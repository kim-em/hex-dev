/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Projection
public import HexCoverings.Sample
public import HexMvGcd.Divide
public import HexResultant.Subresultant

@[expose] public section

/-!
Subresultant-chain certificates for resultants, checked by the kernel.

The resultant `Res(f, g)` of two polynomials in a main variable, with coefficients in
`ℤ[x₀, …, x_{k-1}]`, is read off Brown's subresultant pseudo-remainder sequence
(`HexResultant.Subresultant`): it is the final scale when the last nonzero polynomial is a
constant, and zero otherwise. A certificate lists that sequence: the first scale
`h₂ = lc(g)^δ`, then for each step the scale `h` and the next polynomial. The kernel computes
each pseudo-remainder `prem(prev, curr)` itself (pseudo-division needs no division) and checks,
with `δ` the degree drop,

* `h₂ = lc(g)^δ` and, at each later step, `h · h_prev^(δ-1) = lc(curr)^δ`;
* `prem(prev, curr) = divisor · next` with `deg next < deg curr`, where `divisor` is
  Brown's `(-1)^(δ+1) · lc(prev) · h_prev^δ` (for the first step, the sign alone).

No exact division and no determinant is evaluated. Uniqueness of exact quotients then
identifies the listed sequence with Brown's run, whose final scale is the resultant
(`resultantOrdered_eq_coeffMinor`).

**Packed monomials.** The identities are evaluated after the Kronecker substitution
`xᵢ ↦ X^(2^(w·(k-1-i)))`, which maps a term list to a list of `(exponent, coefficient)`
pairs with a single natural exponent, kept in decreasing order. Comparing two monomials is
one `Nat.blt` and multiplying them one `Nat.add`, both evaluated by the kernel's GMP
arithmetic, instead of a walk over exponent lists. The substitution is a ring
homomorphism; it is injective on polynomials whose degree in every variable is below
`2^w`. Every polynomial entering the check, inputs and certificate alike, has each
exponent below `2^digitBits` (checked). A pseudo-remainder after `δ + 1` rounds has degree at
most `δ + 2` times that bound in each variable, as has each side of the other identities, so
with `w = 2 · digitBits` and `δ < 2^(digitBits - 1)` both sides stay inside the injective
range and an identity of packed values is an identity of polynomials.

The packed operations are written with `Nat.rec` and `List.rec` for kernel reduction;
compiled code uses the equivalent pattern-matching definitions (`@[csimp]`).
-/

namespace Hex.Coverings.Chain

open Hex Hex.RealFormula

/-- A packed polynomial: `(exponent, coefficient)` pairs, exponents strictly decreasing. -/
abbrev Packed := List (Nat × Int)

/-! # Packed arithmetic -/

/-- Merge two packed polynomials, adding coefficients of equal exponents. -/
def mergeImpl : Nat → Packed → Packed → Packed
  | _, [], q => q
  | _, p@(_ :: _), [] => p
  | 0, p, q => p ++ q
  | fuel + 1, t :: ts, u :: us =>
    if Nat.blt u.1 t.1 then t :: mergeImpl fuel ts (u :: us)
    else if Nat.blt t.1 u.1 then u :: mergeImpl fuel (t :: ts) us
    else
      let c := Int.add t.2 u.2
      if Int.decEq c 0 |>.decide then mergeImpl fuel ts us else (t.1, c) :: mergeImpl fuel ts us

/-- Kernel form of `mergeImpl`: a `Nat.rec` on the fuel, each step a non-recursive match. -/
noncomputable def merge (fuel : Nat) : Packed → Packed → Packed :=
  Nat.rec (motive := fun _ => Packed → Packed → Packed)
    (fun p q => match p, q with
      | [], q => q
      | p@(_ :: _), [] => p
      | p, q => p ++ q)
    (fun _ next p q => match p, q with
      | [], q => q
      | p@(_ :: _), [] => p
      | t :: ts, u :: us =>
        if Nat.blt u.1 t.1 then t :: next ts (u :: us)
        else if Nat.blt t.1 u.1 then u :: next (t :: ts) us
        else
          let c := Int.add t.2 u.2
          if Int.decEq c 0 |>.decide then next ts us else (t.1, c) :: next ts us) fuel

@[csimp] theorem merge_eq_impl : @merge = @mergeImpl := by
  funext fuel p q
  induction fuel generalizing p q with
  | zero => cases p <;> cases q <;> rfl
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons t ts =>
      cases q with
      | nil => rfl
      | cons u us =>
        simp only [merge, mergeImpl] at ih ⊢
        by_cases h1 : Nat.blt u.1 t.1 <;> by_cases h2 : Nat.blt t.1 u.1 <;>
          simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true, ih]

/-- Sum of packed polynomials; the fuel `|p| + |q|` always suffices. -/
def add (p q : Packed) : Packed := merge (p.length + q.length) p q

/-- Negation. -/
def negImpl : Packed → Packed
  | [] => []
  | t :: ts => (t.1, Int.neg t.2) :: negImpl ts

/-- Kernel form of `negImpl`. -/
noncomputable def neg (p : Packed) : Packed :=
  List.rec (motive := fun _ => Packed) [] (fun t _ next => (t.1, Int.neg t.2) :: next) p

@[csimp] theorem neg_eq_impl : @neg = @negImpl := by
  funext p
  induction p with
  | nil => rfl
  | cons t ts ih => simp [neg, negImpl] at ih ⊢; exact ih

/-- One term times a packed polynomial; order is preserved. -/
def mulTermImpl (t : Nat × Int) : Packed → Packed
  | [] => []
  | u :: us =>
    let c := Int.mul t.2 u.2
    if Int.decEq c 0 |>.decide then mulTermImpl t us else (Nat.add t.1 u.1, c) :: mulTermImpl t us

/-- Kernel form of `mulTermImpl`. -/
noncomputable def mulTerm (t : Nat × Int) (p : Packed) : Packed :=
  List.rec (motive := fun _ => Packed) []
    (fun u _ next =>
      let c := Int.mul t.2 u.2
      if Int.decEq c 0 |>.decide then next else (Nat.add t.1 u.1, c) :: next) p

@[csimp] theorem mulTerm_eq_impl : @mulTerm = @mulTermImpl := by
  funext t p
  induction p with
  | nil => rfl
  | cons u us ih => simp only [mulTerm, mulTermImpl] at ih ⊢; rw [ih]

/-- One balanced round: add adjacent pairs. -/
def mergeRoundImpl : List Packed → List Packed
  | [] => []
  | [p] => [p]
  | p :: q :: ps => add p q :: mergeRoundImpl ps

/-- Kernel form of `mergeRoundImpl`, carrying the pending unpaired row. -/
noncomputable def mergeRound (ps : List Packed) : List Packed :=
  List.rec (motive := fun _ => Option Packed → List Packed)
    (fun pend => match pend with | none => [] | some p => [p])
    (fun q _ next pend => match pend with
      | none => next (some q)
      | some p => add p q :: next none) ps none

theorem mergeRound_cons_cons (p q : Packed) (ps : List Packed) :
    mergeRound (p :: q :: ps) = add p q :: mergeRound ps := rfl

@[csimp] theorem mergeRound_eq_impl : @mergeRound = @mergeRoundImpl := by
  funext ps
  induction ps using mergeRoundImpl.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 p q ps ih => rw [mergeRound_cons_cons, mergeRoundImpl, ih]

/-- Sum rows by balanced rounds; `fuel` rounds, then a fold. -/
def mergeRowsImpl : Nat → List Packed → Packed
  | _, [] => []
  | _, [p] => p
  | 0, ps => ps.foldr add []
  | fuel + 1, ps => mergeRowsImpl fuel (mergeRoundImpl ps)

/-- Kernel form of `mergeRowsImpl`. -/
noncomputable def mergeRows (fuel : Nat) : List Packed → Packed :=
  Nat.rec (motive := fun _ => List Packed → Packed)
    (fun ps => match ps with | [] => [] | [p] => p | ps => ps.foldr add [])
    (fun _ next ps => match ps with | [] => [] | [p] => p | ps => next (mergeRound ps)) fuel

@[csimp] theorem mergeRows_eq_impl : @mergeRows = @mergeRowsImpl := by
  funext fuel ps
  induction fuel generalizing ps with
  | zero => rcases ps with _ | ⟨p, _ | ⟨q, ps⟩⟩ <;> rfl
  | succ n ih =>
    rcases ps with _ | ⟨p, _ | ⟨q, ps⟩⟩
    · rfl
    · rfl
    · simp only [mergeRows, mergeRowsImpl, ← mergeRound_eq_impl] at ih ⊢; exact ih _

/-- The rows `t · q` for the terms `t` of `p`. -/
def rowsImpl (q : Packed) : Packed → List Packed
  | [] => []
  | t :: ts => mulTerm t q :: rowsImpl q ts

/-- Kernel form of `rowsImpl`. -/
noncomputable def rows (q p : Packed) : List Packed :=
  List.rec (motive := fun _ => List Packed) [] (fun t _ next => mulTerm t q :: next) p

@[csimp] theorem rows_eq_impl : @rows = @rowsImpl := by
  funext q p
  induction p with
  | nil => rfl
  | cons t ts ih => simp only [rows, rowsImpl] at ih ⊢; rw [ih]

/-- Product of packed polynomials. -/
def mul (p q : Packed) : Packed := mergeRows p.length (rows q p)

/-- The constant `1`. -/
def one : Packed := [(0, 1)]

/-- Power by repeated multiplication. -/
def pow (p : Packed) : Nat → Packed
  | 0 => one
  | n + 1 => mul p (pow p n)

/-- Structural equality. -/
def beqImpl : Packed → Packed → Bool
  | [], [] => true
  | t :: ts, u :: us => Nat.beq t.1 u.1 && (Int.decEq t.2 u.2).decide && beqImpl ts us
  | _, _ => false

/-- Kernel form of `beqImpl`. -/
noncomputable def beq (p q : Packed) : Bool :=
  List.rec (motive := fun _ => Packed → Bool)
    (fun q => match q with | [] => true | _ :: _ => false)
    (fun t _ next q => match q with
      | [] => false
      | u :: us => Nat.beq t.1 u.1 && (Int.decEq t.2 u.2).decide && next us) p q

@[csimp] theorem beq_eq_impl : @beq = @beqImpl := by
  funext p q
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons t ts ih => cases q <;> simp [beq, beqImpl, ← ih]

/-! # Polynomials in the main variable

A polynomial in the main variable is the list of its coefficients, constant first. The
pseudo-remainder is written once over any coefficient operations (`premWith`), so that its
packed instance and its algebraic reading share one definition. -/

section Generic

variable {α : Type} (zero : α) (add : α → α → α) (mul : α → α → α) (neg : α → α)

/-- Coefficientwise sum, the shorter list padded with `zero`. -/
def addWith : List α → List α → List α
  | [], b => b
  | a@(_ :: _), [] => a
  | x :: xs, y :: ys => add x y :: addWith xs ys

/-- `r` rounds of pseudo-division by `b`, whose leading coefficient is `lb`: each round
replaces `a` by `lb · a - lead(a) · x^(|a| - |b|) · b`, whose leading coefficient cancels and
is dropped. -/
def premWith (b : List α) (lb : α) : Nat → List α → List α
  | 0, a => a
  | r + 1, a =>
    let t := a.getLastD zero
    let sb := List.replicate (a.length - b.length) zero ++ b
    premWith b lb r ((addWith add (a.map (mul lb)) (sb.map (mul (neg t)))).dropLast)

end Generic

/-- Multiply every coefficient by `c`. -/
def scaleL (c : Packed) : List Packed → List Packed
  | [] => []
  | x :: xs => mul c x :: scaleL c xs

/-- The pseudo-remainder `lc(b)^(|a| - |b| + 1) · a mod b`, not trimmed. -/
def prem (a b : List Packed) : List Packed :=
  premWith [] add mul neg b (b.getLastD []) (a.length - b.length + 1) a

/-- Coefficientwise equality, missing coefficients read as zero. -/
def eqL : List Packed → List Packed → Bool
  | [], b => b.all List.isEmpty
  | x :: xs, [] => x.isEmpty && xs.all List.isEmpty
  | x :: xs, y :: ys => beq x y && eqL xs ys

/-- The leading (last) coefficient. -/
def lead (a : List Packed) : Packed := a.getLastD []

/-! # Packing -/

/-- Bits per variable of a packed exponent. -/
def digitBits : Nat := 16

/-- Width of a packed exponent digit. -/
def width : Nat := 2 * digitBits

/-- The packed exponent of `e = [e₀, …, e_{k-1}]`: `Σ eᵢ · 2^(width · (k-1-i))`. -/
def packExp (acc : Nat) : List Nat → Nat
  | [] => acc
  | e :: es => packExp (Nat.add (Nat.shiftLeft acc width) e) es

/-- Pack a kernel list term by term. A canonical list (decreasing lexicographic exponents
with every entry below `2^width`) packs to decreasing exponents. -/
def pack : KPoly → Packed
  | [] => []
  | t :: ts => (packExp 0 t.1, t.2) :: pack ts

/-- Every exponent entry is below `2^digitBits`. -/
def digitsOK : KPoly → Bool
  | [] => true
  | t :: ts => t.1.all (fun e => Nat.blt e (Nat.pow 2 digitBits)) && digitsOK ts

/-- A kernel list the check accepts: canonical in `k` variables, entries below
`2^digitBits`. -/
def valid (k : Nat) (c : KPoly) : Bool := MvPoly.Kernel.isCanonical k c && digitsOK c

/-! # Certificates -/

/-- One step of Brown's sequence after the first: the scale `h` of `curr` and the next
polynomial (`[]` when the pseudo-remainder vanishes or `curr` is constant). -/
structure Step where
  h : KPoly
  next : List KPoly
  deriving Repr, Inhabited

/-- A certificate for `Res(f, g)` with `deg g ≤ deg f`: the scale `h₂ = lc(g)^δ`, the third
polynomial `g₃` (`[]` when the first pseudo-remainder vanishes), and the later steps. -/
structure Cert where
  h₂ : KPoly
  g₃ : List KPoly
  steps : List Step
  deriving Repr, Inhabited

/-- `(-1)^n` as a packed constant. -/
def sign (n : Nat) : Packed := if n % 2 == 0 then one else [(0, -1)]

/-- `next` is a list of valid kernel lists, shorter than `curr`, with a nonzero leading
coefficient unless empty, and `prem(prev, curr) = divisor · next`. -/
def stepOK (k : Nat) (prev curr : List Packed) (divisor : Packed) (next : List KPoly) : Bool :=
  next.all (valid k) && Nat.blt next.length curr.length &&
  (next.isEmpty || !(next.getLastD []).isEmpty) &&
  eqL (prem prev curr) (scaleL divisor (next.map pack))

/-- Walk the later steps. `prev` and `curr` are packed valid lists, `curr` nonempty with a
nonzero leading coefficient; `hPrev` is the packed previous scale. Returns the resultant. -/
def walk (k : Nat) : List Packed → List Packed → Packed → List Step → Option KPoly
  | _, _, _, [] => none
  | prev, curr, hPrev, s :: rest =>
    let δ := prev.length - curr.length
    if !(valid k s.h && Nat.blt 0 δ && Nat.blt δ (Nat.pow 2 (digitBits - 1)) &&
        beq (mul (pack s.h) (pow hPrev (δ - 1))) (pow (lead curr) δ)) then none
    else if curr.length == 1 then (if rest.isEmpty && s.next.isEmpty then some s.h else none)
    else
      let divisor := mul (sign (δ + 1)) (mul (lead prev) (pow hPrev δ))
      if !stepOK k prev curr divisor s.next then none
      else if s.next.isEmpty then (if rest.isEmpty then some [] else none)
      else walk k curr (s.next.map pack) (pack s.h) rest

/-- Check a certificate for `Res(f, g)`, where `f` and `g` are the coefficient lists
(constant first, leading coefficient nonzero) of the two polynomials, `deg f ≥ deg g ≥ 1`.
Returns the resultant as a kernel list in `k` variables. -/
def check (k : Nat) (f g : List KPoly) (c : Cert) : Option KPoly :=
  let δ := f.length - g.length
  if !(f.all (valid k) && g.all (valid k) && valid k c.h₂ && Nat.blt 1 g.length &&
      Nat.ble g.length f.length && !(f.getLastD []).isEmpty && !(g.getLastD []).isEmpty &&
      Nat.blt δ (Nat.pow 2 (digitBits - 1))) then none
  else
    let F := f.map pack
    let G := g.map pack
    if !(beq (pack c.h₂) (pow (lead G) δ) && stepOK k F G (sign (δ + 1)) c.g₃) then none
    else if c.g₃.isEmpty then (if c.steps.isEmpty then some [] else none)
    else walk k G (c.g₃.map pack) (pack c.h₂) c.steps

/-! # Producer -/

section Producer

variable {k : Nat}

open DensePoly in
/-- The kernel lists of the coefficients of `p`, constant first. -/
def coeffLists (p : DensePoly (Poly k)) : List KPoly :=
  p.coeffs.toList.map MvPoly.Kernel.toList

open DensePoly in
/-- Brown's later steps from the state `(prev, curr, hPrev)`, with the same recurrence as
`subresultantAux`. -/
def produceSteps (prev curr : DensePoly (Poly k)) (hPrev : Poly k) : Nat → List Step
  | 0 => []
  | fuel + 1 =>
    let δ := prev.size - curr.size
    let hCurr := divExp curr.leadingCoeff hPrev δ
    let p := (pseudoDivMod prev curr).2
    if curr.size == 1 then [⟨MvPoly.Kernel.toList hCurr, []⟩]
    else if p.isZero then [⟨MvPoly.Kernel.toList hCurr, []⟩]
    else
      let divisor := negOnePow (δ + 1) * prev.leadingCoeff * powNat hPrev δ
      let next := divScalarImpl p divisor
      ⟨MvPoly.Kernel.toList hCurr, coeffLists next⟩ ::
        produceSteps curr next hCurr fuel

open DensePoly in
/-- The certificate of `Res(f, g)` for `deg f ≥ deg g`, following `subresultantOrdered`.
It is total; `check` accepts it exactly when `deg g ≥ 1` and every exponent of the inputs and of
the listed scales and polynomials fits the packing bounds, so a caller checks it compiled and
falls back to the Laplace determinant when it is rejected. -/
def produce (f g : DensePoly (Poly k)) : Cert :=
  let δ := f.size - g.size
  let h₂ := powNat g.leadingCoeff δ
  let p := (pseudoDivMod f g).2
  if p.isZero then ⟨MvPoly.Kernel.toList h₂, [], []⟩
  else
    let g₃ := scaleImpl (negOnePow (δ + 1)) p
    ⟨MvPoly.Kernel.toList h₂, coeffLists g₃, produceSteps g g₃ h₂ (g.size + 1)⟩

end Producer

/-! # Resultants with optional certificates -/

section Resultant

variable {k : Nat}

/-- `Res(f, g)` as a kernel list, by the Laplace determinant of the Sylvester matrix. -/
def laplace (f g : DensePoly (Poly k)) : KPoly :=
  MvPoly.Kernel.toList (Poly.psc f g f.natDegree g.natDegree 0)

/-- Equality of lists of kernel lists. -/
def eqLists : List KPoly → List KPoly → Bool
  | [], [] => true
  | a :: as, b :: bs => MvPoly.Kernel.beq a b && eqLists as bs
  | _, _ => false

/-- A chain certificate for `Res(f, g)` with the coefficient lists of `f` and `g`. The kernel
compares the lists with the inputs' once and checks the certificate on the literal lists: it
evaluates lazily, so a certificate read against the computed coefficients would recompute them
at every use. -/
structure Witness where
  f : List KPoly
  g : List KPoly
  cert : Cert
  deriving Repr, Inhabited

/-- `Res(f, g)` from the witness `w`, its certificate read for the inputs in order of decreasing
degree, or `none` when the lists are not the inputs' or `check` rejects the certificate.
Reading it for `(g, f)` contributes the sign `(-1)^(deg f · deg g)`. -/
def checkFor (w : Witness) (f g : DensePoly (Poly k)) : Option KPoly :=
  if !(eqLists (coeffLists f) w.f && eqLists (coeffLists g) w.g) then none
  else if w.g.length ≤ w.f.length then check k w.f w.g w.cert
  else (check k w.g w.f w.cert).map fun r =>
    if (w.f.length - 1) * (w.g.length - 1) % 2 == 0 then r else MvPoly.Kernel.neg r

/-- `Res(f, g)` as a kernel list, from a chain certificate when one is given and `check` accepts
it (`checkFor`), and otherwise by the Laplace determinant (`laplace`). The value is
`laplace f g` in every case (`resultant_eq`), so the certificate only chooses how it is
computed. -/
def resultant : Option Witness → DensePoly (Poly k) → DensePoly (Poly k) → KPoly
  | none, f, g => laplace f g
  | some w, f, g =>
    match checkFor w f g with
    | some r => r
    | none => laplace f g

/-- A certificate for `Res(f, g)` that `check` accepts, with the resultant it gives, or `none`
with the Laplace resultant when `produce`'s certificate is rejected (a constant input, or
exponents beyond the packing bounds). -/
def certify (f g : DensePoly (Poly k)) : Option Witness × KPoly :=
  let w : Witness := ⟨coeffLists f, coeffLists g,
    if g.size ≤ f.size then produce f g else produce g f⟩
  match checkFor w f g with
  | some r => (some w, r)
  | none => (none, laplace f g)

end Resultant

/-! # Examples -/

section Examples

/-- `Res(X² + y, X² + yX - 1) = y³ + y² + 2y + 1`, with a two-step chain, checked by the
kernel. -/
example : check 1 [[([1], 1)], [], [([0], 1)]] [[([0], -1)], [([1], 1)], [([0], 1)]]
    { h₂ := [([0], 1)], g₃ := [[([1], -1), ([0], -1)], [([1], 1)]],
      steps := [{ h := [([1], 1)], next := [[([3], 1), ([2], 1), ([1], 2), ([0], 1)]] },
        { h := [([3], 1), ([2], 1), ([1], 2), ([0], 1)], next := [] }] } =
    some [([3], 1), ([2], 1), ([1], 2), ([0], 1)] := by
  decide +kernel

end Examples

end Hex.Coverings.Chain
