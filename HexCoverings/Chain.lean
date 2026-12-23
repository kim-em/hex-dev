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

/-- Merge two packed polynomials, adding coefficients of equal exponents. With too little
fuel the rest is appended unmerged: the result still denotes the sum (`den_mergeImpl`, for
every fuel), possibly not in normal form; `add` passes `|p| + |q|`, which suffices for inputs
already in normal form. -/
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

/-- `merge` and `mergeImpl` agree for every fuel, so compiled code runs `mergeImpl`. -/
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

/-- `neg` and `negImpl` agree, so compiled code runs `negImpl`. -/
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

/-- `mulTerm` and `mulTermImpl` agree, so compiled code runs `mulTermImpl`. -/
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

/-- `mergeRound` adds the first two rows and continues with the rest. -/
theorem mergeRound_cons_cons (p q : Packed) (ps : List Packed) :
    mergeRound (p :: q :: ps) = add p q :: mergeRound ps := rfl

/-- `mergeRound` and `mergeRoundImpl` agree, so compiled code runs `mergeRoundImpl`. -/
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

/-- `mergeRows` and `mergeRowsImpl` agree for every fuel, so compiled code runs `mergeRowsImpl`. -/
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

/-- `rows` and `rowsImpl` agree, so compiled code runs `rowsImpl`. -/
@[csimp] theorem rows_eq_impl : @rows = @rowsImpl := by
  funext q p
  induction p with
  | nil => rfl
  | cons t ts ih => simp only [rows, rowsImpl] at ih ⊢; rw [ih]

/-- Product of packed polynomials. -/
def mul (p q : Packed) : Packed := mergeRows p.length (rows q p)

/-- The constant `1`. -/
def one : Packed := [(0, 1)]

/-- `p ^ n` by repeated multiplication, returning `p` itself at `n = 1`. On the measured
inputs and exponents `2` to `16` (`reports/data/hexcoverings-horner/PowKernel.lean`), repeated
squaring was slower in the kernel from `n = 3`. -/
def pow (p : Packed) : Nat → Packed
  | 0 => one
  | 1 => p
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

/-- `beq` and `beqImpl` agree, so compiled code runs `beqImpl`. -/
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
  /-- The scale `h` of `curr`, with `h · h_prev^(δ-1) = lc(curr)^δ`; when `curr` is constant,
  the resultant. -/
  h : KPoly
  /-- The next polynomial, `prem(prev, curr)` divided by Brown's divisor, as coefficient lists
  constant first; `[]` when the pseudo-remainder vanishes or `curr` is constant. -/
  next : List KPoly
  deriving Repr, Inhabited

/-- A certificate for `Res(f, g)` with `deg g ≤ deg f`: the scale `h₂ = lc(g)^δ`, the third
polynomial `g₃` (`[]` when the first pseudo-remainder vanishes), and the later steps. -/
structure Cert where
  /-- The first scale `h₂ = lc(g)^δ`, with `δ = deg f - deg g`. -/
  h₂ : KPoly
  /-- The third polynomial `(-1)^(δ+1) · prem(f, g)`, as coefficient lists constant first; `[]`
  when `prem(f, g) = 0`. -/
  g₃ : List KPoly
  /-- The later steps: the first gives the scale of `g₃` and the polynomial after it, and so on
  down the sequence. -/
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
Returns the resultant as a kernel list in `k` variables.

Each degree drop `δ = prev.length - curr.length` is at most `deg f`: `deg g ≤ deg f`, and each
list is shorter than the last. The scale identities take `δ`-th powers (`pow`); the power of a
leading coefficient such as `1 + y + z` has `Θ(δ²)` terms, and computing it by repeated
multiplication costs `Θ(δ³)` term products. Kernel replay of this path cannot poll for heartbeats or
cancellation; compiled callers use `checkM`, which runs a `tick` before each row and each sum
of rows of every product. -/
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

/-! # Interruptible checks

Compiled twins of the packed arithmetic, `walk` and `check` in a monad, running `tick` before
each row and each sum of rows of a product, before each round of a pseudo-division and before
each step. With `tick := pure ()` in `Id` each is its pure form (`checkM_id`), so the kernel
reduces the pure forms, unchanged, and compiled callers that can poll call these. -/

section Ticked

variable {m : Type → Type} [Monad m] (tick : m Unit)

/-- The rows `t · q` for the terms `t` of `p` after `acc` reversed, running `tick` before each;
each row is computed before the next tick, as the argument of the tail call. -/
def rowsAcc (q : Packed) : List Packed → Packed → m (List Packed)
  | acc, [] => pure acc.reverse
  | acc, t :: ts => do
    tick
    rowsAcc q (mulTerm t q :: acc) ts

/-- `rowsImpl`, running `tick` before each row (`rowsAcc`). -/
def rowsM (q p : Packed) : m (List Packed) := rowsAcc tick q [] p

/-- One balanced round after `acc` reversed, running `tick` before each sum; each sum is computed
before the next tick, as the argument of the tail call. -/
def mergeRoundAcc : List Packed → List Packed → m (List Packed)
  | acc, [] => pure acc.reverse
  | acc, [p] => pure (p :: acc).reverse
  | acc, p :: q :: ps => do
    tick
    mergeRoundAcc (add p q :: acc) ps

/-- `mergeRoundImpl`, running `tick` before each sum (`mergeRoundAcc`). -/
def mergeRoundM (ps : List Packed) : m (List Packed) := mergeRoundAcc tick [] ps

/-- `mergeRowsImpl`, running `tick` before each sum (`mergeRoundM`) and before the final fold. -/
def mergeRowsM : Nat → List Packed → m Packed
  | _, [] => pure []
  | _, [p] => pure p
  | 0, ps => do
    tick
    return ps.foldr add []
  | fuel + 1, ps => do mergeRowsM fuel (← mergeRoundM tick ps)

/-- `mul`, running `tick` before each row and each sum of rows. -/
def mulM (p q : Packed) : m Packed := do mergeRowsM tick p.length (← rowsM tick q p)

/-- `pow`, by `mulM`. -/
def powM (p : Packed) : Nat → m Packed
  | 0 => pure one
  | 1 => pure p
  | n + 1 => do mulM tick p (← powM p n)

/-- `premWith` with a monadic product, running `tick` before each round. -/
def premWithM {α : Type} (zero : α) (add : α → α → α) (mul : α → α → m α) (neg : α → α)
    (b : List α) (lb : α) : Nat → List α → m (List α)
  | 0, a => pure a
  | r + 1, a => do
    tick
    let t := a.getLastD zero
    let sb := List.replicate (a.length - b.length) zero ++ b
    let x ← a.mapM (mul lb)
    let y ← sb.mapM (mul (neg t))
    premWithM zero add mul neg b lb r (addWith add x y).dropLast

/-- `prem`, by `premWithM` and `mulM`. -/
def premM (a b : List Packed) : m (List Packed) :=
  premWithM tick [] add (mulM tick) neg b (b.getLastD []) (a.length - b.length + 1) a

/-- `scaleL`, by `mulM`. -/
def scaleLM (c : Packed) : List Packed → m (List Packed)
  | [] => pure []
  | x :: xs => do
    let y ← mulM tick c x
    return y :: (← scaleLM c xs)

/-- `stepOK`, by `premM` and `scaleLM`. -/
def stepOKM (k : Nat) (prev curr : List Packed) (divisor : Packed) (next : List KPoly) :
    m Bool := do
  if !(next.all (valid k) && Nat.blt next.length curr.length &&
      (next.isEmpty || !(next.getLastD []).isEmpty)) then return false
  let p ← premM tick prev curr
  let q ← scaleLM tick divisor (next.map pack)
  return eqL p q

/-- `walk`, running `tick` before each step and through its products. -/
def walkM (k : Nat) : List Packed → List Packed → Packed → List Step → m (Option KPoly)
  | _, _, _, [] => pure none
  | prev, curr, hPrev, s :: rest => do
    tick
    let δ := prev.length - curr.length
    if !(valid k s.h && Nat.blt 0 δ && Nat.blt δ (Nat.pow 2 (digitBits - 1))) then return none
    let l ← mulM tick (pack s.h) (← powM tick hPrev (δ - 1))
    let r ← powM tick (lead curr) δ
    if !beq l r then return none
    if curr.length == 1 then return (if rest.isEmpty && s.next.isEmpty then some s.h else none)
    let divisor ← mulM tick (sign (δ + 1)) (← mulM tick (lead prev) (← powM tick hPrev δ))
    if !(← stepOKM tick k prev curr divisor s.next) then return none
    if s.next.isEmpty then return (if rest.isEmpty then some [] else none)
    walkM k curr (s.next.map pack) (pack s.h) rest

/-- `check`, running `tick` first and through its products (`walkM`). -/
def checkM (k : Nat) (f g : List KPoly) (c : Cert) : m (Option KPoly) := do
  tick
  let δ := f.length - g.length
  if !(f.all (valid k) && g.all (valid k) && valid k c.h₂ && Nat.blt 1 g.length &&
      Nat.ble g.length f.length && !(f.getLastD []).isEmpty && !(g.getLastD []).isEmpty &&
      Nat.blt δ (Nat.pow 2 (digitBits - 1))) then return none
  let F := f.map pack
  let G := g.map pack
  if !beq (pack c.h₂) (← powM tick (lead G) δ) then return none
  if !(← stepOKM tick k F G (sign (δ + 1)) c.g₃) then return none
  if c.g₃.isEmpty then return (if c.steps.isEmpty then some [] else none)
  walkM tick k G (c.g₃.map pack) (pack c.h₂) c.steps

end Ticked

section TickedId

/-- With `tick := pure ()` in `Id`, `rowsAcc` returns `acc.reverse ++ rowsImpl q p`. -/
theorem rowsAcc_id (q : Packed) (acc : List Packed) (p : Packed) :
    Id.run (rowsAcc (pure ()) q acc p) = acc.reverse ++ rowsImpl q p := by
  induction p generalizing acc with
  | nil => simp [rowsAcc, rowsImpl]
  | cons t ts ih => simp [rowsAcc, rowsImpl, ih]

/-- With `tick := pure ()` in `Id`, `rowsM` is `rows`. -/
theorem rowsM_id (q p : Packed) : Id.run (rowsM (pure ()) q p) = rows q p := by
  rw [rows_eq_impl, rowsM, rowsAcc_id, List.reverse_nil, List.nil_append]

/-- With `tick := pure ()` in `Id`, `mergeRoundAcc` returns `acc.reverse ++ mergeRoundImpl ps`. -/
theorem mergeRoundAcc_id (acc ps : List Packed) :
    Id.run (mergeRoundAcc (pure ()) acc ps) = acc.reverse ++ mergeRoundImpl ps := by
  induction ps using mergeRoundImpl.induct generalizing acc with
  | case1 => simp [mergeRoundAcc, mergeRoundImpl]
  | case2 => simp [mergeRoundAcc, mergeRoundImpl]
  | case3 p q ps ih => simp [mergeRoundAcc, mergeRoundImpl, ih]

/-- With `tick := pure ()` in `Id`, `mergeRoundM` is `mergeRound`. -/
theorem mergeRoundM_id (ps : List Packed) :
    Id.run (mergeRoundM (pure ()) ps) = mergeRound ps := by
  rw [mergeRound_eq_impl, mergeRoundM, mergeRoundAcc_id, List.reverse_nil, List.nil_append]

/-- With `tick := pure ()` in `Id`, `mergeRowsM` is `mergeRows`. -/
theorem mergeRowsM_id (fuel : Nat) (ps : List Packed) :
    Id.run (mergeRowsM (pure ()) fuel ps) = mergeRows fuel ps := by
  rw [mergeRows_eq_impl]
  induction fuel generalizing ps with
  | zero => rcases ps with _ | ⟨p, _ | ⟨q, ps⟩⟩ <;> rfl
  | succ n ih =>
    rcases ps with _ | ⟨p, _ | ⟨q, ps⟩⟩
    · rfl
    · rfl
    · simp only [mergeRowsM, mergeRowsImpl, Id.run_bind, ih, mergeRoundM_id, mergeRound_eq_impl]

/-- With `tick := pure ()` in `Id`, `mulM` is `mul`. -/
theorem mulM_id (p q : Packed) : Id.run (mulM (pure ()) p q) = mul p q := by
  simp only [mulM, mul, Id.run_bind, rowsM_id, mergeRowsM_id]

/-- With `tick := pure ()` in `Id`, `powM` is `pow`. -/
theorem powM_id (p : Packed) : ∀ n, Id.run (powM (pure ()) p n) = pow p n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp only [powM, pow, Id.run_bind, powM_id p (n + 1), mulM_id]

/-- For a decidable proposition `c`, `Id.run` commutes with `if c`. -/
theorem idRun_ite {α : Type} (c : Prop) [Decidable c] (a b : Id α) :
    Id.run (if c then a else b) = if c then Id.run a else Id.run b := by
  split <;> rfl

/-- `Id.run` of `List.mapM` in `Id` is `List.map` of the runs of `f`. -/
theorem idRun_mapM {α β : Type} (f : α → Id β) (l : List α) :
    Id.run (l.mapM f) = l.map fun x => Id.run (f x) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.mapM_cons, Id.run_bind, Id.run_pure, List.map_cons, ← ih]

/-- If each monadic product runs to the pure one (`hmul : Id.run (mulM x y) = mul x y`), then
`premWithM` with `tick := pure ()` in `Id` is `premWith`. -/
theorem premWithM_id {α : Type} (zero : α) (add : α → α → α) (mul : α → α → α)
    (mulM : α → α → Id α) (hmul : ∀ x y, Id.run (mulM x y) = mul x y) (neg : α → α)
    (b : List α) (lb : α) (r : Nat) (a : List α) :
    Id.run (premWithM (pure ()) zero add mulM neg b lb r a) =
      premWith zero add mul neg b lb r a := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    simp only [premWithM, premWith, Id.run_bind, idRun_mapM, hmul, ih]

/-- With `tick := pure ()` in `Id`, `premM` is `prem`. -/
theorem premM_id (a b : List Packed) : Id.run (premM (pure ()) a b) = prem a b :=
  premWithM_id _ _ mul _ mulM_id _ _ _ _ _

/-- With `tick := pure ()` in `Id`, `scaleLM` is `scaleL`. -/
theorem scaleLM_id (c : Packed) (xs : List Packed) :
    Id.run (scaleLM (pure ()) c xs) = scaleL c xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [scaleLM, scaleL, Id.run_bind, Id.run_pure, mulM_id, ← ih]

/-- With `tick := pure ()` in `Id`, `stepOKM` is `stepOK`. -/
theorem stepOKM_id (k : Nat) (prev curr : List Packed) (divisor : Packed) (next : List KPoly) :
    Id.run (stepOKM (pure ()) k prev curr divisor next) = stepOK k prev curr divisor next := by
  unfold stepOKM stepOK
  by_cases h : (next.all (valid k) && Nat.blt next.length curr.length &&
      (next.isEmpty || !(next.getLastD []).isEmpty)) = true
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Id.run_bind,
      premM_id, scaleLM_id, Id.run_pure]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.not_false, ↓reduceIte, Bool.false_and, Id.run_pure]

/-- With `tick := pure ()` in `Id`, `walkM` is `walk`. -/
theorem walkM_id (k : Nat) (steps : List Step) (prev curr : List Packed) (hPrev : Packed) :
    Id.run (walkM (pure ()) k prev curr hPrev steps) = walk k prev curr hPrev steps := by
  induction steps generalizing prev curr hPrev with
  | nil => rfl
  | cons s rest ih =>
    simp only [walkM, walk, Id.run_bind, Id.run_pure, idRun_ite, mulM_id, powM_id, stepOKM_id,
      ih]
    cases (valid k s.h && Nat.blt 0 (prev.length - curr.length) &&
        Nat.blt (prev.length - curr.length) (Nat.pow 2 (digitBits - 1))) <;>
      cases beq (mul (pack s.h) (pow hPrev (prev.length - curr.length - 1)))
        (pow (lead curr) (prev.length - curr.length)) <;> rfl

/-- With `tick := pure ()` in `Id`, `checkM` is `check`. -/
theorem checkM_id (k : Nat) (f g : List KPoly) (c : Cert) :
    Id.run (checkM (pure ()) k f g c) = check k f g c := by
  simp only [checkM, check, Id.run_bind, Id.run_pure, idRun_ite, powM_id, stepOKM_id, walkM_id]
  cases (f.all (valid k) && g.all (valid k) && valid k c.h₂ && Nat.blt 1 g.length &&
      Nat.ble g.length f.length && !(f.getLastD []).isEmpty && !(g.getLastD []).isEmpty &&
      Nat.blt (f.length - g.length) (Nat.pow 2 (digitBits - 1))) <;>
    cases beq (pack c.h₂) (pow (lead (g.map pack)) (f.length - g.length)) <;>
    cases stepOK k (f.map pack) (g.map pack) (sign (f.length - g.length + 1)) c.g₃ <;> rfl

end TickedId

/-! # Producer -/

section Producer

variable {k : Nat}

open DensePoly in
/-- The kernel lists of the coefficients of `p`, constant first. -/
def coeffLists (p : DensePoly (Poly k)) : List KPoly :=
  p.coeffs.toList.map MvPoly.Kernel.toList

/-- The coefficients denoted by a list of kernel lists. -/
def dl (L : List KPoly) : List (Poly k) := L.map MvPoly.Kernel.denote

/-- The dense polynomial in the main variable of a list of kernel lists, constant first. -/
def Fp (L : List KPoly) : DensePoly (Poly k) := DensePoly.ofList (dl L)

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
It is total; `check` rejects it when `deg g = 0`, when an exponent of the inputs or of the
listed scales and polynomials exceeds the packing bound, or when a degree drop reaches the
checker's bound `2^15` (SPEC `hex-coverings`), so a caller checks it compiled and
falls back to the determinant's value when it is rejected (`laplace`, or compiled
`laplaceM`, which computes it by Brown's sequence for nonzero inputs). -/
def produce (f g : DensePoly (Poly k)) : Cert :=
  let δ := f.size - g.size
  let h₂ := powNat g.leadingCoeff δ
  let p := (pseudoDivMod f g).2
  if p.isZero then ⟨MvPoly.Kernel.toList h₂, [], []⟩
  else
    let g₃ := scaleImpl (negOnePow (δ + 1)) p
    ⟨MvPoly.Kernel.toList h₂, coeffLists g₃, produceSteps g g₃ h₂ (g.size + 1)⟩

open DensePoly in
/-- `produceSteps` in a monad, running `tick` before each step and through its scale
(`divExpM`), pseudo-remainder (`DensePoly.pseudoDivModM`), divisor (`powNatM`, and before
each of its two products) and exact division (`DensePoly.divScalarM`). With
`tick = pure ()` in `Id` it is `produceSteps` (`produceStepsM_pure`). -/
def produceStepsM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit)
    (prev curr : DensePoly (Poly k)) (hPrev : Poly k) : Nat → m (List Step)
  | 0 => pure []
  | fuel + 1 => do
    tick
    let δ := prev.size - curr.size
    let hCurr ← divExpM tick curr.leadingCoeff hPrev δ
    if curr.size == 1 then return [⟨MvPoly.Kernel.toList hCurr, []⟩]
    let p := (← DensePoly.pseudoDivModM tick prev curr).2
    if p.isZero then return [⟨MvPoly.Kernel.toList hCurr, []⟩]
    let s ← powNatM tick hPrev δ
    tick
    let a := negOnePow (δ + 1) * prev.leadingCoeff
    tick
    let next ← DensePoly.divScalarM tick p (a * s)
    return ⟨MvPoly.Kernel.toList hCurr, coeffLists next⟩ ::
      (← produceStepsM tick curr next hCurr fuel)

/-- With `tick := pure ()` in `Id`, `produceStepsM` is `produceSteps`. -/
theorem produceStepsM_pure (prev curr : DensePoly (Poly k)) (hPrev : Poly k) (fuel : Nat) :
    Id.run (produceStepsM (pure ()) prev curr hPrev fuel) = produceSteps prev curr hPrev fuel := by
  induction fuel generalizing prev curr hPrev with
  | zero => rfl
  | succ fuel ih =>
    simp only [produceStepsM, produceSteps, beq_iff_eq]
    by_cases h1 : curr.size = 1
    · simp [h1, divExpM_pure]
    by_cases h2 : (DensePoly.pseudoDivMod prev curr).2.isZero = true
    · simp [h1, h2, divExpM_pure, DensePoly.pseudoDivModM_pure]
    · simp [h1, h2, divExpM_pure, DensePoly.pseudoDivModM_pure, powNatM_pure,
        DensePoly.divScalarM_pure, ih]

open DensePoly in
/-- `produce` in a monad, running `tick` first and through its scale (`powNatM`),
pseudo-remainder (`DensePoly.pseudoDivModM`) and later steps (`produceStepsM`). With
`tick = pure ()` in `Id` it is `produce` (`produceM_pure`). -/
def produceM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (f g : DensePoly (Poly k)) :
    m Cert := do
  tick
  let δ := f.size - g.size
  let h₂ ← powNatM tick g.leadingCoeff δ
  let p := (← DensePoly.pseudoDivModM tick f g).2
  if p.isZero then return ⟨MvPoly.Kernel.toList h₂, [], []⟩
  let g₃ := DensePoly.scaleImpl (negOnePow (δ + 1)) p
  return ⟨MvPoly.Kernel.toList h₂, coeffLists g₃, ← produceStepsM tick g g₃ h₂ (g.size + 1)⟩

/-- With `tick := pure ()` in `Id`, `produceM` is `produce`. -/
theorem produceM_pure (f g : DensePoly (Poly k)) :
    Id.run (produceM (pure ()) f g) = produce f g := by
  simp only [produceM, produce]
  by_cases h : (DensePoly.pseudoDivMod f g).2.isZero = true
  · simp [h, powNatM_pure, DensePoly.pseudoDivModM_pure]
  · simp [h, powNatM_pure, DensePoly.pseudoDivModM_pure, produceStepsM_pure]

end Producer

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
