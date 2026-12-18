/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvPoly

@[expose] public section

/-!
Direct conversion of reflected commutative-ring syntax to `Hex.MvPoly`.

The conversion consumes `Lean.Grind.CommRing.Expr` directly. It normalizes
with `Expr.toPoly`, or with `Expr.toPolyC c` when characteristic evidence is
available, traverses the resulting `Lean.Grind.CommRing.Poly`, translates each
ordered variable and exponent to a `Hex.Mono n`, maps every integer
coefficient through the requested coefficient map, and builds the polynomial
with `Hex.MvPoly.ofTerms` under the requested monomial comparator. Every
variable bound is checked; an identifier outside the sealed size is reported
as `none` rather than reduced modulo the size.
-/

namespace Hex.Reflect

open Lean.Grind.CommRing

/-- Reflected commutative-ring syntax, shared with `Lean.Meta.Sym.Arith`. -/
abbrev RingExpr := Lean.Grind.CommRing.Expr

namespace RingExpr

/-- Number of reflected syntax nodes. -/
def size : RingExpr → Nat
  | .num _ | .natCast _ | .intCast _ | .var _ => 1
  | .neg a => size a + 1
  | .pow a _ => size a + 1
  | .add a b | .sub a b | .mul a b => size a + size b + 1

/-- One more than the largest variable identifier, or zero without
variables. -/
def varBound : RingExpr → Nat
  | .num _ | .natCast _ | .intCast _ => 0
  | .var i => i + 1
  | .neg a => varBound a
  | .pow a _ => varBound a
  | .add a b | .sub a b | .mul a b => Nat.max (varBound a) (varBound b)

/-- `b ^ k` saturating at `cap`, by square and multiply on saturated values,
so it performs `O(log k)` multiplications and never computes a value larger
than `cap * cap`. Bases `0` and `1` are answered without the loop. -/
def satPow (cap b k : Nat) : Nat :=
  if k = 0 then Nat.min 1 cap else if b ≤ 1 then Nat.min b cap else go (Nat.min b cap) k 1
where
  /-- `acc * base ^ k`, saturating at `cap`. -/
  go (base k acc : Nat) : Nat :=
    if acc ≥ cap then cap
    else if _h : k = 0 then acc
    else
      go (Nat.min (base * base) cap) (k / 2)
        (if k % 2 = 1 then Nat.min (acc * base) cap else acc)
  termination_by k
  decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

/-- Upper bounds on the number of monomials and on the bit size of any
coefficient produced by expansion, in one pass, saturating at `cap`. Sums add
term counts and products multiply them; a literal power raises the count to
that power. Collecting `t` like products grows a coefficient by `⌈log2 t⌉`
bits, nothing for a single term; the bit bound charges one bit per addition,
sums bits across products, and multiplies bits by a literal exponent. Each
component is `min cap bound`: it is an upper bound only while it is below
`cap`, and equals `cap` otherwise. -/
def sizeBound (cap : Nat) : RingExpr → Nat × Nat
  | .num k | .intCast k => (Nat.min 1 cap, Nat.min (Nat.log2 k.natAbs + 1) cap)
  | .natCast k => (Nat.min 1 cap, Nat.min (Nat.log2 k + 1) cap)
  | .var _ => (Nat.min 1 cap, Nat.min 1 cap)
  | .neg a => sizeBound cap a
  | .pow a k =>
    let (t, b) := sizeBound cap a
    if k = 0 then (Nat.min 1 cap, Nat.min 1 cap)
    else (satPow cap t k, Nat.min ((b + growth t) * k) cap)
  | .add a b | .sub a b =>
    let (ta, ba) := sizeBound cap a
    let (tb, bb) := sizeBound cap b
    (Nat.min (ta + tb) cap, Nat.min (Nat.max ba bb + 1) cap)
  | .mul a b =>
    let (ta, ba) := sizeBound cap a
    let (tb, bb) := sizeBound cap b
    (Nat.min (ta * tb) cap, Nat.min (ba + bb + growth ta) cap)
where
  /-- Extra bits from collecting up to `t` like monomials: a sum of `t`
  coefficients below `2 ^ b` is below `2 ^ (b + ⌈log2 t⌉)`. -/
  growth (t : Nat) : Nat := if t ≤ 1 then 0 else Nat.log2 (t - 1) + 1

/-- The first component of `sizeBound`: the number of monomials produced by
expansion, saturating at `cap`. Unused; scheduled for removal. -/
@[deprecated "unused; use `(sizeBound cap e).1`" (since := "2026-12-18")]
def termBound (cap : Nat) (e : RingExpr) : Nat := (sizeBound cap e).1

/-- The bit size of any coefficient produced by expansion is at most
`coeffBitBound cap e` whenever that value is below `cap`; the result saturates,
so it is `min cap bound` for the structural bound `bound`. -/
def coeffBitBound (cap : Nat) (e : RingExpr) : Nat := (sizeBound cap e).2

end RingExpr

/-- The exponent list of an ordered Grind monomial over `n` variables, or
`none` when a variable is out of range: every power adds its exponent to one
entry of the all-zero list. This is the specification of `expsFrom`, which
builds the same list in one pass. -/
def monoExps? (n : Nat) : Mon → Option (List Nat)
  | .unit => some (List.replicate n 0)
  | .mult pw m => if pw.x < n then (monoExps? n m).map (·.modify pw.x (· + pw.k)) else none

/-- A specification exponent list has one entry per variable. -/
theorem length_monoExps {n : Nat} : ∀ {m : Mon} {l : List Nat}, monoExps? n m = some l → l.length = n
  | .unit, l, h => by simp only [monoExps?, Option.some.injEq] at h; subst h; simp
  | .mult pw m, l, h => by
    simp only [monoExps?] at h
    split at h
    · obtain ⟨l', h', rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.length_modify, length_monoExps h']
    · cases h

/-- The exponents at positions `pos, …, n - 1` of a Grind monomial whose
variables strictly increase from `pos` and stay below `n`, or `none`
otherwise. Normalized Grind monomials list their variables in strictly
increasing order, so one pass over the monomial and the exponent list
suffices: `O(n + v)` for a monomial in `v` variables. -/
def expsFrom (n : Nat) : Nat → Mon → Option (List Nat)
  | pos, .unit => some (List.replicate (n - pos) 0)
  | pos, .mult pw m =>
    if Nat.ble pos pw.x && Nat.blt pw.x n then
      (expsFrom n (pw.x + 1) m).map fun rest => List.replicate (pw.x - pos) 0 ++ pw.k :: rest
    else none

private theorem modify_replicate_append (k : Nat) (rest : List Nat) : ∀ x : Nat,
    (List.replicate (x + 1) 0 ++ rest).modify x (· + k) = List.replicate x 0 ++ k :: rest
  | 0 => by simp
  | x + 1 => by
    rw [List.replicate_succ, List.cons_append, List.modify_succ_cons,
      modify_replicate_append k rest x]
    simp [List.replicate_succ]

/-- The one-pass exponent list agrees with its specification. -/
theorem monoExps_of_expsFrom {n : Nat} : ∀ {m : Mon} {pos : Nat} {l : List Nat},
    pos ≤ n → expsFrom n pos m = some l → monoExps? n m = some (List.replicate pos 0 ++ l)
  | .unit, pos, l, hpos, h => by
    simp only [expsFrom, Option.some.injEq] at h
    subst h
    simp only [monoExps?, Option.some.injEq, List.replicate_append_replicate]
    congr 1
    omega
  | .mult pw m, pos, l, hpos, h => by
    simp only [expsFrom] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
      obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := monoExps_of_expsFrom (by omega) hrest
      simp only [monoExps?, hc.2, ite_true, ih, Option.map_some, Option.some.injEq]
      rw [modify_replicate_append, ← List.append_assoc, List.replicate_append_replicate]
      congr 2
      omega
    · cases h

/-- The one-pass exponent list from position `0` has one entry per variable. -/
theorem length_expsFrom {n : Nat} {m : Mon} {l : List Nat} (h : expsFrom n 0 m = some l) :
    l.length = n := by
  simpa using length_monoExps (monoExps_of_expsFrom (Nat.zero_le n) h)

/-- An exponent list of length `n` as a monomial (the zero monomial for any
other length, which `monoExps?` never produces). -/
def toMono (n : Nat) (l : List Nat) : Mono n :=
  if h : l.length = n then ⟨⟨l⟩, h⟩ else Mono.zero

/-- The monomial of the specification `monoExps?`. -/
def monoSpec? (n : Nat) (m : Mon) : Option (Mono n) :=
  (monoExps? n m).map (toMono n)

/-- Translate a Grind monomial into an exponent vector, checking every
variable against the sealed size `n`. A monomial with strictly increasing
variables, the form Grind's normalizers produce, is translated in one pass;
any other monomial falls back to the specification `monoSpec?`. -/
def monoOfMon? (n : Nat) (m : Mon) : Option (Mono n) :=
  match h : expsFrom n 0 m with
  | some l => some ⟨⟨l⟩, length_expsFrom h⟩
  | none => monoSpec? n m

/-- The one-pass translation agrees with the specification on every monomial. -/
theorem monoOfMon_eq (n : Nat) (m : Mon) : monoOfMon? n m = monoSpec? n m := by
  unfold monoOfMon?
  split
  · next l hl =>
    have hs := monoExps_of_expsFrom (Nat.zero_le n) hl
    simp only [List.replicate_zero, List.nil_append] at hs
    simp [monoSpec?, hs, toMono, length_expsFrom hl]
  · rfl

/-- The unit monomial is the zero exponent vector. -/
theorem monoSpec?_unit (n : Nat) : monoSpec? n .unit = some Mono.zero := by
  simp only [monoSpec?, monoExps?, Option.map_some, Option.some.injEq, toMono,
    List.length_replicate, dite_true]
  apply Vector.ext
  intro i hi
  change (List.replicate n 0)[i]'(by simpa using hi) = _
  simp [Mono.zero]

/-- Adding `k` to entry `x` of an exponent list of length `n` multiplies its
monomial by the `k`-th power of variable `x`. -/
theorem toMono_modify {n : Nat} (x k : Nat) (hx : x < n) (l : List Nat) (hl : l.length = n) :
    toMono n (l.modify x (· + k)) = Mono.mul (Mono.scale k (Mono.unit ⟨x, hx⟩)) (toMono n l) := by
  have hb : (l.modify x (· + k)).length = n := by rw [List.length_modify, hl]
  simp only [toMono, hb, hl, dite_true]
  apply Vector.ext
  intro i hi
  change (l.modify x (· + k))[i]'(by rw [hb]; exact hi) = _
  rw [List.getElem_modify]
  have := Mono.getElem_mul (Mono.scale k (Mono.unit ⟨x, hx⟩)) ⟨⟨l⟩, hl⟩ ⟨i, hi⟩
  simp only [Fin.getElem_fin] at this
  rw [this]
  have hs := Mono.getElem_scale k (Mono.unit ⟨x, hx⟩ : Mono n) ⟨i, hi⟩
  have hu := Mono.getElem_unit (⟨x, hx⟩ : Fin n) ⟨i, hi⟩
  simp only [Fin.getElem_fin] at hs hu
  rw [hs, hu]
  change _ = k * _ + l[i]
  simp only [Fin.mk.injEq]
  by_cases h : x = i
  · subst h; simp; omega
  · simp [h, Ne.symm h]

/-- The specification of a product monomial: the power of an in-range variable
times the specification of the rest, and `none` for an out-of-range variable. -/
theorem monoSpec?_mult (n : Nat) (pw : Power) (m : Mon) :
    monoSpec? n (.mult pw m) =
      if h : pw.x < n then
        (monoSpec? n m).map fun rest => Mono.mul (Mono.scale pw.k (Mono.unit ⟨pw.x, h⟩)) rest
      else none := by
  unfold monoSpec?
  by_cases hx : pw.x < n
  · simp only [monoExps?, hx, ite_true, dite_true]
    cases hm : monoExps? n m with
    | none => rfl
    | some l =>
      simp only [Option.map_some, Option.some.injEq]
      exact toMono_modify _ _ hx l (length_monoExps hm)
  · simp [monoExps?, hx]

/-- Translate a Grind polynomial into a term list over exponent vectors,
checking every variable against the sealed size `n`. Monomials in Grind's
increasing variable order take the one-pass path of `monoOfMon?`. -/
def polyTerms? (n : Nat) : Poly → Option (List (Mono n × Int))
  | .num k => some (if k = 0 then [] else [(Mono.zero, k)])
  | .add k m p => do
    let mo ← monoOfMon? n m
    let rest ← polyTerms? n p
    return (mo, k) :: rest

/-- Every variable of a Grind monomial is below `n`. -/
def monVarsBelow (n : Nat) : Mon → Bool
  | .unit => true
  | .mult pw m => Nat.blt pw.x n && monVarsBelow n m

/-- Every variable of a Grind polynomial is below `n`. The check reads the
sparse polynomial once, so it costs time proportional to its size rather than
to `n` times its number of terms. -/
def varsBelow (n : Nat) : Poly → Bool
  | .num _ => true
  | .add _ m p => monVarsBelow n m && varsBelow n p

/-- A monomial whose variables are all below `n` has a specification. -/
theorem monoSpec?_isSome {n : Nat} : ∀ {m : Mon}, monVarsBelow n m = true →
    (monoSpec? n m).isSome
  | .unit, _ => by simp [monoSpec?_unit]
  | .mult pw m, h => by
    simp only [monVarsBelow, Bool.and_eq_true, Nat.blt_eq] at h
    rw [monoSpec?_mult, dif_pos h.1, Option.isSome_map]
    exact monoSpec?_isSome h.2

/-- A polynomial whose variables are all below `n` translates to a term list. -/
theorem polyTerms?_isSome {n : Nat} : ∀ {p : Poly}, varsBelow n p = true →
    (polyTerms? n p).isSome
  | .num _, _ => rfl
  | .add k m p, h => by
    simp only [varsBelow, Bool.and_eq_true] at h
    have hm : (monoOfMon? n m).isSome := by rw [monoOfMon_eq]; exact monoSpec?_isSome h.1
    obtain ⟨mo, hmo⟩ := Option.isSome_iff_exists.mp hm
    obtain ⟨rest, hrest⟩ := Option.isSome_iff_exists.mp (polyTerms?_isSome h.2)
    simp [polyTerms?, hmo, hrest]

/-- Normalize reflected syntax, modulo the characteristic when evidence is
available. -/
def normalize (char? : Option Nat) (e : RingExpr) : Poly :=
  match char? with
  | none => e.toPoly
  | some c => e.toPolyC c

/-! # Interruptible normalization

`normalize` runs core's `Expr.toPoly` or `Expr.toPolyC` as one native call,
which neither heartbeats nor cancellation can stop. `normalizeM` computes the
same polynomial step by step: it runs the same `Poly` operations of core
(`combine`, `mulConst`, `mulMon` and their characteristic forms) in the same
order and calls `tick` at every term of the first factor of every product, at
every step of every power and before every power of a numeral literal. A power is computed by a loop rather than by core's recursive descent, so
its depth does not grow with the exponent. Each remaining native call costs time
proportional to its operands, which earlier ticked steps built, except a power
of a numeral literal: its result is exponentially larger than the syntax. Every
such power is passed to `guard` before it runs. With `tick` and `guard` pure,
`normalizeM` is `normalize` (`normalizeM_pure`), and the kernel replays
`normalize` on the result in every proof. -/

/-- Bits of an integer: `Nat.log2 |k| + 1`. -/
def intBits (k : Int) : Nat := Nat.log2 k.natAbs + 1

/-- A power of a numeral literal, which normalization evaluates as one native
call. -/
structure LiteralPower where
  /-- Bits of the literal. -/
  base : Nat
  /-- The exponent. -/
  exponent : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An upper bound on the bits of the result. A literal of at most one bit
(`0`, `1` or `-1`) keeps one bit at any power. An exponent of `2 ^ 32` or more
counts as at least `2 ^ 64` bits whatever the limit: Lean's native `Nat.pow`
aborts on it. -/
def LiteralPower.bits (s : LiteralPower) : Nat :=
  if s.base ≤ 1 then 1
  else if s.exponent ≥ 2 ^ 32 then Nat.max (2 ^ 64) (s.base * s.exponent)
  else s.base * s.exponent

/-- The power and its operand sizes, for a decline. -/
def LiteralPower.describe (s : LiteralPower) : String :=
  s!"a power of a {s.base}-bit literal to the exponent {s.exponent}"

/-- The `Poly` operations of one normalization mode: core's integer operations,
or their forms modulo a characteristic. -/
structure PolyOps where
  /-- Sum of two polynomials. -/
  combine : Poly → Poly → Poly
  /-- Product of an integer constant and a polynomial. -/
  mulConst : Int → Poly → Poly
  /-- Product of a coefficient times a monomial and a polynomial. -/
  mulMon : Int → Mon → Poly → Poly

/-- The operations of `Expr.toPoly`. -/
def PolyOps.int : PolyOps where
  combine := Poly.combine
  mulConst := Poly.mulConst
  mulMon := Poly.mulMon

/-- The operations of `Expr.toPolyC c`. -/
def PolyOps.mod (c : Nat) : PolyOps where
  combine p q := p.combineC q c
  mulConst k p := p.mulConstC k c
  mulMon k m p := p.mulMonC k m c

section NormalizeM

variable {m : Type → Type} [Monad m] (tick : m Unit) (guard : LiteralPower → m Unit)

/-- `Poly.mul` (or `Poly.mulC`) of `p₁` and `p₂`, calling `tick` at every term
of `p₁`. -/
def mulM (o : PolyOps) (p₁ p₂ : Poly) : m Poly :=
  go p₁ (.num 0)
where
  /-- Add `p₂` times every term of the first argument to the accumulator, calling
  `tick` at every term. -/
  go : Poly → Poly → m Poly
    | .num k, acc => do
      tick
      pure (o.combine acc (o.mulConst k p₂))
    | .add k mo p, acc => do
      tick
      go p (o.combine acc (o.mulMon k mo p₂))

/-- `Poly.pow` (or `Poly.powC`) by a loop of `k - 1` products, each `p` times
the previous power, calling `tick` at every step. -/
def powM (o : PolyOps) (p : Poly) : Nat → m Poly
  | 0 => pure (.num 1)
  | k + 1 => loop k p
where
  /-- Multiply the accumulator by `p` the given number of times, calling `tick`
  at every step. -/
  loop : Nat → Poly → m Poly
    | 0, acc => pure acc
    | j + 1, acc => do
      tick
      let acc ← mulM tick o p acc
      loop j acc

/-- `Expr.toPoly`, step by step. -/
def toPolyM : RingExpr → m Poly
  | .num k => pure (.num k)
  | .intCast k => pure (.num k)
  | .natCast k => pure (.num k)
  | .var x => pure (Poly.ofVar x)
  | .add a b => return (← toPolyM a).combine (← toPolyM b)
  | .mul a b => do mulM tick .int (← toPolyM a) (← toPolyM b)
  | .neg a => return (← toPolyM a).mulConst (-1)
  | .sub a b => return (← toPolyM a).combine ((← toPolyM b).mulConst (-1))
  | .pow a k =>
    bif k == 0 then
      pure (.num 1)
    else match a with
    | .num n => do tick; guard ⟨intBits n, k⟩; pure (.num (n^k))
    | .intCast n => do tick; guard ⟨intBits n, k⟩; pure (.num (n^k))
    | .natCast n => do tick; guard ⟨intBits n, k⟩; pure (.num (n^k))
    | .var x => pure (Poly.ofMon (.mult {x, k} .unit))
    | a => do powM tick .int (← toPolyM a) k

/-- `Expr.toPolyC c`, step by step. -/
def toPolyCM (c : Nat) : RingExpr → m Poly
  | .num k => pure (.num (k % c))
  | .natCast k => pure (.num (k % c))
  | .intCast k => pure (.num (k % c))
  | .var x => pure (Poly.ofVar x)
  | .add a b => return (← toPolyCM c a).combineC (← toPolyCM c b) c
  | .mul a b => do mulM tick (.mod c) (← toPolyCM c a) (← toPolyCM c b)
  | .neg a => return (← toPolyCM c a).mulConstC (-1) c
  | .sub a b => return (← toPolyCM c a).combineC ((← toPolyCM c b).mulConstC (-1) c) c
  | .pow a k =>
    bif k == 0 then
      pure (.num 1)
    else match a with
    | .num n => do tick; guard ⟨intBits n, k⟩; pure (.num ((n^k) % c))
    | .var x => pure (Poly.ofMon (.mult {x, k} .unit))
    | a => do powM tick (.mod c) (← toPolyCM c a) k

/-- `normalize`, step by step: core's `Expr.toPoly`, or `Expr.toPolyC c` when
`char? = some c`, computed with the same `Poly` operations in the same order.
`tick` runs at every term of the first factor of every product, at every step
of every power and before every power of a numeral literal;
`guard` receives every power of a numeral literal before it runs. With both pure
it is `normalize` (`normalizeM_pure`). -/
def normalizeM (char? : Option Nat) (e : RingExpr) : m Poly :=
  match char? with
  | none => toPolyM tick guard e
  | some c => toPolyCM tick guard c e

end NormalizeM

/-- With a pure `tick`, `mulM` with core's integer operations is `Poly.mul`. -/
theorem mulM_int (p₁ p₂ : Poly) :
    mulM (m := Id) (pure ()) .int p₁ p₂ = p₁.mul p₂ := by
  unfold mulM Poly.mul
  generalize Poly.num 0 = acc
  induction p₁ generalizing acc with
  | num k => rfl
  | add k mo p ih => exact ih _

/-- With a pure `tick`, `mulM` with the operations modulo `c` is `Poly.mulC`. -/
theorem mulM_mod (c : Nat) (p₁ p₂ : Poly) :
    mulM (m := Id) (pure ()) (.mod c) p₁ p₂ = p₁.mulC p₂ c := by
  unfold mulM Poly.mulC
  generalize Poly.num 0 = acc
  induction p₁ generalizing acc with
  | num k => rfl
  | add k mo p ih => exact ih _

/-- With a pure `tick` and integer operations, `j` steps of the power loop from
`p.pow (i + 1)` reach `p.pow (i + 1 + j)`. -/
theorem powM_loop_int (p : Poly) :
    ∀ j i, powM.loop (m := Id) (pure ()) .int p j (p.pow (i + 1)) =
      p.pow (i + 1 + j)
  | 0, _ => rfl
  | j + 1, i => by
    show powM.loop (m := Id) (pure ()) .int p j
      (mulM (m := Id) (pure ()) .int p (p.pow (i + 1))) = _
    rw [mulM_int, show p.mul (p.pow (i + 1)) = p.pow (i + 1 + 1) from rfl,
      powM_loop_int p j (i + 1)]
    congr 1
    omega

/-- With a pure `tick` and the operations modulo `c`, `j` steps of the power loop
from `p.powC (i + 1) c` reach `p.powC (i + 1 + j) c`. -/
theorem powM_loop_mod (c : Nat) (p : Poly) :
    ∀ j i, powM.loop (m := Id) (pure ()) (.mod c) p j (p.powC (i + 1) c) =
      p.powC (i + 1 + j) c
  | 0, _ => rfl
  | j + 1, i => by
    show powM.loop (m := Id) (pure ()) (.mod c) p j
      (mulM (m := Id) (pure ()) (.mod c) p (p.powC (i + 1) c)) = _
    rw [mulM_mod, show p.mulC (p.powC (i + 1) c) c = p.powC (i + 1 + 1) c from rfl,
      powM_loop_mod c p j (i + 1)]
    congr 1
    omega

/-- With a pure `tick`, `powM` with core's integer operations is `Poly.pow`. -/
theorem powM_int (p : Poly) (k : Nat) :
    powM (m := Id) (pure ()) .int p k = p.pow k := by
  cases k with
  | zero => rfl
  | succ k =>
    have h := powM_loop_int p k 0
    rw [show p.pow (0 + 1) = p from rfl, show 0 + 1 + k = k + 1 by omega] at h
    exact h

/-- With a pure `tick`, `powM` with the operations modulo `c` is `Poly.powC`. -/
theorem powM_mod (c : Nat) (p : Poly) (k : Nat) :
    powM (m := Id) (pure ()) (.mod c) p k = p.powC k c := by
  cases k with
  | zero => rfl
  | succ k =>
    have h := powM_loop_mod c p k 0
    rw [show p.powC (0 + 1) c = p from rfl, show 0 + 1 + k = k + 1 by omega] at h
    exact h

/-- With pure `tick` and `guard`, `toPolyM` is core's `Expr.toPoly`. -/
theorem toPolyM_pure (e : RingExpr) :
    toPolyM (m := Id) (pure ()) (fun _ => pure ()) e = e.toPoly := by
  induction e with
  | num | intCast | natCast | var => rfl
  | add a b iha ihb => simp only [toPolyM, iha, ihb]; rfl
  | mul a b iha ihb =>
    simp only [toPolyM, iha, ihb]
    exact mulM_int _ _
  | neg a ih => simp only [toPolyM, ih]; rfl
  | sub a b iha ihb => simp only [toPolyM, iha, ihb]; rfl
  | pow a k ih =>
    cases k with
    | zero => rw [toPolyM.eq_def]; rfl
    | succ k =>
      cases a <;> first
        | rfl
        | (simp only [toPolyM] at ih ⊢; rw [ih]; simp only [powM_int]; rfl)

/-- With pure `tick` and `guard`, `toPolyCM c` is core's `Expr.toPolyC c`. -/
theorem toPolyCM_pure (c : Nat) (e : RingExpr) :
    toPolyCM (m := Id) (pure ()) (fun _ => pure ()) c e = e.toPolyC c := by
  unfold Expr.toPolyC
  induction e with
  | num | intCast | natCast | var => rfl
  | add a b iha ihb => simp only [toPolyCM, iha, ihb]; rfl
  | mul a b iha ihb =>
    simp only [toPolyCM, iha, ihb]
    exact mulM_mod _ _ _
  | neg a ih => simp only [toPolyCM, ih]; rfl
  | sub a b iha ihb => simp only [toPolyCM, iha, ihb]; rfl
  | pow a k ih =>
    cases k with
    | zero => rw [toPolyCM.eq_def]; rfl
    | succ k =>
      cases a <;> first
        | rfl
        | (simp only [toPolyCM] at ih ⊢; rw [ih]; simp only [powM_mod]; rfl)

/-- With pure `tick` and `guard`, `normalizeM` is `normalize`. -/
theorem normalizeM_pure (char? : Option Nat) (e : RingExpr) :
    normalizeM (m := Id) (pure ()) (fun _ => pure ()) char? e = normalize char? e := by
  cases char? with
  | none => exact toPolyM_pure e
  | some c => exact toPolyCM_pure c e

/-- The term list of a reflected expression over a sealed environment of size
`n`, or `none` when the syntax mentions a variable outside it, even one that
normalization cancels. -/
def convertTerms? (n : Nat) (char? : Option Nat) (e : RingExpr) :
    Option (List (Mono n × Int)) :=
  if Nat.ble (RingExpr.varBound e) n then polyTerms? n (normalize char? e) else none

/-- A successful `convertTerms?` is the term list `polyTerms?` reads off the
normalized polynomial. -/
theorem polyTerms_of_convertTerms {n : Nat} {char? : Option Nat} {e : RingExpr}
    {ts : List (Mono n × Int)} (h : convertTerms? n char? e = some ts) :
    polyTerms? n (normalize char? e) = some ts := by
  unfold convertTerms? at h
  split at h
  · exact h
  · cases h

/-- Build the polynomial from integer-coefficient terms through a coefficient
map, merging monomials that became equal and dropping coefficients mapped to
zero. -/
def ofIntTerms {n : Nat} {C : Type} [Zero C] [Add C] [BEq C] [LawfulBEq C]
    {cmp : Mono n → Mono n → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (ofInt : Int → C) (ts : List (Mono n × Int)) : MvPoly n C cmp :=
  MvPoly.ofTerms (ts.map fun t => (t.1, ofInt t.2))

/-- Direct conversion of reflected syntax to a polynomial over a sealed
environment of size `n`. Use `convertTerms?` followed by `ofIntTerms`. -/
@[deprecated "unused; use `convertTerms?` then `ofIntTerms`" (since := "2026-12-18")]
def convert? {C : Type} [Zero C] [Add C] [BEq C] [LawfulBEq C]
    (n : Nat) (char? : Option Nat) (cmp : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (ofInt : Int → C) (e : RingExpr) : Option (MvPoly n C cmp) :=
  (convertTerms? n char? e).map (ofIntTerms ofInt)

end Hex.Reflect
