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

/-- `b ^ k` saturating at `cap`, without computing an intermediate value
larger than `cap * b`. -/
def satPow (cap b k : Nat) : Nat :=
  if b ≤ 1 then Nat.min b cap else go k 1
where
  go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => if acc ≥ cap then cap else go k (Nat.min (acc * b) cap)

/-- An upper bound on the number of monomials produced by expansion,
saturating at `cap`. Sums add term counts, products multiply them, and a
literal power raises the count to that power. -/
def termBound (cap : Nat) : RingExpr → Nat
  | .num _ | .natCast _ | .intCast _ | .var _ => Nat.min 1 cap
  | .neg a => termBound cap a
  | .pow a k => satPow cap (termBound cap a) k
  | .add a b | .sub a b => Nat.min (termBound cap a + termBound cap b) cap
  | .mul a b => Nat.min (termBound cap a * termBound cap b) cap

/-- An upper bound on the bit size of any coefficient produced by expansion,
saturating at `cap`. Collecting `t` like products grows a coefficient by
`⌈log2 t⌉` bits, nothing for a single term; this bound charges one bit per
addition, sums bits across products, and multiplies bits by a literal
exponent. -/
def coeffBitBound (cap : Nat) : RingExpr → Nat
  | .num k | .intCast k => Nat.min (Nat.log2 k.natAbs + 1) cap
  | .natCast k => Nat.min (Nat.log2 k + 1) cap
  | .var _ => Nat.min 1 cap
  | .neg a => coeffBitBound cap a
  | .pow a k => if k = 0 then Nat.min 1 cap
      else Nat.min ((coeffBitBound cap a + termBitGrowth cap a) * k) cap
  | .add a b | .sub a b => Nat.min (Nat.max (coeffBitBound cap a) (coeffBitBound cap b) + 1) cap
  | .mul a b => Nat.min (coeffBitBound cap a + coeffBitBound cap b + termBitGrowth cap a) cap
where
  /-- Extra bits from collecting up to `t = termBound` like monomials: a sum of
  `t` coefficients below `2 ^ b` is below `2 ^ (b + ⌈log2 t⌉)`. -/
  termBitGrowth (cap : Nat) (a : RingExpr) : Nat :=
    let t := termBound cap a
    if t ≤ 1 then 0 else Nat.log2 (t - 1) + 1

end RingExpr

/-- Add `k` to entry `x` (zero-based) of an exponent list; the list is unchanged
when `x` is not below its length. -/
def bumpExp (x k : Nat) : List Nat → List Nat
  | [] => []
  | e :: es => match x with
    | 0 => (e + k) :: es
    | x + 1 => e :: bumpExp x k es

theorem length_bumpExp (x k : Nat) : ∀ l : List Nat, (bumpExp x k l).length = l.length
  | [] => by simp [bumpExp]
  | e :: es => by cases x <;> simp [bumpExp, length_bumpExp]

theorem getElem_bumpExp (x k : Nat) : ∀ (l : List Nat) (i : Nat) (hi : i < l.length),
    (bumpExp x k l)[i]'(by rw [length_bumpExp]; exact hi) = l[i] + if i = x then k else 0
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | e :: es, i, hi => by
    cases x with
    | zero =>
      cases i with
      | zero => simp [bumpExp]
      | succ i => simp [bumpExp]
    | succ x =>
      cases i with
      | zero => simp [bumpExp]
      | succ i =>
        simp only [bumpExp, List.getElem_cons_succ]
        rw [getElem_bumpExp x k es i (by simpa using hi)]
        simp

/-- The exponent list of an ordered Grind monomial over `n` variables, or
`none` when a variable is out of range. It is built by adding each power to
one entry of a list, which the kernel reduces cheaply, rather than by vector
arithmetic. -/
def monoExps? (n : Nat) : Mon → Option (List Nat)
  | .unit => some (List.replicate n 0)
  | .mult pw m => if pw.x < n then (monoExps? n m).map (bumpExp pw.x pw.k) else none

theorem length_monoExps {n : Nat} : ∀ {m : Mon} {l : List Nat}, monoExps? n m = some l → l.length = n
  | .unit, l, h => by simp only [monoExps?, Option.some.injEq] at h; subst h; simp
  | .mult pw m, l, h => by
    simp only [monoExps?] at h
    split at h
    · obtain ⟨l', h', rfl⟩ := Option.map_eq_some_iff.mp h
      rw [length_bumpExp, length_monoExps h']
    · cases h

/-- An exponent list of length `n` as a monomial (the zero monomial for any
other length, which `monoExps?` never produces). -/
def toMono (n : Nat) (l : List Nat) : Mono n :=
  if h : l.length = n then ⟨⟨l⟩, h⟩ else Mono.zero

/-- Translate an ordered Grind monomial into an exponent vector, checking
every variable against the sealed size `n`. -/
def monoOfMon? (n : Nat) (m : Mon) : Option (Mono n) :=
  match h : monoExps? n m with
  | some l => some ⟨⟨l⟩, length_monoExps h⟩
  | none => none

theorem monoOfMon?_eq (n : Nat) (m : Mon) : monoOfMon? n m = (monoExps? n m).map (toMono n) := by
  unfold monoOfMon?
  split
  · next l h => simp [h, toMono, length_monoExps h]
  · next h => simp [h]

theorem monoOfMon?_unit (n : Nat) : monoOfMon? n .unit = some Mono.zero := by
  simp only [monoOfMon?_eq, monoExps?, Option.map_some, Option.some.injEq, toMono,
    List.length_replicate, dite_true]
  apply Vector.ext
  intro i hi
  change (List.replicate n 0)[i]'(by simpa using hi) = _
  simp [Mono.zero]

theorem toMono_bumpExp {n : Nat} (x k : Nat) (hx : x < n) (l : List Nat) (hl : l.length = n) :
    toMono n (bumpExp x k l) = Mono.mul (Mono.scale k (Mono.unit ⟨x, hx⟩)) (toMono n l) := by
  have hb : (bumpExp x k l).length = n := by rw [length_bumpExp, hl]
  simp only [toMono, hb, hl, dite_true]
  apply Vector.ext
  intro i hi
  change (bumpExp x k l)[i]'(by rw [hb]; exact hi) = _
  rw [getElem_bumpExp _ _ _ _ (by rw [hl]; exact hi)]
  have := Mono.getElem_mul (Mono.scale k (Mono.unit ⟨x, hx⟩)) ⟨⟨l⟩, hl⟩ ⟨i, hi⟩
  simp only [Fin.getElem_fin] at this
  rw [this]
  have hs := Mono.getElem_scale k (Mono.unit ⟨x, hx⟩ : Mono n) ⟨i, hi⟩
  have hu := Mono.getElem_unit (⟨x, hx⟩ : Fin n) ⟨i, hi⟩
  simp only [Fin.getElem_fin] at hs hu
  rw [hs, hu]
  change _ = k * _ + l[i]
  simp only [Fin.mk.injEq]
  split <;> omega

theorem monoOfMon?_mult (n : Nat) (pw : Power) (m : Mon) :
    monoOfMon? n (.mult pw m) =
      if h : pw.x < n then
        (monoOfMon? n m).map fun rest => Mono.mul (Mono.scale pw.k (Mono.unit ⟨pw.x, h⟩)) rest
      else none := by
  rw [monoOfMon?_eq, monoOfMon?_eq]
  by_cases hx : pw.x < n
  · simp only [monoExps?, hx, ite_true, dite_true]
    cases hm : monoExps? n m with
    | none => rfl
    | some l =>
      simp only [Option.map_some, Option.some.injEq]
      exact toMono_bumpExp _ _ hx l (length_monoExps hm)
  · simp [monoExps?, hx]

/-- Translate a Grind polynomial into a term list over exponent vectors,
checking every variable against the sealed size `n`. -/
def polyTerms? (n : Nat) : Poly → Option (List (Mono n × Int))
  | .num k => some (if k = 0 then [] else [(Mono.zero, k)])
  | .add k m p => do
    let mo ← monoOfMon? n m
    let rest ← polyTerms? n p
    return (mo, k) :: rest

/-- Normalize reflected syntax, modulo the characteristic when evidence is
available. -/
def normalize (char? : Option Nat) (e : RingExpr) : Poly :=
  match char? with
  | none => e.toPoly
  | some c => e.toPolyC c

/-- The term list of a reflected expression over a sealed environment of size
`n`. -/
def convertTerms? (n : Nat) (char? : Option Nat) (e : RingExpr) :
    Option (List (Mono n × Int)) :=
  polyTerms? n (normalize char? e)

/-- Build the polynomial from integer-coefficient terms through a coefficient
map, merging monomials that became equal and dropping coefficients mapped to
zero. -/
def ofIntTerms {n : Nat} {C : Type} [Zero C] [Add C] [BEq C] [LawfulBEq C]
    {cmp : Mono n → Mono n → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (ofInt : Int → C) (ts : List (Mono n × Int)) : MvPoly n C cmp :=
  MvPoly.ofTerms (ts.map fun t => (t.1, ofInt t.2))

/-- Direct conversion of reflected syntax to a polynomial over a sealed
environment of size `n`. -/
def convert? {C : Type} [Zero C] [Add C] [BEq C] [LawfulBEq C]
    (n : Nat) (char? : Option Nat) (cmp : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (ofInt : Int → C) (e : RingExpr) : Option (MvPoly n C cmp) :=
  (convertTerms? n char? e).map (ofIntTerms ofInt)

/-- The largest absolute coefficient of a term list, in bits. -/
def coefficientBits {n : Nat} (ts : List (Mono n × Int)) : Nat :=
  ts.foldl (fun acc t => Nat.max acc (Nat.log2 t.2.natAbs + 1)) 0


end Hex.Reflect
