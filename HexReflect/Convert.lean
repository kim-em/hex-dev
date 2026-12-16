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
  if k = 0 then Nat.min 1 cap else if b ≤ 1 then Nat.min b cap else go k 1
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

/-- The exponent list of an ordered Grind monomial over `n` variables, or
`none` when a variable is out of range: every power adds its exponent to one
entry of the all-zero list. This is the specification of `expsFrom`, which
builds the same list in one pass. -/
def monoExps? (n : Nat) : Mon → Option (List Nat)
  | .unit => some (List.replicate n 0)
  | .mult pw m => if pw.x < n then (monoExps? n m).map (·.modify pw.x (· + pw.k)) else none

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

theorem monoSpec?_unit (n : Nat) : monoSpec? n .unit = some Mono.zero := by
  simp only [monoSpec?, monoExps?, Option.map_some, Option.some.injEq, toMono,
    List.length_replicate, dite_true]
  apply Vector.ext
  intro i hi
  change (List.replicate n 0)[i]'(by simpa using hi) = _
  simp [Mono.zero]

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

/-- Normalize reflected syntax, modulo the characteristic when evidence is
available. -/
def normalize (char? : Option Nat) (e : RingExpr) : Poly :=
  match char? with
  | none => e.toPoly
  | some c => e.toPolyC c

/-- The term list of a reflected expression over a sealed environment of size
`n`, or `none` when the syntax mentions a variable outside it, even one that
normalization cancels. -/
def convertTerms? (n : Nat) (char? : Option Nat) (e : RingExpr) :
    Option (List (Mono n × Int)) :=
  if Nat.ble (RingExpr.varBound e) n then polyTerms? n (normalize char? e) else none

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
