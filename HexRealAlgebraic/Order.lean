/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealAlgebraic.Basic
public import Init.Data.Order

public section

/-! Exact comparison and rounding of canonical real algebraic numbers. -/

namespace Hex.RealAlgebraicNumber

/-- Exact comparison, using the separation precision of the product polynomial. -/
@[expose] def compare (a b : RealAlgebraicNumber) : Ordering :=
  a.toAlgebraic.realCompare b.toAlgebraic

instance : Ord RealAlgebraicNumber := ⟨compare⟩
instance : LT RealAlgebraicNumber := ⟨fun a b => compare a b = .lt⟩
instance : LE RealAlgebraicNumber := ⟨fun a b => compare a b ≠ .gt⟩
instance : DecidableLT RealAlgebraicNumber := fun a b =>
  inferInstanceAs (Decidable (compare a b = .lt))
instance : DecidableLE RealAlgebraicNumber := fun a b =>
  inferInstanceAs (Decidable (compare a b ≠ .gt))

/-- Minimum, returning the left argument on a tie. -/
@[expose] def min (a b : RealAlgebraicNumber) : RealAlgebraicNumber :=
  if a ≤ b then a else b
/-- Maximum, returning the left argument on a tie. -/
@[expose] def max (a b : RealAlgebraicNumber) : RealAlgebraicNumber :=
  if b ≤ a then a else b

instance : Min RealAlgebraicNumber := ⟨min⟩
instance : Max RealAlgebraicNumber := ⟨max⟩

/-- The exact sign, valued in minus one, zero, and one. -/
@[expose] def sign (a : RealAlgebraicNumber) : Int :=
  match compare a 0 with
  | .lt => -1
  | .eq => 0
  | .gt => 1

/-- Absolute value computed by exact sign comparison. -/
@[expose] def abs (a : RealAlgebraicNumber) : RealAlgebraicNumber :=
  if a < 0 then -a else a

/-- The coefficients of a primitive linear minimal polynomial are coprime. -/
private theorem linear_coprime (a : RealAlgebraicNumber)
    (degree : a.toAlgebraic.p.natDegree = 1) :
    (a.toAlgebraic.p.coeff 0).natAbs.Coprime (a.toAlgebraic.p.coeff 1).natAbs := by
  have size := DensePoly.natDegree_eq_size_sub_one a.toAlgebraic.p
  have hsize : a.toAlgebraic.p.size = 2 := by omega
  let d := (a.toAlgebraic.p.coeff 0).natAbs.gcd (a.toAlgebraic.p.coeff 1).natAbs
  have divides : (d : Int) ∣ ZPoly.content a.toAlgebraic.p := by
    apply ZPoly.dvd_content_of_nat_dvd_coeff
    intro n
    cases n with
    | zero => exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left ..)
    | succ n =>
      cases n with
      | zero => exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right ..)
      | succ n =>
        rw [DensePoly.coeff_eq_zero_of_size_le _ (by omega)]
        change (d : Int) ∣ (0 : Int)
        exact Int.dvd_zero _
  rw [a.toAlgebraic.prim] at divides
  exact Nat.dvd_one.mp (Int.ofNat_dvd.mp divides)

/-- A linear canonical minimal polynomial has positive leading coefficient,
so its coefficient `1` is a valid rational denominator. -/
private theorem linear_pos (a : RealAlgebraicNumber)
    (degree : a.toAlgebraic.p.natDegree = 1) : 0 < a.toAlgebraic.p.coeff 1 := by
  have size := DensePoly.natDegree_eq_size_sub_one a.toAlgebraic.p
  have hsize : a.toAlgebraic.p.size = 2 := by omega
  have last := DensePoly.leadingCoeff_eq_coeff_last a.toAlgebraic.p (by omega)
  rw [hsize] at last
  simpa only [last] using a.toAlgebraic.pos_lc

/-- Recognize a rational by its linear canonical minimal polynomial. Its
primitive coefficients already supply a reduced numerator and denominator;
the erased proofs avoid another runtime gcd and rational division. -/
@[expose] def toRat? (a : RealAlgebraicNumber) : Option Rat :=
  let p := a.toAlgebraic.p
  if degree : p.natDegree = 1 then
    some {
      num := -p.coeff 0
      den := (p.coeff 1).natAbs
      den_nz := by
        exact Int.natAbs_ne_zero.mpr (Int.ne_of_gt (linear_pos a degree))
      reduced := by simpa only [Int.natAbs_neg] using linear_coprime a degree }
  else none

/-- Rational recognition preserves the coefficient quotient of the canonical
linear polynomial. The runtime constructor only omits redundant normalization. -/
theorem toRat?_formula (a : RealAlgebraicNumber) :
    a.toRat? = if a.toAlgebraic.p.natDegree = 1 then
      some (-(a.toAlgebraic.p.coeff 0 : Rat) / (a.toAlgebraic.p.coeff 1 : Rat))
    else none := by
  dsimp only [toRat?]
  split
  · rename_i degree
    congr 1
    rw [Rat.mk_eq_divInt, Int.natAbs_of_nonneg (Int.le_of_lt (linear_pos a degree)),
      Rat.divInt_eq_div, Rat.intCast_neg]
  · rfl

/-- The floor of the lower real endpoint `re - radius` of a ball. -/
@[expose] def floorLowerOf (b : DyadicComplexBall) : Int :=
  (b.re.toRat - b.radius.toRat).floor

/-- The floor of the upper real endpoint `re + radius` of a ball. -/
@[expose] def floorUpperOf (b : DyadicComplexBall) : Int :=
  (b.re.toRat + b.radius.toRat).floor

/-- The floor of the lower endpoint of the precision-two enclosure. -/
@[expose] def floorLower (a : RealAlgebraicNumber) : Int :=
  floorLowerOf (a.approxBall 2)

/-- The floor of the upper endpoint of the precision-two enclosure. -/
@[expose] def floorUpper (a : RealAlgebraicNumber) : Int :=
  floorUpperOf (a.approxBall 2)

/-- Exact floor: the enclosure supplies at most two consecutive candidates,
with one comparison at the intervening integer when necessary. The
enclosure is computed once for both candidates. -/
@[expose] def floor (a : RealAlgebraicNumber) : Int :=
  match a.toRat? with
  | some q => q.floor
  | none =>
    let b := a.approxBall 2
    let lo := floorLowerOf b
    let hi := floorUpperOf b
    if lo = hi then lo
    else if a < (hi : RealAlgebraicNumber) then lo else hi

/-- On a nonrational value, `floor` chooses between the two endpoint
candidates `floorLower` and `floorUpper`. -/
theorem floor_of_toRat?_none (a : RealAlgebraicNumber) (h : a.toRat? = none) :
    a.floor = if a.floorLower = a.floorUpper then a.floorLower
      else if a < (a.floorUpper : RealAlgebraicNumber) then a.floorLower else a.floorUpper := by
  simp only [floor, h]
  rfl

/-- Exact ceiling. Rational values use rational ceiling; a nonrational value
is never an integer, so its ceiling is one more than its floor. This avoids
canonicalizing a negation solely to round it. The companion proves both the
ceiling inequalities and the unchanged negation relation `ceil_eq`. -/
@[expose] def ceil (a : RealAlgebraicNumber) : Int :=
  match a.toRat? with
  | some q => q.ceil
  | none => a.floor + 1

/-- The order of the certified real interval of `s` against `q`, when the
interval excludes `q`. -/
@[expose] def squareOrder? (s : DyadicSquare) (q : Rat) : Option Ordering :=
  if (s.re + s.radiusHi).toRat < q then some .lt
  else if q < (s.re - s.radiusHi).toRat then some .gt
  else none

/-- Refine an isolation to each of `targets` in turn until its real interval
excludes `q`. `none` means the schedule ran out or a refinement failed. -/
@[expose] def searchRat {p : ZPoly} (q : Rat) : List Int → RefinedIsolation p → Option Ordering
  | [], _ => none
  | t :: rest, a => do
    let a' ← a.refineTo? t
    match squareOrder? a'.1.1.square q with
    | some o => some o
    | none => searchRat q rest a'.1

/-- Comparison with a rational, equal to `compare a (ofRat q)`. A rational `a`
compares as a rational. Otherwise the stored isolation of `a` is probed and then
refined until its real interval excludes `q`, along targets up to one more than
the separation precision of `a`'s minimal polynomial times the linear factor of
`q`. Only when a refinement fails or the targets run out does it construct
`ofRat q` and fall back to `compare`. -/
@[expose] def compareRat (a : RealAlgebraicNumber) (q : Rat) : Ordering :=
  match a.toRat? with
  | some r => if r < q then .lt else if r = q then .eq else .gt
  | none =>
    let rep := a.toAlgebraic.rep
    match squareOrder? rep.1.square q with
    | some o => o
    | none =>
      let lin := ZPoly.ratPolyPrimitivePart (DensePoly.ofList [-q, 1])
      let cap := AlgebraicNumber.separationPrec (a.toAlgebraic.p * lin) + 1
      let start : Int := Max.max 1 rep.1.square.prec
      let schedule := (Interval.targets cap ((cap - start).toNat + 1) start).map Prod.fst
      match searchRat q schedule rep with
      | some o => o
      | none => compare a (ofRat q)

/-- `a < q`, by `compareRat`. -/
@[expose] def ltRat (a : RealAlgebraicNumber) (q : Rat) : Bool := a.compareRat q == .lt

/-- `q < a`, by `compareRat`. -/
@[expose] def gtRat (a : RealAlgebraicNumber) (q : Rat) : Bool := a.compareRat q == .gt

end Hex.RealAlgebraicNumber
