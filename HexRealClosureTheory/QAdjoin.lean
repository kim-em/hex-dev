/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.Element
public import HexRealClosure.QAdjoin
public import HexNumberFieldTheory.Exact

public section

/-!
# Correctness of packing number-field coordinates at a selected root

`packQAdjoin_complex` and `packQAdjoinOf_complex` show that packing `Hex.QAdjoin` coordinates over
a handle's canonical generator gives an `Element` with the same complex value as the coordinates,
and `packQAdjoin_checked` that the checked real conversion of the coordinates returns the same
real algebraic number. `packQAdjoin?_isSome_iff` and `packQAdjoin?_eq_some_iff` show that
`packQAdjoin?` accepts exactly coordinates over the canonical generator, and `packQAdjoin?_sound`
and `packQAdjoin?_checked` that accepted results keep their value. `packQAdjoin_add` and
`packQAdjoin_mul` show that packing commutes with addition and multiplication.
-/

namespace Hex.RealClosure.Root.Handle

/-- Packing exact fixed-field coordinates preserves the chosen generator's
complex value and therefore its selected real embedding. -/
theorem packQAdjoin_complex {context : Nat} {d : Root context} (h : Root.Handle d)
    (c : Hex.QAdjoin h.canonical.toAlgebraic) :
    (h.packQAdjoin c).value.toAlgebraic.toComplex =
      c.toAlgebraicNumber.toComplex := by
  have source := Hex.PolyQuot.toAlgebraicNumber_toComplex
    (a := c) h.canonical.toAlgebraic.rep h.canonical.toAlgebraic.rep_mk
  have value := Hex.RealClosure.evalCanonical_real c.coeffs h.canonical
  rw [packQAdjoin, Hex.RealClosure.Element.ofPolyWith_eq,
    Hex.RealClosure.Element.ofPoly_value]
  rw [← h.canonical_eq]
  rw [← Hex.RealAlgebraicNumber.ofReal_toReal]
  rw [value]
  rw [Hex.QAdjoin.toAlgebraicNumber, source]
  change (((Hex.RealClosure.realPoly c.coeffs).eval h.canonical.toReal : ℝ) : ℂ) =
    (HexPolyTheory.toPolynomial c.coeffs).eval₂ (algebraMap Rat ℂ)
      h.canonical.toAlgebraic.rep.root
  have mapped : (Hex.RealClosure.realPoly c.coeffs).map Complex.ofRealHom =
      (HexPolyTheory.toPolynomial c.coeffs).map (algebraMap Rat ℂ) := by
    ext i
    simp [Hex.RealClosure.realPoly, Hex.RealClosure.ratCast]
  rw [Polynomial.eval₂_eq_eval_map, ← mapped]
  rw [show h.canonical.toAlgebraic.rep.root = (h.canonical.toReal : ℂ) from
    h.canonical.ofReal_toReal.symm]
  change Complex.ofRealHom ((Hex.RealClosure.realPoly c.coeffs).eval h.canonical.toReal) =
    ((Hex.RealClosure.realPoly c.coeffs).map Complex.ofRealHom).eval
      (Complex.ofRealHom h.canonical.toReal)
  exact (Polynomial.eval_map_apply _ _).symm

/-- Coordinates transported along an equality of generators retain their
selected value. -/
theorem packQAdjoinOf_complex {context : Nat} {d : Root context}
    {a : Hex.AlgebraicNumber} (h : Root.Handle d)
    (ha : a = h.canonical.toAlgebraic) (c : Hex.QAdjoin a) :
    (h.packQAdjoinOf ha c).value.toAlgebraic.toComplex =
      c.toAlgebraicNumber.toComplex := by
  cases ha
  exact h.packQAdjoin_complex c

/-- The checked reader accepts exactly the selected generator. -/
theorem packQAdjoin?_isSome_iff {context : Nat} {d : Root context}
    {a : Hex.AlgebraicNumber} (h : Root.Handle d) (c : Hex.QAdjoin a) :
    (h.packQAdjoin? c).isSome = true ↔ a = h.canonical.toAlgebraic := by
  unfold packQAdjoin?
  split
  · case isTrue hsame =>
      constructor
      · intro _
        exact Hex.AlgebraicNumber.toComplex_injective
          ((Hex.AlgebraicNumber.beq_iff a h.canonical.toAlgebraic).mp hsame)
      · intro _
        rfl
  · case isFalse hsame =>
      constructor
      · intro hf
        cases hf
      · intro ha
        exact False.elim (hsame
          ((Hex.AlgebraicNumber.beq_iff a h.canonical.toAlgebraic).mpr
            (congrArg Hex.AlgebraicNumber.toComplex ha)))

/-- The checked packer returns exactly the proof-carrying result when the
external generator equals this handle's selected root. -/
theorem packQAdjoin?_eq_some_iff {context : Nat} {d : Root context}
    {a : Hex.AlgebraicNumber} (h : Root.Handle d) (c : Hex.QAdjoin a)
    {e : Element d} :
    h.packQAdjoin? c = some e ↔
      ∃ ha : a = h.canonical.toAlgebraic, e = h.packQAdjoinOf ha c := by
  unfold packQAdjoin?
  split
  · case isTrue hsame =>
      have ha : a = h.canonical.toAlgebraic :=
        Hex.AlgebraicNumber.toComplex_injective
          ((Hex.AlgebraicNumber.beq_iff a h.canonical.toAlgebraic).mp hsame)
      cases ha
      simp [packQAdjoinOf, packQAdjoin, Hex.RealClosure.Element.ofPolyWith_eq, h.pack_eq, eq_comm]
  · case isFalse hsame =>
      constructor
      · intro he
        cases he
      · rintro ⟨ha, _⟩
        exact False.elim (hsame
          ((Hex.AlgebraicNumber.beq_iff a h.canonical.toAlgebraic).mpr
            (congrArg Hex.AlgebraicNumber.toComplex ha)))

/-- Accepted coordinates preserve their canonical algebraic value. -/
theorem packQAdjoin?_sound {context : Nat} {d : Root context}
    {a : Hex.AlgebraicNumber} (h : Root.Handle d) (c : Hex.QAdjoin a)
    {e : Element d} (he : h.packQAdjoin? c = some e) :
    e.value.toAlgebraic.toComplex = c.toAlgebraicNumber.toComplex := by
  obtain ⟨ha, rfl⟩ := (h.packQAdjoin?_eq_some_iff c).mp he
  exact h.packQAdjoinOf_complex ha c

/-- Accepted coordinates also pass the independent real-algebraic check. -/
theorem packQAdjoin?_checked {context : Nat} {d : Root context}
    {a : Hex.AlgebraicNumber} (h : Root.Handle d) (c : Hex.QAdjoin a)
    {e : Element d} (he : h.packQAdjoin? c = some e) :
    Hex.RealAlgebraicNumber.ofAlgebraic? c.toAlgebraicNumber = some e.value := by
  apply (Hex.RealAlgebraicNumber.ofAlgebraic?_eq_some _ _).2
  apply Hex.AlgebraicNumber.toComplex_injective
  exact (h.packQAdjoin?_sound c he).symm

/-- The checked real conversion of the exact fixed-field result returns the
same real-algebraic value as the packed Hex element. -/
theorem packQAdjoin_checked {context : Nat} {d : Root context} (h : Root.Handle d)
    (c : Hex.QAdjoin h.canonical.toAlgebraic) :
    Hex.RealAlgebraicNumber.ofAlgebraic? c.toAlgebraicNumber =
      some (h.packQAdjoin c).value := by
  apply (Hex.RealAlgebraicNumber.ofAlgebraic?_eq_some _ _).2
  apply Hex.AlgebraicNumber.toComplex_injective
  exact (h.packQAdjoin_complex c).symm

/-- Fixed-field addition and packed addition have the same selected value. -/
theorem packQAdjoin_add {context : Nat} {d : Root context} (h : Root.Handle d)
    (a b : Hex.QAdjoin h.canonical.toAlgebraic) :
    (h.packQAdjoin (a + b)).value =
      (h.packQAdjoin a + h.packQAdjoin b).value := by
  apply Hex.RealAlgebraicNumber.ext
  apply Hex.AlgebraicNumber.toComplex_injective
  change (h.packQAdjoin (a + b)).value.toAlgebraic.toComplex =
    (Hex.RealClosure.Element.add (h.packQAdjoin a) (h.packQAdjoin b)).value.toAlgebraic.toComplex
  rw [Hex.RealClosure.Element.value_add,
    Hex.RealAlgebraicNumber.add_toAlgebraic,
    Hex.AlgebraicNumber.add_toComplex,
    h.packQAdjoin_complex, h.packQAdjoin_complex, h.packQAdjoin_complex]
  simpa only [Hex.QAdjoin.toAlgebraicNumber,
    Hex.PolyQuot.toAlgebraicNumber_toComplex] using
    Hex.PolyQuot.map_add a b h.canonical.toAlgebraic.rep
      h.canonical.toAlgebraic.rep_mk

/-- Fixed-field multiplication and packed multiplication have the same selected value. -/
theorem packQAdjoin_mul {context : Nat} {d : Root context} (h : Root.Handle d)
    (a b : Hex.QAdjoin h.canonical.toAlgebraic) :
    (h.packQAdjoin (a * b)).value =
      (h.packQAdjoin a * h.packQAdjoin b).value := by
  apply Hex.RealAlgebraicNumber.ext
  apply Hex.AlgebraicNumber.toComplex_injective
  change (h.packQAdjoin (a * b)).value.toAlgebraic.toComplex =
    (Hex.RealClosure.Element.mul (h.packQAdjoin a) (h.packQAdjoin b)).value.toAlgebraic.toComplex
  rw [Hex.RealClosure.Element.value_mul,
    Hex.RealAlgebraicNumber.mul_toAlgebraic,
    Hex.AlgebraicNumber.mul_toComplex,
    h.packQAdjoin_complex, h.packQAdjoin_complex, h.packQAdjoin_complex]
  simpa only [Hex.QAdjoin.toAlgebraicNumber,
    Hex.PolyQuot.toAlgebraicNumber_toComplex] using
    Hex.PolyQuot.map_mul a b h.canonical.toAlgebraic.rep
      h.canonical.toAlgebraic.rep_mk

end Hex.RealClosure.Root.Handle

/-- info: 'Hex.RealClosure.Root.Handle.packQAdjoin_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Root.Handle.packQAdjoin_complex
/-- info: 'Hex.RealClosure.Root.Handle.packQAdjoin_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Root.Handle.packQAdjoin_checked
/-- info: 'Hex.RealClosure.Root.Handle.packQAdjoin_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Root.Handle.packQAdjoin_add
/-- info: 'Hex.RealClosure.Root.Handle.packQAdjoin_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Root.Handle.packQAdjoin_mul
/-- info: 'Hex.RealClosure.Root.Handle.packQAdjoinOf_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Root.Handle.packQAdjoinOf_complex
/-- info: 'Hex.RealClosure.Root.Handle.packQAdjoin?_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Root.Handle.packQAdjoin?_sound
/-- info: 'Hex.RealClosure.Root.Handle.packQAdjoin?_isSome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Root.Handle.packQAdjoin?_isSome_iff
/-- info: 'Hex.RealClosure.Root.Handle.packQAdjoin?_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Root.Handle.packQAdjoin?_eq_some_iff
/-- info: 'Hex.RealClosure.Root.Handle.packQAdjoin?_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Root.Handle.packQAdjoin?_checked
