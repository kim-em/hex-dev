/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.NumberFieldTower

public section

/-!
# Round trip from a real algebraic number through a native tower

`present_roundtrip` composes `present?_success`, `Presentation.checked` and
`Presentation.generator_value`: every real algebraic number has a native presentation over the
rational base, the trivial-tower conversion `Trivial.Map.rational` sends its retained root back to
the original number, and the presentation's real model evaluates the retained generator to the
original real value.
-/

namespace Hex.RealClosure.NumberField

/-- A real algebraic number presented as a native root converts back to itself. -/
theorem present_roundtrip (generator : RealAlgebraicNumber) (registry : BaseContext.Registry) :
    ∃ source, present? generator registry = some source ∧
      (Trivial.Map.rational registry).root source.root = generator ∧
      source.model.value source.root.convertedValue = generator.toReal := by
  obtain ⟨source, presented⟩ := present?_success generator registry
  exact ⟨source, presented, (RealAlgebraicNumber.beq_iff _ _).mp source.checked,
    source.generator_value⟩

end Hex.RealClosure.NumberField

/-- info: 'Hex.RealClosure.NumberField.present_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.NumberField.present_roundtrip
