/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.SampleSigns

public section

/-! Finite-sign realization of native samples.

`Sample.realize` gives, for every cell of a complete family `Sample.family parent polynomials`,
one point of the cell in a real closed model of the parent context at which every input
polynomial takes the sign recorded by the cell's sample. The recorded signs are both the
ordinary sample signs `Sample.signs` and the infinitesimal signs `Region.localSigns`. With the
model taken in `ℝ`, this is the joint membership-and-sign conclusion of the SPEC's
`Sample.realize` over a supplied model: the point lies strictly between the finite boundaries
(a section's point is its root), and an infinite endpoint imposes no inequality. The root
selections and arithmetic laws that interpret the polynomials are laws of the model. -/

namespace Hex.RealClosure.Tower.Sample
variable {registry : BaseContext.Registry} {parent : Context registry} {K : Type u}
variable [Field K] [LinearOrder K] [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- Every cell of a complete family contains a model point at which the cell's sample passes
its native membership check and both its ordinary and its infinitesimal recorded signs are the
signs of the interpreted input polynomials. The point is the model value of the sample. -/
theorem realize {polynomials : List parent.Poly} (family : Family parent polynomials)
    (original : Model parent K) (region : Region parent) (present : region ∈ family.cells) :
    ∃ x : K, region.Mem original x ∧ region.sample.cell.contains region.sample.value = true ∧
      let signs := polynomials.map (fun p => (SignType.sign
        ((HexPolyTheory.Interpret.interpret original.value original.zero_iff p).eval x) : Int))
      region.sample.signs polynomials = signs ∧ region.localSigns polynomials = signs := by
  have ordered : region.Ordered original := by
    rcases (family.mem_cells region).mp present with ⟨_, _, rfl⟩ | sector
    · trivial
    · exact (family.regions_correct original region sector).1
  obtain ⟨realization, checked, cell⟩ := region.sample_correct original ordered
  have inside : region.Mem original (realization.target.value region.sample.value) :=
    (cell _).mp ((Cell.contains_correct realization.target _ _).mp checked)
  exact ⟨_, inside, checked, (family.cell_signs original region present).2 _ inside,
    family.localSigns_real original region present _ inside⟩

end Hex.RealClosure.Tower.Sample

/-- info: 'Hex.RealClosure.Tower.Sample.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Sample.realize
