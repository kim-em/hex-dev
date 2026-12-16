/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.TowerUnion
public import HexRealClosureTheory.SelectedRoot
public import HexRealRootsTheory.RealClosed

public section

/-!
# Relative algebraic closure conformance checks

These examples check the relative algebraic closure `Union.field` and the ambient
`Ambient.ofUnion` from `HexRealClosureTheory.Union`, together with `Tower.Model.restrictUnion`,
for the rationals in `ℝ` and for rational-function bases with infinitesimal ambients.

- **Oracle:** none (each check is an `example` proved by the theorems under test)
- **Mode:** always
- **Covered operations:**
  - `Ambient.ofUnion`
  - `Union.adjoin`
  - `Tower.Model.restrictUnion`
- **Covered properties:**
  - the relative algebraic closure of `ℚ` in `ℝ` is real closed and gives an `Ambient Rat`
  - tower models over the rational base restrict to it with unchanged values
  - `√2` and `√3` lie in one finite extension of `ℚ`
  - an algebraic ambient is its own relative algebraic closure (`Ambient.union_eq_top`)
  - restriction keeps the base inclusion of a rational-function base
  - the restricted closure over `ℚ(ε)` contains a positive square root of `ε`
- **Covered edge cases:**
  - an ambient `ℝ` that is not algebraic over the base
  - a base that is itself a rational-function field
-/

noncomputable section
namespace Hex.RealClosure.Union.Tests

private def registry : BaseContext.Registry := fun _ => none
private abbrev rationalBase := Tower.Context.base (BaseContext.rational registry)
private noncomputable def rationalModel : Tower.Model rationalBase ℝ :=
  Tower.Model.base (BaseContext.rational registry) (Rat.castHom ℝ) ratSign
private theorem rational_value (a : rationalBase.Value) :
    rationalModel.value a = (a.stored : ℝ) :=
  Tower.Model.base_value (BaseContext.rational registry) (Rat.castHom ℝ) ratSign a

/-- The rational native base restricts from ℝ to its relative algebraic union. -/
example : Tower.Model rationalBase (Ambient.ofUnion ℝ Rat.cast_strictMono).Carrier := by
  have algebraic (a : rationalBase.Value) : IsAlgebraic Rat (rationalModel.value a) := by
    rw [rational_value]
    simpa using (isAlgebraic_algebraMap a.stored :
      IsAlgebraic Rat (algebraMap Rat ℝ a.stored))
  exact rationalModel.restrictUnion algebraic

attribute [local instance 2000] Field.toGrindField
open Polynomial

/-- The usual rational embedding in the real numbers satisfies the union theorem. -/
example : IsRealClosed (Carrier Rat ℝ) := realClosed

/-- The restriction constructor applies to the actual nonalgebraic real ambient. -/
example : Ambient Rat := Ambient.ofUnion ℝ Rat.cast_strictMono

/-- The restriction targets the same relative algebraic union packaged by
`Ambient.ofUnion` for the ordinary rational embedding in ℝ. -/
example {registry : BaseContext.Registry} {context : Tower.Context registry}
    (model : Tower.Model context ℝ)
    (algebraic : ∀ a : context.Value, IsAlgebraic Rat (model.value a)) :
    Tower.Model context (Ambient.ofUnion ℝ Rat.cast_strictMono).Carrier :=
  model.restrictUnion algebraic

/-- The same carrier agreement holds for a general ordered base embedding. -/
example {registry : BaseContext.Registry} {context : Tower.Context registry}
    {B R : Type u} [Field B] [LinearOrder B] [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [Algebra B R]
    (ordered : StrictMono (algebraMap B R)) (model : Tower.Model context R)
    (algebraic : ∀ a : context.Value, IsAlgebraic B (model.value a)) :
    Tower.Model context (Ambient.ofUnion R ordered).Carrier :=
  model.restrictUnion algebraic

/-- An actual algebraic ambient can restrict any interpreted tower without
changing any native value's interpretation in that ambient. -/
example {registry : BaseContext.Registry} {context : Tower.Context registry}
    (ambient : Ambient Rat) (model : Tower.Model context ambient.Carrier) :
    letI : Algebra Rat ambient.Carrier := ambient.inclusion.toAlgebra
    ∃ restricted : Tower.Model context (Carrier Rat ambient.Carrier),
      ∀ a, ((restricted.value a : ambient.Carrier) = model.value a) := by
  letI : Algebra Rat ambient.Carrier := ambient.inclusion.toAlgebra
  have algebraic (a : context.Value) : IsAlgebraic Rat (model.value a) := by
    obtain ⟨p, nonzero, root⟩ := ambient.algebraic (model.value a)
    exact ⟨p, nonzero, root⟩
  exact ⟨model.restrictUnion algebraic, fun a => model.restrictUnion_value algebraic a⟩

private theorem sqrt_member (n : Nat) : Real.sqrt n ∈ field Rat ℝ := by
  apply root_mem (X ^ 2 - C (n : Carrier Rat ℝ))
    (X_pow_sub_C_ne_zero (by decide) _) (Real.sqrt n)
  simp only [IsRoot.def, eval_map, eval₂_sub, eval₂_pow, eval₂_X, eval₂_natCast,
    map_natCast]
  rw [Real.sq_sqrt (by positivity), sub_self]

/-- One finite compatible extension contains both actual selected real square roots. -/
example : ∃ common : IntermediateField Rat ℝ,
    FiniteDimensional Rat common ∧ common ≤ field Rat ℝ ∧
      Real.sqrt 2 ∈ common ∧ Real.sqrt 3 ∈ common := by
  classical
  have two : ∀ x ∈ ({Real.sqrt 2} : Finset ℝ), IsAlgebraic Rat x := by
    simpa using (mem_iff _).mp (sqrt_member 2)
  have three : ∀ x ∈ ({Real.sqrt 3} : Finset ℝ), IsAlgebraic Rat x := by
    simpa using (mem_iff _).mp (sqrt_member 3)
  obtain ⟨common, dimension, member, left, right⟩ := common_extension _ _ two three
  refine ⟨common, dimension, member, left ?_, right ?_⟩
  · exact mem_adjoin _ _ (Finset.mem_singleton_self _)
  · exact mem_adjoin _ _ (Finset.mem_singleton_self _)

/-- Every element of the actual Tau Ceti ambient lies in its algebraic union. -/
example :
    let ambient := Ambient.ofField Rat
    let _ : Algebra Rat ambient.Carrier := ambient.inclusion.toAlgebra
    field Rat ambient.Carrier = ⊤ := Ambient.union_eq_top _

open scoped Hex.OrderedFn.Infinitesimal

private abbrev Base := @Hex.RationalFn Rat (Field.toGrindField (K := Rat)) inferInstance
private noncomputable def ambient : Ambient Base := Ambient.infinitesimal Rat

/-- A nonrational base retains its actual chosen inclusion through restriction. -/
example (a : Base) :
    let _ : Algebra Base ambient.Carrier := ambient.inclusion.toAlgebra
    inclusion ((Ambient.ofUnion ambient.Carrier ambient.monotone).inclusion a) =
      ambient.inclusion a := by
  let _ : Algebra Base ambient.Carrier := ambient.inclusion.toAlgebra
  exact Ambient.ofUnion_inclusion _ _ a

private noncomputable def wide : Ambient (Hex.RationalFn Base) := Ambient.infinitesimal Base

private noncomputable def embedding : Base →+* wide.Carrier :=
  wide.inclusion.comp HexRationalFnTheory.constantHom

private theorem embedding_monotone : StrictMono embedding := by
  intro a b less
  exact wide.monotone ((Hex.OrderedFn.Infinitesimal.C_lt a b).mpr less)

/-- Restrict a second infinitesimal ambient over the first rational-function
base, then carry its square root of the first infinitesimal back into that ambient. -/
example :
    let _ : Algebra Base wide.Carrier := embedding.toAlgebra
    ∃ s : (Ambient.ofUnion wide.Carrier embedding_monotone).Carrier,
      0 < s ∧
      (Ambient.ofUnion.val wide.Carrier embedding_monotone s) ^ 2 =
        embedding (Hex.RationalFn.X : Base) := by
  let _ : Algebra Base wide.Carrier := embedding.toAlgebra
  let restricted := Ambient.ofUnion wide.Carrier embedding_monotone
  obtain ⟨s, positive, square, _, _⟩ := restricted.exists_sqrt
    (Hex.RationalFn.X : Base) Hex.OrderedFn.Infinitesimal.X_pos
    (by simpa only [Hex.RationalFn.C_one] using
      Hex.OrderedFn.Infinitesimal.X_lt_C (1 : Rat) zero_lt_one)
  refine ⟨s, positive, ?_⟩
  rw [← map_pow, square, Ambient.ofUnion.val_inclusion]
  rfl

end Hex.RealClosure.Union.Tests
