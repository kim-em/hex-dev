/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.NativeRealization

/-!
Every selected level of an actual stored algebraic suffix is bound by the
interpretation constructed along it: the interpreted generator of each level
realizes that level's own descriptor at the interpreted values of its
coefficients, all read through the final reader and the actual suffix embedding.
-/

public section


namespace Hex.RealClosure.Tower

variable {registry : BaseContext.Registry}

namespace Model

variable {B K : Type} [Lean.Grind.Field B] [DecidableEq B] {sign : B → Int}
variable [Field K] [LinearOrder K] [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K]

local instance : Field B := HexPolyTheory.fieldOfGrind

/-- `realize_suffix`, additionally reading every stored infinitesimal of the
base as a positive real and binding every selected level of the suffix and
every packing record at it. -/
theorem realize_packed (base : BaseContext.Context registry B sign)
    (following : base.chain.Realization registry) (model : Model (Context.base base) K)
    (suffix : Suffix (Context.base base)) (packings : suffix.Packings)
    (values : List suffix.context.Value) :
    ∃ interpretation : CoefficientMap (model.extend suffix).field ℝ,
      (∀ a ∈ values, (model.extend suffix).domain interpretation a ∧
        (SignType.sign ((model.extend suffix).read interpretation a) : Int) =
          suffix.context.sign a) ∧
      (∀ a r, following.RealValue a.stored r →
        (model.extend suffix).domain interpretation (suffix.embed a) ∧
          (model.extend suffix).read interpretation (suffix.embed a) = r) ∧
      (∀ a : (Context.base base).Value, following.Parameter a.stored →
        (model.extend suffix).domain interpretation (suffix.embed a) ∧
          0 < (model.extend suffix).read interpretation (suffix.embed a)) ∧
      suffix.Bound ((model.extend suffix).read interpretation)
        ((model.extend suffix).domain interpretation) ∧
      suffix.Packed ((model.extend suffix).read interpretation)
        ((model.extend suffix).domain interpretation) packings := by
  obtain ⟨inventory, extend⟩ := model.extend_packed (G := ℝ) suffix packings values
  obtain ⟨native, data, real, parameters⟩ :=
    following.exists_parameters (inventory.map (fun a => a.stored))
  let original := model.baseInterpretation base native
  have member : ∀ a : (Context.base base).Value, a.stored ∈ native.domain →
      model.domain original a := fun a inside =>
    (model.baseInterpretation_domain base native a).mpr inside
  obtain ⟨interpretation, finite, coefficients, levels, packed⟩ := extend original
    (fun a inside => member a (data a.stored (List.mem_map.mpr ⟨a, inside, rfl⟩)).1)
    (fun a inside => by
      rw [model.baseInterpretation_read]
      exact (data a.stored (List.mem_map.mpr ⟨a, inside, rfl⟩)).2)
  refine ⟨interpretation, finite, ?_, ?_, levels, packed⟩
  · intro a r inherited
    have old := real a.stored r inherited
    have preserved := coefficients a (member a old.1)
    refine ⟨preserved.1, preserved.2.trans ?_⟩
    rw [model.baseInterpretation_read]
    exact old.2
  · intro a stored
    have old := parameters a.stored stored
    have preserved := coefficients a (member a old.1)
    refine ⟨preserved.1, preserved.2 ▸ ?_⟩
    rw [model.baseInterpretation_read]
    exact old.2

end Model

variable {context : Context registry}

/-- A stored infinitesimal parameter of the origin's base, through the actual
suffix embedding. -/
@[expose] def Origin.Parameter (origin : Origin context)
    (following : origin.base.Realization) : context.Value → Prop := by
  cases origin with
  | pack base suffix same =>
    cases same
    exact fun a => ∃ b, a = suffix.embed b ∧
      BaseContext.Chain.Realization.Parameter following b.stored

/-- Every selected level of the origin's suffix is realized by `read` on `domain`. -/
@[expose] noncomputable def Origin.Bound (origin : Origin context) :
    (context.Value → ℝ) → (context.Value → Prop) → Prop := by
  cases origin with
  | pack base suffix same =>
    cases same
    exact suffix.Bound

/-- Introduce a stored parameter through the actual suffix embedding. -/
@[simp] theorem Origin.parameter_pack {B : Type} [Lean.Grind.Field B] [DecidableEq B]
    {sign : B → Int} (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base)) (following : base.chain.Realization registry)
    (a : suffix.context.Value) :
    (Origin.pack base suffix rfl).Parameter following a ↔
      ∃ b, a = suffix.embed b ∧ BaseContext.Chain.Realization.Parameter following b.stored :=
  Iff.rfl

/-- Packing records at every selected level of the origin's suffix. -/
@[expose] def Origin.Packings (origin : Origin context) : Type := by
  cases origin with
  | pack base suffix same =>
    cases same
    exact suffix.Packings

/-- No packing records at any level of the origin's suffix. -/
@[expose] def Origin.Packings.none (origin : Origin context) : origin.Packings := by
  cases origin with
  | pack base suffix same =>
    cases same
    exact Suffix.Packings.none suffix

/-- Every packing record of the origin's suffix is realized by `read` on `domain`. -/
@[expose] noncomputable def Origin.Packed (origin : Origin context) :
    (context.Value → ℝ) → (context.Value → Prop) → origin.Packings → Prop := by
  cases origin with
  | pack base suffix same =>
    cases same
    exact suffix.Packed

/-- A packed origin binds exactly its suffix's levels. -/
@[simp] theorem Origin.bound_pack {B : Type} [Lean.Grind.Field B] [DecidableEq B]
    {sign : B → Int} (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base)) (read : suffix.context.Value → ℝ)
    (domain : suffix.context.Value → Prop) :
    (Origin.pack base suffix rfl).Bound read domain ↔ suffix.Bound read domain := Iff.rfl

/-- `Origin.realize`, additionally reading every stored infinitesimal parameter
as a positive real and binding every selected level of the origin's suffix and
every packing record at it, for any interpretation `model` of the context. -/
theorem Origin.realize_model {K : Type} [Field K] [LinearOrder K] [DecidableEq K]
    [IsStrictOrderedRing K] [IsRealClosed K]
    (origin : Origin context) (following : origin.base.Realization)
    (model : Model context K) (packings : origin.Packings) (values : List context.Value) :
    ∃ interpretation : CoefficientMap model.field ℝ,
      (∀ a ∈ values, model.domain interpretation a ∧
        (SignType.sign (model.read interpretation a) : Int) = context.sign a) ∧
      (∀ a r, origin.RealValue following a r →
        model.domain interpretation a ∧ model.read interpretation a = r) ∧
      (∀ a, origin.Parameter following a →
        model.domain interpretation a ∧ 0 < model.read interpretation a) ∧
      origin.Bound (model.read interpretation) (model.domain interpretation) ∧
      origin.Packed (model.read interpretation) (model.domain interpretation) packings := by
  cases origin with
  | pack base suffix same =>
    cases same
    let original := suffix.restrict following.reference.model model
    have same : model = original.extend suffix :=
      original.extend_unique suffix model (fun _ => rfl)
    rw [same]
    obtain ⟨interpretation, finite, real, parameters, levels, packed⟩ :=
      original.realize_packed base following suffix packings values
    refine ⟨interpretation, finite, ?_, ?_, levels, packed⟩
    · intro a r inherited
      obtain ⟨b, rfl, inherited⟩ := inherited
      exact real b r inherited
    · intro a stored
      obtain ⟨b, rfl, stored⟩ := stored
      exact parameters b stored

/-- `Origin.realize_values`, additionally reading every stored infinitesimal
parameter as a positive real and binding every selected level of the origin's
suffix: each level's generator realizes that level's own descriptor at the
real values of its coefficients, and each packing record at that level its
original equation and recorded sign. -/
theorem Origin.realize_packed (origin : Origin context)
    (following : origin.base.Realization) (packings : origin.Packings)
    (values : List context.Value) :
    ∃ read : context.Value → ℝ, ∃ domain : context.Value → Prop,
      Transport.Closed read domain ∧
      (∀ a ∈ values, domain a ∧ (SignType.sign (read a) : Int) = context.sign a) ∧
      (∀ a r, origin.RealValue following a r → domain a ∧ read a = r) ∧
      (∀ a, origin.Parameter following a → domain a ∧ 0 < read a) ∧
      origin.Bound read domain ∧ origin.Packed read domain packings := by
  cases origin with
  | pack base suffix same =>
    cases same
    let model := following.reference.model.extend suffix
    obtain ⟨interpretation, finite, real, parameters, levels, packed⟩ :=
      (Origin.pack base suffix rfl).realize_model following model packings values
    exact ⟨model.read interpretation, model.domain interpretation,
      model.closed interpretation, finite, real, parameters, levels, packed⟩

end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.Model.realize_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Model.realize_packed

/-- info: 'Hex.RealClosure.Tower.Origin.realize_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Origin.realize_packed

/-- info: 'Hex.RealClosure.Tower.Origin.realize_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Origin.realize_model
