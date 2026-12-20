/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.CoefficientComposition
public import HexRealClosureTheory.CoefficientEmbedding
public import HexRealClosureTheory.BaseOrder

public section

/-!
# Ordinary real interpretations of staged infinitesimal bases

For a base context built as a chain of real and infinitesimal stages,
`Chain.Realization.exists_interpretation` gives, for every finite family of native values, a
partial `CoefficientMap` into `ℝ` that preserves their native signs and every value inherited
from the real prefix. The proof specializes the infinitesimals in stage order using
`CoefficientMap.native_parameter`, which interprets the indeterminate of one rational-function
stage while keeping the coefficient dictionary.

`Chain.Realization.Parameter` names the stored infinitesimal parameters of a chain, and
`Chain.Realization.exists_parameters` additionally reads each of them as a positive real.
-/

namespace Hex.RealClosure.CoefficientMap

/-- `native_parameter`, additionally interpreting the new indeterminate by a
positive real. -/
theorem native_parameter_pos {F : Type} [Field F] [DecidableEq F]
    [LinearOrder F] [IsStrictOrderedRing F]
    (native : Lean.Grind.Field F) (compatible : Field.toGrindField (K := F) = native)
    (first : CoefficientMap F ℝ)
    (values : List (@RationalFn F native inferInstance))
    (data : ∀ a ∈ @nativeCoefficients F native inferInstance values,
      a ∈ first.domain ∧ (SignType.sign (first.map a) : Int) = (SignType.sign a : Int)) :
    letI : Field (@RationalFn F native inferInstance) :=
      @HexPolyTheory.fieldOfGrind _ (@RationalFn.instField F native inferInstance)
    ∃ interpretation : CoefficientMap (@RationalFn F native inferInstance) ℝ,
      (∀ q ∈ values, q ∈ interpretation.domain ∧
        (SignType.sign (interpretation.map q) : Int) =
          @OrderedFn.Infinitesimal.sign F native inferInstance OrderedFn.orderSign q) ∧
      (∀ a : F, a ∈ first.domain →
        @RationalFn.C F native inferInstance a ∈ interpretation.domain ∧
          interpretation.map (@RationalFn.C F native inferInstance a) = first.map a) ∧
      @RationalFn.X F native inferInstance ∈ interpretation.domain ∧
        0 < interpretation.map (@RationalFn.X F native inferInstance) := by
  cases compatible
  obtain ⟨t, positive, -, stable⟩ :=
    exists_signs_parameter first values data 1 zero_lt_one
  have variable_ := first.parameterMap_X t
  refine ⟨first.parameterMap t, stable, first.parameterMap_C t, variable_.1, ?_⟩
  exact lt_of_lt_of_eq positive variable_.2.symm

end Hex.RealClosure.CoefficientMap

namespace Hex.RealClosure.BaseContext

variable {registry : Registry} {K : Type} [Lean.Grind.Field K] [DecidableEq K]
variable {sign : K → Int} {chain : Chain registry K sign}

/-- A stored infinitesimal parameter of an actual staged base: each
infinitesimal stage's indeterminate, included as a constant at every later
stage. -/
@[expose] def Chain.Realization.Parameter (following : chain.Realization registry) :
    K → Prop := by
  induction following with
  | real parent model previous => exact fun _ => False
  | infinitesimal parent previous ih =>
    exact fun a => a = RationalFn.X ∨ ∃ b, a = RationalFn.C b ∧ ih b

/-- The real prefix stores no infinitesimal parameter. -/
@[simp] theorem Chain.Realization.parameter_real
    {A : Type} [Lean.Grind.Field A] [DecidableEq A]
    {approx : A → Rat → OrderedFn.Oracle.Bounds} {nativeSign : A → Int}
    (parent : RealChain registry A approx nativeSign)
    (model : (RealContext.ofChain parent).Interpretation)
    (previous : parent.Realization registry model) (a : A) :
    (Chain.Realization.real parent model previous).Parameter a ↔ False := Iff.rfl

/-- An infinitesimal stage adds its indeterminate and retains earlier parameters. -/
@[simp] theorem Chain.Realization.parameter_infinitesimal
    (parent : Chain registry K sign) (previous : parent.Realization registry)
    (a : RationalFn K) :
    (Chain.Realization.infinitesimal parent previous).Parameter a ↔
      a = RationalFn.X ∨ ∃ b, a = RationalFn.C b ∧ previous.Parameter b := Iff.rfl

/-- `exists_interpretation`, additionally reading every stored infinitesimal
parameter as a positive real. -/
theorem Chain.Realization.exists_parameters (following : chain.Realization registry) :
    ∀ values : List K,
      letI : Field K := HexPolyTheory.fieldOfGrind
      ∃ interpretation : CoefficientMap K ℝ,
        (∀ a ∈ values, a ∈ interpretation.domain ∧
          (SignType.sign (interpretation.map a) : Int) = sign a) ∧
        (∀ a r, following.RealValue a r →
          a ∈ interpretation.domain ∧ interpretation.map a = r) ∧
        (∀ a, following.Parameter a → a ∈ interpretation.domain ∧ 0 < interpretation.map a) := by
  induction following with
  | @real B field equality approx sign parent model previous =>
    intro values
    letI : Field B := HexPolyTheory.fieldOfGrind
    refine ⟨CoefficientMap.ofHom model.hom, ?_, ?_, fun _ absurd => absurd.elim⟩
    · intro a member
      refine ⟨CoefficientMap.ofHom_domain model.hom a, ?_⟩
      rw [CoefficientMap.ofHom_map]
      exact (model.sign a).symm
    · intro a r real
      change model.hom a = r at real
      exact ⟨CoefficientMap.ofHom_domain model.hom a,
        (CoefficientMap.ofHom_map model.hom a).trans real⟩
  | @infinitesimal B field equality sign parent previous ih =>
    intro values
    letI : Field B := HexPolyTheory.fieldOfGrind
    let original := previous.ordered
    letI : LinearOrder B := original.order
    letI : IsStrictOrderedRing B := original.ordered
    obtain ⟨first, data, real, parameters⟩ := ih (CoefficientMap.nativeCoefficients values)
    have converted : ∀ a ∈ CoefficientMap.nativeCoefficients values,
        a ∈ first.domain ∧ (SignType.sign (first.map a) : Int) = (SignType.sign a : Int) := by
      intro a member
      exact ⟨(data a member).1, (data a member).2.trans (original.sign a)⟩
    obtain ⟨second, stable, constants, variable_⟩ := CoefficientMap.native_parameter_pos field
      (HexPolyTheory.toGrind_fieldOfGrind (s := field)) first values converted
    refine ⟨second, ?_, ?_, ?_⟩
    · intro a member
      refine ⟨(stable a member).1, ?_⟩
      have signs : Hex.OrderedFn.orderSign = sign := by
        funext a
        exact (Hex.OrderedFn.Infinitesimal.orderSign_eq a).trans (original.sign a).symm
      exact (stable a member).2.trans
        (congrArg (fun f => @Hex.OrderedFn.Infinitesimal.sign B field equality f a) signs)
    · intro a r inherited
      change ∃ b, a = RationalFn.C b ∧ previous.RealValue b r at inherited
      obtain ⟨b, rfl, inherited⟩ := inherited
      have old := real b r inherited
      exact ⟨(constants b old.1).1, (constants b old.1).2.trans old.2⟩
    · intro a stored
      change a = RationalFn.X ∨ ∃ b, a = RationalFn.C b ∧ previous.Parameter b at stored
      rcases stored with rfl | ⟨b, rfl, stored⟩
      · exact variable_
      · have old := parameters b stored
        exact ⟨(constants b old.1).1, (constants b old.1).2 ▸ old.2⟩

end Hex.RealClosure.BaseContext

namespace Hex.RealClosure.CoefficientMap

/-- Specialize a native rational-function stage without changing its field
dictionary. The new interpretation retains every old domain coefficient,
including those mapped to zero, as well as the finite requested signs. -/
theorem native_parameter {F : Type} [Field F] [DecidableEq F]
    [LinearOrder F] [IsStrictOrderedRing F]
    (native : Lean.Grind.Field F) (compatible : Field.toGrindField (K := F) = native)
    (first : CoefficientMap F ℝ)
    (values : List (@RationalFn F native inferInstance))
    (data : ∀ a ∈ @nativeCoefficients F native inferInstance values,
      a ∈ first.domain ∧ (SignType.sign (first.map a) : Int) = (SignType.sign a : Int)) :
    letI : Field (@RationalFn F native inferInstance) :=
      @HexPolyTheory.fieldOfGrind _ (@RationalFn.instField F native inferInstance)
    ∃ interpretation : CoefficientMap (@RationalFn F native inferInstance) ℝ,
      (∀ q ∈ values, q ∈ interpretation.domain ∧
        (SignType.sign (interpretation.map q) : Int) =
          @OrderedFn.Infinitesimal.sign F native inferInstance OrderedFn.orderSign q) ∧
      (∀ a : F, a ∈ first.domain →
        @RationalFn.C F native inferInstance a ∈ interpretation.domain ∧
          interpretation.map (@RationalFn.C F native inferInstance a) = first.map a) := by
  obtain ⟨interpretation, stable, constants, -⟩ :=
    native_parameter_pos native compatible first values data
  exact ⟨interpretation, stable, constants⟩

end Hex.RealClosure.CoefficientMap

namespace Hex.RealClosure.BaseContext

variable {registry : Registry} {K : Type} [Lean.Grind.Field K] [DecidableEq K]
variable {sign : K → Int} {chain : Chain registry K sign}

/-- A finite family in any actual provider-derived staged base has a partial
ordinary-real interpretation preserving its native signs and every coefficient
inherited from the caller's real prefix. Successive infinitesimals are
specialized in predecessor order after collecting the next finite inventory. -/
theorem Chain.Realization.exists_interpretation (following : chain.Realization registry) :
    ∀ values : List K,
      letI : Field K := HexPolyTheory.fieldOfGrind
      ∃ interpretation : CoefficientMap K ℝ,
        (∀ a ∈ values, a ∈ interpretation.domain ∧
          (SignType.sign (interpretation.map a) : Int) = sign a) ∧
        (∀ a r, following.RealValue a r →
          a ∈ interpretation.domain ∧ interpretation.map a = r) := by
  intro values
  obtain ⟨interpretation, finite, real, -⟩ := following.exists_parameters values
  exact ⟨interpretation, finite, real⟩

end Hex.RealClosure.BaseContext

/-- info: 'Hex.RealClosure.BaseContext.Chain.Realization.exists_interpretation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.BaseContext.Chain.Realization.exists_interpretation

/-- info: 'Hex.RealClosure.BaseContext.Chain.Realization.exists_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.BaseContext.Chain.Realization.exists_parameters

