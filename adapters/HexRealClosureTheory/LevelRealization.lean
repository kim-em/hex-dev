/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.NativeRealization
public import HexRealClosureTheory.TransportSample
public import HexRealClosureTheory.TransportInventory

/-!
Every selected level of an actual stored algebraic suffix is bound by the
interpretation constructed along it: the interpreted generator of each level
realizes that level's own descriptor at the interpreted values of its
coefficients, all read through the final reader and the actual suffix embedding.
-/

public section

namespace Hex.RealClosure.Transport

open Hex.SignDet HexRealRootsTheory HexPolyTheory.Interpret

variable {E : Type u} {K : Type v} [Zero E] [DecidableEq E]

/-- The finite endpoint value, if any. -/
@[expose] def endpointValue : Hex.Endpoint E → List E
  | .finite x => [x]
  | _ => []

/-- The source values read by `roots`: head and query coefficients and
finite endpoints. -/
@[expose] def rootValues (p : Hex.DensePoly E) (a b : Hex.Endpoint E)
    (qs : List (Hex.DensePoly E)) : List E :=
  Inventory.coefficients p ++ (endpointValue a ++ (endpointValue b ++
    qs.flatMap Inventory.coefficients))

variable [Field K] [DecidableEq K]

/-- Interpretation reads only the stored coefficients. -/
theorem polynomial_congr {read read' : E → K} (p : Hex.DensePoly E)
    (agree : ∀ x ∈ Inventory.coefficients p, read x = read' x) :
    polynomial read p = polynomial read' p := by
  unfold polynomial
  congr 1
  apply Array.ext (by simp)
  intro i inside _
  simp only [Array.getElem_map]
  have bound : i < p.toArray.size := by simpa using inside
  apply agree
  refine List.mem_map.mpr ⟨i, List.mem_range.mpr (by simpa using bound), ?_⟩
  rw [← Hex.DensePoly.toArray_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem bound]
  rfl

omit [Zero E] [DecidableEq E] [DecidableEq K] [Field K] in
/-- Interpretation reads only the finite endpoint value. -/
theorem endpoint_congr [CommRing K] {read read' : E → K} (a : Hex.Endpoint E)
    (agree : ∀ x ∈ endpointValue a, read x = read' x) :
    endpoint read a = endpoint read' a := by
  cases a with
  | finite x => simp only [endpoint, agree x (by simp [endpointValue])]
  | negInf => rfl
  | posInf => rfl

variable [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

omit [IsStrictOrderedRing K] [IsRealClosed K] in
/-- `roots` reads only the head and query coefficients and finite endpoints. -/
theorem roots_congr {read read' : E → K} (p : Hex.DensePoly E) (a b : Hex.Endpoint E)
    (qs : List (Hex.DensePoly E)) (condition : List Int)
    (agree : ∀ x ∈ rootValues p a b qs, read x = read' x) :
    roots read p a b qs condition = roots read' p a b qs condition := by
  have head := polynomial_congr p fun x member => agree x (List.mem_append_left _ member)
  have lower := endpoint_congr a fun x member =>
    agree x (List.mem_append_right _ (List.mem_append_left _ member))
  have upper := endpoint_congr b fun x member => agree x (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ member)))
  have queries : qs.map (polynomial read) = qs.map (polynomial read') :=
    List.map_congr_left fun q member => polynomial_congr q fun x inside =>
      agree x (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨q, member, inside⟩))))
  unfold roots
  rw [head, lower, upper, queries]

variable {C : Type w} {D : Type z} [One E] [Add E] [Sub E] [Mul E] [NatCast E]
variable [DecidableEq C] [DecidableEq D]

/-- The root of the actual checked target descriptor realizes the original
descriptor's root condition at the interpreted coefficients. -/
theorem checkedDescriptor_root (read : E → K) (S : E → Prop) (closed : Closed read S)
    (contextMap : C → D) (sourceSign : E → Int) (context : C)
    (d : Descriptor E C sourceSign context)
    (data : DescriptorData read S sourceSign (fun x : K => (SignType.sign x : Int))
      d.raw d.evidence) :
    (checkedDescriptor read S closed contextMap sourceSign
        (fun x : K => (SignType.sign x : Int)) context d data).root
        (fun x : K => x) (fun _ => Iff.rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) ∈
      roots read d.raw.head d.raw.lower d.raw.upper d.raw.queries d.raw.signs := by
  let mapped := checkedDescriptor read S closed contextMap sourceSign
    (fun x : K => (SignType.sign x : Int)) context d data
  have raw : mapped.raw = descriptor read contextMap d.raw :=
    checkedDescriptor_raw read S closed contextMap sourceSign _ context d data
  have queries := descriptor_queries read S closed contextMap d.raw data.members data.head
  have spec := mapped.root_spec (fun y : K => y) (fun _ => Iff.rfl) rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rw [raw, queries] at spec
  rw [mem_roots]
  simpa only [descriptor] using spec

end Hex.RealClosure.Transport

namespace Hex.RealClosure.Tower

variable {registry : BaseContext.Registry}

/-- The source values read by a descriptor's root condition. -/
@[expose] def levelValues {source : Context registry}
    (d : SignDet.Descriptor source.Value Signature source.sign source.signature) :
    List source.Value :=
  Transport.rootValues d.raw.head d.raw.lower d.raw.upper d.raw.queries

/-- Every selected level of `suffix` is realized by `read` on `domain`: at each
level, the generator, read through the remaining embedding, lies in `domain`
and among the real roots of that level's interpreted descriptor with its Thom
signs. The level's coefficients lie in `domain` and are read by `read` through
the actual embedding of that level into the final context. -/
@[expose] noncomputable def Suffix.Bound {G : Type} [Field G] [DecidableEq G] [LinearOrder G]
    [IsStrictOrderedRing G] [IsRealClosed G] :
    {source : Context registry} → (suffix : Suffix source) → (suffix.context.Value → G) →
      (suffix.context.Value → Prop) → Prop
  | _, .nil, _, _ => True
  | source, .root d rest, read, domain =>
      domain (rest.embed (source.adjoin d).generator) ∧
      (∀ a ∈ levelValues d, domain (Suffix.embed (.root d rest) a)) ∧
      read (rest.embed (source.adjoin d).generator) ∈
        Transport.roots (fun a => read (Suffix.embed (.root d rest) a))
          d.raw.head d.raw.lower d.raw.upper d.raw.queries d.raw.signs ∧
      rest.Bound read domain

namespace Model

variable {K G : Type}
variable [Field K] [LinearOrder K] [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K]
variable [Field G] [LinearOrder G] [DecidableEq G] [IsStrictOrderedRing G] [IsRealClosed G]

/-- `extend_inventory`, additionally binding every selected level: the final
reader realizes each level's descriptor at its generator, reading the level's
coefficients through the actual suffix embedding. -/
theorem extend_levels {source : Context registry} (model : Model source K)
    (suffix : Suffix source) (values : List suffix.context.Value) :
    ∃ inventory : List source.Value,
      ∀ interpretation : CoefficientMap model.field G,
        (∀ a ∈ inventory, model.domain interpretation a) →
        (∀ a ∈ inventory,
          (SignType.sign (model.read interpretation a) : Int) = source.sign a) →
        ∃ extended : CoefficientMap (model.extend suffix).field G,
          (∀ a ∈ values, (model.extend suffix).domain extended a ∧
            (SignType.sign ((model.extend suffix).read extended a) : Int) =
              suffix.context.sign a) ∧
          (∀ a : source.Value, model.domain interpretation a →
            (model.extend suffix).domain extended (suffix.embed a) ∧
              (model.extend suffix).read extended (suffix.embed a) =
                model.read interpretation a) ∧
          suffix.Bound ((model.extend suffix).read extended)
            ((model.extend suffix).domain extended) := by
  induction suffix with
  | nil =>
    refine ⟨values, ?_⟩
    intro interpretation members signs
    exact ⟨interpretation, fun a member => ⟨members a member, signs a member⟩,
      fun a member => ⟨member, rfl⟩, trivial⟩
  | @root parent descriptor rest ih =>
    obtain ⟨inventory, realizeTail⟩ := ih (model.adjoin descriptor) values
    obtain ⟨q, minimal, selected, built, realizeRoot⟩ :=
      model.adjoin_inventory (G := G) descriptor inventory
    refine ⟨adjoinCoefficients descriptor q inventory selected ++ levelValues descriptor, ?_⟩
    intro interpretation members signs
    obtain ⟨data, middle, finite, coefficients, generatorMem, generator, -⟩ :=
      realizeRoot interpretation (fun a member => members a (List.mem_append_left _ member))
        (fun a member => signs a (List.mem_append_left _ member))
    obtain ⟨extended, finiteTail, oldTail, boundTail⟩ := realizeTail middle
      (fun a member => (finite a member).1) (fun a member => (finite a member).2)
    have old : ∀ a : parent.Value, model.domain interpretation a →
        ((model.adjoin descriptor).extend rest).domain extended
            (rest.embed ((parent.adjoin descriptor).embed a)) ∧
          ((model.adjoin descriptor).extend rest).read extended
              (rest.embed ((parent.adjoin descriptor).embed a)) =
            model.read interpretation a := by
      intro a member
      have level := coefficients a member
      have middleMember := (model.adjoin descriptor).domain_iff middle _ |>.mpr level.1
      have tail := oldTail ((parent.adjoin descriptor).embed a) middleMember
      exact ⟨tail.1, tail.2.trans (by simpa only [read_apply] using level.2)⟩
    have top := oldTail (parent.adjoin descriptor).generator
      ((model.adjoin descriptor).domain_iff middle _ |>.mpr generatorMem)
    refine ⟨extended, finiteTail, old, top.1,
      fun a member => (old a (members a (List.mem_append_right _ member))).1, ?_, boundTail⟩
    change ((model.adjoin descriptor).extend rest).read extended
        (rest.embed (parent.adjoin descriptor).generator) ∈
      Transport.roots (fun a => ((model.adjoin descriptor).extend rest).read extended
          (rest.embed ((parent.adjoin descriptor).embed a)))
        descriptor.raw.head descriptor.raw.lower descriptor.raw.upper descriptor.raw.queries
        descriptor.raw.signs
    rw [top.2, read_apply, generator,
      Transport.roots_congr (read' := model.read interpretation) _ _ _ _ _ fun a member =>
        (old a (members a (List.mem_append_right _ member))).2]
    exact Transport.checkedDescriptor_root _ _ (model.closed interpretation) id _ _ descriptor data

end Model
end Hex.RealClosure.Tower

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

namespace Hex.RealClosure.Tower

variable {registry : BaseContext.Registry}

namespace Model

variable {B K : Type} [Lean.Grind.Field B] [DecidableEq B] {sign : B → Int}
variable [Field K] [LinearOrder K] [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K]

local instance : Field B := HexPolyTheory.fieldOfGrind

/-- `realize_suffix`, additionally reading every stored infinitesimal of the
base as a positive real and binding every selected level of the suffix. -/
theorem realize_levels (base : BaseContext.Context registry B sign)
    (following : base.chain.Realization registry) (model : Model (Context.base base) K)
    (suffix : Suffix (Context.base base)) (values : List suffix.context.Value) :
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
        ((model.extend suffix).domain interpretation) := by
  obtain ⟨inventory, extend⟩ := model.extend_levels (G := ℝ) suffix values
  obtain ⟨native, data, real, parameters⟩ :=
    following.exists_parameters (inventory.map (fun a => a.stored))
  let original := model.baseInterpretation base native
  have member : ∀ a : (Context.base base).Value, a.stored ∈ native.domain →
      model.domain original a := fun a inside =>
    (model.baseInterpretation_domain base native a).mpr inside
  obtain ⟨interpretation, finite, coefficients, levels⟩ := extend original
    (fun a inside => member a (data a.stored (List.mem_map.mpr ⟨a, inside, rfl⟩)).1)
    (fun a inside => by
      rw [model.baseInterpretation_read]
      exact (data a.stored (List.mem_map.mpr ⟨a, inside, rfl⟩)).2)
  refine ⟨interpretation, finite, ?_, ?_, levels⟩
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

/-- A packed origin binds exactly its suffix's levels. -/
@[simp] theorem Origin.bound_pack {B : Type} [Lean.Grind.Field B] [DecidableEq B]
    {sign : B → Int} (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base)) (read : suffix.context.Value → ℝ)
    (domain : suffix.context.Value → Prop) :
    (Origin.pack base suffix rfl).Bound read domain ↔ suffix.Bound read domain := Iff.rfl

/-- `Origin.realize_values`, additionally reading every stored infinitesimal
parameter as a positive real and binding every selected level of the origin's
suffix: each level's generator realizes that level's own descriptor at the
real values of its coefficients. -/
theorem Origin.realize_levels (origin : Origin context)
    (following : origin.base.Realization) (values : List context.Value) :
    ∃ read : context.Value → ℝ, ∃ domain : context.Value → Prop,
      Transport.Closed read domain ∧
      (∀ a ∈ values, domain a ∧ (SignType.sign (read a) : Int) = context.sign a) ∧
      (∀ a r, origin.RealValue following a r → domain a ∧ read a = r) ∧
      (∀ a, origin.Parameter following a → domain a ∧ 0 < read a) ∧
      origin.Bound read domain := by
  cases origin with
  | pack base suffix same =>
    cases same
    let model := following.reference.model
    obtain ⟨interpretation, finite, real, parameters, levels⟩ :=
      model.realize_levels base following suffix values
    refine ⟨(model.extend suffix).read interpretation,
      (model.extend suffix).domain interpretation,
      (model.extend suffix).closed interpretation, finite, ?_, ?_, levels⟩
    · intro a r inherited
      obtain ⟨b, rfl, inherited⟩ := inherited
      exact real b r inherited
    · intro a stored
      obtain ⟨b, rfl, stored⟩ := stored
      exact parameters b stored

end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Transport.roots_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.roots_congr

/-- info: 'Hex.RealClosure.Transport.checkedDescriptor_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.checkedDescriptor_root

/-- info: 'Hex.RealClosure.Tower.Model.extend_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Model.extend_levels

/-- info: 'Hex.RealClosure.BaseContext.Chain.Realization.exists_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.BaseContext.Chain.Realization.exists_parameters

/-- info: 'Hex.RealClosure.Tower.Model.realize_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Model.realize_levels

/-- info: 'Hex.RealClosure.Tower.Origin.realize_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Origin.realize_levels
