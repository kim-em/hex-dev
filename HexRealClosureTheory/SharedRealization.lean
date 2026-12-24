/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.NativeRealization
public import HexRealClosureTheory.LiveRequest
public import HexRealClosureTheory.TransportInventory
public import HexRealClosureTheory.ModelInventory
import all HexRealClosureTheory.ContextModel

public section

/-!
# Real specialization of gathered tower contexts

Specializes a `Shared` gathering, whose canonical model lives in a real closed field `K`, at one
real-valued reader: a partial map from the shared target to `ℝ`, built from a `CoefficientMap`
into `ℝ`, that respects arithmetic on its domain, gives the native signs on a finite inventory of
requested values, and fixes the prescribed real values of the base provider constants.
`Inclusion.Model.fieldHom` and `Shared.Model.ownerHom` include each owner's value field in the
target, so every owner reads its values through the same interpretation
(`Shared.Model.ownerRead_apply`, `Shared.Model.owner_closed`). `Origin.read_base`,
`Origin.realValue_model`, `BaseInclusion.realValue` and `Suffix.realValue_owner` show the provider
values are fixed whichever native value represents them.

`Shared.inventory` collects the requested operands of every owner. `Shared.Model.Realized` and
`Shared.Realized` state the laws of a simultaneous specialization; `Shared.Model.realized_of`,
`Shared.Model.realized`, `Shared.Model.realize` and `Shared.Model.lawful` produce them for the
canonical model, and `Shared.realize_values` does so for any result of `Shared.gather?` without a
supplied model.

For live requests, `Live.Frame.inventory`, `Live.Request.inventory` and
`Live.Collection.inventory` add the coefficients reached by descriptor replay, and
`Live.Collection.realize` specializes a gathered collection. After infinitesimal enlargement,
`Live.Enlargement.model_previous_value`, `Live.Enlargement.model_constant` and
`Live.Enlargement.realValue_step` relate the models before and after, and
`Live.Enlargement.realized`, `Live.Enlargement.realize_model` and `Live.Enlargement.realize` give
a specialization in which the added infinitesimal parameter is positive
(`Live.Enlargement.Realized`) and that composes across successive enlargements.
-/

open scoped List
open scoped Hex.OrderedFn.Infinitesimal

namespace Hex.RealClosure.Tower

variable {registry : BaseContext.Registry}
variable {K : Type} [Field K] [LinearOrder K] [DecidableEq K]

namespace Inclusion.Model

variable {source target : Context registry} {inclusion : Inclusion source target}
variable {original : Tower.Model source K} (model : Inclusion.Model inclusion original)

/-- The original value field is included in the actual shared target field.
Membership uses the retained native inclusion, including its selected roots. -/
noncomputable def fieldHom : original.field →+* model.target.field :=
  Subfield.inclusion (by
    rintro a ⟨value, rfl⟩
    exact ⟨inclusion.value value, model.value value⟩)

omit [DecidableEq K] in
/-- The field inclusion agrees with the executable map on every stored value. -/
private theorem fieldHom_value (a : source.Value) :
    model.fieldHom (original.toValue a) = model.target.toValue (inclusion.value a) := by
  apply Subtype.ext
  exact (model.value a).symm

omit [DecidableEq K] in
/-- Restrict the same ordinary reader to an original owner. This is agreement
of total readers, including the fallback outside their common domain. -/
theorem read_comap (interpretation : CoefficientMap model.target.field ℝ) (a : source.Value) :
    original.read (interpretation.comap model.fieldHom) a =
      model.target.read interpretation (inclusion.value a) := by
  rw [Tower.Model.read_apply, CoefficientMap.comap_map, model.fieldHom_value,
    Tower.Model.read_apply]

omit [DecidableEq K] in
/-- Owner membership is exactly membership of its transported semantic value. -/
theorem domain_comap (interpretation : CoefficientMap model.target.field ℝ) (a : source.Value) :
    original.domain (interpretation.comap model.fieldHom) a ↔
      model.target.domain interpretation (inclusion.value a) := by
  rw [Tower.Model.domain_iff, CoefficientMap.comap_domain, model.fieldHom_value,
    Tower.Model.domain_iff]

end Inclusion.Model

variable {base : BaseContext.PackedContext registry} {owners : List (Context registry)}

/-- The next canonical base sends an original coefficient through the actual
constant inclusion into the infinitesimal ambient. -/
theorem Model.next_constant [IsStrictOrderedRing K]
    (reference : Tower.Model (Context.ofBase base) K) (ambient : Ambient (Hex.RationalFn K))
    (b : (Context.ofBase base).Value) :
    (Tower.Model.next base reference ambient).value (Context.baseValue base.infinitesimal
      (RationalFn.C (Context.baseStored base b))) =
      Ambient.coefficientHom ambient (reference.value b) := by
  cases base with
  | pack original =>
    erw [Tower.Model.next_pack]
    exact Tower.Model.nextBase_embed original reference ambient b

/-- A canonical context reader fixes every original provider coefficient at
its prescribed real value, regardless of which native value represents it.
The conclusion has no origin cast; the premise is the context realization clause. -/
theorem Origin.read_base [IsStrictOrderedRing K] [IsRealClosed K]
    {context : Context registry} (origin : Origin context) (sameBase : origin.base = base)
    (following : base.Realization) (reference : Tower.Model (Context.ofBase base) K)
    (model : Tower.Model context K)
    (canonical : origin.model? following reference = some model)
    (interpretation : CoefficientMap model.field ℝ)
    (real : ∀ a r, origin.RealValue (sameBase.symm ▸ following) a r →
      model.domain interpretation a ∧ model.read interpretation a = r)
    (b : (Context.ofBase base).Value) (r : ℝ)
    (inherited : BaseContext.PackedContext.Realization.RealValue following b r)
    (a : context.Value) (same : model.value a = reference.value b) :
    model.domain interpretation a ∧ model.read interpretation a = r := by
  cases origin with
  | pack original suffix sameContext =>
    change BaseContext.PackedContext.pack original = base at sameBase
    cases sameBase
    cases sameContext
    have factory := Origin.model?_pack original suffix rfl following reference
    have baseFactory : (Context.base original).model? following reference = some reference :=
      Context.model?_base following reference
    rw [baseFactory] at factory
    dsimp only [Option.map] at factory
    rw [canonical] at factory
    have aligned := Option.some.inj factory
    have coefficient := real (suffix.embed b) r
      ((Origin.realValue_pack original suffix following _ r).mpr ⟨b, rfl, inherited⟩)
    have values : model.toValue a = model.toValue (suffix.embed b) := by
      apply (model.toValue_equal _ _).mpr
      exact same.trans (by erw [aligned, Tower.Model.extend_embed])
    rw [Tower.Model.domain_iff, values, ← Tower.Model.domain_iff]
    rw [Tower.Model.read_apply, values, ← Tower.Model.read_apply]
    exact coefficient

/-- Actual checked base transport retains each prescribed provider value. -/
theorem BaseInclusion.realValue {source target : BaseContext.PackedContext registry}
    (inclusion : BaseInclusion source target) (original : source.Realization)
    (following : target.Realization) (a : (Context.ofBase source).Value) (r : ℝ)
    (real : BaseContext.PackedContext.Realization.RealValue original a r) :
    BaseContext.PackedContext.Realization.RealValue following (inclusion.value a) r := by
  cases source with
  | pack source =>
    cases target with
    | pack target =>
      exact following.subsequence_realValue source.chain original inclusion.coefficients
        inclusion.produced a.stored r real

/-- The canonical owner factory sends inherited provider values to real-valued
coefficients of the common base. Agreement follows from the checked inclusion,
without a separate hypothesis relating the two provider histories. -/
theorem Origin.realValue_model [IsStrictOrderedRing K] [IsRealClosed K]
    {context : Context registry} (origin : Origin context)
    (original : origin.base.Realization) (following : base.Realization)
    (reference : Tower.Model (Context.ofBase base) K) (model : Tower.Model context K)
    (canonical : origin.model? following reference = some model)
    (a : context.Value) (r : ℝ) (real : origin.RealValue original a r) :
    ∃ b, BaseContext.PackedContext.Realization.RealValue following b r ∧
      model.value a = reference.value b := by
  cases origin with
  | pack source suffix same =>
    cases same
    rw [Origin.model?_pack] at canonical
    cases found : BaseInclusion.make? (.pack source) base with
    | none =>
      have factory : (Context.base source).model? following reference = none := by
        rw [Context.model?, Context.origin_base]
        simp only [Origin.model?]
        rw [found]
        rfl
      rw [factory] at canonical
      contradiction
    | some inclusion =>
      erw [Context.model?_baseMap (.pack source) following reference inclusion found] at canonical
      change some ((BaseInclusion.Model.derive following inclusion reference).source.extend suffix) =
        some model at canonical
      have aligned := Option.some.inj canonical
      obtain ⟨b, same, inherited⟩ := real
      subst a
      refine ⟨inclusion.value b, inclusion.realValue original following b r inherited, ?_⟩
      rw [← aligned]
      erw [Tower.Model.extend_embed]
      exact (Context.model?_value (.pack source) following reference inclusion found
        _ (Context.model?_baseMap (.pack source) following reference inclusion found) b).symm

/-- A packed suffix retains the actual provider history in its extracted
owner base, with the same prescribed coefficient values. -/
theorem Suffix.realValue_owner (base : BaseContext.PackedContext registry)
    (following : base.Realization) (suffix : Suffix (Context.ofBase base))
    (b : (Context.ofBase base).Value) (r : ℝ)
    (real : BaseContext.PackedContext.Realization.RealValue following b r) :
    ∃ original : suffix.context.origin.base.Realization,
      suffix.context.origin.RealValue original (suffix.embed b) r := by
  cases base with
  | pack base =>
    have origin := Suffix.origin_exact base suffix
    change ∃ original : suffix.context.origin.base.Realization,
      suffix.context.origin.RealValue original (suffix.embed b) r
    erw [origin]
    exact ⟨following, (Origin.realValue_pack base suffix following _ r).mpr ⟨b, rfl, real⟩⟩

omit [DecidableEq K] in
/-- Domain membership and preserved native sign reflect exact zero. -/
theorem Model.read_eq_zero_iff {context : Context registry}
    (model : Tower.Model context K) (interpretation : CoefficientMap model.field ℝ)
    (a : context.Value) (domain : model.domain interpretation a)
    (sign : (SignType.sign (model.read interpretation a) : Int) = context.sign a) :
    model.read interpretation a = 0 ↔ a = 0 := by
  have data := model.inventory_agreement interpretation [a]
    (fun x member => by cases List.mem_singleton.mp member; exact domain)
    (fun x member => by cases List.mem_singleton.mp member; exact sign)
  exact (data a (List.mem_singleton.mpr rfl)).2.2

/-- The finite images of every owner's requested operands, in request order. -/
def Shared.inventory (shared : Shared base owners)
    (values : (index : Fin owners.length) → List (owners[index]).Value) :
    List shared.input.context.Value :=
  (List.finRange owners.length).flatMap fun index => (values index).map (shared.value index)

/-- The image in the shared context of each requested operand of each owner belongs to
`Shared.inventory`. -/
theorem Shared.mem_inventory (shared : Shared base owners)
    (values : (index : Fin owners.length) → List (owners[index]).Value)
    (index : Fin owners.length) (a : (owners[index]).Value) (member : List.Mem a (values index)) :
    shared.value index a ∈ shared.inventory values := by
  apply List.mem_flatMap.mpr
  exact ⟨index, List.mem_finRange index, List.mem_map.mpr ⟨a, member, rfl⟩⟩

namespace Shared.Model

variable [IsStrictOrderedRing K] [IsRealClosed K]

variable {shared : Shared base owners} {following : base.Realization}
variable {reference : Tower.Model (Context.ofBase base) K}
variable {reader : OwnerReader registry K}
variable (model : Shared.Model (reader := reader) shared following reference)

/-- All original value fields enter the same target through their factory maps. -/
noncomputable def ownerHom (index : Fin owners.length) :
    (model.owners.get index).1.field →+* model.target.field :=
  Subfield.inclusion (by
    rintro a ⟨value, rfl⟩
    exact ⟨shared.value index value, model.value index value⟩)

/-- `ownerHom` sends the value of an owner's element to the target value of its image in
the shared context. -/
theorem ownerHom_value (index : Fin owners.length) (a : (owners[index]).Value) :
    model.ownerHom index ((model.owners.get index).1.toValue a) =
      model.target.toValue (shared.value index a) := by
  apply Subtype.ext
  exact (model.value index a).symm

/-- Every original owner uses the restriction of one ordinary interpretation. -/
noncomputable def ownerRead (interpretation : CoefficientMap model.target.field ℝ)
    (index : Fin owners.length) : (owners[index]).Value → ℝ :=
  (model.owners.get index).1.read (interpretation.comap (model.ownerHom index))

/-- The domain of `ownerRead`: owner `index`'s domain for the interpretation pulled back
along `ownerHom index`. -/
def ownerDomain (interpretation : CoefficientMap model.target.field ℝ)
    (index : Fin owners.length) : (owners[index]).Value → Prop :=
  (model.owners.get index).1.domain (interpretation.comap (model.ownerHom index))

/-- Each owner's reader is its canonical owner model's reader at the restricted
interpretation. -/
theorem ownerRead_eq (interpretation : CoefficientMap model.target.field ℝ)
    (index : Fin owners.length) :
    model.ownerRead interpretation index =
      (model.owners.get index).1.read (interpretation.comap (model.ownerHom index)) := by
  unfold ownerRead; rfl

/-- Unfolds `ownerDomain`: it is the canonical owner model's domain at the interpretation
pulled back along `ownerHom index`. -/
theorem ownerDomain_eq (interpretation : CoefficientMap model.target.field ℝ)
    (index : Fin owners.length) :
    model.ownerDomain interpretation index =
      (model.owners.get index).1.domain (interpretation.comap (model.ownerHom index)) := by
  unfold ownerDomain; rfl

/-- Owner `index` reads each value as the target reader reads its image in the shared
context. -/
theorem ownerRead_apply (interpretation : CoefficientMap model.target.field ℝ)
    (index : Fin owners.length) (a : (owners[index]).Value) :
    model.ownerRead interpretation index a =
      model.target.read interpretation (shared.value index a) := by
  unfold ownerRead
  rw [Tower.Model.read_apply, CoefficientMap.comap_map, model.ownerHom_value,
    Tower.Model.read_apply]

/-- An owner's value is in the owner's domain exactly when its image in the shared
context is in the target's domain. -/
theorem ownerDomain_iff (interpretation : CoefficientMap model.target.field ℝ)
    (index : Fin owners.length) (a : (owners[index]).Value) :
    model.ownerDomain interpretation index a ↔
      model.target.domain interpretation (shared.value index a) := by
  unfold ownerDomain
  rw [Tower.Model.domain_iff, CoefficientMap.comap_domain, model.ownerHom_value,
    Tower.Model.domain_iff]

/-- Original arithmetic is preserved on the pulled-back domain, even though
native inclusions need not preserve unreduced syntax literally. -/
theorem owner_closed (interpretation : CoefficientMap model.target.field ℝ)
    (index : Fin owners.length) :
    Transport.Closed (model.ownerRead interpretation index)
      (model.ownerDomain interpretation index) :=
  (model.owners.get index).1.closed _

/-- Laws of one simultaneous ordinary interpretation, indexed by its actual
canonical owner models and finite inventories. -/
structure Realized (values : (index : Fin owners.length) → List (owners[index]).Value)
    (extra : List shared.input.context.Value)
    (interpretation : CoefficientMap model.target.field ℝ) : Prop where
  /-- Each owner's domain contains `0`, `1` and natural-number casts and is closed under
  `+`, `-` and `*`, and the owner's reader preserves `0`, `1`, the natural-number casts and
  `+`, `-` and `*` on that domain. -/
  ownerClosed : ∀ index, Transport.Closed (model.ownerRead interpretation index)
    (model.ownerDomain interpretation index)
  /-- Each requested operand of each owner is in that owner's domain and is read with its
  native sign. -/
  finite : ∀ index a, a ∈ values index →
    model.ownerDomain interpretation index a ∧
      (SignType.sign (model.ownerRead interpretation index a) : Int) = (owners[index]).sign a
  /-- Each extra shared-context value is in the target's domain and is read with its native
  sign. -/
  additional : ∀ a ∈ extra, model.target.domain interpretation a ∧
    (SignType.sign (model.target.read interpretation a) : Int) = shared.input.context.sign a
  /-- Shared-context values with equal interpretations in `K` are read as the same real
  number. -/
  coherent : ∀ a b, model.target.value a = model.target.value b →
    model.target.read interpretation a = model.target.read interpretation b
  /-- Every shared-context value with a prescribed real value from the base realization is
  in the target's domain and is read as that real value. -/
  real : ∀ a r, shared.input.context.origin.RealValue (shared.base_eq.symm ▸ following) a r →
    model.target.domain interpretation a ∧ model.target.read interpretation a = r
  /-- Every shared-context value whose interpretation in `K` equals that of a base value
  with a prescribed real value is in the target's domain and is read as that real value. -/
  representativeFixed : ∀ b r, BaseContext.PackedContext.Realization.RealValue following b r →
    ∀ a, model.target.value a = reference.value b →
      model.target.domain interpretation a ∧ model.target.read interpretation a = r
  /-- For each owner, every value with a prescribed real value from a realization of that
  owner's base is in the owner's domain and is read as that real value. -/
  ownerFixed : ∀ index (original : (owners[index]).origin.base.Realization) a r,
    (owners[index]).origin.RealValue original a r →
      model.ownerDomain interpretation index a ∧ model.ownerRead interpretation index a = r

/-- Simultaneously realize all finite original-owner requests in one ordinary
interpretation. Canonical owner models, arithmetic domains and sign agreement
come from the actual gather factory. No independent owner realization or
caller-supplied agreement is used. This is relative semantic specialization,
not the direct accepted finite-replay exporter contract. The laws hold at any
supplied interpretation of a canonical target that agrees on the owner
inventories and fixes the inherited coefficients, given the factory's owner
provider images. -/
theorem realized_of
    (canonicalTarget : shared.input.context.model? following reference = some model.target)
    (ownerImages : ∀ index (original : (owners[index]).origin.base.Realization) a r,
      (owners[index]).origin.RealValue original a r →
        ∃ b, following.RealValue b r ∧
          (model.owners.get index).1.value a = reference.value b)
    (values : (index : Fin owners.length) → List (owners[index]).Value)
    (extra : List shared.input.context.Value)
    (interpretation : CoefficientMap model.target.field ℝ)
    (finite : ∀ a ∈ shared.inventory values ++ extra, model.target.domain interpretation a ∧
      (SignType.sign (model.target.read interpretation a) : Int) = shared.input.context.sign a)
    (real : ∀ a r, shared.input.context.origin.RealValue (shared.base_eq.symm ▸ following) a r →
      model.target.domain interpretation a ∧ model.target.read interpretation a = r) :
    model.Realized values extra interpretation := by
  have fixed (b) (r) (inherited : BaseContext.PackedContext.Realization.RealValue following b r)
      (a) (same : model.target.value a = reference.value b) :
      model.target.domain interpretation a ∧ model.target.read interpretation a = r := by
    have canonical := canonicalTarget
    rw [Context.model?_origin] at canonical
    exact shared.input.context.origin.read_base shared.base_eq following reference model.target
      canonical interpretation real b r inherited a same
  refine {
    ownerClosed := model.owner_closed interpretation
    finite := ?_
    additional := ?_
    coherent := ?_
    real := real
    representativeFixed := fixed
    ownerFixed := ?_ }
  · intro index a member
    obtain ⟨domain, sign⟩ := finite _
      (List.mem_append_left _ (shared.mem_inventory values index a member))
    refine ⟨(model.ownerDomain_iff interpretation index a).mpr domain, ?_⟩
    rw [model.ownerRead_apply]
    exact sign.trans ((model.owners.get index).2.val.sign a)
  · intro a member
    exact finite a (List.mem_append_right _ member)
  · intro a b same
    rw [Tower.Model.read_apply, Tower.Model.read_apply, (model.target.toValue_equal _ _).mpr same]
  · intro index original a r inherited
    obtain ⟨b, realBase, same⟩ := ownerImages index original a r inherited
    have preserved := fixed b r realBase (shared.value index a) ((model.value index a).trans same)
    exact ⟨(model.ownerDomain_iff interpretation index a).mpr preserved.1,
      (model.ownerRead_apply interpretation index a).trans preserved.2⟩

/-- Under `canonicalTarget` and `ownerImages`, some `CoefficientMap` `interpretation`, defined on a
subring of the target field with values in `ℝ`, satisfies
`model.Realized values extra interpretation`. It is obtained from
`Context.realize` on `shared.inventory values ++ extra` and `realized_of`. -/
private theorem realizeWith
    (canonicalTarget : shared.input.context.model? following reference = some model.target)
    (ownerImages : ∀ index (original : (owners[index]).origin.base.Realization) a r,
      (owners[index]).origin.RealValue original a r →
        ∃ b, following.RealValue b r ∧
          (model.owners.get index).1.value a = reference.value b)
    (values : (index : Fin owners.length) → List (owners[index]).Value)
    (extra : List shared.input.context.Value := []) :
    ∃ interpretation : CoefficientMap model.target.field ℝ,
      model.Realized values extra interpretation := by
  obtain ⟨interpretation, finite, real⟩ :=
    shared.input.context.realize (shared.base_eq.symm ▸ following) model.target
      (shared.inventory values ++ extra)
  exact ⟨interpretation,
    model.realized_of canonicalTarget ownerImages values extra interpretation finite real⟩

/-- Simultaneously realize the ordered gather's actual finite owner requests. -/
theorem realize (model : Shared.Model shared following reference)
    (values : (index : Fin owners.length) → List (owners[index]).Value)
    (extra : List shared.input.context.Value := []) :
    ∃ interpretation : CoefficientMap model.target.field ℝ,
      model.Realized values extra interpretation := by
  refine model.realizeWith model.canonical ?_ values extra
  intro index original a r inherited
  have canonical := model.canonicalOwners index
  change (owners[index]).model? following reference = some (model.owners.get index).1 at canonical
  rw [Context.model?_origin] at canonical
  exact (owners[index]).origin.realValue_model original following reference
    (model.owners.get index).1 canonical a r inherited

/-- Any interpretation of the ordered gather's target that agrees with the
native signs on the owner inventories and `extra` and fixes the inherited real
coefficients satisfies every simultaneous owner law. -/
theorem realized (model : Shared.Model shared following reference)
    (values : (index : Fin owners.length) → List (owners[index]).Value)
    (extra : List shared.input.context.Value)
    (interpretation : CoefficientMap model.target.field ℝ)
    (finite : ∀ a ∈ shared.inventory values ++ extra, model.target.domain interpretation a ∧
      (SignType.sign (model.target.read interpretation a) : Int) = shared.input.context.sign a)
    (real : ∀ a r, shared.input.context.origin.RealValue (shared.base_eq.symm ▸ following) a r →
      model.target.domain interpretation a ∧ model.target.read interpretation a = r) :
    model.Realized values extra interpretation := by
  refine model.realized_of model.canonical ?_ values extra interpretation finite real
  intro index original a r inherited
  have canonical := model.canonicalOwners index
  change (owners[index]).model? following reference = some (model.owners.get index).1 at canonical
  rw [Context.model?_origin] at canonical
  exact (owners[index]).origin.realValue_model original following reference
    (model.owners.get index).1 canonical a r inherited

/-- Every interpretation of the canonical target that agrees with the native
signs on the owner inventories and any `extra` values, and fixes the inherited
real coefficients, satisfies every simultaneous owner law. -/
@[expose] def Lawful (values : (index : Fin owners.length) → List (owners[index]).Value) : Prop :=
  ∀ (extra : List shared.input.context.Value) (interpretation : CoefficientMap model.target.field ℝ),
    (∀ a ∈ shared.inventory values ++ extra, model.target.domain interpretation a ∧
      (SignType.sign (model.target.read interpretation a) : Int) = shared.input.context.sign a) →
    (∀ a r, shared.input.context.origin.RealValue (shared.base_eq.symm ▸ following) a r →
      model.target.domain interpretation a ∧ model.target.read interpretation a = r) →
    model.Realized values extra interpretation

/-- The ordered gather's canonical model is lawful. -/
theorem lawful (model : Shared.Model shared following reference)
    (values : (index : Fin owners.length) → List (owners[index]).Value) : model.Lawful values :=
  fun extra interpretation finite real => model.realized values extra interpretation finite real

end Shared.Model

/-- Simultaneous ordinary-reader laws for an actual shared context. Fields
retain the original owner maps and the prescribed provider values. -/
structure Shared.Realized (shared : Shared base owners) (following : base.Realization)
    (values : (index : Fin owners.length) → List (owners[index]).Value)
    (extra : List shared.input.context.Value)
    (read : shared.input.context.Value → ℝ) (domain : shared.input.context.Value → Prop) : Prop where
  /-- `domain` contains `0`, `1` and natural-number casts and is closed under `+`, `-` and
  `*`, and `read` preserves `0`, `1`, the natural-number casts and `+`, `-` and `*` on it. -/
  closed : Transport.Closed read domain
  /-- Pulled back along each owner's map into the shared context, `domain` contains `0`,
  `1` and the natural-number casts and is closed under `+`, `-` and `*`, and `read`
  preserves these constants and operations on it (`Transport.Closed`). -/
  ownerClosed : ∀ index, Transport.Closed (fun a => read (shared.value index a))
    (fun a => domain (shared.value index a))
  /-- The image of each requested operand of each owner is in `domain`, is read with the
  owner's native sign, and is read as `0` exactly when the operand is zero. -/
  finite : ∀ index a, a ∈ values index → domain (shared.value index a) ∧
    (SignType.sign (read (shared.value index a)) : Int) = (owners[index]).sign a ∧
    (read (shared.value index a) = 0 ↔ a = 0)
  /-- Each extra value is in `domain`, is read with its native sign, and is read as `0`
  exactly when it is zero. -/
  additional : ∀ a ∈ extra, domain a ∧ (SignType.sign (read a) : Int) = shared.input.context.sign a ∧
    (read a = 0 ↔ a = 0)
  /-- Shared-context values identified by the native equality test are read as the same real
  number. -/
  coherent : ∀ a b, shared.input.context.equal a b = true → read a = read b
  /-- Every shared-context value with a prescribed real value from the base realization is in
  `domain` and is read as that real value. -/
  real : ∀ a r, shared.input.context.origin.RealValue (shared.base_eq.symm ▸ following) a r →
    domain a ∧ read a = r
  /-- The image in the shared context of every base value with a prescribed real value under
  `following` is in `domain` and is read as that real value. -/
  baseFixed : ∀ b r, BaseContext.PackedContext.Realization.RealValue following b r →
    domain (shared.input.value b) ∧ read (shared.input.value b) = r
  /-- For each owner, the image of every value with a prescribed real value from a
  realization of that owner's base is in `domain` and is read as that real value. -/
  ownerFixed : ∀ index (original : (owners[index]).origin.base.Realization) a r,
    (owners[index]).origin.RealValue original a r →
      domain (shared.value index a) ∧ read (shared.value index a) = r

/-- Forget the symbolic reference while retaining the same simultaneous reader. -/
theorem Shared.Model.Realized.toShared [IsStrictOrderedRing K] [IsRealClosed K]
    {shared : Shared base owners} {following : base.Realization}
    {reference : Tower.Model (Context.ofBase base) K} {reader : OwnerReader registry K}
    {model : Shared.Model (reader := reader) shared following reference}
    {values : (index : Fin owners.length) → List (owners[index]).Value}
    {extra : List shared.input.context.Value}
    {interpretation : CoefficientMap model.target.field ℝ}
    (data : model.Realized values extra interpretation) :
    shared.Realized following values extra (model.target.read interpretation)
      (model.target.domain interpretation) := by
  refine
    { closed := model.target.closed interpretation, ownerClosed := ?_, finite := ?_,
      additional := ?_, coherent := ?_, real := data.real, baseFixed := ?_, ownerFixed := ?_ }
  · intro index
    have reads : model.ownerRead interpretation index =
        fun a => model.target.read interpretation (shared.value index a) :=
      funext (model.ownerRead_apply interpretation index)
    have domains : model.ownerDomain interpretation index =
        fun a => model.target.domain interpretation (shared.value index a) :=
      funext fun a => propext (model.ownerDomain_iff interpretation index a)
    rw [← reads, ← domains]
    exact data.ownerClosed index
  · intro index a member
    obtain ⟨domain, sign⟩ := data.finite index a member
    exact ⟨(model.ownerDomain_iff interpretation index a).mp domain,
      (model.ownerRead_apply interpretation index a) ▸ sign, by
        rw [← model.ownerRead_apply]
        exact Tower.Model.read_eq_zero_iff (model.owners.get index).1 _ a domain sign⟩
  · intro a member
    obtain ⟨domain, sign⟩ := data.additional a member
    exact ⟨domain, sign, Tower.Model.read_eq_zero_iff model.target interpretation a domain sign⟩
  · intro a b equal
    rw [model.target.equal_spec] at equal
    exact data.coherent a b (of_decide_eq_true equal)
  · intro b r inherited
    exact data.representativeFixed b r inherited (shared.input.value b) (model.input b)
  · intro index original a r inherited
    have preserved := data.ownerFixed index original a r inherited
    exact ⟨(model.ownerDomain_iff interpretation index a).mp preserved.1,
      (model.ownerRead_apply interpretation index a).symm.trans preserved.2⟩

private theorem Shared.Model.realized_values [IsStrictOrderedRing K] [IsRealClosed K]
    {shared : Shared base owners} {following : base.Realization}
    {reference : Tower.Model (Context.ofBase base) K} {reader : OwnerReader registry K}
    (model : Shared.Model (reader := reader) shared following reference)
    (values : (index : Fin owners.length) → List (owners[index]).Value)
    (extra : List shared.input.context.Value)
    (interpretation : CoefficientMap model.target.field ℝ)
    (data : model.Realized values extra interpretation) :
    ∃ read : shared.input.context.Value → ℝ, ∃ domain : shared.input.context.Value → Prop,
      shared.Realized following values extra read domain :=
  ⟨_, _, data.toShared⟩

/-- Realize an actual native gather without a supplied ambient model. Every
owner uses the same ordinary reader through its retained checked inclusion.
Arithmetic holds on the pulled-back domains; mathematical equality and all
requested signs are coherent across owners. -/
theorem Shared.realize_values (shared : Shared base owners) (following : base.Realization)
    (produced : Shared.gather? base owners = some shared)
    (values : (index : Fin owners.length) → List (owners[index]).Value)
    (extra : List shared.input.context.Value := []) :
    ∃ read : shared.input.context.Value → ℝ, ∃ domain : shared.input.context.Value → Prop,
      shared.Realized following values extra read domain := by
  classical
  let reference := following.reference
  let model := Shared.Model.ofGather following reference.model owners shared produced
  obtain ⟨interpretation, data⟩ := model.realize values extra
  exact model.realized_values values extra interpretation data

namespace Live

/-- Every requested value and polynomial coefficient, together with every
coefficient reached by the retained descriptor's actual finite replay. -/
@[expose] def Frame.inventory {owner : Context registry} (frame : Frame owner) : List owner.Value :=
  frame.values ++ frame.polynomials.flatMap Transport.Inventory.coefficients ++
    frame.descriptors.flatMap fun descriptor =>
      Transport.Inventory.descriptor descriptor.raw descriptor.evidence

/-- Enumerate original operands at the exact positions retained by gathering. -/
@[expose] def Request.inventory (request : Request registry) (index : Fin request.owners.length) :
    List (request.owners[index]).Value :=
  (request.frame ⟨index.val, by simpa only [Request.owners, List.length_map] using index.isLt⟩).inventory

/-- Operands and replay coefficients of every refreshed target-side frame.
Pass this inventory as `extra` or `fresh` when these replays will be exported. -/
@[expose] def Collection.inventory {request : Request registry} (collection : Collection base request) :
    List collection.shared.input.context.Value := collection.frames.flatMap Frame.inventory

/-- One ordinary reader simultaneously preserves the full finite operand and
replay inventories of an actual gathered collection. Domains and arithmetic
are pulled back through its original owner maps; caller provider coefficients
stay fixed. The symbolic reference is constructed internally. -/
theorem Collection.realize {request : Request registry} (collection : Collection base request)
    (following : base.Realization) (produced : request.gather? base = some collection)
    (extra : List collection.shared.input.context.Value := []) :
    ∃ read : collection.shared.input.context.Value → ℝ,
      ∃ domain : collection.shared.input.context.Value → Prop,
      collection.shared.Realized following request.inventory extra read domain :=
  collection.shared.realize_values following
    (Request.gather?_shared base request collection produced) request.inventory extra

/-- Every operand follows the actual predecessor inclusion into the returned
model. This law composes for any number of successful enlargements. -/
theorem Enlargement.model_previous_value [IsStrictOrderedRing K] [IsRealClosed K]
    {request : Request registry} {original : Collection base request}
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    (result : Enlargement original) (old : Shared.Model original.shared following reference)
    (ambient : Ambient (Hex.RationalFn K)) (produced : original.enlarge? = some result)
    (a : original.shared.input.context.Value) :
    (result.model old ambient produced).target.value (result.previous.value a) =
      Ambient.coefficientHom ambient (old.target.value a) := by
  obtain ⟨previous, aligned⟩ := result.model_previous old ambient produced
  rw [← aligned, previous.value, Tower.Model.liftInfinitesimal_value]

/-- A carried coefficient and the next canonical base constant have the same
semantic value in the actual returned model. This law composes predecessor
maps across successive enlargements. -/
theorem Enlargement.model_constant [IsStrictOrderedRing K] [IsRealClosed K]
    {request : Request registry} {original : Collection base request}
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    (result : Enlargement original) (old : Shared.Model original.shared following reference)
    (ambient : Ambient (Hex.RationalFn K)) (produced : original.enlarge? = some result)
    (b : (Context.ofBase base).Value) :
    (result.model old ambient produced).target.value
        (result.previous.value (original.shared.input.value b)) =
      (Tower.Model.next base reference ambient).value (Context.baseValue base.infinitesimal
        (RationalFn.C (Context.baseStored base b))) := by
  rw [result.model_previous_value old ambient produced, old.input]
  exact (Tower.Model.next_constant reference ambient b).symm

/-- One enlargement carries a prescribed coefficient and its canonical value
agreement to the next base. Repeating this step retains both hypotheses needed
by `ModelRealized.representativeFixed`. -/
theorem Enlargement.realValue_step [IsStrictOrderedRing K] [IsRealClosed K]
    {request : Request registry} {original : Collection base request}
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    (result : Enlargement original) (old : Shared.Model original.shared following reference)
    (ambient : Ambient (Hex.RationalFn K)) (produced : original.enlarge? = some result)
    (b : (Context.ofBase base).Value) (r : ℝ)
    (real : BaseContext.PackedContext.Realization.RealValue following b r)
    (a : original.shared.input.context.Value) (same : old.target.value a = reference.value b) :
    let next := Context.baseValue base.infinitesimal (RationalFn.C (Context.baseStored base b))
    BaseContext.PackedContext.Realization.RealValue following.infinitesimal next r ∧
      (result.model old ambient produced).target.value (result.previous.value a) =
        (Tower.Model.next base reference ambient).value next := by
  refine ⟨(BaseContext.PackedContext.Realization.realValue_infinitesimal following b r).mpr real, ?_⟩
  rw [result.model_previous_value old ambient produced, same]
  exact (Tower.Model.next_constant reference ambient b).symm

/-- Laws of one ordinary specialization after adding an infinitesimal.
The predecessor and original-owner inclusions are the actual returned maps. -/
structure Enlargement.Realized {request : Request registry} {original : Collection base request}
    (result : Enlargement original) (following : base.Realization)
    (values : List original.shared.input.context.Value)
    (fresh : List result.collection.shared.input.context.Value)
    (read : result.collection.shared.input.context.Value → ℝ)
    (domain : result.collection.shared.input.context.Value → Prop) : Prop
    extends toShared : result.collection.shared.Realized
      following.infinitesimal request.inventory fresh read domain where
  /-- Pulled back along the inclusion `result.previous` of the previous shared context,
  `domain` contains `0`, `1` and the natural-number casts and is closed under `+`, `-` and
  `*`, and `read` preserves these constants and operations on it (`Transport.Closed`). -/
  previousClosed : Transport.Closed (fun a => read (result.previous.value a))
    (fun a => domain (result.previous.value a))
  /-- The image of each listed previous value is in `domain`, is read with its sign in the
  previous context, and is read as `0` exactly when the value is zero. -/
  previous : ∀ a ∈ values, domain (result.previous.value a) ∧
    (SignType.sign (read (result.previous.value a)) : Int) = original.shared.input.context.sign a ∧
    (read (result.previous.value a) = 0 ↔ a = 0)
  /-- Each base value with a prescribed real value, included through the previous shared
  context, is in `domain` and is read as that real value. -/
  previousBaseFixed : ∀ b r, BaseContext.PackedContext.Realization.RealValue following b r →
    domain (result.previous.value (original.shared.input.value b)) ∧
    read (result.previous.value (original.shared.input.value b)) = r
  /-- The added infinitesimal parameter is in `domain`. -/
  parameter : domain result.parameter
  /-- The added infinitesimal parameter is read as a positive real number. -/
  positive : 0 < read result.parameter

/-- The canonical model additionally fixes every native representative of
an inherited provider coefficient, allowing successive enlargement factories. -/
structure Enlargement.ModelRealized [IsStrictOrderedRing K] [IsRealClosed K]
    {request : Request registry} {original : Collection base request}
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    {reader : OwnerReader registry K}
    (result : Enlargement original) (old : Shared.Model (reader := reader) original.shared following reference)
    (values : List original.shared.input.context.Value)
    (fresh : List result.collection.shared.input.context.Value)
    (read : result.collection.shared.input.context.Value → ℝ)
    (domain : result.collection.shared.input.context.Value → Prop)
    : Prop extends result.Realized following values fresh read domain where
  /-- Every previous shared-context value whose interpretation under `old` equals that of a
  base value with a prescribed real value is, after inclusion, in `domain` and is read
  as that real value. -/
  representativeFixed : ∀ b r, BaseContext.PackedContext.Realization.RealValue following b r →
    ∀ a, old.target.value a = reference.value b →
      domain (result.previous.value a) ∧ read (result.previous.value a) = r

/-- Interpret an actual predecessor inclusion with one supplied finite
specialization of the returned canonical model. Both owner readers use this
same arithmetic-domain and inherited-coefficient proof. -/
theorem Enlargement.realized [IsStrictOrderedRing K] [IsRealClosed K]
    {request : Request registry} {original : Collection base request}
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    {reader : OwnerReader registry K}
    (result : Enlargement original)
    (old : Shared.Model (reader := reader) original.shared following reference)
    (ambient : Ambient (Hex.RationalFn K))
    {nextReader : OwnerReader registry ambient.Carrier}
    (returned : Shared.Model (reader := nextReader) result.collection.shared
      following.infinitesimal (Tower.Model.next base reference ambient))
    (parameter : returned.target.value result.parameter = ambient.inclusion Hex.RationalFn.X)
    (previous : Inclusion.Model result.previous (old.target.liftInfinitesimal ambient))
    (aligned : previous.target = returned.target)
    (values : List original.shared.input.context.Value)
    (fresh : List result.collection.shared.input.context.Value)
    (interpretation : CoefficientMap returned.target.field ℝ)
    (data : returned.Realized request.inventory
      (values.map result.previous.value ++ result.parameter :: fresh) interpretation) :
    result.ModelRealized old values fresh (returned.target.read interpretation)
      (returned.target.domain interpretation) := by
  have parameterSign : result.collection.shared.input.context.sign result.parameter = 1 := by
    rw [returned.target.sign, parameter, ambient.inclusion_sign]
    simp [Hex.OrderedFn.Infinitesimal.X_pos]
  let lifted := old.target.liftInfinitesimal ambient
  have preserved (a : original.shared.input.context.Value) :
      returned.target.value (result.previous.value a) = lifted.value a := by
    rw [← aligned]
    exact previous.value a
  -- Use the aligned target directly so public reader domains have no field
  -- cast through the existential predecessor model's target.
  let embedding : lifted.field →+* returned.target.field :=
    Subfield.inclusion (by
      rintro a ⟨value, rfl⟩
      exact ⟨result.previous.value value, preserved value⟩)
  have embeddingValue (a : original.shared.input.context.Value) :
      embedding (lifted.toValue a) = returned.target.toValue (result.previous.value a) :=
    Subtype.ext (preserved a).symm
  let extra := values.map result.previous.value ++ result.parameter :: fresh
  have reads : lifted.read (interpretation.comap embedding) =
      fun a => returned.target.read interpretation (result.previous.value a) := by
    funext a
    rw [Tower.Model.read_apply, CoefficientMap.comap_map, embeddingValue, Tower.Model.read_apply]
  have domains : lifted.domain (interpretation.comap embedding) =
      fun a => returned.target.domain interpretation (result.previous.value a) := by
    funext a
    apply propext
    rw [Tower.Model.domain_iff, CoefficientMap.comap_domain, embeddingValue, Tower.Model.domain_iff]
  have carriedFixed : ∀ b r, BaseContext.PackedContext.Realization.RealValue following b r →
      ∀ a, old.target.value a = reference.value b →
        returned.target.domain interpretation (result.previous.value a) ∧
        returned.target.read interpretation (result.previous.value a) = r := by
    intro b r inherited a same
    let coefficient := Context.baseValue base.infinitesimal
      (RationalFn.C (Context.baseStored base b))
    have realCoefficient : BaseContext.PackedContext.Realization.RealValue
        following.infinitesimal coefficient r :=
      (BaseContext.PackedContext.Realization.realValue_infinitesimal following b r).mpr inherited
    apply data.representativeFixed coefficient r realCoefficient
    rw [preserved, Tower.Model.liftInfinitesimal_value, same]
    exact (Tower.Model.next_constant reference ambient b).symm
  refine
    {
      toRealized := {
        toShared := {
          closed := returned.target.closed interpretation
          ownerClosed := ?_
          finite := ?_
          additional := ?_
          coherent := ?_
          real := data.real
          baseFixed := ?_
          ownerFixed := ?_ }
        previousClosed := ?_
        previous := ?_
        previousBaseFixed := fun b r inherited => carriedFixed b r inherited _ (old.input b)
        parameter := ?_
        positive := ?_ }
      representativeFixed := carriedFixed }
  · intro index
    have ownerReads : returned.ownerRead interpretation index =
        fun a => returned.target.read interpretation (result.collection.shared.value index a) :=
      funext (returned.ownerRead_apply interpretation index)
    have ownerDomains : returned.ownerDomain interpretation index =
        fun a => returned.target.domain interpretation (result.collection.shared.value index a) :=
      funext fun a => propext (returned.ownerDomain_iff interpretation index a)
    rw [← ownerReads, ← ownerDomains]
    exact data.ownerClosed index
  · intro index a member
    obtain ⟨domain, sign⟩ := data.finite index a member
    exact ⟨(returned.ownerDomain_iff interpretation index a).mp domain,
      (returned.ownerRead_apply interpretation index a) ▸ sign, by
        rw [← returned.ownerRead_apply]
        exact Tower.Model.read_eq_zero_iff (returned.owners.get index).1 _ a domain sign⟩
  · intro a member
    obtain ⟨domain, sign⟩ := data.additional a
      (List.mem_append_right _ (List.mem_cons_of_mem _ member))
    exact ⟨domain, sign, Tower.Model.read_eq_zero_iff returned.target interpretation a domain sign⟩
  · intro a b equal
    rw [returned.target.equal_spec] at equal
    rw [Tower.Model.read_apply, Tower.Model.read_apply,
      (returned.target.toValue_equal a b).mpr (of_decide_eq_true equal)]
  · intro b r inherited
    exact data.representativeFixed b r inherited _ (returned.input b)
  · intro index original a r inherited
    have preserved := data.ownerFixed index original a r inherited
    exact ⟨(returned.ownerDomain_iff interpretation index a).mp preserved.1,
      (returned.ownerRead_apply interpretation index a).symm.trans preserved.2⟩
  · rw [← reads, ← domains]
    exact lifted.closed _
  · intro a member
    obtain ⟨domain, sign⟩ := data.additional _
      (List.mem_append_left _ (List.mem_map.mpr ⟨a, member, rfl⟩))
    have oldSign := sign.trans (previous.sign a)
    refine ⟨domain, oldSign, ?_⟩
    rw [← congrFun reads a]
    apply Tower.Model.read_eq_zero_iff lifted (interpretation.comap embedding) a
    · rw [congrFun domains a]
      exact domain
    · rw [congrFun reads a]
      exact oldSign
  · exact (data.additional result.parameter
      (List.mem_append_right _ (List.mem_cons_self ..))).1
  · have sign := (data.additional result.parameter
      (List.mem_append_right _ (List.mem_cons_self ..))).2
    rw [parameterSign] at sign
    have realSign : SignType.sign (returned.target.read interpretation result.parameter) = 1 := by
      cases value : SignType.sign (returned.target.read interpretation result.parameter) <;> simp_all
    exact sign_eq_one_iff.mp realSign

/-- Given a returned model sending `result.parameter` to `ambient.inclusion Hex.RationalFn.X`, an
aligned predecessor inclusion model, and an interpretation realizing `request.inventory` and
`values.map result.previous.value ++ result.parameter :: fresh`, some read function and domain
satisfy `result.ModelRealized`. This is the existential form of `Enlargement.realized`. -/
private theorem Enlargement.realizeWith [IsStrictOrderedRing K] [IsRealClosed K]
    {request : Request registry} {original : Collection base request}
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    {reader : OwnerReader registry K}
    (result : Enlargement original)
    (old : Shared.Model (reader := reader) original.shared following reference)
    (ambient : Ambient (Hex.RationalFn K))
    {nextReader : OwnerReader registry ambient.Carrier}
    (returned : Shared.Model (reader := nextReader) result.collection.shared
      following.infinitesimal (Tower.Model.next base reference ambient))
    (parameter : returned.target.value result.parameter = ambient.inclusion Hex.RationalFn.X)
    (previous : Inclusion.Model result.previous (old.target.liftInfinitesimal ambient))
    (aligned : previous.target = returned.target)
    (values : List original.shared.input.context.Value)
    (fresh : List result.collection.shared.input.context.Value)
    (interpretation : CoefficientMap returned.target.field ℝ)
    (data : returned.Realized request.inventory
      (values.map result.previous.value ++ result.parameter :: fresh) interpretation) :
    ∃ read : result.collection.shared.input.context.Value → ℝ,
      ∃ domain : result.collection.shared.input.context.Value → Prop,
      result.ModelRealized old values fresh read domain :=
  ⟨_, _, result.realized old ambient returned parameter previous aligned values fresh interpretation data⟩

/-- Specialize an actual enlargement at one ordinary interpretation for its
original owner inventories, requested old and fresh values and new parameter.
The old reader is the pullback through the returned predecessor inclusion.
The previous canonical model can come from gathering or any earlier enlargement.
The next infinitesimal ambient is constructed internally; this remains the
relative semantic route. -/
theorem Enlargement.realize_model [IsStrictOrderedRing K] [IsRealClosed K]
    {request : Request registry} {original : Collection base request}
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    (result : Enlargement original) (old : Shared.Model original.shared following reference)
    (produced : original.enlarge? = some result)
    (values : List original.shared.input.context.Value)
    (fresh : List result.collection.shared.input.context.Value := []) :
    ∃ read : result.collection.shared.input.context.Value → ℝ,
      ∃ domain : result.collection.shared.input.context.Value → Prop,
      result.ModelRealized old values fresh read domain := by
  classical
  let ambient := Ambient.ofField (Hex.RationalFn K)
  let returned := result.model old ambient produced
  obtain ⟨previous, aligned⟩ := result.model_previous old ambient produced
  obtain ⟨interpretation, data⟩ := returned.realize request.inventory
    (values.map result.previous.value ++ result.parameter :: fresh)
  exact result.realizeWith old ambient returned (result.model_parameter old ambient produced)
    previous aligned values fresh interpretation data

/-- Specialize an actual first enlargement without a caller-supplied model.
The canonical starting model is constructed from the actual gather and provider
history. Further enlargements use `realize_model` with their factory models. -/
theorem Enlargement.realize {request : Request registry} {original : Collection base request}
    (result : Enlargement original) (following : base.Realization)
    (gathered : request.gather? base = some original)
    (produced : original.enlarge? = some result)
    (values : List original.shared.input.context.Value)
    (fresh : List result.collection.shared.input.context.Value := []) :
    ∃ read : result.collection.shared.input.context.Value → ℝ,
      ∃ domain : result.collection.shared.input.context.Value → Prop,
      result.Realized following values fresh read domain := by
  classical
  let reference := following.reference
  let old := original.model following reference.model gathered
  obtain ⟨read, domain, data⟩ := result.realize_model old produced values fresh
  exact ⟨read, domain, data.toRealized⟩

end Live

end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.Inclusion.Model.fieldHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Inclusion.Model.fieldHom

/-- info: 'Hex.RealClosure.Tower.Inclusion.Model.read_comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Inclusion.Model.read_comap

/-- info: 'Hex.RealClosure.Tower.Shared.Model.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Shared.Model.realize

/-- info: 'Hex.RealClosure.Tower.Shared.realize_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Shared.realize_values

/-- info: 'Hex.RealClosure.Tower.Live.Collection.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Collection.realize

/-- info: 'Hex.RealClosure.Tower.Live.Enlargement.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Enlargement.realize

/-- info: 'Hex.RealClosure.Tower.Live.Enlargement.realize_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Enlargement.realize_model

/-- info: 'Hex.RealClosure.Tower.Inclusion.Model.domain_comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Inclusion.Model.domain_comap

/-- info: 'Hex.RealClosure.Tower.Model.next_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Model.next_constant

/-- info: 'Hex.RealClosure.Tower.Origin.read_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Origin.read_base

/-- info: 'Hex.RealClosure.Tower.Live.Enlargement.model_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Enlargement.model_constant

/-- info: 'Hex.RealClosure.Tower.BaseInclusion.realValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.BaseInclusion.realValue

/-- info: 'Hex.RealClosure.Tower.Origin.realValue_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Origin.realValue_model

/-- info: 'Hex.RealClosure.Tower.Suffix.realValue_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Suffix.realValue_owner

/-- info: 'Hex.RealClosure.Tower.Model.read_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Model.read_eq_zero_iff

/-- info: 'Hex.RealClosure.Tower.Live.Enlargement.model_previous_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Enlargement.model_previous_value

/-- info: 'Hex.RealClosure.Tower.Live.Enlargement.realValue_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Enlargement.realValue_step
