/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.ReplayRealization
public import HexRealClosureTheory.SharedRealization
public import HexRealClosureTheory.OwnerLevels
public import HexRealClosure.LiveFrame

/-!
Interleaved export of a live collection: every original owner's operands, root
descriptors and replays follow their retained checked inclusions into the one
shared target, where one ordinary reader realizes the target's own tower
coordinates, every submitted replay and packing record, the root law at every
carried selected-root generator, and every owner-side law of the shared gather
or enlargement at once.
-/

public section

open scoped Hex.OrderedFn.Infinitesimal

namespace Hex.RealClosure.Tower
open Hex.SignDet

variable {registry : BaseContext.Registry} {base : BaseContext.PackedContext registry}
variable {owners : List (Context registry)}
variable {K : Type} [Field K] [LinearOrder K] [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- `Sample.realizeReplay` at the canonical interpretation of a lawful shared
model, ordered or reconciled: one coefficient interpretation of the shared
target satisfies every simultaneous owner law of `Shared.Model.Realized`, reads
every stored parameter as positive, binds every selected level of the target's
suffix and every packing record at it, and realizes every submitted descriptor
and replay. -/
theorem Shared.Model.realizeReplay {shared : Shared base owners} {following : base.Realization}
    {reference : Tower.Model (Context.ofBase base) K} {reader : OwnerReader registry K}
    (model : Shared.Model (reader := reader) shared following reference)
    (values : (index : Fin owners.length) → List (owners[index]).Value)
    (lawful : model.Lawful values)
    (packings : shared.input.context.origin.Packings)
    (descriptors : List (Descriptor shared.input.context.Value Signature
      shared.input.context.sign shared.input.context.signature))
    (replays : List (Sample.Frozen shared.input.context))
    (extra : List shared.input.context.Value) :
    ∃ interpretation : CoefficientMap model.target.field ℝ,
      let target := shared.input.context
      let read := model.target.read interpretation
      let domain := model.target.domain interpretation
      let agree := Transport.Inventory.Agreement read domain target.sign
        (fun x : ℝ => (SignType.sign x : Int))
      model.Realized values extra interpretation ∧
      (∀ a, target.origin.Parameter (shared.base_eq.symm ▸ following) a →
        domain a ∧ 0 < read a) ∧
      target.origin.Bound read domain ∧ target.origin.Packed read domain packings ∧
      (∀ d ∈ descriptors, agree (Sample.descriptorInventory d) ∧
        Sample.DescriptorRealized d read) ∧
      ∀ replay ∈ replays, agree replay.inventory ∧ replay.Realized read := by
  obtain ⟨interpretation, agreed, real, parameters, levels, packed, described, frozen⟩ :=
    Sample.realizeModel shared.input.context (shared.base_eq.symm ▸ following) model.target
      packings descriptors replays (shared.inventory values ++ extra)
  exact ⟨interpretation, lawful extra interpretation
      (fun a inside => ⟨(agreed a inside).1, (agreed a inside).2.1⟩) real,
    parameters, levels, packed, described, frozen⟩

/-- Agreement with the native target signs on an owner's mapped values gives
agreement with that owner's own native signs for the pulled-back reader. -/
theorem Shared.Model.owner_agreement {shared : Shared base owners} {following : base.Realization}
    {reference : Tower.Model (Context.ofBase base) K} {reader : OwnerReader registry K}
    (model : Shared.Model (reader := reader) shared following reference)
    (interpretation : CoefficientMap model.target.field ℝ) (index : Fin owners.length)
    (values : List (owners[index]).Value)
    (agree : Transport.Inventory.Agreement (model.target.read interpretation)
      (model.target.domain interpretation) shared.input.context.sign
      (fun x : ℝ => (SignType.sign x : Int)) (values.map (shared.value index))) :
    Transport.Inventory.Agreement (fun a => model.target.read interpretation (shared.value index a))
      (fun a => model.target.domain interpretation (shared.value index a)) (owners[index]).sign
      (fun x : ℝ => (SignType.sign x : Int)) values := by
  intro a inside
  have entry := agree _ (List.mem_map.mpr ⟨a, inside, rfl⟩)
  have signed : (SignType.sign (model.target.read interpretation (shared.value index a)) : Int) =
      shared.input.context.sign (shared.value index a) := entry.2.1
  have same := model.value index a
  refine ⟨entry.1, ?_, ?_⟩
  · show (SignType.sign (model.target.read interpretation (shared.value index a)) : Int) = _
    rw [signed, model.target.sign, same, ← (model.owners.get index).1.sign]
  · show model.target.read interpretation (shared.value index a) = 0 ↔ a = 0
    rw [entry.2.2, ← model.target.zero_iff, same, (model.owners.get index).1.zero_iff]

/-- `v` minus a finite endpoint, if any. -/
@[expose] def endpointDifference {E : Type} [Sub E] (v : E) : Hex.Endpoint E → List E
  | .finite a => [v - a]
  | _ => []

/-- The target values read when checking that `v` is the root selected by `d`:
`v`, the head and query coefficients and finite endpoints, the head and every
query evaluated at `v`, and `v` minus each finite endpoint. -/
@[expose] def selectionValues {target : Context registry}
    (d : Descriptor target.Value Signature target.sign target.signature) (v : target.Value) :
    List target.Value :=
  v :: (levelValues d ++ ((d.raw.head :: d.raw.queries).map (·.eval v) ++
    (endpointDifference v d.raw.lower ++ endpointDifference v d.raw.upper)))

open HexPolyTheory.Interpret HexRealRootsTheory in
/-- A value interpreted as the selected root of a realized descriptor is read
as that root: agreement with the native signs on `selectionValues` carries the
defining equation, the strict endpoint inequalities and the derivative signs
from the interpretation to the reader. -/
theorem Model.read_root {target : Context registry} (model : Model target K)
    (interpretation : CoefficientMap model.field ℝ)
    (d : Descriptor target.Value Signature target.sign target.signature) (v : target.Value)
    (root : model.value v = d.root model.value model.zero_iff model.one model.add model.sub
      model.mul model.nat model.sign)
    (agree : Transport.Inventory.Agreement (model.read interpretation)
      (model.domain interpretation) target.sign (fun x : ℝ => (SignType.sign x : Int))
      (selectionValues d v))
    (realized : Sample.DescriptorRealized d (model.read interpretation)) :
    model.read interpretation v ∈ Transport.roots (model.read interpretation)
      d.raw.head d.raw.lower d.raw.upper d.raw.queries d.raw.signs := by
  have closed := model.closed interpretation
  have spec := d.root_spec model.value model.zero_iff model.one model.add model.sub model.mul
    model.nat model.sign
  rw [← root] at spec
  obtain ⟨rootIn, rootSigns⟩ := spec
  rw [Tarski.mem_rootsIn] at rootIn
  have level : ∀ a ∈ levelValues d, a ∈ selectionValues d v := fun a inside =>
    List.mem_cons_of_mem _ (List.mem_append_left _ inside)
  have hv : model.domain interpretation v := (agree v (List.mem_cons_self ..)).1
  have evalAt : ∀ q ∈ d.raw.head :: d.raw.queries,
      (interpret (fun x : ℝ => x) (fun _ => Iff.rfl)
          (Transport.polynomial (model.read interpretation) q)).eval (model.read interpretation v) =
        model.read interpretation (q.eval v) ∧
      (SignType.sign (model.read interpretation (q.eval v)) : Int) =
        SignType.sign ((interpret model.value model.zero_iff q).eval (model.value v)) ∧
      (model.read interpretation (q.eval v) = 0 ↔
        (interpret model.value model.zero_iff q).eval (model.value v) = 0) := by
    intro q member
    have coefficients : ∀ i < q.size, model.domain interpretation (q.coeff i) := by
      intro i hi
      have stored : q.coeff i ∈ Transport.Inventory.coefficients q :=
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      apply (agree _ (level _ _)).1
      rcases List.mem_cons.mp member with same | query
      · subst same
        exact List.mem_append_left _ stored
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨q, query, stored⟩)))
    have evaluation := Transport.Evaluation.of_closed _ _ closed q v hv coefficients
    have readEval := Transport.Ring.polynomial_eval (model.read interpretation) closed.read_zero
      q v evaluation.products evaluation.sums
    have valueEval := eval_interpret model.value model.zero_iff model.add model.mul q v
    have entry := agree (q.eval v) (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map.mpr ⟨q, member, rfl⟩))))
    have signEntry : (SignType.sign (model.read interpretation (q.eval v)) : Int) =
        target.sign (q.eval v) := entry.2.1
    refine ⟨?_, ?_, ?_⟩
    · exact (eval_interpret (fun x : ℝ => x) (fun _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (Transport.polynomial (model.read interpretation) q) (model.read interpretation v)).trans
        readEval.symm
    · rw [signEntry, model.sign, valueEval]
    · rw [entry.2.2, valueEval, model.zero_iff]
  have gap : ∀ a, model.domain interpretation a → v - a ∈ selectionValues d v →
      (SignType.sign (model.read interpretation v - model.read interpretation a) : Int) =
        SignType.sign (model.value v - model.value a) := by
    intro a ha inside
    have entry : (SignType.sign (model.read interpretation (v - a)) : Int) =
        target.sign (v - a) := (agree (v - a) inside).2.1
    rw [← closed.read_sub v a hv ha, entry, model.sign, model.sub]
  rw [Transport.mem_roots]
  refine ⟨?_, ?_⟩
  · have nonzero : interpret (fun x : ℝ => x) (fun _ => Iff.rfl)
        (Transport.polynomial (model.read interpretation) d.raw.head) ≠ 0 := by
      obtain ⟨x, member, -⟩ := realized
      exact Polynomial.ne_zero_of_mem_roots
        ((Tarski.mem_rootsIn _ _ _ _).mp ((Transport.mem_roots _ _ _ _ _ _ _).mp member).1).1
    rw [Tarski.mem_rootsIn_iff _ nonzero]
    obtain ⟨evaluated, -, zero⟩ := evalAt d.raw.head (List.mem_cons_self ..)
    refine ⟨evaluated.trans (zero.mpr (Polynomial.isRoot_of_mem_roots rootIn.1)), ?_⟩
    obtain ⟨lowerK, upperK⟩ := (Tarski.inInterval_iff _ _ _).mp rootIn.2
    refine (Tarski.inInterval_iff _ _ _).mpr ⟨?_, ?_⟩
    · revert lowerK
      cases lower : d.raw.lower with
      | negInf => intro; trivial
      | posInf => intro impossible; exact impossible
      | finite a =>
        intro below
        change model.value a < model.value v at below
        change model.read interpretation a < model.read interpretation v
        have ha : model.domain interpretation a := (agree a (level a (by
          simp [levelValues, Transport.rootValues, Transport.endpointValue, lower]))).1
        have signed := gap a ha (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ (by
            simp [endpointDifference, lower])))))
        rw [sign_pos (sub_pos.mpr below)] at signed
        have positive : SignType.sign
            (model.read interpretation v - model.read interpretation a) = 1 := by
          cases value : SignType.sign
            (model.read interpretation v - model.read interpretation a) <;> simp_all
        exact sub_pos.mp (sign_eq_one_iff.mp positive)
    · revert upperK
      cases upper : d.raw.upper with
      | posInf => intro; trivial
      | negInf => intro impossible; exact impossible
      | finite b =>
        intro above
        change model.value v < model.value b at above
        change model.read interpretation v < model.read interpretation b
        have hb : model.domain interpretation b := (agree b (level b (by
          simp [levelValues, Transport.rootValues, Transport.endpointValue, upper]))).1
        have signed := gap b hb (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ (by
            simp [endpointDifference, upper])))))
        rw [sign_neg (sub_neg.mpr above)] at signed
        have negative : SignType.sign
            (model.read interpretation v - model.read interpretation b) = -1 := by
          cases value : SignType.sign
            (model.read interpretation v - model.read interpretation b) <;> simp_all
        exact sub_neg.mp (sign_eq_neg_one_iff.mp negative)
  · rw [← rootSigns]
    unfold signsAt
    rw [List.map_map]
    apply List.map_congr_left
    intro q member
    obtain ⟨evaluated, signed, -⟩ := evalAt q (List.mem_cons_of_mem _ member)
    simp only [Function.comp_apply]
    rw [evaluated]
    exact signed

namespace Live

variable {request : Request registry}

/-- Per-request laws of one reader on a live collection's target. At every
original request position the reader agrees with the native target signs and
zero tests on the owner's mapped values and polynomial coefficients; the
refreshed descriptors keep the original raw descriptors mapped through the
owner's inclusion, and are realized; and every original descriptor is realized
by the same reader pulled back through its owner's inclusion. -/
@[expose] def Collection.Exported (collection : Collection base request)
    (read : collection.shared.input.context.Value → ℝ)
    (domain : collection.shared.input.context.Value → Prop) : Prop :=
  ∀ index : Fin request.length,
    let target := collection.shared.input.context
    let inclusion := collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩
    let agree := Transport.Inventory.Agreement read domain target.sign
      (fun x : ℝ => (SignType.sign x : Int))
    agree ((request.frame index).values.map inclusion.value) ∧
    agree (((request.frame index).polynomials.map inclusion.polynomial).flatMap
      Transport.Inventory.coefficients) ∧
    (collection.frame index).descriptors.map (·.raw) =
      (request.frame index).descriptors.map
        ((request.owners[index.val]'(by simp [Request.owners])).mapDescriptor target
          inclusion.value) ∧
    (∀ d ∈ (collection.frame index).descriptors,
      agree (Sample.descriptorInventory d) ∧ Sample.DescriptorRealized d read) ∧
    ∀ d ∈ (request.frame index).descriptors,
      Sample.DescriptorRealized d (fun a => read (inclusion.value a))

/-- Simultaneous owner laws whose target-side inventory covers the
collection's refreshed frames give every per-request law. -/
theorem Collection.exported (collection : Collection base request)
    {following : base.Realization} {extra : List collection.shared.input.context.Value}
    {read : collection.shared.input.context.Value → ℝ}
    {domain : collection.shared.input.context.Value → Prop}
    (realized : collection.shared.Realized following request.inventory extra read domain)
    (covered : ∀ a ∈ collection.inventory, a ∈ extra) :
    collection.Exported read domain := by
  intro index
  have member : collection.frame index ∈ collection.frames :=
    List.mem_of_getElem? (collection.frame_eq index)
  have agreement : Transport.Inventory.Agreement read domain collection.shared.input.context.sign
      (fun x : ℝ => (SignType.sign x : Int)) (collection.frame index).inventory :=
    fun a inside => realized.additional a (covered a (List.mem_flatMap.mpr ⟨_, member, inside⟩))
  refine ⟨?_, ?_, collection.frame_descriptors index, fun d inside => ?_, fun d inside => ?_⟩
  · rw [← collection.frame_values index]
    exact agreement.mono fun a inside => List.mem_append_left _ (List.mem_append_left _ inside)
  · rw [← collection.frame_polynomials index]
    exact agreement.mono fun a inside => List.mem_append_left _ (List.mem_append_right _ inside)
  · have described : Transport.Inventory.Agreement read domain
        collection.shared.input.context.sign (fun x : ℝ => (SignType.sign x : Int))
        (Sample.descriptorInventory d) := agreement.mono fun a mem =>
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, inside, List.mem_append_right _ mem⟩)
    exact ⟨described, Sample.descriptor_realized d realized.closed described⟩
  · let owner : Fin request.owners.length := ⟨index.val, by simp [Request.owners]⟩
    have owned : Transport.Inventory.Agreement (fun a => read (collection.shared.value owner a))
        (fun a => domain (collection.shared.value owner a)) (request.owners[owner]).sign
        (fun x : ℝ => (SignType.sign x : Int)) (Sample.descriptorInventory d) := fun a mem =>
      realized.finite owner a
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, inside, List.mem_append_right _ mem⟩))
    exact Sample.descriptor_realized d (realized.ownerClosed owner) owned

/-- For each pair of adjacent refreshed frames shaped like a selected root's
request, one descriptor followed by one value, the `selectionValues` of that
descriptor at that value. -/
@[expose] def Collection.selections (collection : Collection base request) :
    List collection.shared.input.context.Value :=
  (collection.frames.zip collection.frames.tail).flatMap fun pair =>
    match pair.1.descriptors, pair.2.values with
    | [d], [v] => selectionValues d v
    | _, _ => []

/-- Every target value whose native sign the exporter's reader agrees with:
the refreshed frames' operands, coefficients and replays, and the selected-root
checks of `selections`. -/
@[expose] def Collection.carried (collection : Collection base request) :
    List collection.shared.input.context.Value :=
  collection.inventory ++ collection.selections

/-- The root law at every carried generator: for a selected root inside the
request, the reader reads its carried child value as a root of the refreshed
predecessor descriptor, with that descriptor's Thom signs. -/
@[expose] def Collection.Selected (collection : Collection base request)
    (read : collection.shared.input.context.Value → ℝ) : Prop :=
  ∀ {parent : Context registry} (root : Root parent)
    (descriptor : Descriptor parent.Value Signature parent.sign parent.signature),
    root.selection = .selected descriptor →
    ∀ {pre post : Request registry}, request = pre ++ rootRequest root ++ post →
    ∃ (predecessor child : Frame collection.shared.input.context)
      (fresh : Descriptor collection.shared.input.context.Value Signature
        collection.shared.input.context.sign collection.shared.input.context.signature)
      (value : collection.shared.input.context.Value),
      collection.frames[pre.length]? = some predecessor ∧
      collection.frames[pre.length + 1]? = some child ∧
      predecessor.descriptors = [fresh] ∧ child.values = [value] ∧
      read value ∈ Transport.roots read fresh.raw.head fresh.raw.lower fresh.raw.upper
        fresh.raw.queries fresh.raw.signs

/-- Agreement with the native target signs on `carried` at an interpretation of
any canonical shared model gives the root law at every carried generator. -/
theorem Collection.selected (collection : Collection base request)
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    {reader : OwnerReader registry K}
    (model : Shared.Model (reader := reader) collection.shared following reference)
    (interpretation : CoefficientMap model.target.field ℝ)
    (agree : Transport.Inventory.Agreement (model.target.read interpretation)
      (model.target.domain interpretation) collection.shared.input.context.sign
      (fun x : ℝ => (SignType.sign x : Int)) collection.carried) :
    collection.Selected (model.target.read interpretation) := by
  intro parent root descriptor selected pre post split
  obtain ⟨parentModel, predecessor, child, fresh, value, first, second, only, values, meaning, -⟩ :=
    Collection.root_agreement root descriptor selected collection split model
  refine ⟨predecessor, child, fresh, value, first, second, only, values, ?_⟩
  have pair : (predecessor, child) ∈ collection.frames.zip collection.frames.tail := by
    apply List.mem_of_getElem? (i := pre.length)
    rw [List.getElem?_zip_eq_some]
    exact ⟨first, by rw [List.getElem?_tail]; exact second⟩
  have freshMember : fresh ∈ predecessor.descriptors := by
    rw [only]; exact List.mem_singleton_self _
  have predecessorMember : predecessor ∈ collection.frames := List.mem_of_getElem? first
  have described : Transport.Inventory.Agreement (model.target.read interpretation)
      (model.target.domain interpretation) collection.shared.input.context.sign
      (fun x : ℝ => (SignType.sign x : Int)) (Sample.descriptorInventory fresh) :=
    agree.mono fun a inside => List.mem_append_left _ (List.mem_flatMap.mpr ⟨predecessor,
      predecessorMember, List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨fresh, freshMember, List.mem_append_right _ inside⟩)⟩)
  exact Model.read_root model.target interpretation fresh value meaning
    (agree.mono fun a inside => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, pair, by
      simp only [only, values]
      exact inside⟩))
    (Sample.descriptor_realized fresh (model.target.closed interpretation) described)

/-- Obligations reached in one original owner: its sample guards and
selected-sign replays, and packing records at the levels of its own stored
suffix. -/
structure Reached (owner : Context registry) where
  sample : Sample.Obligations owner := {}
  packings : owner.origin.Packings := Origin.Packings.none owner.origin

/-- Obligations reached in each original owner, at its request position. -/
abbrev Request.Obligations (request : Request registry) : Type :=
  (index : Fin request.length) → Reached (request.owners[index.val]'(by simp [Request.owners]))

/-- Every owner guard, every coefficient reached by the owners' replays, and
every value read by the level and packing laws of each owner's stored suffix,
mapped into the target through each owner's retained inclusion. -/
@[expose] def Collection.owned (collection : Collection base request)
    (obligations : request.Obligations) : List collection.shared.input.context.Value :=
  (List.finRange request.length).flatMap fun index =>
    ((obligations index).sample.inventory ++
        (request.owners[index.val]'(by simp [Request.owners])).origin.levels
          (obligations index).packings).map
      (collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩).value

/-- Pulled back through each owner's retained inclusion, the reader agrees with
that owner's native signs and zero tests on its guards and on the reached
inventory of each of its replays, and realizes every replay; and it binds every
selected level of the owner's stored suffix and every packing record at it:
each level's generator is read as a root of that level's descriptor
(`Origin.Bound`, `Origin.Packed`). -/
@[expose] def Collection.OwnerRealized (collection : Collection base request)
    (obligations : request.Obligations) (read : collection.shared.input.context.Value → ℝ)
    (domain : collection.shared.input.context.Value → Prop) : Prop :=
  ∀ index : Fin request.length,
    let inclusion := collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩
    let origin := (request.owners[index.val]'(by simp [Request.owners])).origin
    (obligations index).sample.Satisfied (fun a => read (inclusion.value a))
        (fun a => domain (inclusion.value a)) ∧
      origin.Bound (fun a => read (inclusion.value a)) (fun a => domain (inclusion.value a)) ∧
      origin.Packed (fun a => read (inclusion.value a)) (fun a => domain (inclusion.value a))
        (obligations index).packings

/-- Agreement with the native target signs on `owned` at an interpretation of
any canonical shared model satisfies every owner's obligations. -/
theorem Collection.ownerRealized (collection : Collection base request)
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    {reader : OwnerReader registry K}
    (model : Shared.Model (reader := reader) collection.shared following reference)
    (interpretation : CoefficientMap model.target.field ℝ) (obligations : request.Obligations)
    (agree : Transport.Inventory.Agreement (model.target.read interpretation)
      (model.target.domain interpretation) collection.shared.input.context.sign
      (fun x : ℝ => (SignType.sign x : Int)) (collection.owned obligations)) :
    collection.OwnerRealized obligations (model.target.read interpretation)
      (model.target.domain interpretation) := by
  intro index
  let owner : Fin request.owners.length := ⟨index.val, by simp [Request.owners]⟩
  have closed : Transport.Closed
      (fun a => model.target.read interpretation (collection.shared.value owner a))
      (fun a => model.target.domain interpretation (collection.shared.value owner a)) := by
    have reads : model.ownerRead interpretation owner =
        fun a => model.target.read interpretation (collection.shared.value owner a) :=
      funext (model.ownerRead_apply interpretation owner)
    have domains : model.ownerDomain interpretation owner =
        fun a => model.target.domain interpretation (collection.shared.value owner a) :=
      funext fun a => propext (model.ownerDomain_iff interpretation owner a)
    rw [← reads, ← domains]
    exact model.owner_closed interpretation owner
  have owned := model.owner_agreement interpretation owner
    ((obligations index).sample.inventory ++
      (request.owners[owner]).origin.levels (obligations index).packings)
    (agree.mono fun a inside => List.mem_flatMap.mpr ⟨index, List.mem_finRange index, inside⟩)
  have reads : model.ownerRead interpretation owner =
      fun a => model.target.read interpretation (collection.shared.value owner a) :=
    funext (model.ownerRead_apply interpretation owner)
  have domains : model.ownerDomain interpretation owner =
      fun a => model.target.domain interpretation (collection.shared.value owner a) :=
    funext fun a => propext (model.ownerDomain_iff interpretation owner a)
  have levels := owned.mono fun _ inside => List.mem_append_right _ inside
  rw [← reads, ← domains, model.ownerRead_eq, model.ownerDomain_eq] at levels
  have bound := reader.levels_packed (request.owners[owner]).origin (model.owners.get owner).1
    (model.canonicalOwners owner) (obligations index).packings _ levels
  rw [← model.ownerRead_eq, ← model.ownerDomain_eq, reads, domains] at bound
  exact ⟨(obligations index).sample.satisfied closed
    (owned.mono fun _ inside => List.mem_append_left _ inside), bound⟩

/-- Interleaved export of an actual live collection at a lawful canonical model
of its shared target, ordered or reconciled. One ordinary reader on the shared
target satisfies every simultaneous owner law (`Shared.Realized`: arithmetic on
every owner's pulled-back domain, the native owner signs and zero tests on
every owner's operands, polynomial coefficients and descriptor replays, fixed
provider coefficients for the target and every owner, and coherence), reads
every stored parameter as positive, binds every selected level of the target's
suffix and every packing record at it, and realizes every refreshed and every
original descriptor. It reads the carried generator of every selected root in
the request as a root of its refreshed descriptor, and realizes every submitted
target-side replay and, through each owner's retained inclusion, every owner's
replay. The replays and the target's packing records are submitted by the
caller; this theorem realizes whatever finite family it receives. -/
theorem Collection.realizeReplayWith (collection : Collection base request)
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    {reader : OwnerReader registry K}
    (model : Shared.Model (reader := reader) collection.shared following reference)
    (lawful : model.Lawful request.inventory)
    (packings : collection.shared.input.context.origin.Packings)
    (replays : List (Sample.Frozen collection.shared.input.context))
    (obligations : request.Obligations) (values : List collection.shared.input.context.Value) :
    ∃ read : collection.shared.input.context.Value → ℝ,
      ∃ domain : collection.shared.input.context.Value → Prop,
      let target := collection.shared.input.context
      let agree := Transport.Inventory.Agreement read domain target.sign
        (fun x : ℝ => (SignType.sign x : Int))
      collection.shared.Realized following request.inventory
        (values ++ (collection.carried ++ collection.owned obligations)) read domain ∧
      (∀ a, target.origin.Parameter (collection.shared.base_eq.symm ▸ following) a →
        domain a ∧ 0 < read a) ∧
      target.origin.Bound read domain ∧ target.origin.Packed read domain packings ∧
      collection.Exported read domain ∧ collection.Selected read ∧
      collection.OwnerRealized obligations read domain ∧
      ∀ replay ∈ replays, agree replay.inventory ∧ replay.Realized read := by
  obtain ⟨interpretation, data, parameters, levels, packed, -, frozen⟩ :=
    model.realizeReplay request.inventory lawful packings [] replays
      (values ++ (collection.carried ++ collection.owned obligations))
  have realized := data.toShared
  exact ⟨_, _, realized, parameters, levels, packed,
    collection.exported realized fun a inside => List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_left _ inside)),
    collection.selected model interpretation fun a inside =>
      realized.additional a (List.mem_append_right _ (List.mem_append_left _ inside)),
    collection.ownerRealized model interpretation obligations fun a inside =>
      realized.additional a (List.mem_append_right _ (List.mem_append_right _ inside)),
    frozen⟩

/-- `Collection.realizeReplayWith` for an actual ordered gather, with its
canonical model constructed from the gather and the caller's provider history. -/
theorem Collection.realizeReplay (collection : Collection base request)
    (following : base.Realization) (produced : request.gather? base = some collection)
    (packings : collection.shared.input.context.origin.Packings)
    (replays : List (Sample.Frozen collection.shared.input.context))
    (obligations : request.Obligations) (values : List collection.shared.input.context.Value) :
    ∃ read : collection.shared.input.context.Value → ℝ,
      ∃ domain : collection.shared.input.context.Value → Prop,
      let target := collection.shared.input.context
      let agree := Transport.Inventory.Agreement read domain target.sign
        (fun x : ℝ => (SignType.sign x : Int))
      collection.shared.Realized following request.inventory
        (values ++ (collection.carried ++ collection.owned obligations)) read domain ∧
      (∀ a, target.origin.Parameter (collection.shared.base_eq.symm ▸ following) a →
        domain a ∧ 0 < read a) ∧
      target.origin.Bound read domain ∧ target.origin.Packed read domain packings ∧
      collection.Exported read domain ∧ collection.Selected read ∧
      collection.OwnerRealized obligations read domain ∧
      ∀ replay ∈ replays, agree replay.inventory ∧ replay.Realized read := by
  classical
  let model := collection.model following following.reference.model produced
  exact collection.realizeReplayWith model (model.lawful request.inventory) packings replays
    obligations values

/-- Interleaved export after an enlargement, at a lawful canonical model
`returned` of the enlarged target whose parameter is the ambient infinitesimal
and whose predecessor inclusion interprets the lift of the predecessor model
`old`; both may be ordered or reconciled. The one reader of
`Collection.realizeReplayWith` on the enlarged target additionally satisfies
every law of `Enlargement.ModelRealized`: it pulls back through the returned
predecessor inclusion to an arithmetic reader agreeing with the previous
target's native signs and zero tests on `values`, fixes the previous
representatives of every provider coefficient, and reads the returned
parameter handle as positive. -/
theorem Enlargement.realizeReplayWith {original : Collection base request}
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    {reader : OwnerReader registry K} (result : Enlargement original)
    (old : Shared.Model (reader := reader) original.shared following reference)
    (ambient : Ambient (Hex.RationalFn K))
    {nextReader : OwnerReader registry ambient.Carrier}
    (returned : Shared.Model (reader := nextReader) result.collection.shared
      following.infinitesimal (Tower.Model.next base reference ambient))
    (parameter : returned.target.value result.parameter = ambient.inclusion Hex.RationalFn.X)
    (previous : Inclusion.Model result.previous (old.target.liftInfinitesimal ambient))
    (aligned : previous.target = returned.target) (lawful : returned.Lawful request.inventory)
    (packings : result.collection.shared.input.context.origin.Packings)
    (replays : List (Sample.Frozen result.collection.shared.input.context))
    (obligations : request.Obligations) (values : List original.shared.input.context.Value)
    (fresh : List result.collection.shared.input.context.Value) :
    ∃ read : result.collection.shared.input.context.Value → ℝ,
      ∃ domain : result.collection.shared.input.context.Value → Prop,
      let target := result.collection.shared.input.context
      let agree := Transport.Inventory.Agreement read domain target.sign
        (fun x : ℝ => (SignType.sign x : Int))
      result.ModelRealized old values
        (fresh ++ (result.collection.carried ++ result.collection.owned obligations)) read domain ∧
      (∀ a, target.origin.Parameter
          (result.collection.shared.base_eq.symm ▸ following.infinitesimal) a →
        domain a ∧ 0 < read a) ∧
      target.origin.Bound read domain ∧ target.origin.Packed read domain packings ∧
      result.collection.Exported read domain ∧ result.collection.Selected read ∧
      result.collection.OwnerRealized obligations read domain ∧
      ∀ replay ∈ replays, agree replay.inventory ∧ replay.Realized read := by
  let extra := fresh ++ (result.collection.carried ++ result.collection.owned obligations)
  obtain ⟨interpretation, data, parameters, levels, packed, -, frozen⟩ :=
    returned.realizeReplay request.inventory lawful packings [] replays
      (values.map result.previous.value ++ result.parameter :: extra)
  have realized := result.realized old ambient returned parameter previous aligned values extra
    interpretation data
  exact ⟨_, _, realized, parameters, levels, packed,
    result.collection.exported realized.toShared fun a inside => List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_left _ inside)),
    result.collection.selected returned interpretation fun a inside =>
      realized.toShared.additional a (List.mem_append_right _ (List.mem_append_left _ inside)),
    result.collection.ownerRealized returned interpretation obligations fun a inside =>
      realized.toShared.additional a (List.mem_append_right _ (List.mem_append_right _ inside)),
    frozen⟩

/-- `Enlargement.realizeReplayWith` from an ordered canonical predecessor model
`old`, which may come from a gather or from any earlier enlargement. -/
theorem Enlargement.realizeReplay_model {original : Collection base request}
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    (result : Enlargement original) (old : Shared.Model original.shared following reference)
    (produced : original.enlarge? = some result)
    (packings : result.collection.shared.input.context.origin.Packings)
    (replays : List (Sample.Frozen result.collection.shared.input.context))
    (obligations : request.Obligations) (values : List original.shared.input.context.Value)
    (fresh : List result.collection.shared.input.context.Value) :
    ∃ read : result.collection.shared.input.context.Value → ℝ,
      ∃ domain : result.collection.shared.input.context.Value → Prop,
      let target := result.collection.shared.input.context
      let agree := Transport.Inventory.Agreement read domain target.sign
        (fun x : ℝ => (SignType.sign x : Int))
      result.ModelRealized old values
        (fresh ++ (result.collection.carried ++ result.collection.owned obligations)) read domain ∧
      (∀ a, target.origin.Parameter
          (result.collection.shared.base_eq.symm ▸ following.infinitesimal) a →
        domain a ∧ 0 < read a) ∧
      target.origin.Bound read domain ∧ target.origin.Packed read domain packings ∧
      result.collection.Exported read domain ∧ result.collection.Selected read ∧
      result.collection.OwnerRealized obligations read domain ∧
      ∀ replay ∈ replays, agree replay.inventory ∧ replay.Realized read := by
  classical
  let ambient := Ambient.ofField (Hex.RationalFn K)
  let returned := result.model old ambient produced
  obtain ⟨previous, aligned⟩ := result.model_previous old ambient produced
  exact result.realizeReplayWith old ambient returned (result.model_parameter old ambient produced)
    previous aligned (returned.lawful request.inventory) packings replays obligations values fresh

/-- `Enlargement.realizeReplay_model` for a first enlargement of an actual
ordered gather, with the canonical predecessor model constructed from the
gather and the caller's provider history. -/
theorem Enlargement.realizeReplay {original : Collection base request}
    (result : Enlargement original) (following : base.Realization)
    (gathered : request.gather? base = some original)
    (produced : original.enlarge? = some result)
    (packings : result.collection.shared.input.context.origin.Packings)
    (replays : List (Sample.Frozen result.collection.shared.input.context))
    (obligations : request.Obligations) (values : List original.shared.input.context.Value)
    (fresh : List result.collection.shared.input.context.Value) :
    ∃ read : result.collection.shared.input.context.Value → ℝ,
      ∃ domain : result.collection.shared.input.context.Value → Prop,
      let target := result.collection.shared.input.context
      let agree := Transport.Inventory.Agreement read domain target.sign
        (fun x : ℝ => (SignType.sign x : Int))
      result.Realized following values
        (fresh ++ (result.collection.carried ++ result.collection.owned obligations)) read domain ∧
      (∀ a, target.origin.Parameter
          (result.collection.shared.base_eq.symm ▸ following.infinitesimal) a →
        domain a ∧ 0 < read a) ∧
      target.origin.Bound read domain ∧ target.origin.Packed read domain packings ∧
      result.collection.Exported read domain ∧ result.collection.Selected read ∧
      result.collection.OwnerRealized obligations read domain ∧
      ∀ replay ∈ replays, agree replay.inventory ∧ replay.Realized read := by
  classical
  let old := original.model following following.reference.model gathered
  obtain ⟨read, domain, realized, rest⟩ :=
    result.realizeReplay_model old produced packings replays obligations values fresh
  exact ⟨read, domain, realized.toRealized, rest⟩

end Live
end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.Shared.Model.realizeReplay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Shared.Model.realizeReplay

/-- info: 'Hex.RealClosure.Tower.Live.Collection.realizeReplay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Collection.realizeReplay

/-- info: 'Hex.RealClosure.Tower.Live.Enlargement.realizeReplay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Enlargement.realizeReplay

/-- info: 'Hex.RealClosure.Tower.Model.read_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Model.read_root

/-- info: 'Hex.RealClosure.Tower.Live.Enlargement.realizeReplay_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Enlargement.realizeReplay_model
