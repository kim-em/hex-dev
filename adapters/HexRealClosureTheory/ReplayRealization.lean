/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.LevelRealization

/-!
Ordinary-real realization of frozen selected-root replays submitted in one
actual native context, with no supplied model.
-/

public section

namespace Hex.RealClosure.Tower
open Hex.SignDet

variable {registry : BaseContext.Registry} {context : Context registry}

/-- Native signs reflect zero; the origin supplies a model in which to check this. -/
theorem Origin.sign_eq_zero (origin : Origin context) (following : origin.base.Realization)
    (a : context.Value) : context.sign a = 0 ↔ a = 0 := by
  cases origin with
  | pack base suffix same =>
    cases same
    let model := following.reference.model.extend suffix
    exact (model.sign a).symm ▸ (Sample.signCast_eq_zero _).trans (model.zero_iff a)

namespace Sample

/-- Every value read by the submitted descriptors and replays, followed by the
requested values. -/
@[expose] def inventory {parent : Context registry}
    (descriptors : List (Descriptor parent.Value Signature parent.sign parent.signature))
    (replays : List (Frozen parent)) (values : List parent.Value) : List parent.Value :=
  descriptors.flatMap descriptorInventory ++ replays.flatMap Frozen.inventory ++ values

/-- Native sign agreement on `inventory` realizes every submitted descriptor
and replay with the native zero tests. -/
private theorem collect {parent : Context registry} (following : parent.origin.base.Realization)
    {read : parent.Value → ℝ} {domain : parent.Value → Prop} (closed : Transport.Closed read domain)
    (descriptors : List (Descriptor parent.Value Signature parent.sign parent.signature))
    (replays : List (Frozen parent)) (values : List parent.Value)
    (finite : ∀ a ∈ inventory descriptors replays values,
      domain a ∧ (SignType.sign (read a) : Int) = parent.sign a) :
    let agree := Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int))
    agree values ∧
      (∀ d ∈ descriptors, agree (descriptorInventory d) ∧ DescriptorRealized d read) ∧
      ∀ replay ∈ replays, agree replay.inventory ∧ replay.Realized read := by
  have agreement : Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int)) (inventory descriptors replays values) := by
    intro a inside
    obtain ⟨domainMem, sign⟩ := finite a inside
    refine ⟨domainMem, sign, ?_⟩
    rw [← parent.origin.sign_eq_zero following a, ← sign]
    exact (Sample.signCast_eq_zero _).symm
  have described : ∀ d ∈ descriptors, Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int)) (descriptorInventory d) := fun d member =>
    agreement.mono fun a inside =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨d, member, inside⟩))
  have frozen : ∀ replay ∈ replays, Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int)) replay.inventory := fun replay member =>
    agreement.mono fun a inside =>
      List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨replay, member, inside⟩))
  exact ⟨agreement.mono fun a inside => List.mem_append_right _ inside,
    fun d member => ⟨described d member, descriptor_realized d closed (described d member)⟩,
    fun replay member => ⟨frozen replay member, replay.realized closed (frozen replay member)⟩⟩

/-- Finitely many frozen replays and packing records submitted in one actual
native context, together with the caller's provider history, have one
ordinary-real realization that also binds the tower's own coordinates. A single
reader fixes every inherited real coefficient, reads every stored
infinitesimal parameter as a positive real, and at every selected level of the
context's stored suffix reads the level's generator as a root of that level's
own interpreted descriptor with its Thom signs, the level's coefficients being
read through the actual suffix embedding. At the same generator every packing
record of that level, including canonical-zero packings, has its original
polynomial equal to its representative with the recorded sign. The reader
agrees with the native signs and zero tests on the requested `values` and on
the reached inventory of every submitted descriptor and replay, and realizes
every descriptor's root condition and every replay's joint sign condition at
once. Coverage of every obligation a consumer's replay reached is the
collector's responsibility: the theorem realizes whatever finite family it is
given. Values and replays from
earlier contexts enter through the retained native inclusions into `parent`;
enlargement keeps `parent` in staged normal form, so this also covers
infinitesimals added after selected roots. Every input is accepted checker
evidence; no model, inventory or agreement is supplied. They are derived from
the context's stored origin. -/
theorem realizeReplay (parent : Context registry)
    (following : parent.origin.base.Realization) (packings : parent.origin.Packings)
    (descriptors : List (Descriptor parent.Value Signature parent.sign parent.signature))
    (replays : List (Frozen parent)) (values : List parent.Value) :
    ∃ read : parent.Value → ℝ, ∃ domain : parent.Value → Prop,
      let agree := Transport.Inventory.Agreement read domain parent.sign
        (fun x : ℝ => (SignType.sign x : Int))
      Transport.Closed read domain ∧ agree values ∧
      (∀ a r, parent.origin.RealValue following a r → domain a ∧ read a = r) ∧
      (∀ a, parent.origin.Parameter following a → domain a ∧ 0 < read a) ∧
      parent.origin.Bound read domain ∧ parent.origin.Packed read domain packings ∧
      (∀ d ∈ descriptors, agree (descriptorInventory d) ∧ DescriptorRealized d read) ∧
      ∀ replay ∈ replays, agree replay.inventory ∧ replay.Realized read := by
  obtain ⟨read, domain, closed, finite, real, parameters, levels, packed⟩ :=
    parent.origin.realize_packed following packings (inventory descriptors replays values)
  obtain ⟨agreed, described, frozen⟩ :=
    collect following closed descriptors replays values finite
  exact ⟨read, domain, closed, agreed, real, parameters, levels, packed, described, frozen⟩

/-- `realizeReplay` for a supplied interpretation `model` of the context: the
reader is `model.read` at one coefficient interpretation, so further laws
proved for that interpretation, such as those of a shared gather, hold for the
same reader. -/
theorem realizeModel {K : Type} [Field K] [LinearOrder K] [DecidableEq K]
    [IsStrictOrderedRing K] [IsRealClosed K] (parent : Context registry)
    (following : parent.origin.base.Realization) (model : Model parent K)
    (packings : parent.origin.Packings)
    (descriptors : List (Descriptor parent.Value Signature parent.sign parent.signature))
    (replays : List (Frozen parent)) (values : List parent.Value) :
    ∃ interpretation : CoefficientMap model.field ℝ,
      let read := model.read interpretation
      let domain := model.domain interpretation
      let agree := Transport.Inventory.Agreement read domain parent.sign
        (fun x : ℝ => (SignType.sign x : Int))
      agree values ∧
      (∀ a r, parent.origin.RealValue following a r → domain a ∧ read a = r) ∧
      (∀ a, parent.origin.Parameter following a → domain a ∧ 0 < read a) ∧
      parent.origin.Bound read domain ∧ parent.origin.Packed read domain packings ∧
      (∀ d ∈ descriptors, agree (descriptorInventory d) ∧ DescriptorRealized d read) ∧
      ∀ replay ∈ replays, agree replay.inventory ∧ replay.Realized read := by
  obtain ⟨interpretation, finite, real, parameters, levels, packed⟩ :=
    parent.origin.realize_model following model packings (inventory descriptors replays values)
  obtain ⟨agreed, described, frozen⟩ :=
    collect following (model.closed interpretation) descriptors replays values finite
  exact ⟨interpretation, agreed, real, parameters, levels, packed, described, frozen⟩

/-- `realizeReplay` without packing records: one ordinary reader realizing
every submitted root condition and recorded sign, reading every stored
parameter as positive and binding every selected level of the context's
suffix. -/
theorem realizeTower (parent : Context registry)
    (following : parent.origin.base.Realization)
    (descriptors : List (Descriptor parent.Value Signature parent.sign parent.signature))
    (replays : List (Frozen parent)) (values : List parent.Value) :
    ∃ read : parent.Value → ℝ, ∃ domain : parent.Value → Prop,
      let agree := Transport.Inventory.Agreement read domain parent.sign
        (fun x : ℝ => (SignType.sign x : Int))
      Transport.Closed read domain ∧ agree values ∧
      (∀ a r, parent.origin.RealValue following a r → domain a ∧ read a = r) ∧
      (∀ a, parent.origin.Parameter following a → domain a ∧ 0 < read a) ∧
      parent.origin.Bound read domain ∧
      (∀ d ∈ descriptors, agree (descriptorInventory d) ∧ DescriptorRealized d read) ∧
      ∀ replay ∈ replays, agree replay.inventory ∧ replay.Realized read := by
  obtain ⟨read, domain, closed, finite, real, parameters, levels, -, described, frozen⟩ :=
    realizeReplay parent following (.none parent.origin) descriptors replays values
  exact ⟨read, domain, closed, finite, real, parameters, levels, described, frozen⟩

/-- The final-context part of `realizeTower`: one ordinary reader fixing every
inherited real coefficient, agreeing with the native signs and zero tests on
the requested `values` and on every reached replay inventory, and realizing
every descriptor's root condition and every replay's joint sign condition. -/
theorem realizeFrozen (parent : Context registry)
    (following : parent.origin.base.Realization)
    (descriptors : List (Descriptor parent.Value Signature parent.sign parent.signature))
    (replays : List (Frozen parent)) (values : List parent.Value) :
    ∃ read : parent.Value → ℝ, ∃ domain : parent.Value → Prop,
      let agree := Transport.Inventory.Agreement read domain parent.sign
        (fun x : ℝ => (SignType.sign x : Int))
      Transport.Closed read domain ∧ agree values ∧
      (∀ a r, parent.origin.RealValue following a r → domain a ∧ read a = r) ∧
      (∀ d ∈ descriptors, agree (descriptorInventory d) ∧ DescriptorRealized d read) ∧
      ∀ replay ∈ replays, agree replay.inventory ∧ replay.Realized read := by
  obtain ⟨read, domain, closed, finite, real, -, -, described, frozen⟩ :=
    realizeTower parent following descriptors replays values
  exact ⟨read, domain, closed, finite, real, described, frozen⟩

end Sample
end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.Sample.realizeFrozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Sample.realizeFrozen

/-- info: 'Hex.RealClosure.Tower.Sample.realizeTower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Sample.realizeTower

/-- info: 'Hex.RealClosure.Tower.Sample.realizeReplay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Sample.realizeReplay

/-- info: 'Hex.RealClosure.Tower.Sample.realizeModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Sample.realizeModel
