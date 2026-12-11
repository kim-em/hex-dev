/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.LevelRealization
public import HexRealClosureTheory.TransportInventory
public import HexRealClosureTheory.TransportSample

/-!
Ordinary-real realization of frozen selected-root replays submitted in one
actual native context, with no supplied model.
-/

public section

namespace Hex.RealClosure.Tower
open Hex.SignDet

variable {registry : BaseContext.Registry} {context : Context registry}

private theorem sign_cast_zero {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : K) : ((SignType.sign x : Int)) = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply sign_eq_zero_iff.mp
    cases hs : SignType.sign x <;> simp_all
  · rintro rfl
    simp

/-- Native signs reflect zero; the origin supplies a model in which to check this. -/
theorem Origin.sign_eq_zero (origin : Origin context) (following : origin.base.Realization)
    (a : context.Value) : context.sign a = 0 ↔ a = 0 := by
  cases origin with
  | pack base suffix same =>
    cases same
    let model := following.reference.model.extend suffix
    exact (model.sign a).symm ▸ (sign_cast_zero _).trans (model.zero_iff a)

namespace Sample

/-- A frozen selected-root replay over `parent`: a checked descriptor with
checked joint signs for further queries. -/
structure Frozen (parent : Context registry) where
  descriptor : Descriptor parent.Value Signature parent.sign parent.signature
  queries : List parent.Poly
  signs : SelectedSigns descriptor queries

/-- The frozen replay's sign condition holds at exactly one real root of the
interpreted head in the interpreted interval. The condition is the descriptor's
signs on its mapped derivative queries followed by the recorded query signs.
For a closed reader, `Transport.descriptor_queries` identifies the mapped
derivative queries with derivatives of the interpreted head. -/
@[expose] noncomputable def Frozen.Realized {parent : Context registry} (replay : Frozen parent)
    (read : parent.Value → ℝ) : Prop :=
  ∃! x, x ∈ Transport.roots read replay.descriptor.raw.head replay.descriptor.raw.lower
    replay.descriptor.raw.upper (replay.descriptor.raw.queries ++ replay.queries)
    (replay.descriptor.raw.signs ++ replay.signs.values.toList)

/-- Every coefficient reached by the frozen joint replay, then by the
descriptor's own retained replay. -/
@[expose] def Frozen.inventory {parent : Context registry} (replay : Frozen parent) :
    List parent.Value :=
  Transport.Inventory.replay replay.descriptor.raw.head replay.descriptor.raw.lower
      replay.descriptor.raw.upper (replay.descriptor.raw.queries ++ replay.queries)
      replay.signs.evidence ++
    Transport.Inventory.replay replay.descriptor.raw.head replay.descriptor.raw.lower
      replay.descriptor.raw.upper replay.descriptor.raw.queries replay.descriptor.evidence

theorem Frozen.realized {parent : Context registry} (replay : Frozen parent)
    {read : parent.Value → ℝ} {domain : parent.Value → Prop}
    (closed : Transport.Closed read domain)
    (agreement : Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int)) replay.inventory) :
    replay.Realized read := by
  classical
  obtain ⟨accepted, rows⟩ := replay.signs.check_eq
  have row : (replay.descriptor.raw.signs ++ replay.signs.values.toList, 1) ∈
      (replay.signs.evidence.table accepted).rows.toList := by
    have member := List.mem_singleton_self
      (replay.descriptor.raw.signs ++ replay.signs.values.toList, (1 : Nat))
    rw [← rows] at member
    exact (List.mem_filter.mp member).1
  exact Transport.unique_root read domain closed parent.sign parent.signature _ _ _ _
    replay.signs.evidence
    (Transport.Inventory.replay_data closed _ _ _ _ replay.signs.evidence
      (agreement.mono fun _ inside => List.mem_append_left _ inside)) accepted _
    (SignTable.count_mem _ row)

/-- A checked descriptor's root condition: exactly one real root of the
interpreted head in the interpreted interval has the recorded signs on the
mapped derivative queries. -/
@[expose] noncomputable def DescriptorRealized {parent : Context registry}
    (d : Descriptor parent.Value Signature parent.sign parent.signature)
    (read : parent.Value → ℝ) : Prop :=
  ∃! x, x ∈ Transport.roots read d.raw.head d.raw.lower d.raw.upper d.raw.queries d.raw.signs

/-- Every coefficient reached by a descriptor's retained replay. -/
@[expose] def descriptorInventory {parent : Context registry}
    (d : Descriptor parent.Value Signature parent.sign parent.signature) : List parent.Value :=
  Transport.Inventory.replay d.raw.head d.raw.lower d.raw.upper d.raw.queries d.evidence

theorem descriptor_realized {parent : Context registry}
    (d : Descriptor parent.Value Signature parent.sign parent.signature)
    {read : parent.Value → ℝ} {domain : parent.Value → Prop}
    (closed : Transport.Closed read domain)
    (agreement : Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int)) (descriptorInventory d)) :
    DescriptorRealized d read := by
  classical
  obtain ⟨-, -, accepted, one⟩ := RawDescriptor.check_iff.mp d.accepted
  exact Transport.unique_root read domain closed parent.sign parent.signature _ _ _ _ d.evidence
    (Transport.Inventory.replay_data closed _ _ _ _ d.evidence agreement) accepted _ one

/-- Finitely many frozen replays submitted in one actual native context,
together with the caller's provider history, have one ordinary-real
realization that also binds the tower's own coordinates. A single reader fixes
every inherited real coefficient, reads every stored infinitesimal parameter as
a positive real, and at every selected level of the context's stored suffix
reads the level's generator as a root of that level's own interpreted
descriptor with its Thom signs, the level's coefficients being read through the
actual suffix embedding. It agrees with the native signs and zero tests on the
requested `values` and on every reached replay inventory, and realizes every
descriptor's root condition and every replay's joint sign condition at once.
Values and replays from earlier contexts enter through the retained native
inclusions into `parent`; enlargement keeps `parent` in staged normal form, so
this also covers infinitesimals added after selected roots. No model,
inventory or agreement is supplied; they are derived from the context's stored
origin. This is not the full `Sample.realizeReplay`: reached zero packings
and consuming accepted serialized replay evidence remain open. -/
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
  let inventory := descriptors.flatMap descriptorInventory ++ replays.flatMap Frozen.inventory
  obtain ⟨read, domain, closed, finite, real, parameters, levels⟩ :=
    parent.origin.realize_levels following (inventory ++ values)
  have agreement : Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int)) (inventory ++ values) := by
    intro a inside
    obtain ⟨domainMem, sign⟩ := finite a inside
    refine ⟨domainMem, sign, ?_⟩
    rw [← parent.origin.sign_eq_zero following a, ← sign]
    exact (sign_cast_zero _).symm
  have described : ∀ d ∈ descriptors, Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int)) (descriptorInventory d) := fun d member =>
    agreement.mono fun a inside =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨d, member, inside⟩))
  have frozen : ∀ replay ∈ replays, Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int)) replay.inventory := fun replay member =>
    agreement.mono fun a inside =>
      List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨replay, member, inside⟩))
  exact ⟨read, domain, closed, agreement.mono fun a inside => List.mem_append_right _ inside,
    real, parameters, levels,
    fun d member => ⟨described d member, descriptor_realized d closed (described d member)⟩,
    fun replay member => ⟨frozen replay member, replay.realized closed (frozen replay member)⟩⟩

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
