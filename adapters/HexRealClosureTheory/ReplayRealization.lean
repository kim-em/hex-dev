/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.NativeRealization
public import HexRealClosureTheory.TransportInventory
public import HexRealClosureTheory.TransportSample

/-!
Ordinary-real realization of a frozen selected-root replay over an actual
native tower, with no supplied model.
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
interpreted head in the interpreted interval: the descriptor's Thom signs
followed by the recorded query signs. -/
@[expose] noncomputable def Frozen.Realized {parent : Context registry} (replay : Frozen parent)
    (read : parent.Value → ℝ) : Prop :=
  ∃! x, x ∈ Transport.roots read replay.descriptor.raw.head replay.descriptor.raw.lower
    replay.descriptor.raw.upper (replay.descriptor.raw.queries ++ replay.queries)
    (replay.descriptor.raw.signs ++ replay.signs.values.toList)

/-- Every coefficient reached by the frozen joint replay. -/
@[expose] def Frozen.inventory {parent : Context registry} (replay : Frozen parent) :
    List parent.Value :=
  Transport.Inventory.replay replay.descriptor.raw.head replay.descriptor.raw.lower
    replay.descriptor.raw.upper (replay.descriptor.raw.queries ++ replay.queries)
    replay.signs.evidence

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
    (Transport.Inventory.replay_data closed _ _ _ _ replay.signs.evidence agreement) accepted _
    (SignTable.count_mem _ row)

/-- A checked descriptor's root condition: exactly one real root of the
interpreted head in the interpreted interval has its Thom signs. -/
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

/-- Finitely many frozen replays over one actual native tower, together with
the caller's provider history, have one ordinary-real realization. A single
reader fixes every inherited real coefficient, preserves the signs of the
requested `values`, and realizes every descriptor's root condition and every
replay's joint sign condition at once. Values
and replays from earlier contexts enter through the retained native inclusions
into `parent`; enlargement keeps `parent` in staged normal form, so this also
covers infinitesimals added after selected roots. No model, inventory or
agreement is supplied; they are derived from the context's stored origin. -/
theorem realizeReplays (parent : Context registry)
    (following : parent.origin.base.Realization)
    (descriptors : List (Descriptor parent.Value Signature parent.sign parent.signature))
    (replays : List (Frozen parent)) (values : List parent.Value) :
    ∃ read : parent.Value → ℝ, ∃ domain : parent.Value → Prop,
      Transport.Closed read domain ∧
      (∀ a ∈ values, domain a ∧ (SignType.sign (read a) : Int) = parent.sign a) ∧
      (∀ a r, parent.origin.RealValue following a r → domain a ∧ read a = r) ∧
      (∀ d ∈ descriptors, DescriptorRealized d read) ∧
      ∀ replay ∈ replays, replay.Realized read := by
  let inventory := descriptors.flatMap descriptorInventory ++ replays.flatMap Frozen.inventory
  obtain ⟨read, domain, closed, finite, real⟩ :=
    parent.realize_values following (inventory ++ values)
  have agreement : Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int)) inventory := by
    intro a inside
    obtain ⟨domainMem, sign⟩ := finite a (List.mem_append_left _ inside)
    refine ⟨domainMem, sign, ?_⟩
    rw [← parent.origin.sign_eq_zero following a, ← sign]
    exact (sign_cast_zero _).symm
  refine ⟨read, domain, closed, fun a member => finite a (List.mem_append_right _ member),
    real, fun d member => descriptor_realized d closed (agreement.mono ?_),
    fun replay member => replay.realized closed (agreement.mono ?_)⟩
  · exact fun a inside => List.mem_append_left _ (List.mem_flatMap.mpr ⟨d, member, inside⟩)
  · exact fun a inside => List.mem_append_right _ (List.mem_flatMap.mpr ⟨replay, member, inside⟩)

/-- One frozen replay: the requested values and the replay's root condition
are realized by one ordinary reader. -/
theorem realizeReplay (parent : Context registry)
    (following : parent.origin.base.Realization) (replay : Frozen parent)
    (values : List parent.Value) :
    ∃ read : parent.Value → ℝ, ∃ domain : parent.Value → Prop,
      Transport.Closed read domain ∧
      (∀ a ∈ values, domain a ∧ (SignType.sign (read a) : Int) = parent.sign a) ∧
      (∀ a r, parent.origin.RealValue following a r → domain a ∧ read a = r) ∧
      replay.Realized read := by
  obtain ⟨read, domain, closed, finite, real, -, all⟩ :=
    realizeReplays parent following [] [replay] values
  exact ⟨read, domain, closed, finite, real, all replay (List.mem_singleton_self _)⟩

end Sample
end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.Sample.realizeReplay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Sample.realizeReplay

/-- info: 'Hex.RealClosure.Tower.Sample.realizeReplays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Sample.realizeReplays
