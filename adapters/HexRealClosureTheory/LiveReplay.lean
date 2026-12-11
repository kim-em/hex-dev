/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.ReplayRealization
public import HexRealClosure.LiveFrame

/-!
Interleaved export of a live collection: every original owner's operands and
root descriptors follow their retained checked inclusions into the one shared
target, where `Sample.realizeReplay` realizes them all with one ordinary reader.
-/

public section

namespace Hex.RealClosure.Tower.Live
open Hex.SignDet

variable {registry : BaseContext.Registry} {base : BaseContext.PackedContext registry}
variable {request : Request registry}

/-- Every operand and polynomial coefficient carried into the shared target by
the actual frame transports. -/
private def Collection.carried (collection : Collection base request) :
    List collection.shared.input.context.Value :=
  collection.frames.flatMap fun frame =>
    frame.values ++ frame.polynomials.flatMap Transport.Inventory.coefficients

/-- Interleaved export of an actual live collection. Every original owner's
requested operands, polynomials and root descriptors follow the inclusion
retained at their request position into the shared target, where descriptors
are checked again against the target's own binding. One ordinary reader on the
target then realizes all of them together with the caller's target-side
replays and per-level packing records: it fixes every inherited real
coefficient, reads every stored parameter as positive, binds every selected
level of the target's stored suffix, agrees with the native target signs and
zero tests on every carried operand and coefficient, and realizes every
refreshed descriptor, whose raw data is the original descriptor mapped through
its owner's inclusion. An `Enlargement` supplies a `Collection` through
`Enlargement.collection`, so this also covers infinitesimals added after
selected roots. Replays and packing records are submitted by the caller; the
theorem realizes them but does not assemble them from the original requests or
link them to those requests. Its sign and zero agreement is against the native
target signs; it states no owner-side or previous-context laws for the same
reader, no bridge to an enlargement's returned parameter handle, and no law
at a root request's carried generator. Collecting every obligation a consumer
reached remains the caller's. -/
theorem Collection.realizeReplay (collection : Collection base request)
    (following : collection.shared.input.context.origin.base.Realization)
    (packings : collection.shared.input.context.origin.Packings)
    (replays : List (Sample.Frozen collection.shared.input.context))
    (values : List collection.shared.input.context.Value) :
    ∃ read : collection.shared.input.context.Value → ℝ,
      ∃ domain : collection.shared.input.context.Value → Prop,
      let target := collection.shared.input.context
      let agree := Transport.Inventory.Agreement read domain target.sign
        (fun x : ℝ => (SignType.sign x : Int))
      Transport.Closed read domain ∧ agree values ∧
      (∀ a r, target.origin.RealValue following a r → domain a ∧ read a = r) ∧
      (∀ a, target.origin.Parameter following a → domain a ∧ 0 < read a) ∧
      target.origin.Bound read domain ∧ target.origin.Packed read domain packings ∧
      (∀ index : Fin request.length,
        let map := (collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩).value
        agree ((request.frame index).values.map map) ∧
        agree (((request.frame index).polynomials.map
          (collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩).polynomial).flatMap
            Transport.Inventory.coefficients) ∧
        (collection.frame index).descriptors.map (·.raw) =
          (request.frame index).descriptors.map
            ((request.owners[index.val]'(by simp [Request.owners])).mapDescriptor target map) ∧
        ∀ d ∈ (collection.frame index).descriptors,
          agree (Sample.descriptorInventory d) ∧ Sample.DescriptorRealized d read) ∧
      ∀ replay ∈ replays, agree replay.inventory ∧ replay.Realized read := by
  obtain ⟨read, domain, closed, finite, real, parameters, levels, packed, described, frozen⟩ :=
    Sample.realizeReplay collection.shared.input.context following packings
      (collection.frames.flatMap Frame.descriptors) replays (values ++ collection.carried)
  refine ⟨read, domain, closed, finite.mono fun a inside => List.mem_append_left _ inside,
    real, parameters, levels, packed, fun index => ?_, frozen⟩
  have member : collection.frame index ∈ collection.frames :=
    List.mem_of_getElem? (collection.frame_eq index)
  have carried : ∀ a ∈ (collection.frame index).values ++
      (collection.frame index).polynomials.flatMap Transport.Inventory.coefficients,
      a ∈ values ++ collection.carried := fun a inside =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, member, inside⟩)
  refine ⟨?_, ?_, collection.frame_descriptors index, fun d inside =>
    described d (List.mem_flatMap.mpr ⟨_, member, inside⟩)⟩
  · rw [← collection.frame_values index]
    exact finite.mono fun a inside => carried a (List.mem_append_left _ inside)
  · rw [← collection.frame_polynomials index]
    exact finite.mono fun a inside => carried a (List.mem_append_right _ inside)

end Hex.RealClosure.Tower.Live

/-- info: 'Hex.RealClosure.Tower.Live.Collection.realizeReplay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Collection.realizeReplay
