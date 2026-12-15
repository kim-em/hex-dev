/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.LiveReplay
public import HexRealClosureTheory.ReconciledRealization

/-!
The interleaved exporter for reconciled gathers, whose original owners may
require provider-key permutations, and for their enlargements.
-/

public section

open scoped Hex.OrderedFn.Infinitesimal

namespace Hex.RealClosure.Tower

variable {registry : BaseContext.Registry} {base : BaseContext.PackedContext registry}
variable {K : Type} [Field K] [LinearOrder K] [DecidableEq K]
variable [IsStrictOrderedRing K] [IsRealClosed K]

namespace Live

variable {request : Request registry}

/-- `Collection.realizeReplayWith` for an actual reconciled gather. -/
theorem Collection.realizeReconciledReplay (collection : Collection base request)
    (following : base.Realization) (produced : request.gatherReconciled? base = some collection)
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
  let model := collection.reconciledModel following following.reference.model produced
  exact collection.realizeReplayWith model (model.lawfulReconciled request.inventory) packings
    replays obligations values

/-- `Enlargement.realizeReplayWith` from a reconciled canonical predecessor
model, which may come from a reconciled gather or any earlier enlargement. -/
theorem Enlargement.realizeReconciledReplay_model {original : Collection base request}
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    (result : Enlargement original)
    (old : Shared.Model (reader := OwnerReader.reconciled following reference)
      original.shared following reference)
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
  let returned := result.reconciledModel old ambient produced
  obtain ⟨previous, aligned⟩ := result.reconciled_previous old ambient produced
  exact result.realizeReplayWith old ambient returned
    (result.reconciled_parameter old ambient produced) previous aligned
    (returned.lawfulReconciled request.inventory) packings replays obligations values fresh

end Live
end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.Live.Collection.realizeReconciledReplay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Collection.realizeReconciledReplay

/-- info: 'Hex.RealClosure.Tower.Live.Enlargement.realizeReconciledReplay_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Enlargement.realizeReconciledReplay_model
