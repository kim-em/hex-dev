/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.ReconciledReplay

/-!
A nested sample exporter and checker. A run checks finitely many sign claims
natively, in the final context and in the original live contexts, and returns
the obligations it reached as data: every value whose native sign it consulted
and every selected-sign replay it accepted. The exporter submits exactly those
obligations to `Live.Collection.realizeReplayWith`, so the realized family
covers every check the run reached by construction, and every claim holds at
one ordinary reader. Coverage is of the submitted checks: the arithmetic that
produced the checked values is not recorded.
-/

public section

open scoped Hex.OrderedFn.Infinitesimal

namespace Hex.RealClosure.Tower
open Hex.SignDet

variable {registry : BaseContext.Registry}

namespace Sample

/-- One sign claim of a sample in one context: the sign of a value, or the
signs of further queries at the selected root of a checked descriptor. -/
inductive Claim (parent : Context registry) where
  | sign (value : parent.Value) (expected : Int)
  | selected (descriptor : Descriptor parent.Value Signature parent.sign parent.signature)
      (queries : List parent.Poly) (expected : List Int)

/-- Concatenate the obligations of two runs. -/
@[expose] def Obligations.append {parent : Context registry} (first second : Obligations parent) :
    Obligations parent :=
  ⟨first.guards ++ second.guards, first.replays ++ second.replays⟩

/-- Check one claim natively and return the obligations it reached: the
consulted value, or the selected-sign replay built for the queries. -/
@[expose] def Claim.check? {parent : Context registry} : Claim parent → Option (Obligations parent)
  | .sign a expected => if parent.sign a = expected then some { guards := [a] } else none
  | .selected d queries expected =>
    match d.buildSigns queries with
    | .ok signs =>
      if signs.values.toList = expected then some { replays := [⟨d, queries, signs⟩] } else none
    | .error _ => none

/-- Check every claim, concatenating the reached obligations in claim order. -/
@[expose] def check? {parent : Context registry} : List (Claim parent) → Option (Obligations parent)
  | [] => some {}
  | claim :: rest => do
    let first ← claim.check?
    let later ← check? rest
    return first.append later

/-- The meaning of a claim at an ordinary reader. -/
@[expose] noncomputable def Claim.Holds {parent : Context registry} (read : parent.Value → ℝ) :
    Claim parent → Prop
  | .sign a expected => (SignType.sign (read a) : Int) = expected
  | .selected d queries expected =>
    ∃! x, x ∈ Transport.roots read d.raw.head d.raw.lower d.raw.upper (d.raw.queries ++ queries)
      (d.raw.signs ++ expected)

theorem Obligations.Satisfied.left {parent : Context registry} {first second : Obligations parent}
    {read : parent.Value → ℝ} {domain : parent.Value → Prop}
    (satisfied : (first.append second).Satisfied read domain) : first.Satisfied read domain :=
  ⟨satisfied.1.mono fun a inside => by
      rcases List.mem_append.mp inside with guard | replay
      · exact List.mem_append_left _ (List.mem_append_left _ guard)
      · obtain ⟨r, member, found⟩ := List.mem_flatMap.mp replay
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨r, List.mem_append_left _ member, found⟩),
    fun replay member => satisfied.2 replay (List.mem_append_left _ member)⟩

theorem Obligations.Satisfied.right {parent : Context registry} {first second : Obligations parent}
    {read : parent.Value → ℝ} {domain : parent.Value → Prop}
    (satisfied : (first.append second).Satisfied read domain) : second.Satisfied read domain :=
  ⟨satisfied.1.mono fun a inside => by
      rcases List.mem_append.mp inside with guard | replay
      · exact List.mem_append_left _ (List.mem_append_right _ guard)
      · obtain ⟨r, member, found⟩ := List.mem_flatMap.mp replay
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨r, List.mem_append_right _ member, found⟩),
    fun replay member => satisfied.2 replay (List.mem_append_right _ member)⟩

/-- A reader satisfying the obligations reached by an accepted claim satisfies
the claim. -/
theorem Claim.holds {parent : Context registry} (claim : Claim parent)
    {obligations : Obligations parent} (accepted : claim.check? = some obligations)
    {read : parent.Value → ℝ} {domain : parent.Value → Prop}
    (satisfied : obligations.Satisfied read domain) : claim.Holds read := by
  cases claim with
  | sign a expected =>
    simp only [Claim.check?] at accepted
    split at accepted
    · next same =>
      cases accepted
      have entry := satisfied.1 a (List.mem_append_left _ (List.mem_singleton_self a))
      exact entry.2.1.trans same
    · cases accepted
  | selected d queries expected =>
    simp only [Claim.check?] at accepted
    split at accepted
    · next signs built =>
      split at accepted
      · next same =>
        cases accepted
        have realized := satisfied.2 _ (List.mem_singleton_self _)
        change ∃! x, x ∈ Transport.roots read d.raw.head d.raw.lower d.raw.upper
          (d.raw.queries ++ queries) (d.raw.signs ++ signs.values.toList) at realized
        rw [same] at realized
        exact realized
      · cases accepted
    · cases accepted

/-- A reader satisfying the obligations reached by an accepted run satisfies
every checked claim. -/
theorem holds {parent : Context registry} (claims : List (Claim parent))
    {obligations : Obligations parent} (accepted : check? claims = some obligations)
    {read : parent.Value → ℝ} {domain : parent.Value → Prop}
    (satisfied : obligations.Satisfied read domain) : ∀ claim ∈ claims, claim.Holds read := by
  induction claims generalizing obligations with
  | nil => intro claim member; cases member
  | cons first rest ih =>
    simp only [check?] at accepted
    cases checked : first.check? with
    | none => simp [checked] at accepted
    | some head =>
      cases later : check? rest with
      | none => simp [checked, later] at accepted
      | some tail =>
        simp only [checked, later, bind, Option.bind, pure, Option.some.injEq] at accepted
        subst accepted
        intro claim member
        rcases List.mem_cons.mp member with same | inside
        · subst same
          exact claim.holds checked satisfied.left
        · exact ih later satisfied.right claim inside

end Sample

namespace Live

variable {base : BaseContext.PackedContext registry}
variable {K : Type} [Field K] [LinearOrder K] [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- A nested sample input: each original live context with its requested
operands and the sign claims made in it. -/
abbrev Nested (registry : BaseContext.Registry) :=
  List (Σ owner : Context registry, Frame owner × List (Sample.Claim owner))

/-- The live request of a nested input. -/
@[expose] def Nested.request (nested : Nested registry) : Request registry :=
  nested.map fun entry => ⟨entry.1, entry.2.1⟩

/-- Claims recorded in each original owner, at its request position. -/
abbrev Request.Claims (request : Request registry) : Type :=
  (index : Fin request.length) →
    List (Sample.Claim (request.owners[index.val]'(by simp [Request.owners])))

/-- The claims of a nested input at their request positions. -/
@[expose] def Nested.claims : (nested : Nested registry) → (Nested.request nested).Claims
  | [], index => nomatch index
  | entry :: _, ⟨0, _⟩ => entry.2.2
  | _ :: rest, ⟨n + 1, valid⟩ => Nested.claims rest ⟨n, Nat.lt_of_succ_lt_succ valid⟩

/-- Check every owner's claims natively in one pass over the nested input,
keeping the obligations each owner's check reached at its request position. -/
@[expose] def Nested.check? : (nested : Nested registry) → Option nested.request.Obligations
  | [] => some fun index => nomatch index
  | entry :: rest =>
    match Sample.check? entry.2.2, Nested.check? rest with
    | some first, some later => some fun
      | ⟨0, _⟩ => first
      | ⟨n + 1, valid⟩ => later ⟨n, Nat.lt_of_succ_lt_succ valid⟩
    | _, _ => none

theorem Nested.check?_eq : ∀ {nested : Nested registry} {owned : nested.request.Obligations},
    nested.check? = some owned →
      ∀ index, Sample.check? (Nested.claims nested index) = some (owned index)
  | [], _, _, index => nomatch index
  | entry :: rest, owned, accepted, index => by
    unfold Nested.check? at accepted
    split at accepted
    · next first later head tail =>
      cases accepted
      match index with
      | ⟨0, _⟩ => exact head
      | ⟨n + 1, valid⟩ => exact Nested.check?_eq tail ⟨n, Nat.lt_of_succ_lt_succ valid⟩
    · cases accepted

/-- The nested exporter: check every owner's claims natively, then gather the
owners into one shared context with the ordered gather. Final-context claims
are checked there with `Sample.check?`. -/
@[expose] def Nested.export? (base : BaseContext.PackedContext registry)
    (nested : Nested registry) :
    Option (Collection base nested.request × nested.request.Obligations) :=
  match nested.check? with
  | none => none
  | some owners =>
    match nested.request.gather? base with
    | none => none
    | some collection => some (collection, owners)

/-- `Nested.export?` with the reconciled gather, which also accepts owners
requiring provider-key permutations. -/
@[expose] def Nested.exportReconciled? (base : BaseContext.PackedContext registry)
    (nested : Nested registry) :
    Option (Collection base nested.request × nested.request.Obligations) :=
  match nested.check? with
  | none => none
  | some owners =>
    match nested.request.gatherReconciled? base with
    | none => none
    | some collection => some (collection, owners)

/-- A successful export is an actual gather with natively accepted owner claims. -/
theorem Nested.export?_spec {base : BaseContext.PackedContext registry} {nested : Nested registry}
    {collection : Collection base nested.request} {owned : nested.request.Obligations}
    (exported : Nested.export? base nested = some (collection, owned)) :
    nested.request.gather? base = some collection ∧ nested.check? = some owned := by
  unfold Nested.export? at exported
  split at exported
  · cases exported
  · next owners checked =>
    split at exported
    · cases exported
    · next result gathered =>
      cases exported
      exact ⟨gathered, checked⟩

/-- A successful reconciled export is an actual reconciled gather with natively
accepted owner claims. -/
theorem Nested.exportReconciled?_spec {base : BaseContext.PackedContext registry}
    {nested : Nested registry}
    {collection : Collection base nested.request} {owned : nested.request.Obligations}
    (exported : Nested.exportReconciled? base nested = some (collection, owned)) :
    nested.request.gatherReconciled? base = some collection ∧ nested.check? = some owned := by
  unfold Nested.exportReconciled? at exported
  split at exported
  · cases exported
  · next owners checked =>
    split at exported
    · cases exported
    · next result gathered =>
      cases exported
      exact ⟨gathered, checked⟩

/-- Owner claims hold at a reader realizing each owner's obligations through
its inclusion. -/
theorem Collection.ownerHolds {request : Request registry} (collection : Collection base request)
    (ownerClaims : request.Claims) {owned : request.Obligations}
    (ownerChecked : ∀ index, Sample.check? (ownerClaims index) = some (owned index))
    {read : collection.shared.input.context.Value → ℝ}
    {domain : collection.shared.input.context.Value → Prop}
    (owners : collection.OwnerRealized owned read domain) :
    ∀ index : Fin request.length, ∀ claim ∈ ownerClaims index,
      claim.Holds fun a =>
        read ((collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩).value a) :=
  fun index => Sample.holds (ownerClaims index) (ownerChecked index) (owners index)

/-- Reached final-context obligations are satisfied by a reader agreeing on
their guards and realizing their replays, as every exporter entry point gives. -/
theorem Sample.Obligations.satisfied_of {parent : Context registry}
    {reached : Sample.Obligations parent} {read : parent.Value → ℝ} {domain : parent.Value → Prop}
    (guards : Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int)) reached.guards)
    (replays : ∀ replay ∈ reached.replays, Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int)) replay.inventory ∧ replay.Realized read) :
    reached.Satisfied read domain := by
  refine ⟨fun a inside => ?_, fun replay member => (replays replay member).2⟩
  rcases List.mem_append.mp inside with guard | reachedReplay
  · exact guards a guard
  · obtain ⟨replay, member, found⟩ := List.mem_flatMap.mp reachedReplay
    exact (replays replay member).1 a found

/-- Completeness of the nested exporter at any lawful canonical model of an
actual gather, ordered or reconciled. For final-context claims and owner claims
that the native checker accepts, one ordinary reader satisfies every law of
`Collection.realizeReplayWith` for exactly the obligations the checker reached,
and every claim holds: final-context claims at the reader, and each owner's
claims at the reader pulled back through that owner's retained inclusion. -/
theorem Collection.realizeClaimsWith {request : Request registry}
    (collection : Collection base request)
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    {reader : OwnerReader registry K}
    (model : Shared.Model (reader := reader) collection.shared following reference)
    (lawful : model.Lawful request.inventory)
    (packings : collection.shared.input.context.origin.Packings)
    (claims : List (Sample.Claim collection.shared.input.context))
    {reached : Sample.Obligations collection.shared.input.context}
    (checked : Sample.check? claims = some reached)
    (ownerClaims : request.Claims) {owned : request.Obligations}
    (ownerChecked : ∀ index, Sample.check? (ownerClaims index) = some (owned index)) :
    ∃ read : collection.shared.input.context.Value → ℝ,
      ∃ domain : collection.shared.input.context.Value → Prop,
      let target := collection.shared.input.context
      collection.shared.Realized following request.inventory
        (reached.guards ++ (collection.carried ++ collection.owned owned)) read domain ∧
      (∀ a, target.origin.Parameter (collection.shared.base_eq.symm ▸ following) a →
        domain a ∧ 0 < read a) ∧
      target.origin.Bound read domain ∧ target.origin.Packed read domain packings ∧
      collection.Exported read domain ∧ collection.Selected read ∧
      collection.OwnerRealized owned read domain ∧ reached.Satisfied read domain ∧
      (∀ claim ∈ claims, claim.Holds read) ∧
      ∀ index : Fin request.length, ∀ claim ∈ ownerClaims index,
        claim.Holds fun a =>
          read ((collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩).value a) := by
  obtain ⟨read, domain, realized, parameters, levels, packed, exported, selected, owners,
      replays⟩ :=
    collection.realizeReplayWith model lawful packings reached.replays owned reached.guards
  have satisfied : reached.Satisfied read domain :=
    Sample.Obligations.satisfied_of
      (fun a guard => realized.additional a (List.mem_append_left _ guard)) replays
  exact ⟨read, domain, realized, parameters, levels, packed, exported, selected, owners,
    satisfied, Sample.holds claims checked satisfied,
    collection.ownerHolds ownerClaims ownerChecked owners⟩

/-- `Collection.realizeClaimsWith` for an actual ordered gather. -/
theorem Collection.realizeClaims {request : Request registry}
    (collection : Collection base request) (following : base.Realization)
    (produced : request.gather? base = some collection)
    (packings : collection.shared.input.context.origin.Packings)
    (claims : List (Sample.Claim collection.shared.input.context))
    {reached : Sample.Obligations collection.shared.input.context}
    (checked : Sample.check? claims = some reached)
    (ownerClaims : request.Claims) {owned : request.Obligations}
    (ownerChecked : ∀ index, Sample.check? (ownerClaims index) = some (owned index)) :
    ∃ read : collection.shared.input.context.Value → ℝ,
      ∃ domain : collection.shared.input.context.Value → Prop,
      let target := collection.shared.input.context
      collection.shared.Realized following request.inventory
        (reached.guards ++ (collection.carried ++ collection.owned owned)) read domain ∧
      (∀ a, target.origin.Parameter (collection.shared.base_eq.symm ▸ following) a →
        domain a ∧ 0 < read a) ∧
      target.origin.Bound read domain ∧ target.origin.Packed read domain packings ∧
      collection.Exported read domain ∧ collection.Selected read ∧
      collection.OwnerRealized owned read domain ∧ reached.Satisfied read domain ∧
      (∀ claim ∈ claims, claim.Holds read) ∧
      ∀ index : Fin request.length, ∀ claim ∈ ownerClaims index,
        claim.Holds fun a =>
          read ((collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩).value a) := by
  classical
  let model := collection.model following following.reference.model produced
  exact collection.realizeClaimsWith model (model.lawful request.inventory) packings claims
    checked ownerClaims ownerChecked

/-- `Collection.realizeClaimsWith` for an actual reconciled gather. -/
theorem Collection.realizeReconciledClaims {request : Request registry}
    (collection : Collection base request) (following : base.Realization)
    (produced : request.gatherReconciled? base = some collection)
    (packings : collection.shared.input.context.origin.Packings)
    (claims : List (Sample.Claim collection.shared.input.context))
    {reached : Sample.Obligations collection.shared.input.context}
    (checked : Sample.check? claims = some reached)
    (ownerClaims : request.Claims) {owned : request.Obligations}
    (ownerChecked : ∀ index, Sample.check? (ownerClaims index) = some (owned index)) :
    ∃ read : collection.shared.input.context.Value → ℝ,
      ∃ domain : collection.shared.input.context.Value → Prop,
      let target := collection.shared.input.context
      collection.shared.Realized following request.inventory
        (reached.guards ++ (collection.carried ++ collection.owned owned)) read domain ∧
      (∀ a, target.origin.Parameter (collection.shared.base_eq.symm ▸ following) a →
        domain a ∧ 0 < read a) ∧
      target.origin.Bound read domain ∧ target.origin.Packed read domain packings ∧
      collection.Exported read domain ∧ collection.Selected read ∧
      collection.OwnerRealized owned read domain ∧ reached.Satisfied read domain ∧
      (∀ claim ∈ claims, claim.Holds read) ∧
      ∀ index : Fin request.length, ∀ claim ∈ ownerClaims index,
        claim.Holds fun a =>
          read ((collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩).value a) := by
  classical
  let model := collection.reconciledModel following following.reference.model produced
  exact collection.realizeClaimsWith model (model.lawfulReconciled request.inventory) packings
    claims checked ownerClaims ownerChecked

/-- Completeness after an enlargement of an ordered gather, from any canonical
predecessor model: claims checked in the enlarged target and owner claims hold
at the one reader of `Enlargement.realizeReplay_model`, which also satisfies
every law of `Enlargement.ModelRealized`. -/
theorem Enlargement.realizeClaims_model {request : Request registry}
    {original : Collection base request}
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    (result : Enlargement original) (old : Shared.Model original.shared following reference)
    (produced : original.enlarge? = some result)
    (packings : result.collection.shared.input.context.origin.Packings)
    (values : List original.shared.input.context.Value)
    (claims : List (Sample.Claim result.collection.shared.input.context))
    {reached : Sample.Obligations result.collection.shared.input.context}
    (checked : Sample.check? claims = some reached)
    (ownerClaims : request.Claims) {owned : request.Obligations}
    (ownerChecked : ∀ index, Sample.check? (ownerClaims index) = some (owned index)) :
    ∃ read : result.collection.shared.input.context.Value → ℝ,
      ∃ domain : result.collection.shared.input.context.Value → Prop,
      result.ModelRealized old values
        (reached.guards ++ (result.collection.carried ++ result.collection.owned owned))
        read domain ∧
      result.collection.Exported read domain ∧ result.collection.Selected read ∧
      reached.Satisfied read domain ∧ (∀ claim ∈ claims, claim.Holds read) ∧
      ∀ index : Fin request.length, ∀ claim ∈ ownerClaims index,
        claim.Holds fun a =>
          read ((result.collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩).value a) := by
  obtain ⟨read, domain, realized, -, -, -, exported, selected, owners, replays⟩ :=
    result.realizeReplay_model old produced packings reached.replays owned values reached.guards
  have satisfied : reached.Satisfied read domain :=
    Sample.Obligations.satisfied_of
      (fun a guard => realized.additional a (List.mem_append_left _ guard)) replays
  exact ⟨read, domain, realized, exported, selected, satisfied, Sample.holds claims checked satisfied,
    result.collection.ownerHolds ownerClaims ownerChecked owners⟩

/-- `Enlargement.realizeClaims_model` from a reconciled canonical predecessor
model. -/
theorem Enlargement.realizeReconciledClaims_model {request : Request registry}
    {original : Collection base request}
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    (result : Enlargement original)
    (old : Shared.Model (reader := OwnerReader.reconciled following reference)
      original.shared following reference)
    (produced : original.enlarge? = some result)
    (packings : result.collection.shared.input.context.origin.Packings)
    (values : List original.shared.input.context.Value)
    (claims : List (Sample.Claim result.collection.shared.input.context))
    {reached : Sample.Obligations result.collection.shared.input.context}
    (checked : Sample.check? claims = some reached)
    (ownerClaims : request.Claims) {owned : request.Obligations}
    (ownerChecked : ∀ index, Sample.check? (ownerClaims index) = some (owned index)) :
    ∃ read : result.collection.shared.input.context.Value → ℝ,
      ∃ domain : result.collection.shared.input.context.Value → Prop,
      result.ModelRealized old values
        (reached.guards ++ (result.collection.carried ++ result.collection.owned owned))
        read domain ∧
      result.collection.Exported read domain ∧ result.collection.Selected read ∧
      reached.Satisfied read domain ∧ (∀ claim ∈ claims, claim.Holds read) ∧
      ∀ index : Fin request.length, ∀ claim ∈ ownerClaims index,
        claim.Holds fun a =>
          read ((result.collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩).value a) := by
  obtain ⟨read, domain, realized, -, -, -, exported, selected, owners, replays⟩ :=
    result.realizeReconciledReplay_model old produced packings reached.replays owned values
      reached.guards
  have satisfied : reached.Satisfied read domain :=
    Sample.Obligations.satisfied_of
      (fun a guard => realized.additional a (List.mem_append_left _ guard)) replays
  exact ⟨read, domain, realized, exported, selected, satisfied, Sample.holds claims checked satisfied,
    result.collection.ownerHolds ownerClaims ownerChecked owners⟩

end Live
end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.Sample.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Sample.holds

/-- info: 'Hex.RealClosure.Tower.Live.Collection.realizeClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Collection.realizeClaims

/-- info: 'Hex.RealClosure.Tower.Live.Collection.realizeReconciledClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Collection.realizeReconciledClaims

/-- info: 'Hex.RealClosure.Tower.Live.Enlargement.realizeClaims_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Enlargement.realizeClaims_model

/-- info: 'Hex.RealClosure.Tower.Live.Enlargement.realizeReconciledClaims_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Enlargement.realizeReconciledClaims_model
