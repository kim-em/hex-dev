/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.BasePermutationTotal
public import HexRealClosure.BaseSubsequence

public section

/-!
# Staged inclusions with reordered real constants

`Chain.reorder?` lifts the key-checked reordering `RealChain.reorder?` through infinitesimal levels
with `Chain.lift?`. `Chain.reconcile?` and `PackedContext.reconcile?` use the ordered inclusion
`subsequence?` when it exists and otherwise the reordering, so they succeed whenever the source and
target constant keys are duplicate-free, the source keys are contained in the target's and the
target has at least as many infinitesimals (`PackedContext.reconcile?_success`;
`PackedContext.reconcile?_isSome` for a duplicate-free target). `Chain.reconcile?_ordered`,
`PackedContext.reconcile?_self` and `PackedContext.reconcile?_next` give the ordered, identity and
next-infinitesimal cases.
-/

namespace Hex.RealClosure.BaseContext

open OrderedFn OrderedFn.Oracle
variable {registry : Registry}

/-- Reconcile provider-variable order while retaining the order of all original
infinitesimals. Additional target infinitesimals include the predecessor as constants. -/
@[expose] def Chain.reorder? {K L : Type}
    [Lean.Grind.Field K] [DecidableEq K] [Lean.Grind.Field L] [DecidableEq L]
    {sourceSign : K → Int} {targetSign : L → Int}
    (target : Chain registry L targetSign) (source : Chain registry K sourceSign) :
    Option (FieldEmbedding K L) :=
  Chain.lift? (fun target source => target.reorder? source) target source

/-- Reordering follows the common staged alignment equations. -/
theorem Chain.reorder?.eq_lift {K L : Type}
    [Lean.Grind.Field K] [DecidableEq K] [Lean.Grind.Field L] [DecidableEq L]
    {sourceSign : K → Int} {targetSign : L → Int}
    (target : Chain registry L targetSign) (source : Chain registry K sourceSign) :
    target.reorder? source =
  match target with
  | @Chain.real _ B field eq approx sign targetReal =>
    match source with
    | @Chain.real _ A sourceField sourceEq sourceApprox sourceSign sourceReal =>
      targetReal.reorder? sourceReal
    | @Chain.infinitesimal _ A sourceField sourceEq sourceSign sourceParent =>
      (none : Option (FieldEmbedding (RationalFn A) B))
  | @Chain.infinitesimal _ B field eq sign parent =>
    if source.signature.infinitesimals < parent.signature.infinitesimals + 1 then
      (parent.reorder? source).map fun previous =>
        previous.comp (FieldEmbedding.constants B)
    else
      match source with
      | @Chain.real _ A sourceField sourceEq sourceApprox sourceSign sourceReal =>
        (none : Option (FieldEmbedding A (RationalFn B)))
      | @Chain.infinitesimal _ A sourceField sourceEq sourceSign sourceParent =>
        (parent.reorder? sourceParent).map FieldEmbedding.rationalFunctions := by
  rw [Chain.reorder?, Chain.lift?.eq_def]
  rfl

/-- Prefer the existing subsequence inclusion; only a failed ordered inclusion
runs the checked real-provider reordering factory. -/
@[expose] def Chain.reconcile? {K L : Type}
    [Lean.Grind.Field K] [DecidableEq K] [Lean.Grind.Field L] [DecidableEq L]
    {sourceSign : K → Int} {targetSign : L → Int}
    (target : Chain registry L targetSign) (source : Chain registry K sourceSign) :
    Option (FieldEmbedding K L) :=
  match target.subsequence? source with
  | some map => some map
  | none => target.reorder? source

/-- Provider-key inclusion and sufficient infinitesimal depth guarantee that
the actual staged reordering factory produces a native embedding. -/
theorem Chain.reorder?_success {K L : Type}
    [Lean.Grind.Field K] [DecidableEq K] [Lean.Grind.Field L] [DecidableEq L]
    {sourceSign : K → Int} {targetSign : L → Int}
    (target : Chain registry L targetSign) (source : Chain registry K sourceSign)
    (sourceUnique : source.signature.constants.Nodup)
    (targetUnique : target.signature.constants.Nodup)
    (included : source.signature.constants ⊆ target.signature.constants)
    (depth : source.signature.infinitesimals ≤ target.signature.infinitesimals) :
    (target.reorder? source).isSome = true := by
  induction target generalizing K with
  | real targetReal =>
    cases source with
    | real sourceReal =>
      exact targetReal.reorder?_success sourceReal sourceUnique targetUnique included
    | infinitesimal sourceParent =>
      change sourceParent.signature.infinitesimals + 1 ≤ 0 at depth
      omega
  | infinitesimal parent ih =>
    by_cases deeper : source.signature.infinitesimals < parent.signature.infinitesimals + 1
    · rw [Chain.reorder?.eq_lift]
      simp only [deeper, ↓reduceIte, Option.isSome_map]
      exact ih source sourceUnique targetUnique included (by omega)
    · cases source with
      | real sourceReal =>
        change ¬ 0 < parent.signature.infinitesimals + 1 at deeper
        omega
      | infinitesimal sourceParent =>
        rw [Chain.reorder?.eq_lift]
        simp only [deeper, ↓reduceIte, Option.isSome_map]
        apply ih sourceParent sourceUnique targetUnique included
        change sourceParent.signature.infinitesimals + 1 ≤ parent.signature.infinitesimals + 1 at depth
        omega

/-- Native staged reordering accepts exactly distinct contained provider keys
and a target retaining every original infinitesimal predecessor. -/
theorem Chain.reorder?_isSome {K L : Type}
    [Lean.Grind.Field K] [DecidableEq K] [Lean.Grind.Field L] [DecidableEq L]
    {sourceSign : K → Int} {targetSign : L → Int}
    (target : Chain registry L targetSign) (source : Chain registry K sourceSign) :
    (target.reorder? source).isSome = true ↔
      source.signature.constants.Nodup ∧ target.signature.constants.Nodup ∧
        source.signature.constants ⊆ target.signature.constants ∧
          source.signature.infinitesimals ≤ target.signature.infinitesimals := by
  constructor
  · intro accepted
    induction target generalizing K with
    | real targetReal =>
      cases source with
      | real sourceReal =>
        have keys := (targetReal.reorder?_isSome sourceReal).mp accepted
        exact ⟨keys.1, keys.2.1, keys.2.2, Nat.le_refl _⟩
      | infinitesimal sourceParent =>
        change false = true at accepted
        contradiction
    | infinitesimal parent ih =>
      by_cases deeper : source.signature.infinitesimals < parent.signature.infinitesimals + 1
      · rw [Chain.reorder?.eq_lift] at accepted
        simp only [deeper, ↓reduceIte, Option.isSome_map] at accepted
        obtain ⟨sourceUnique, targetUnique, included, depth⟩ := ih source accepted
        exact ⟨sourceUnique, targetUnique, included, by
          change source.signature.infinitesimals ≤ parent.signature.infinitesimals + 1
          omega⟩
      · cases source with
        | real sourceReal =>
          change ¬ 0 < parent.signature.infinitesimals + 1 at deeper
          omega
        | infinitesimal sourceParent =>
          rw [Chain.reorder?.eq_lift] at accepted
          simp only [deeper, ↓reduceIte, Option.isSome_map] at accepted
          obtain ⟨sourceUnique, targetUnique, included, depth⟩ := ih sourceParent accepted
          exact ⟨sourceUnique, targetUnique, included, Nat.succ_le_succ depth⟩
  · rintro ⟨sourceUnique, targetUnique, included, depth⟩
    exact target.reorder?_success source sourceUnique targetUnique included depth

/-- Reconciliation succeeds under the same key and depth conditions while
retaining the existing ordered inclusion whenever it is available. -/
theorem Chain.reconcile?_success {K L : Type}
    [Lean.Grind.Field K] [DecidableEq K] [Lean.Grind.Field L] [DecidableEq L]
    {sourceSign : K → Int} {targetSign : L → Int}
    (target : Chain registry L targetSign) (source : Chain registry K sourceSign)
    (sourceUnique : source.signature.constants.Nodup)
    (targetUnique : target.signature.constants.Nodup)
    (included : source.signature.constants ⊆ target.signature.constants)
    (depth : source.signature.infinitesimals ≤ target.signature.infinitesimals) :
    (target.reconcile? source).isSome = true := by
  unfold Chain.reconcile?
  split
  · rfl
  · exact target.reorder?_success source sourceUnique targetUnique included depth

/-- For a target with distinct provider keys, reconciliation accepts exactly
source key inclusion and sufficient infinitesimal depth. -/
theorem Chain.reconcile?_isSome {K L : Type}
    [Lean.Grind.Field K] [DecidableEq K] [Lean.Grind.Field L] [DecidableEq L]
    {sourceSign : K → Int} {targetSign : L → Int}
    (target : Chain registry L targetSign) (source : Chain registry K sourceSign)
    (targetUnique : target.signature.constants.Nodup) :
    (target.reconcile? source).isSome = true ↔
      source.signature.constants.Nodup ∧
        source.signature.constants ⊆ target.signature.constants ∧
          source.signature.infinitesimals ≤ target.signature.infinitesimals := by
  constructor
  · intro accepted
    unfold Chain.reconcile? at accepted
    cases ordered : target.subsequence? source with
    | some map =>
      have conditions := (target.subsequence?_isSome source).mp (by rw [ordered]; rfl)
      exact ⟨conditions.1.nodup targetUnique, conditions.1.subset, conditions.2⟩
    | none =>
      rw [ordered] at accepted
      have conditions := (target.reorder?_isSome source).mp accepted
      exact ⟨conditions.1, conditions.2.2.1, conditions.2.2.2⟩
  · rintro ⟨sourceUnique, included, depth⟩
    exact target.reconcile?_success source sourceUnique targetUnique included depth

/-- An available ordered inclusion is returned without positional exchanges. -/
theorem Chain.reconcile?_ordered {K L : Type}
    [Lean.Grind.Field K] [DecidableEq K] [Lean.Grind.Field L] [DecidableEq L]
    {sourceSign : K → Int} {targetSign : L → Int}
    (target : Chain registry L targetSign) (source : Chain registry K sourceSign)
    (map : FieldEmbedding K L) (accepted : target.subsequence? source = some map) :
    target.reconcile? source = some map := by
  simp only [Chain.reconcile?, accepted]

/-- A self inclusion keeps the original native identity map. -/
theorem Chain.reconcile?_self {K : Type} [Lean.Grind.Field K] [DecidableEq K]
    {sign : K → Int} (chain : Chain registry K sign) :
    chain.reconcile? chain = some (FieldEmbedding.identity K) :=
  chain.reconcile?_ordered chain _ chain.subsequence?_self

/-- Reconcile the actual staged carriers retained by packed context handles. -/
@[expose] def PackedContext.reconcile? (source target : PackedContext registry) :
    Option (FieldEmbedding source.Carrier target.Carrier) := by
  cases source with
  | pack original =>
    cases target with
    | pack following => exact following.chain.reconcile? original.chain

/-- Packed reconciliation uses the original actual chain maps. -/
theorem PackedContext.reconcile?_ofChain
    {K L : Type} [Lean.Grind.Field K] [DecidableEq K]
    [Lean.Grind.Field L] [DecidableEq L] {sourceSign : K → Int} {targetSign : L → Int}
    (source : Chain registry K sourceSign) (target : Chain registry L targetSign) :
    (PackedContext.pack (Context.ofChain source)).reconcile?
      (.pack (Context.ofChain target)) = target.reconcile? source := by
  change (Context.ofChain target).chain.reconcile? (Context.ofChain source).chain = _
  rw [Context.ofChain_chain, Context.ofChain_chain]

/-- The packed factory produces a map whenever distinct provider keys are
included and the target retains sufficient infinitesimal depth. -/
theorem PackedContext.reconcile?_success (source target : PackedContext registry)
    (sourceUnique : source.signature.constants.Nodup)
    (targetUnique : target.signature.constants.Nodup)
    (included : source.signature.constants ⊆ target.signature.constants)
    (depth : source.signature.infinitesimals ≤ target.signature.infinitesimals) :
    (source.reconcile? target).isSome = true := by
  cases source with
  | pack source =>
    cases target with
    | pack target =>
      exact target.chain.reconcile?_success source.chain sourceUnique targetUnique included depth

/-- Packed handles retain the exact acceptance conditions of their actual
staged chains, including source distinctness derived on acceptance. -/
theorem PackedContext.reconcile?_isSome (source target : PackedContext registry)
    (targetUnique : target.signature.constants.Nodup) :
    (source.reconcile? target).isSome = true ↔
      source.signature.constants.Nodup ∧
        source.signature.constants ⊆ target.signature.constants ∧
          source.signature.infinitesimals ≤ target.signature.infinitesimals := by
  cases source with
  | pack source =>
    cases target with
    | pack target => exact target.chain.reconcile?_isSome source.chain targetUnique

/-- Packed self reconciliation preserves the original native identity. -/
theorem PackedContext.reconcile?_self (context : PackedContext registry) :
    context.reconcile? context = some (FieldEmbedding.identity context.Carrier) := by
  cases context with
  | pack context => exact context.chain.reconcile?_self

/-- The next target infinitesimal includes the accepted reconciled map as
constants, preserving both the ordered fast path and provider reordering. -/
theorem PackedContext.reconcile?_next (source : PackedContext registry)
    {K : Type} [Lean.Grind.Field K] [DecidableEq K] {sign : K → Int}
    (target : Context registry K sign)
    (deeper : source.signature.infinitesimals ≤ target.chain.signature.infinitesimals) :
    source.reconcile? (.pack target.infinitesimal) =
      (source.reconcile? (.pack target)).map fun previous =>
        previous.comp (FieldEmbedding.constants K) := by
  cases source with
  | pack source =>
    change target.infinitesimal.chain.reconcile? source.chain =
      (target.chain.reconcile? source.chain).map _
    rw [Context.infinitesimal_chain]
    have depth : source.chain.signature.infinitesimals < target.chain.signature.infinitesimals + 1 :=
      Nat.lt_succ_of_le deeper
    rw [Chain.reconcile?, Chain.subsequence?.eq_lift]
    simp only [depth, ↓reduceIte]
    cases found : target.chain.subsequence? source.chain with
    | none =>
      simp only [found, Option.map_none]
      rw [Chain.reorder?.eq_lift]
      simp only [depth, ↓reduceIte, Chain.reconcile?, found]
    | some ordered => simp only [found, Option.map_some, Chain.reconcile?]

end Hex.RealClosure.BaseContext

/-- info: 'Hex.RealClosure.BaseContext.Chain.reconcile?_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.BaseContext.Chain.reconcile?_ordered

/-- info: 'Hex.RealClosure.BaseContext.Chain.reconcile?_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.BaseContext.Chain.reconcile?_self

/-- info: 'Hex.RealClosure.BaseContext.PackedContext.reconcile?_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.BaseContext.PackedContext.reconcile?_self

/-- info: 'Hex.RealClosure.BaseContext.Chain.reorder?_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.BaseContext.Chain.reorder?_success

/-- info: 'Hex.RealClosure.BaseContext.Chain.reconcile?_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.BaseContext.Chain.reconcile?_success

/-- info: 'Hex.RealClosure.BaseContext.PackedContext.reconcile?_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.BaseContext.PackedContext.reconcile?_success

/-- info: 'Hex.RealClosure.BaseContext.Chain.reorder?_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.BaseContext.Chain.reorder?_isSome

/-- info: 'Hex.RealClosure.BaseContext.Chain.reconcile?_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.BaseContext.Chain.reconcile?_isSome

/-- info: 'Hex.RealClosure.BaseContext.PackedContext.reconcile?_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.BaseContext.PackedContext.reconcile?_isSome

/-- info: 'Hex.RealClosure.BaseContext.PackedContext.reconcile?_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.BaseContext.PackedContext.reconcile?_next
