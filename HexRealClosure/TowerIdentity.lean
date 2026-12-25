/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.TowerContext

public section

/-!
# Decidable equality of tower contexts

`Chain.same?` and `Context.same?` compare two tower contexts level by level, checking the base and
every root descriptor (including its replay evidence) for equality, and return a proof of
equality on success. `Context.same?_self` shows every context is recognized as equal to itself,
which gives the `DecidableEq (Context registry)` instance.
-/

namespace Hex.RealClosure.Tower

private def replayDecEq {E : Type} [Zero E] [DecidableEq E]
    (left right : SignDet.Replay E Signature) : Decidable (left = right) :=
    match left, right with
    | .leaf a, .leaf b => decidable_of_iff (a = b) (by simp)
    | .leaf _, .split _ _ _ => isFalse (by intro h; cases h)
    | .split _ _ _, .leaf _ => isFalse (by intro h; cases h)
    | .split a l r, .split b s t =>
      if nodes : a = b then
        letI := replayDecEq l s
        if leftChildren : l = s then
          letI := replayDecEq r t
          if rightChildren : r = t then
            isTrue (by cases nodes; cases leftChildren; cases rightChildren; rfl)
          else isFalse (by intro same; cases same; exact rightChildren rfl)
        else isFalse (by intro same; cases same; exact leftChildren rfl)
      else isFalse (by intro same; cases same; exact nodes rfl)

private instance {E : Type} [Zero E] [DecidableEq E] :
    DecidableEq (SignDet.Replay E Signature) := replayDecEq

/-- Decide equality of descriptors from their raw data and evidence. The raw contexts are not
compared: `RawDescriptor.check_eq` shows that both are determined by the shared binding. -/
private def descriptorDecEq {E : Type} [Zero E] [DecidableEq E] [One E] [Add E]
    [Sub E] [Mul E] [NatCast E] {sign : E → Int} {binding : Signature} :
    DecidableEq (SignDet.Descriptor E Signature sign binding) := fun left right =>
  decidable_of_iff (left.raw.head = right.raw.head ∧
    left.raw.lower = right.raw.lower ∧ left.raw.upper = right.raw.upper ∧
    left.raw.indices = right.raw.indices ∧ left.raw.signs = right.raw.signs ∧
    left.evidence = right.evidence) (by
    constructor
    · intro data
      have contexts : left.raw.context = right.raw.context :=
        (SignDet.RawDescriptor.check_eq left.accepted).2.1.trans
          (SignDet.RawDescriptor.check_eq right.accepted).2.1.symm
      rcases left with ⟨⟨lc, lh, ll, lu, li, ls⟩, le, la⟩
      rcases right with ⟨⟨rc, rh, rl, ru, ri, rs⟩, re, ra⟩
      dsimp only at data contexts
      rcases data with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      cases contexts
      rfl
    · intro same
      cases same
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

variable {registry : BaseContext.Registry}

/-- Check native context identity, including every descriptor and replay.
The returned equality aligns the original coefficient types. -/
def Chain.same? {E : Type} [Zero E] [DecidableEq E] [One E] [Add E] [Neg E]
    [Sub E] [Mul E] [Inv E] [Div E] [NatCast E]
    {sign : E → Int} {clean : E → Bool} {codec : SignDet.ValueCodec E}
    {binding : Signature} (left : Chain registry E sign clean codec binding)
    (right : Context registry) : Option (PLift (Context.pack left = right)) := by
  cases left with
  | base original =>
    cases right with
    | pack other =>
      cases other with
      | base other =>
        exact if same : BaseContext.PackedContext.pack original = .pack other then
          some ⟨by cases same; rfl⟩ else none
      | root => exact none
  | root parent descriptor frame encoded =>
    cases right with
    | pack other =>
      cases other with
      | base => exact none
      | root previous selected otherFrame otherEncoded =>
        exact match Chain.same? parent (.pack previous) with
          | none => none
          | some ⟨same⟩ => by
            cases same
            letI := descriptorDecEq descriptor selected
            exact if descriptors : descriptor = selected then
              some ⟨by
                cases descriptors
                have frames : frame = otherFrame :=
                  Option.some.inj (encoded.symm.trans otherEncoded)
                cases frames
                rfl⟩
            else none

/-- Check native context identity by `Chain.same?`, returning a proof of equality on success. -/
def Context.same? (left right : Context registry) : Option (PLift (left = right)) := by
  cases left with
  | pack chain => exact chain.same? right

/-- A chain is identified with its own packed context. -/
theorem Chain.same?_self {E : Type} [Zero E] [DecidableEq E] [One E] [Add E] [Neg E]
    [Sub E] [Mul E] [Inv E] [Div E] [NatCast E]
    {sign : E → Int} {clean : E → Bool} {codec : SignDet.ValueCodec E}
    {binding : Signature} (chain : Chain registry E sign clean codec binding) :
    chain.same? (.pack chain) = some ⟨rfl⟩ := by
  induction chain with
  | base context => simp [Chain.same?]
  | root parent descriptor frame encoded ih => simp [Chain.same?, ih]

/-- Every immutable context is recognized as its own original owner. -/
theorem Context.same?_self (context : Context registry) :
    context.same? context = some ⟨rfl⟩ := by
  cases context with
  | pack chain => exact chain.same?_self

/-- Native context equality compares every actual predecessor, descriptor and
replay. -/
instance : DecidableEq (Context registry) := fun left right =>
    match checked : left.same? right with
    | some ⟨same⟩ => isTrue same
    | none => isFalse (by
      intro same
      cases same
      rw [Context.same?_self] at checked
      cases checked)

end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.Context.same?_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Context.same?_self
