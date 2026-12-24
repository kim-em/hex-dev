/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.PackingInventory
public import HexRealClosureTheory.FiniteRead

public section

/-!
# Passing finite transport data to the next algebraic level

`NextData` lists what the evidence of the next level `next` needs from the current one: the data
of its root descriptor and, for each of its packing, value-sign and inverse records, the replays,
differences and products those records check. `advance` turns the current level's
`Inventory.Data` and a `NextData` into `Inventory.Data` for `next`, read through `finiteRead` at
the point selected by the current descriptor.
-/

namespace Hex.RealClosure.Algebraic.Packing.Inventory

variable {E : Type u} {Ctx : Type v} {K : Type w} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Neg E] [Sub E] [Mul E] [Inv E] [Div E] [NatCast E]
variable [DecidableEq Ctx] {coeffSign : E → Int} {parent : Ctx}
variable {context : Context E Ctx coeffSign parent}
variable [Field K] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
variable {C : Type z} [DecidableEq C] {binding : C}

/-- Retained original keys, signs and reached predecessor operations of the
next algebraic level. These include construction differences and inverse
products that native replay alone does not retain. The descriptor and all record replays keep their exact
query slices; no interpretation of the whole current extension is assumed. -/
structure NextData (entries : List (Packing context)) (records : List (ValueSign context))
    (read : E → K) (next : Context (Element context) C Element.sign binding)
    (nextEntries : List (Packing next)) (nextRecords : List (ValueSign next))
    (nextFacts : List (InverseFact next)) : Prop where
  /-- The current-level premises of the next level's root descriptor: its derivative queries,
head guard and selected-root replay. -/
  descriptor : Packing.DescriptorData entries records read next.root.raw next.root.evidence
  /-- For each next-level packing record, the current-level premises of its joint replay of the
next root's queries followed by the representative and the original minus the representative. -/
  packingReplay : ∀ entry ∈ nextEntries,
    Packing.ReplayData entries records read next.root.raw.head next.root.raw.lower next.root.raw.upper
      (next.root.raw.queries ++ [entry.representative, entry.original - entry.representative])
      entry.signs.evidence
  /-- For each next-level packing record, the current-level premises of the coefficient
subtraction `entry.original - entry.representative`. -/
  packingDifference : ∀ entry ∈ nextEntries,
    Packing.DifferenceData entries read entry.original entry.representative
  /-- For each next-level cached input-sign record, the current-level premises of its replay of
the next root's queries followed by the record's polynomial. -/
  signs : ∀ record ∈ nextRecords,
    Packing.ReplayData entries records read next.root.raw.head next.root.raw.lower next.root.raw.upper
      (next.root.raw.queries ++ [record.value.polynomial]) record.signs.evidence
  /-- For each next-level inverse fact, the current-level premises of its packing record's replay
of the next root's queries followed by the representative and the original minus the
representative. -/
  inversePacking : ∀ fact ∈ nextFacts,
    Packing.ReplayData entries records read next.root.raw.head next.root.raw.lower next.root.raw.upper
      (next.root.raw.queries ++ [fact.entry.representative,
        fact.entry.original - fact.entry.representative]) fact.entry.signs.evidence
  /-- For each next-level inverse fact, the current-level premises of the coefficient
subtraction of its packing record's original and representative. -/
  inverseOriginal : ∀ fact ∈ nextFacts,
    Packing.DifferenceData entries read fact.entry.original fact.entry.representative
  /-- For each next-level inverse fact, the current-level premises of its inverse replay of the
next root's queries followed by `a` and `a * v - 1`, where `a` is the operand's polynomial and `v`
is the packed value's polynomial. -/
  inverseReplay : ∀ fact ∈ nextFacts,
    Packing.ReplayData entries records read next.root.raw.head next.root.raw.lower next.root.raw.upper
      (next.root.raw.queries ++ [fact.inverse.argument.polynomial,
        fact.inverse.argument.polynomial * fact.entry.value.polynomial - 1])
      fact.inverse.signs.evidence
  /-- For each next-level inverse fact, the current-level premises of the product of the operand's
polynomial and the packed value's polynomial. -/
  inverseProduct : ∀ fact ∈ nextFacts,
    Packing.ProductData entries read fact.inverse.argument.polynomial fact.entry.value.polynomial
  /-- For each next-level inverse fact, the current-level premises of subtracting `1` from the
product of the operand's polynomial and the packed value's polynomial. -/
  inverseDifference : ∀ fact ∈ nextFacts,
    Packing.DifferenceData entries read (fact.inverse.argument.polynomial * fact.entry.value.polynomial) 1

/-- Given the retained keys and operations in `NextData`, assemble the next
level's finite premises at the predecessor's shared point. This follows each literal replay and primitive
operation; it uses no universally closed reader on algebraic syntax. -/
theorem advance (entries : List (Packing context)) (records : List (ValueSign context))
    (facts : List (InverseFact context)) (read : E → K) (zero : read 0 = 0) (unit : read 1 = 1)
    (data : Data context entries records facts read)
    (next : Context (Element context) C Element.sign binding)
    (nextEntries : List (Packing next)) (nextRecords : List (ValueSign next))
    (nextFacts : List (InverseFact next))
    (nextData : NextData entries records read next nextEntries nextRecords nextFacts) :
    Data next nextEntries nextRecords nextFacts (context.finiteRead read zero unit data.descriptor) := by
  have equations : ∀ entry ∈ entries,
      eval read (context.finitePoint read zero unit data.descriptor) entry.value.polynomial =
        eval read (context.finitePoint read zero unit data.descriptor) entry.original :=
    fun entry member => (entry.atPoint read zero unit data.descriptor (data.packings entry member)).1
  refine ⟨Packing.lift_descriptor entries records read zero unit data.descriptor data.packings data.signs
      next.root.raw next.root.evidence nextData.descriptor, ?_, ?_, ?_⟩
  · intro entry member
    exact ⟨Packing.lift_replay entries records read zero unit data.descriptor data.packings data.signs
      _ _ _ _ _ (nextData.packingReplay entry member),
      Packing.lift_difference entries read zero _ _ _ equations (nextData.packingDifference entry member)⟩
  · intro record member
    exact ⟨Packing.lift_replay entries records read zero unit data.descriptor data.packings data.signs
      _ _ _ _ _ (nextData.signs record member)⟩
  · intro fact member
    exact ⟨Packing.lift_replay entries records read zero unit data.descriptor data.packings data.signs
        _ _ _ _ _ (nextData.inversePacking fact member),
      Packing.lift_difference entries read zero _ _ _ equations (nextData.inverseOriginal fact member),
      Packing.lift_replay entries records read zero unit data.descriptor data.packings data.signs
        _ _ _ _ _ (nextData.inverseReplay fact member),
      Packing.lift_product entries read zero _ _ _ equations (nextData.inverseProduct fact member),
      Packing.lift_difference entries read zero _ _ _ equations (nextData.inverseDifference fact member)⟩

end Hex.RealClosure.Algebraic.Packing.Inventory

/-- info: 'Hex.RealClosure.Algebraic.Packing.Inventory.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Packing.Inventory.advance
