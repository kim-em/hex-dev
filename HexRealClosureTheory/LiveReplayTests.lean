/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.LiveReplay

public section

/-!
# Live replay conformance checks

These theorems check that the real-valued readers of `LiveReplay` can be used by an importing
module on gathered and enlarged live collections.

- **Oracle:** none (each property is a theorem, checked by the kernel; `#print axioms` checks
  that only the standard axioms are used)
- **Mode:** always
- **Covered operations:**
  - `Request.gather?`
  - `Collection.realizeReplay`
  - `Collection.enlarge?`
  - `Enlargement.realizeReplay_model`
- **Covered properties:**
  - for a selected root in a gathered request, there are a descriptor and a value such that the
    reader's value is the unique real root satisfying the descriptor's interval and sign row
    (`selected_unique`)
  - after two enlargements, one reader satisfies the exporter laws of the second target and reads
    both infinitesimal parameters as positive (`enlarge_twice`)
- **Covered edge cases:**
  - two successive enlargements
-/

open scoped Hex.OrderedFn.Infinitesimal

namespace Hex.RealClosure.Tower.Live.ReplayTests

variable {registry : BaseContext.Registry} {base : BaseContext.PackedContext registry}
variable {request : Request registry} {original : Collection base request}

/-- A selected root inside an actual gathered request: the exporter's reader
reads the carried child generator as the unique real root of the refreshed
predecessor descriptor, and the same reader pulled back to the parent owner
realizes the original descriptor. No model or agreement is supplied. -/
theorem selected_unique (collection : Collection base request) (following : base.Realization)
    (produced : request.gather? base = some collection)
    {parent : Context registry} (root : Root parent)
    (descriptor : SignDet.Descriptor parent.Value Signature parent.sign parent.signature)
    (selected : root.selection = .selected descriptor) {pre post : Request registry}
    (split : request = pre ++ rootRequest root ++ post) :
    ∃ read : collection.shared.input.context.Value → ℝ,
      ∃ (fresh : SignDet.Descriptor collection.shared.input.context.Value Signature
          collection.shared.input.context.sign collection.shared.input.context.signature)
        (value : collection.shared.input.context.Value),
      ∀ x, x ∈ Transport.roots read fresh.raw.head fresh.raw.lower fresh.raw.upper
          fresh.raw.queries fresh.raw.signs ↔ x = read value := by
  obtain ⟨read, domain, -, -, -, -, exported, chosen, -, -⟩ :=
    collection.realizeReplay following produced (.none _) [] (fun _ => {}) []
  obtain ⟨predecessor, child, fresh, value, first, -, only, -, member⟩ :=
    chosen root descriptor selected split
  have index : pre.length < request.length := by
    subst split
    simp [rootRequest_length root descriptor selected]
  have frame : collection.frame ⟨pre.length, index⟩ = predecessor :=
    Option.some.inj ((collection.frame_eq ⟨pre.length, index⟩).symm.trans first)
  obtain ⟨-, -, -, refreshed, -⟩ := exported ⟨pre.length, index⟩
  obtain ⟨-, y, -, unique⟩ := refreshed fresh (by rw [frame, only]; exact List.mem_singleton_self _)
  refine ⟨read, fresh, value, fun x => ⟨fun inside => ?_, fun same => same ▸ member⟩⟩
  exact (unique x inside).trans (unique _ member).symm

/-- After two actual enlargements, one reader realizes every exporter law of
the second enlarged target, reads both returned parameters as positive and
agrees with the first enlarged context's sign of its parameter. -/
theorem enlarge_twice (first : Enlargement original) (next : Enlargement first.collection)
    (following : base.Realization) (gathered : request.gather? base = some original)
    (built : original.enlarge? = some first) (produced : first.collection.enlarge? = some next) :
    ∃ read : next.collection.shared.input.context.Value → ℝ,
      ∃ domain : next.collection.shared.input.context.Value → Prop,
        Transport.Closed read domain ∧ 0 < read next.parameter ∧
        0 < read (next.previous.value first.parameter) ∧
        next.collection.Exported read domain ∧ next.collection.Selected read := by
  classical
  let reference := following.reference
  let initial := original.model following reference.model gathered
  let ambient := Ambient.ofField (Hex.RationalFn reference.Carrier)
  let previous := first.model initial ambient built
  obtain ⟨read, domain, data, -, -, -, exported, chosen, -, -⟩ :=
    next.realizeReplay_model previous produced (.none _) [] (fun _ => {}) [first.parameter] []
  have old := data.previous first.parameter (by simp)
  have sign : first.collection.shared.input.context.sign first.parameter = 1 := by
    rw [(first.model initial ambient built).target.sign, first.model_parameter initial ambient built,
      ambient.inclusion_sign]
    simp [Hex.OrderedFn.Infinitesimal.X_pos]
  rw [sign] at old
  have positive : SignType.sign (read (next.previous.value first.parameter)) = 1 := by
    cases value : SignType.sign (read (next.previous.value first.parameter)) <;> simp_all
  exact ⟨read, domain, data.closed, data.positive, sign_eq_one_iff.mp positive, exported, chosen⟩

end Hex.RealClosure.Tower.Live.ReplayTests

/-- info: 'Hex.RealClosure.Tower.Live.ReplayTests.selected_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.ReplayTests.selected_unique

/-- info: 'Hex.RealClosure.Tower.Live.ReplayTests.enlarge_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.ReplayTests.enlarge_twice
