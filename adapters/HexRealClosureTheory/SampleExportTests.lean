/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.SampleExport
public meta import HexRealClosureTheory.SampleExport

/-!
An actual nested exporter/checker fixture: `α = √2` over ℚ, `β = √α` over
`ℚ(α)`, and an owner `ℚ(ε)` with one infinitesimal. Original owners make sign
and selected-sign claims, the request is gathered over the infinitesimal base,
and the final context checks its own sign and selected-sign claims about the
carried `β`, `α` and `ε`: `β` is the selected root of `z² - α` on `(0, 2)`, above `ε`.
Arithmetic claims record the expressions producing their values, including
`α⁻¹ · 2 = α`, `2 / α = α` and `1/ε > 1`, and reject the inverse of zero and division by zero.
The native packing record `y² ≡ α` behind `β · β` becomes an owner claim, the
record `z² ≡ α` at the refreshed descriptor of `β`'s root becomes a
final-context packing claim (both converted by `Sample.Native.toPacking`), and
the generator squares at each level of `β`'s suffix are supplied as the owner's
separate packing records (`Origin.Packings.ofNative`); the executable fixture
checks the final-context packing claim with `Sample.check?`.
The executable fixture checks the exports and claims; `export_holds` proves separately that a
successful export with a base realization and accepted final-context claims has one ordinary
reader, via `Live.Collection.realizeClaims`, for the obligations reached, and the proof of
`packed_holds` uses `Live.Collection.packed` to read the final-context record at a carried root.

- **Oracle:** none (expected signs and identities are hand-derived from `α = √2`, `β = √α` and
  `0 < ε < 1`; `export_holds` and `packed_holds` are theorems checked by the kernel, with
  `#print axioms` guards)
- **Mode:** always (`#eval run` at elaboration)
- **Covered operations:**
  - `Nested.export?`
  - `Nested.exportReconciled?`
  - `Sample.check?`
  - `Sample.Packing.build?`
  - `Sample.Packing.ofAlgebraic`
  - `Live.Collection.packed`
  - `Live.Collection.realizeClaims`
- **Covered properties:**
  - nested export accepts the owners' true sign and selected-sign claims, also through a reconciled
    base, and the final context accepts its own claims about the carried `β`, `α` and `ε`
  - a successful nested export, with a base realization and final-context claims accepted by
    `Sample.check?`, has one ordinary reader satisfying every owner and final-context claim and
    binding each stored level's generator to a root of its descriptor (`export_holds`)
  - under the same premises, when the request splits as `pre ++ rootRequest root ++ post` for a
    selected root, packing records checked at its refreshed descriptor hold at its carried
    generator, under a reader supplied by the theorem (`packed_holds`)
- **Covered edge cases:**
  - a false selected-sign claim, the claim that `β² - α` is positive (it is zero), the inverse of
    zero and division by zero (`1 / 0`) are rejected
  - a packing record with a non-equivalent representative is rejected; the native representative
    `α` of `z²` and the unreduced representative `z²` are accepted
  - nested inputs with a false owner sign claim or a false selected-sign claim are rejected by
    `Nested.export?` and by `Nested.exportReconciled?`, while the same inputs with the true
    sign are accepted by both
-/

public section

namespace Hex.RealClosure.Tower.Live.SampleExportTests

private def registry : BaseContext.Registry := fun _ => none
private abbrev rational := BaseContext.rational registry

private def require (test : Bool) (message : String) : IO Unit :=
  unless test do throw (IO.userError message)

def run : IO Unit := do
  let base := Context.base rational
  let x : base.Poly := DensePoly.ofCoeffs #[0, 1]
  let some descriptor := SignDet.Descriptor.validate base.sign base.signature
      { context := base.signature, head := x*x - DensePoly.C (1+1),
        lower := .finite 1, upper := .finite (1+1), indices := [], signs := [] }
    | throw (IO.userError "alpha descriptor failed")
  let alphaRoot := Root.ofSelection base (.selected descriptor)
  let parent := alphaRoot.context
  let alpha := alphaRoot.value
  let y : parent.Poly := DensePoly.ofCoeffs #[0, 1]
  let some dependent := SignDet.Descriptor.validate parent.sign parent.signature
      { context := parent.signature, head := y*y - DensePoly.C alpha,
        lower := .finite 0, upper := .finite (1+1), indices := [1], signs := [1] }
    | throw (IO.userError "beta descriptor failed")
  let betaRoot := Root.ofSelection parent (.selected dependent)
  let child := betaRoot.context
  let beta := betaRoot.value
  let small := Context.base rational.infinitesimal
  let epsilon : small.Value := BaseContext.Element.infinitesimal rational
  -- The native record retained by packing `β * β`: `y²` reduces to `α` at `β`'s level.
  require ((parent.adjoin dependent).pack (y*y) == beta * beta)
    "the squared generator is not the native packing of y²"
  let some ownerRecord := Sample.Native.build? dependent (y*y)
    | throw (IO.userError "owner packing failed")
  require (ownerRecord.value == beta * beta) "the owner record does not bind β * β"
  let ownerPacking := ownerRecord.toPacking
  require (ownerPacking.sign == 1 && ownerPacking.original == y*y &&
      ownerPacking.representative == DensePoly.C alpha)
    "owner packing is not the native reduction of y²"
  -- At each level of `β`'s own stored suffix, the native record of squaring the
  -- level's generator. The `√α` level carries the derivative query `2y > 0`.
  let levelRecords : ∀ {c : Context registry},
      (d : SignDet.Descriptor c.Value Signature c.sign c.signature) → List (Sample.Native d) :=
    fun d => (Sample.Native.build? d (DensePoly.ofCoeffs #[0, 0, 1])).toList
  require ((levelRecords descriptor).length == 1 && (levelRecords dependent).length == 1)
    "a level packing record failed to build"
  let childPackings := Origin.Packings.ofNative levelRecords child.origin
  let routed := fun {c : Context registry}
      (d : SignDet.Descriptor c.Value Signature c.sign c.signature) =>
    ((levelRecords d).map Sample.Native.toPacking).flatMap Sample.Packing.inventory
  require ((child.origin.levels childPackings).length ==
      (child.origin.levels (Origin.Packings.none child.origin)).length +
        (routed descriptor).length + (routed dependent).length)
    "owner-level packing records were not built at the owner's levels"
  let nested : Nested registry :=
    [{ owner := parent, frame := { descriptors := [dependent] },
        claims := [.selected dependent [y - DensePoly.C (1 : parent.Value), y - DensePoly.C alpha]
          [1, -1]] ++ Sample.Native.claims [ownerRecord] },
      { owner := child, frame := { values := [beta] },
        claims := [.sign (beta - 1) 1,
          .term (.value beta * .value beta - .value (betaRoot.embed alpha)) 0],
        packings := childPackings },
      { owner := base, frame := { descriptors := [descriptor] },
        claims := [.selected descriptor [x - DensePoly.C (1 : base.Value)] [1]] },
      { owner := parent, frame := { values := [alpha] },
        claims := [.sign (alpha - 1) 1, .term (.value alpha * .value alpha - 2) 0,
          .term ((Sample.Term.value alpha)⁻¹ * 2 - .value alpha) 0,
          .term (2 / Sample.Term.value alpha - .value alpha) 0,
          .term (-Sample.Term.value alpha + 1) (-1)] },
      { owner := small, frame := { values := [epsilon] },
        claims := [.sign epsilon 1, .sign (1 - epsilon) 1,
          .term ((Sample.Term.value epsilon)⁻¹ - 1) 1] }]
  let some (collection, owned) := Nested.export? (.pack rational.infinitesimal) nested
    | throw (IO.userError "nested export rejected accepted claims")
  require ((List.finRange nested.request.length).all fun index =>
      (owned index).sample.replays.length ==
        ((Nested.claims nested index).filter fun
          | .sign _ _ | .term _ _ => false | _ => true).length)
    "owner obligations do not record one replay per selected or packing claim"
  require ((List.finRange nested.request.length).all fun index =>
      index.val != 0 || ((owned index).sample.replays.length == 2 &&
        (owned index).sample.guards.length == (y*y).size + (DensePoly.C alpha).size))
    "the routed owner packing record is missing from the owner's obligations"
  require ((List.finRange nested.request.length).all fun index =>
      index.val != 1 ||
        (((nested.request.owners[index.val]'(by simp [Request.owners])).origin.levels
          (owned index).packings).length == (child.origin.levels childPackings).length))
    "the routed level packing records are missing from the exported obligations"
  let target := collection.shared.input.context
  let some betaFrame := collection.frames[1]? | throw (IO.userError "missing beta frame")
  let some carried := betaFrame.values[0]? | throw (IO.userError "missing carried beta")
  let some alphaFrame := collection.frames[3]? | throw (IO.userError "missing alpha frame")
  let some carriedAlpha := alphaFrame.values[0]? | throw (IO.userError "missing carried alpha")
  let some epsilonFrame := collection.frames[4]? | throw (IO.userError "missing epsilon frame")
  let some carriedEpsilon := epsilonFrame.values[0]? | throw (IO.userError "missing epsilon")
  let z : target.Poly := DensePoly.ofCoeffs #[0, 1]
  let some final := SignDet.Descriptor.validate target.sign target.signature
      { context := target.signature, head := z*z - DensePoly.C carriedAlpha,
        lower := .finite 0, upper := .finite (1+1), indices := [], signs := [] }
    | throw (IO.userError "final-context descriptor failed")
  let some predecessor := collection.frames[0]? | throw (IO.userError "missing alpha-level frame")
  let [fresh] := predecessor.descriptors | throw (IO.userError "missing refreshed descriptor")
  let some carriedRecord := Sample.Native.build? fresh (z*z)
    | throw (IO.userError "refreshed packing failed")
  let carriedPacking := carriedRecord.toPacking
  require (carriedPacking.sign == 1 && carriedPacking.representative == DensePoly.C carriedAlpha)
    "refreshed packing is not the native reduction of z²"
  require (Sample.Packing.build? fresh (z*z) (DensePoly.C carried)).isNone
    "a packing with a nonzero difference was accepted"
  require (Sample.Packing.build? fresh (z*z) (DensePoly.C carriedAlpha)).isSome
    "the native representative of z² was rejected"
  require (Sample.Packing.build? fresh (z*z) (z*z)).isSome
    "the unreduced representative z² was rejected"
  let claims : List (Sample.Claim target) :=
    [.term (.value carried * .value carried - .value carriedAlpha) 0,
      .sign (carried - carriedEpsilon) 1,
      .selected final [z - DensePoly.C carried, z - DensePoly.C carriedEpsilon] [0, 1],
      .packing carriedPacking]
  let some reached := Sample.check? claims
    | throw (IO.userError "final-context claims rejected")
  require (reached.guards.length == 5 + (z*z).size + (DensePoly.C carriedAlpha).size &&
      reached.replays.length == 2)
    "final-context obligations do not match the checked claims"
  require (Sample.check? [.selected final [z - DensePoly.C carried] [1]]).isNone
    "final-context check accepted a false selected-sign claim"
  require (Sample.check? [.term (.value carried * .value carried - .value carriedAlpha) 1]).isNone
    "final-context check accepted a false arithmetic sign"
  require (Sample.check? [.term (Sample.Term.inv (0 : Sample.Term target)) 0]).isNone
    "an inverse of zero was accepted"
  require (Sample.check? [.term (1 / (0 : Sample.Term target)) 0]).isNone
    "a division by zero was accepted"
  require (Nested.exportReconciled? (.pack rational.infinitesimal) nested).isSome
    "reconciled nested export rejected accepted claims"
  let refuted : Nested registry :=
    [{ owner := child, frame := { values := [beta] }, claims := [.sign (beta - 1) (-1)] }]
  require (Nested.export? (.pack rational) refuted).isNone
    "nested export accepted a false owner sign claim"
  let wrong : Nested registry :=
    [{ owner := parent, frame := { descriptors := [dependent] },
        claims := [.selected dependent [y - DensePoly.C (1 : parent.Value)] [-1]] }]
  require (Nested.export? (.pack rational) wrong).isNone
    "nested export accepted a false selected-sign claim"
  require (Nested.exportReconciled? (.pack rational) refuted).isNone
    "reconciled nested export accepted a false owner sign claim"
  require (Nested.exportReconciled? (.pack rational) wrong).isNone
    "reconciled nested export accepted a false selected-sign claim"
  -- Matched controls: the same owners, frames and base with the true sign, so each rejection
  -- above is caused by the false claim.
  let refutedControl : Nested registry :=
    [{ owner := child, frame := { values := [beta] }, claims := [.sign (beta - 1) 1] }]
  let wrongControl : Nested registry :=
    [{ owner := parent, frame := { descriptors := [dependent] },
        claims := [.selected dependent [y - DensePoly.C (1 : parent.Value)] [1]] }]
  require ((Nested.export? (.pack rational) refutedControl).isSome &&
      (Nested.exportReconciled? (.pack rational) refutedControl).isSome)
    "nested export rejected the true owner sign claim"
  require ((Nested.export? (.pack rational) wrongControl).isSome &&
      (Nested.exportReconciled? (.pack rational) wrongControl).isSome)
    "nested export rejected the true selected-sign claim"

#eval run

/-- The fixture's completeness consumer: any successful export of a nested
input, together with accepted final-context claims, has one ordinary reader at
which every owner claim and every final-context claim holds, and which, pulled
back through each owner's inclusion, binds every level of that owner's stored
suffix and every packing record the input supplied there: each level's
generator is read as a root of its descriptor. In the run above this covers
the `√2` and `√α` levels of `β`'s owner. -/
theorem export_holds {reg : BaseContext.Registry} {base : BaseContext.PackedContext reg}
    {nested : Nested reg}
    {collection : Collection base nested.request} {owned : nested.request.Obligations}
    (exported : Nested.export? base nested = some (collection, owned))
    (following : base.Realization)
    (claims : List (Sample.Claim collection.shared.input.context))
    {reached : Sample.Obligations collection.shared.input.context}
    (checked : Sample.check? claims = some reached) :
    ∃ read : collection.shared.input.context.Value → ℝ,
      ∃ domain : collection.shared.input.context.Value → Prop,
      (∀ claim ∈ claims, claim.Holds read) ∧
      ∀ index : Fin nested.request.length,
        let inclusion := collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩
        let origin := (nested.request.owners[index.val]'(by simp [Request.owners])).origin
        (∀ claim ∈ Nested.claims nested index, claim.Holds fun a => read (inclusion.value a)) ∧
        origin.Bound (fun a => read (inclusion.value a)) (fun a => domain (inclusion.value a)) ∧
        origin.Packed (fun a => read (inclusion.value a)) (fun a => domain (inclusion.value a))
          (Nested.packings nested index) := by
  obtain ⟨gathered, ownerChecked⟩ := Nested.export?_spec exported
  obtain ⟨read, domain, -, -, -, -, -, -, levels, -, final, owners⟩ :=
    collection.realizeClaims following gathered (.none _) claims checked _
      (fun index => (Nested.check?_eq ownerChecked index).1)
  refine ⟨read, domain, final, fun index => ⟨owners index, (levels index).2.1, ?_⟩⟩
  rw [← (Nested.check?_eq ownerChecked index).2]
  exact (levels index).2.2.1

/-- The fixture's carried-generator consumer: when the nested request contains
a selected root's request, every packing record checked in the final context at
that root's refreshed descriptor holds at the root's carried generator, at the
same reader as every other claim. In the run above this is `z² ≡ α` at the
carried `β`. -/
theorem packed_holds {reg : BaseContext.Registry} {base : BaseContext.PackedContext reg}
    {nested : Nested reg}
    {collection : Collection base nested.request} {owned : nested.request.Obligations}
    (exported : Nested.export? base nested = some (collection, owned))
    (following : base.Realization)
    {parent : Context reg} (root : Root parent)
    (descriptor : SignDet.Descriptor parent.Value Signature parent.sign parent.signature)
    (selection : root.selection = .selected descriptor)
    {pre post : Request reg} (split : nested.request = pre ++ rootRequest root ++ post)
    (claims : List (Sample.Claim collection.shared.input.context))
    {reached : Sample.Obligations collection.shared.input.context}
    (checked : Sample.check? claims = some reached) :
    ∃ read : collection.shared.input.context.Value → ℝ,
      (∀ claim ∈ claims, claim.Holds read) ∧
      ∃ (predecessor child : Frame collection.shared.input.context)
        (fresh : SignDet.Descriptor collection.shared.input.context.Value Signature
          collection.shared.input.context.sign collection.shared.input.context.signature)
        (value : collection.shared.input.context.Value),
        collection.frames[pre.length]? = some predecessor ∧
        collection.frames[pre.length + 1]? = some child ∧
        predecessor.descriptors = [fresh] ∧ child.values = [value] ∧
        ∀ entry : Sample.Packing fresh, .packing entry ∈ claims →
          entry.Equation read (read value) := by
  obtain ⟨gathered, ownerChecked⟩ := Nested.export?_spec exported
  obtain ⟨read, -, -, -, -, -, -, selected, -, -, final, -⟩ :=
    collection.realizeClaims following gathered (.none _) claims checked _
      (fun index => (Nested.check?_eq ownerChecked index).1)
  obtain ⟨predecessor, child, fresh, value, first, second, only, values, packed⟩ :=
    collection.packed selected root descriptor selection split
  exact ⟨read, final, predecessor, child, fresh, value, first, second, only, values,
    fun entry member => packed entry (final _ member)⟩

end Hex.RealClosure.Tower.Live.SampleExportTests

/-- info: 'Hex.RealClosure.Tower.Live.SampleExportTests.export_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.SampleExportTests.export_holds

/-- info: 'Hex.RealClosure.Tower.Live.SampleExportTests.packed_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.SampleExportTests.packed_holds
