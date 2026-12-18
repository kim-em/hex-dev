/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.TowerRefinement
public import HexRealClosure.TowerCatalog
public import HexRealClosure.TowerOrder
public import HexRealClosure.TowerSplit
public meta import HexRealClosure.TowerRefinement
public meta import HexRealClosure.TowerCatalog
public meta import HexRealClosure.TowerOrder
public meta import HexRealClosure.TowerSplit

/-!
# Tower refinement conformance checks

Checks `Context.refine`, which replaces a reducible non-monic defining polynomial by a factor, over
the algebraic predecessor `ℚ(√2)` and over `ℚ`, together with transport of values, polynomials and
a later root, and `Split.build?`, which persists the split of `(X² - 2)(X² - 3)` at `√2` when
inverting `X² - 3`.

- **Oracle:** none (expected values are hand-determined root equations, inverses and order, and
  round-trips of values written by the code under test)
- **Mode:** always
- **Covered operations:**
  - `Context.refine`
  - `buildReencoding`
  - `transport`
  - `mapPoly`
  - `mapRaw`
  - `later?`
  - `polynomial`
  - `pack`
  - `Split.build?`
  - `Split.inclusion`
- **Covered properties:**
  - refinement changes the signature and transports the root `β = √√2` to the refined generator,
    preserving `β² = √2`, inverses, a noncanonical one, zero and `β < 3`
  - polynomial transport keeps degree and roots
  - the refined context reads its own values and rejects values of the original context
  - a later root over the refined context is rebound to the refined signature, keeps its equation
    and inverse, and its stale descriptor is rejected
  - over `ℚ`, refinement to the fractional factor `(X² - 2)/2` keeps an unreduced `x⁷`
  - the split re-encodes `√2` by `X² - 2`, rebuilds the downstream root `√√2`, transports the
    submitted values, polynomial and root with their equations and order, maps an unsubmitted
    old inverse and the operand's inverse through `Split.inclusion`, keeps the old context valid,
    and rejects an old packet and a stale descriptor binding in the new context
  - `Refinement.mk` and `Later.mk` are not accessible
- **Covered edge cases:**
  - a non-monic reducible defining polynomial `3(Y² - √2)(Y - 3)`
  - a fractional non-monic factor
  - an element that is zero at the root but not as a polynomial
  - a split operand with constant gcd, and one vanishing at the root, both return `none`
-/

namespace Hex.RealClosure.Tower.RefinementTests
open SignDet

private def registry : BaseContext.Registry := fun _ => none

/-- Change a nonmonic reducible definition over an actual algebraic predecessor
while retaining the selected root, inverse, noncanonical one and polynomials. -/
private def sample : Option (Array Bool) :=
  let base := Context.base (BaseContext.rational registry)
  let two : base.Value := 1 + 1
  let raw₁ : RawDescriptor base.Value Signature :=
    { context := base.signature, head := DensePoly.ofCoeffs #[-two, 0, 1],
      lower := .finite 1, upper := .finite two, indices := [], signs := [] }
  (Descriptor.validate base.sign base.signature raw₁).bind fun d₁ =>
  let first := base.adjoin d₁
  let alpha := first.generator
  let three : first.context.Value := 1 + 1 + 1
  let x : DensePoly first.context.Value := DensePoly.ofCoeffs #[0, 1]
  let cofactor := DensePoly.ofCoeffs #[-alpha, 0, 1]
  let raw₂ : RawDescriptor first.context.Value Signature :=
    { context := first.context.signature,
      head := DensePoly.scale three (cofactor * (x - DensePoly.C three)),
      lower := .finite 1, upper := .finite (1 + 1), indices := [], signs := [] }
  (Descriptor.validate first.context.sign first.context.signature raw₂).bind fun source =>
  let old := first.context.adjoin source
  let beta := old.generator
  let below := beta - old.embed three
  let inverse := below⁻¹
  let semanticOne := below * inverse
  let zero := beta * beta - old.embed alpha
  ((source.buildReencoding cofactor (.finite 1) (.finite (1 + 1))).toOption).bind fun result =>
  result.bind fun encoding =>
  let refinement := first.context.refine encoding
  let next := refinement.extension.context
  let newBeta := refinement.transport beta
  let newBelow := refinement.transport below
  let newInverse := refinement.transport inverse
  let p : DensePoly old.context.Value :=
    DensePoly.ofCoeffs #[beta * below, -(beta + below), semanticOne]
  let converted := refinement.mapPoly p
  let oldPacket := old.context.write semanticOne
  let newPacket := next.write (refinement.transport semanticOne)
  let raw₃ : RawDescriptor old.context.Value Signature :=
    { context := old.context.signature, head := DensePoly.ofCoeffs #[-beta, 0, 1],
      lower := .finite 1, upper := .finite (1 + 1), indices := [1], signs := [1] }
  (Descriptor.validate old.context.sign old.context.signature raw₃).bind fun later =>
  (refinement.later? later).map fun moved =>
  let convertedLater := moved.descriptor
  let oldThird := old.context.adjoin later
  let third := moved.extension
  let laterInverse := (oldThird.generator - oldThird.embed beta)⁻¹
  let movedInverse := moved.transport laterInverse
  let stale := { refinement.mapRaw later with context := old.context.signature }
  #[
    decide (old.context.signature ≠ next.signature),
    next.equal (newBeta * newBeta) (refinement.extension.embed alpha),
    next.equal (newBelow * newInverse) 1,
    decide (semanticOne ≠ 1), next.equal (refinement.transport semanticOne) 1,
    decide (zero = 0), decide (refinement.transport zero = 0),
    decide (converted.natDegree = p.natDegree),
    next.equal (converted.eval newBeta) 0,
    decide (old.context.compare beta (old.embed three) = .lt),
    decide (next.compare newBeta (refinement.extension.embed three) = .lt),
    (old.context.read oldPacket).toOption.isSome,
    (next.read oldPacket).toOption.isNone,
    (next.read newPacket).toOption.isSome,
    next.equal newBeta refinement.extension.generator,
    decide (convertedLater.raw.context = next.signature),
    (Descriptor.validate next.sign next.signature stale).isNone,
    third.context.equal (third.generator * third.generator) (third.embed newBeta),
    third.context.equal
      ((third.generator - third.embed newBeta) * movedInverse) 1]

/--
info: some #[true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]
-/
#guard_msgs in
#eval sample

/-- Direct refinement over the rational base into a fractional nonmonic
head keeps general stored representatives without a degree bound. -/
private def baseSample : Option (Array Bool) :=
  let base := Context.base (BaseContext.rational registry)
  let two : base.Value := 1 + 1
  let three : base.Value := two + 1
  let x : DensePoly base.Value := DensePoly.ofCoeffs #[0, 1]
  let factor := x * x - DensePoly.C two
  let raw : RawDescriptor base.Value Signature :=
    { context := base.signature, head := DensePoly.scale three (factor * (x - DensePoly.C three)),
      lower := .finite 1, upper := .finite two, indices := [], signs := [] }
  (Descriptor.validate base.sign base.signature raw).bind fun source =>
  let old := base.adjoin source
  let half : base.Value := 1 / two
  ((source.buildReencoding (DensePoly.scale half factor) (.finite 1) (.finite two)).toOption).bind fun result =>
  result.map fun encoding =>
  let refinement := base.refine encoding
  let next := refinement.extension.context
  let root := refinement.transport old.generator
  let p := DensePoly.natPow x 7
  let packed := refinement.extension.pack p
  let packet := next.write packed
  #[next.equal (root * root) (refinement.extension.embed two),
    decide (refinement.polynomial root = x),
    decide ((refinement.polynomial packed).natDegree = 7),
    (next.read packet).toOption.isSome,
    (old.context.read packet).toOption.isNone,
    decide (old.context.signature ≠ next.signature)]

/-- info: some #[true, true, true, true, true, true] -/
#guard_msgs in
#eval baseSample

#check_failure Tower.Refinement.mk
#check_failure Later.mk

/-- Persist the split of `(X² - 2)(X² - 3)` at `√2` when inverting `X² - 3`,
with the downstream root `γ = √√2` and a submitted frame containing `γ`, `α`,
`Z² - γ` and the root `√γ`. -/
private def splitSample : Option (Array Bool) :=
  let base := Context.base (BaseContext.rational registry)
  let two : base.Value := 1 + 1
  let three : base.Value := two + 1
  let x : DensePoly base.Value := DensePoly.ofCoeffs #[0, 1]
  let raw₁ : RawDescriptor base.Value Signature :=
    { context := base.signature,
      head := (x * x - DensePoly.C two) * (x * x - DensePoly.C three),
      lower := .finite 1, upper := .finite (three / two), indices := [], signs := [] }
  (Descriptor.validate base.sign base.signature raw₁).bind fun d₁ =>
  let first := base.adjoin d₁
  let alpha := first.generator
  let raw₂ : RawDescriptor first.context.Value Signature :=
    { context := first.context.signature, head := DensePoly.ofCoeffs #[-alpha, 0, 1],
      lower := .finite 1, upper := .finite (1 + 1), indices := [1], signs := [1] }
  (Descriptor.validate first.context.sign first.context.signature raw₂).bind fun d₂ =>
  let second := first.context.adjoin d₂
  let gamma := second.generator
  let raw₃ : RawDescriptor second.context.Value Signature :=
    { context := second.context.signature, head := DensePoly.ofCoeffs #[-gamma, 0, 1],
      lower := .finite 1, upper := .finite (1 + 1), indices := [1], signs := [1] }
  (Descriptor.validate second.context.sign second.context.signature raw₃).bind fun d₃ =>
  let empty : Suffix base := .nil
  let later : Suffix first.context := .root d₂ .nil
  let old := second.context
  let oldAlpha := second.embed alpha
  let operand := oldAlpha * oldAlpha - second.embed (first.embed three)
  let unsubmitted := (gamma - second.embed (first.embed three))⁻¹
  let frame : Live.Frame old :=
    { values := [gamma, oldAlpha], polynomials := [DensePoly.ofCoeffs #[-gamma, 0, 1]],
      descriptors := [d₃] }
  let q := x * x - DensePoly.C three
  let constant := x - DensePoly.C three
  (Split.build? empty d₁ later q frame).bind fun split =>
  match split.frame.values, split.frame.descriptors with
  | [movedGamma, movedAlpha], [movedRoot] =>
    let next := split.rebuilt.result.context
    let map := split.inclusion.value
    let fourth := next.adjoin movedRoot
    let stale := { movedRoot.raw with context := old.signature }
    some #[
      decide (split.head.natDegree = 2), decide (d₁.raw.head.natDegree = 4),
      decide (split.encoding.target.raw.head.natDegree = 2),
      decide (old.signature ≠ next.signature),
      next.equal movedAlpha (map oldAlpha), next.equal movedGamma (map gamma),
      next.equal (movedAlpha * movedAlpha) (map (second.embed (first.embed two))),
      next.equal (movedGamma * movedGamma) movedAlpha,
      decide (next.compare movedGamma 1 = .gt),
      decide (next.compare movedAlpha (map (second.embed (first.embed (three / two)))) = .lt),
      fourth.context.equal (fourth.generator * fourth.generator) (fourth.embed movedGamma),
      next.equal (map unsubmitted * (movedGamma - map (second.embed (first.embed three)))) 1,
      next.equal (map operand⁻¹) (map operand)⁻¹,
      next.equal (map operand⁻¹ * map operand) 1,
      old.equal (gamma * gamma) oldAlpha, old.equal (operand * operand⁻¹) 1,
      (old.read (old.write gamma)).toOption.isSome,
      (next.read (old.write gamma)).toOption.isNone,
      (next.read (next.write movedGamma)).toOption.isSome,
      (Descriptor.validate next.sign next.signature stale).isNone,
      (Split.build? empty d₁ later constant frame).isNone,
      (Split.build? empty d₁ later (x * x - DensePoly.C two) frame).isNone]
  | _, _ => none

#guard splitSample == some (Array.replicate 22 true)

end Hex.RealClosure.Tower.RefinementTests
