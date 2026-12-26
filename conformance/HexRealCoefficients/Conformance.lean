/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealCoefficients
public meta import HexRealCoefficients
public import HexRCF.RealCoefficientTactic
public import HexRCF.RealCoefficientCommonField
public import HexRCF.AlgebraicRoots
public import HexRCF.FiniteDefault
public import HexRCF.FieldSelectionConformance
public import HexRCF.CheckedConversions
public import HexRCF.NativeSpecializeConformance
public import HexRCF.FrozenReplay
public import HexRCF.FiniteCoordinates
public import HexRCF.FiniteSourceTactic
public import HexRCF.FiniteProduction
public import HexRCF.FiniteFieldCells
public import HexRCF.PreparedCoefficients
public import HexRCF.RegisteredConstants
public import HexRCF.MixedConstants
public import HexRCF.PolynomialTactic
public import HexRCF.NamedConstants
public import HexRCF.CoarseConstants
public import HexRealTactic.Pi
public import HexRealCoefficients.PipelineCases
public import HexRealCoefficients.Fixtures

/-!
# HexRealCoefficients conformance

The cases live in the `conformance/HexRCF` modules imported above, which
elaborate their checks in their own import environments; registrations of
`Real.pi` and `Real.exp 1` differ between those modules, so each provider is
exercised where it is registered. The packet-replay, adapter, prover-input and
realization cases are in non-`module` files of the same `HexConformance`
library and are named below without being imported: `MaximalCoefficients`,
`FieldSpecializeConformance`, `CellReplay.Check`, `CellBuildConformance`,
`SectionReplayConformance`, `PointReplayConformance`,
`RealCoefficientsConformance`, `RealFormulaConformance` and `Realization`.
`PipelineCases` adds a raw source through the public exact pipeline. This
module adds direct checks of the fixed request ladder, the shipped `π`
enclosures, the `RealFormula` adapter, the common-field core, refutation replay
and complete production.

Every expected value is derived from the contract in the library SPEC or the
documented interface of the operation (a completed square, a sign, a root, an
exact field identity, a named error), never by running the operation. Sizes stay below the upper end of
SPEC/testing.md § Profile sizes: each tactic case and each frozen proof is
replayed by the kernel, so a goal costs kernel time that grows with the field
degree and the number of cells; the guarded frozen-replay source uses a
common field of degree 8 (`FrozenReplay`). Larger inputs belong to the
benchmarks (`bench/HexRCF`), not to this merge-gating module.

**Oracle:** none. No operation emits fixtures for an external oracle.

**Mode:** always.

**Covered operations:**

* `rcf` through `HexRealCoefficients.Basic`, whose registered handlers are
  exactly `CommonTactic.dispatch` and `Tactic.supplied`, in
  that order (`NamedConstants`): with exact algebraic coefficients
  (`RealCoefficientTactic`, `RealCoefficientCommonField`, `AlgebraicRoots`,
  `FiniteDefault`), checked through tactic outcomes, not through which
  internal route decided them, except that the selected-root route is checked
  by the closing lemma in its proof term (§ Selected-root route); with registered constants through
  `Tactic.supplied` (`RegisteredConstants`, `MixedConstants`,
  `PolynomialTactic`, `NamedConstants`, `CoarseConstants`); and through
  `HexRealTactic` with the shipped `HexRealCoefficients.Pi` registration
  (`HexRealTactic.Pi`);
* `Reify.prepare`: coordinate order, shared-subject splitting and divisor
  inventory (`MaximalCoefficients`, `RealCoefficientsConformance`);
* `Selected.real`, `Selected.field`, `Coefficients.ofField`, `.toReal`
  coefficients, `AlgebraicRoot.identify` and
  `RepresentationSpecialize.polynomial` (`FieldSelectionConformance`,
  `CheckedConversions`, `NativeSpecializeConformance`,
  `FieldSpecializeConformance`, `AlgebraicRoots`, `MixedConstants`);
* `CommonPrepare.prepare`, `FieldProgram.run` and `CommonPrepare.Common.input`
  (below);
* `Coefficients.prepare` and the `Coordinates` methods `build`, `check`,
  `buildTotal`, `proveTotal` and `checkDomains` (below, and
  `FiniteCoordinates`) and `prove` (`FiniteSourceTactic`);
  `FieldBuild.produceWithin`, `FieldCells.produce`, `FieldCells.check`,
  `FieldCells.forall_formula`, `FieldCells.exists_formula`,
  `Replay.buildCellsTotal` and `Replay.checkCells` (`FrozenReplay`,
  `PipelineCases`, `FiniteCoordinates`, `FiniteProduction`, `FiniteFieldCells`,
  `PreparedCoefficients`, and below);
* `FieldLiteral.throwRefuted`, the report of a false fixed-field verdict
  (below);
* the fixed-field API `Coefficients.prepareField`, the `Environment` methods
  `prove`, `transport`, `checkDomains`, `proveReplay` and `proveTotalReplay`,
  `Replay.check` and
  `Replay.check_sound` (`PreparedCoefficients`, `AlgebraicRoots`) and the packet
  checkers `CellReplay`, `CompleteReplay`, `SectionReplay`, `PointReplay`
  (`CellReplay.Check`, `CellBuildConformance`, `SectionReplayConformance`,
  `PointReplayConformance`);
* `@[rcf_constant]` registration and `Finite.prepare`, `Finite.build`,
  `Finite.check`, `Finite.requests`, `AlgebraicBounds.enclose` and the
  reduced targets of `Relations.reduce?` (`RegisteredConstants`,
  `MixedConstants`, `PolynomialTactic`, `NamedConstants`, `CoarseConstants`,
  and below);
* the shipped `HexRealCoefficients.Pi` registration (below and
  `HexRealTactic.Pi`);
* `RealFormula.ofPoly`, `ofCmp`, `ofFormula`, `bound`, `guard`,
  `ofSentence`, `toSentence?`, `decide?` and the adapter `check_sound`
  (`RealFormulaConformance`, and below);
* `Realization.exists_real` (`Realization`).

**Covered properties:**

* every accepted goal is closed by a kernel-checked proof of the original
  target, and false sentences produce a replayed false verdict rather than a
  proof;
* a false fixed-field verdict is reported only after its refutation replays;
  an ordinary replay failure is reported as a sentence that may be false, which
  is not a verdict, while exhaustion of the caller's heartbeats (an injected
  heartbeat exception), interruption and a failed invariant propagate, and a declaration the replay adds is discarded on
  success and on failure;
* `CommonPrepare.prepare` accepts exactly the leaves whose source polynomial
  and square select their anchor, deduplicates repeated anchors (a single
  distinct anchor is its own generator), and gives each leaf its field
  polynomial evaluated at the anchor;
* `FieldProgram.run` computes the field arithmetic of its nodes (sum,
  difference, negation, product, quotient and rational literals), refuses a
  value above its bits limit, a product or inverse above its work limit and a
  division by zero at the dividing node, and, when every divisor is nonzero,
  agrees with the unguarded evaluation at limits `FieldProgram.need`
  (`FieldProgram.run_eq`);
* `Common.input` refuses the first original divisor whose value is zero, in
  divisor order, and otherwise binds the given coefficients, divisors,
  formula and quantifier;
* `Coordinates.proveTotal` returns kernel-checked proofs of the original
  goal for the committed true sentences and emits the fixed-field false
  diagnostic for the committed false sentence; the end-to-end case observes
  the diagnostic, and the `FieldLiteral.throwRefuted` cases check how the
  report depends on the replay outcome;
* `Coordinates.checkDomains` accepts prepared coordinates and refuses ones
  whose original divisor proofs were dropped, and `Coordinates.buildTotal`
  refuses the latter with the same diagnostic;
* frozen certificates are rejected after tampering with signs, rows,
  coefficient subjects, provider versions, precision requests, divisor guards
  and enclosure observations;
* the request ladder is `2⁻⁴, 2⁻⁸, 2⁻¹⁶, 2⁻³², 2⁻⁶⁴`, each the square of the
  previous one;
* the shipped `π` enclosure is Mathlib's twenty-digit interval for requests at
  `2⁻⁶⁰` and above, and below it is a different enclosure (the SPEC's Machin
  series; the cases check its selection and width, not its derivation) of
  width at most the request, strictly narrower at `2⁻⁸⁰` than at `2⁻⁶¹` and at
  `2⁻¹²⁰` than at `2⁻⁸⁰`;
* `RealFormula.bound q` is the positive-denominator polynomial of `x - q`;
* translated polynomials round-trip; translated sentences agree pointwise
  with their sources, and for the committed unbounded sentences the reverse
  translation returns the original, and for the committed bounded sentences
  it returns the unbounded sentence with the explicit guard (`2x + 3 > 0` and
  `2x - 1 ≤ 0` for `(-3/2, 1/2]`);
* an accepted RCF certificate for a translated sentence proves the shared
  sentence (`RealFormula.check_sound`).
* a polynomial certificate whose replay reached the maximum recursion depth is not
  replayed again at a later request (`PolynomialLiteral.replayKey`), and a provider
  failure that no request retries ends the handler in its first round while another
  enclosure is deferred (below).

**Covered edge cases:**

* rational fallback, repeated and shared roots, wrong conjugates and negative
  generators;
* a source polynomial that does not vanish at the anchor, the square of a
  conjugate, and a repeated anchor;
* cancelled and exactly zero divisors, and a zero node divided by;
* zero bits and zero work limits;
* empty half-open domains and empty formulas;
* singleton bounds, duplicate and missing providers, stale versions and
  resource declines;
* nested quantifiers rejected by the adapter, and zero and negative inputs
  to `RealFormula.bound`;
* the open-endpoint infinitesimal witness, and a negated formula whose row
  fails the truth premise;
* an existential whose witness lies outside the coefficient field.
-/

namespace Hex.RCF.RealCoefficients.Conformance

open Hex.RCF.RealCoefficients

/-! ## Request ladder -/

#guard Finite.requests == #[1 / 2 ^ 4, 1 / 2 ^ 8, 1 / 2 ^ 16, 1 / 2 ^ 32, 1 / 2 ^ 64]
#guard (List.range 4).all fun i => Finite.requests[i + 1]! == Finite.requests[i]! ^ 2

/-! ## Shipped `π` enclosures -/

private def width (b : Hex.OrderedFn.Oracle.Bounds) : Rat := b.upper - b.lower

/-- info: 2 -/
#guard_msgs in
#eval pi.version
#guard piDigits.lower == 314159265358979323846 / 10 ^ 20
#guard piDigits.upper == 314159265358979323847 / 10 ^ 20
#guard (pi.approximation (1 / 2 ^ 4)).lower == piDigits.lower
#guard (pi.approximation (1 / 2 ^ 4)).upper == piDigits.upper
#guard (pi.approximation (1 / 2 ^ 60)).lower == piDigits.lower
#guard (pi.approximation (1 / 2 ^ 60)).upper == piDigits.upper
#guard (pi.approximation (1 / 2 ^ 61)).lower != piDigits.lower
#guard width (pi.approximation (1 / 2 ^ 61)) ≤ 1 / 2 ^ 61
#guard width (pi.approximation (1 / 2 ^ 80)) ≤ 1 / 2 ^ 80
#guard width (pi.approximation (1 / 2 ^ 80)) < width piDigits
#guard piDigits.lower ≤ (pi.approximation (1 / 2 ^ 80)).lower
#guard (pi.approximation (1 / 2 ^ 80)).upper ≤ piDigits.upper
#guard width (pi.approximation (1 / 2 ^ 80)) < width (pi.approximation (1 / 2 ^ 61))
#guard width (pi.approximation (1 / 2 ^ 120)) ≤ 1 / 2 ^ 120
#guard width (pi.approximation (1 / 2 ^ 120)) < width (pi.approximation (1 / 2 ^ 80))

/-! ## Guard polynomial -/

open Hex.RCF.RealFormula in
#guard bound (3 / 2) == MvPoly.C 2 * MvPoly.X 0 - MvPoly.C 3
open Hex.RCF.RealFormula in
#guard bound 0 == MvPoly.C 1 * MvPoly.X 0 - MvPoly.C 0
open Hex.RCF.RealFormula in
#guard bound (-3 / 2) == MvPoly.C 2 * MvPoly.X 0 - MvPoly.C (-3)

/-! ## Adapter -/

section Adapter
open Hex.RCF.RealFormula

private def cubic : ZPoly := DensePoly.ofCoeffs #[(-1 : Int), -1, 0, 1]
private def cubicSentence : Hex.RCF.Sentence := .existsReal (.atom ⟨cubic, .eq⟩)
private def positive : Hex.RCF.Sentence :=
  .forallReal (.atom ⟨DensePoly.ofCoeffs #[(1 : Int), 0, 1], .gt⟩)

#guard toSentence? (ofSentence cubicSentence) == some cubicSentence
#guard toSentence? (ofSentence positive) == some positive
#guard toSentence? (.quant .forallReal (.quant .existsReal (.matrix .tt))) == none

private def lo : Dyadic := Dyadic.ofInt (-3) >>> (1 : Int)
private def hi : Dyadic := Dyadic.ofInt 1 >>> (1 : Int)
private def guarded : Hex.RCF.Formula :=
  .and (.atom ⟨DensePoly.ofCoeffs #[(3 : Int), 2], .gt⟩)
    (.atom ⟨DensePoly.ofCoeffs #[(-1 : Int), 2], .le⟩)

#guard toSentence? (ofSentence (.existsIoc lo hi (.atom ⟨cubic, .eq⟩))) ==
  some (.existsReal (.and guarded (.atom ⟨cubic, .eq⟩)))
#guard toSentence? (ofSentence (.forallIoc lo hi (.atom ⟨cubic, .eq⟩))) ==
  some (.forallReal (.or (.not guarded) (.atom ⟨cubic, .eq⟩)))

#guard (Hex.RCF.build? cubicSentence).any fun r => r.certificate.check cubicSentence
#guard (Hex.RCF.build? positive).any fun r => r.certificate.check positive

-- `decide?` decides an eligible translated sentence and declines ineligible shared input.
-- `x ^ 2 + 1 > 0` everywhere and `x ^ 3 - x - 1` has odd degree, so both hold; no `x` has
-- `x ^ 2 + 1 < 0`.
#guard decide? (ofSentence positive) == some true
#guard decide? (ofSentence cubicSentence) == some true
#guard decide? (ofSentence (.forallReal (.atom ⟨DensePoly.ofCoeffs #[(1 : Int), 0, 1], .lt⟩)))
  == some false
-- Adversarial: two quantifiers, or none, are outside the adapter's one-quantifier fragment.
#guard decide? (.quant .forallReal (.quant .existsReal (.matrix .tt))) == none
#guard decide? (.matrix .tt) == none

end Adapter

/-! ## Common-field preparation

`CommonPrepare.prepare` accepts a leaf exactly when its source polynomial vanishes at the
anchor and the anchor lies strictly inside the disc of the source square (`Leaf.Selects`).
A single distinct anchor is its own generator, written `x` in its own field. The anchor
here is `√2`, the selected positive root of `x ^ 2 - 2`. -/

section Common
open Hex

private def sqrtTwo : RealAlgebraicNumber :=
  Selected.real SquareTwo.polynomial SquareTwo.square (by decide +kernel) (by decide +kernel)
    (by rfl) (by decide) (by decide) SquareTwo.checked SquareTwo.squarefree (by decide +kernel)

private def generatorPoly : DensePoly Rat := DensePoly.ofList [0, 1]
private def squarePoly : DensePoly Rat := DensePoly.ofList [0, 0, 1]
private def sourcePoly : DensePoly Rat := DensePoly.ofList [-2, 0, 1]

/-- The source data of `√2` as a leaf whose value is `field (√2)`. -/
private def leaf (field : DensePoly Rat) (polynomial : DensePoly Rat := sourcePoly)
    (square : DyadicSquare := SquareTwo.square) : CommonPrepare.Leaf :=
  ⟨sqrtTwo, field, polynomial, square⟩

/-- The square of the conjugate root `-√2`. -/
private def conjugateSquare : DyadicSquare := ⟨Dyadic.ofInt (-181) >>> (7 : Int), 0, 8⟩

/-- Two leaves with the same anchor: `√2` itself and `(√2) ^ 2`. -/
private def pair : Array CommonPrepare.Leaf := #[leaf generatorPoly, leaf squarePoly]

-- Typical: the anchor's own polynomial and square select it.
#guard CommonPrepare.prepare #[leaf generatorPoly] matches .ok _
-- Adversarial: `x ^ 2 - 3` does not vanish at `√2`.
#guard CommonPrepare.prepare #[leaf generatorPoly (DensePoly.ofList [-3, 0, 1])] matches
  .error .presentation
-- Edge: the disc of the square of half-width 1 at `0` has `√2` on its boundary, so the strict
-- margin `2 · 1 ^ 2 - (√2) ^ 2 = 0` refuses it; at half-width 2 the margin is `8 - 2 > 0`.
#guard CommonPrepare.prepare #[leaf generatorPoly sourcePoly ⟨0, 0, 0⟩] matches
  .error .presentation
#guard CommonPrepare.prepare #[leaf generatorPoly sourcePoly ⟨0, 0, -1⟩] matches .ok _
-- Adversarial: every leaf is checked, so a valid first leaf does not admit a second leaf
-- whose source polynomial `x ^ 2 - 3` does not vanish at `√2`.
#guard CommonPrepare.prepare
    #[leaf generatorPoly, leaf squarePoly (DensePoly.ofList [-3, 0, 1])] matches
  .error .presentation
-- Adversarial: the disc of the conjugate `-√2`'s square does not contain `√2`.
#guard CommonPrepare.prepare #[leaf generatorPoly sourcePoly conjugateSquare] matches
  .error .presentation
-- Edge: distinct anchors are kept once each, in order of first occurrence.
#guard CommonPrepare.dedup #[sqrtTwo, CubeTwo.realAlgebraic, sqrtTwo] ==
  #[sqrtTwo, CubeTwo.realAlgebraic]
-- Edge: with a repeated anchor the common field is `ℚ(√2)` itself, both leaves get the
-- generator `x` as their coordinate, and each leaf's value is its field polynomial there:
-- `√2` and `(√2) ^ 2 = 2`.
#guard match CommonPrepare.prepare pair with
  | .ok c => c.p == SquareTwo.polynomial &&
      (c.coordinates.map (·.coeffs)).toList == [generatorPoly, generatorPoly] &&
      ((c.values pair).map (·.coeffs)).toList == [generatorPoly, DensePoly.C 2]
  | .error _ => false

/-! ## Fixed-field programs

`FieldProgram.run` evaluates nodes in order. It declines a value above `Limits.bits`, a
product or inverse above `Limits.work`, and a division whose divisor node is zero, naming
the dividing node.
When every division has a nonzero divisor, limits at least `FieldProgram.need` let it agree
with the unguarded `FieldProgram.plain` (`FieldProgram.run_eq`). -/

private def common : CommonPrepare.Common := CommonPrepare.common #[leaf generatorPoly]
private def leaves : Array common.E := common.values #[leaf generatorPoly]
private def wide : FieldProgram.Limits := ⟨2 ^ 20, 2 ^ 20⟩
private def coeffsOf (values : Array common.E) : List (DensePoly Rat) :=
  (values.map (·.coeffs)).toList

open FieldProgram in
-- `√2`, `√2 · √2 = 2`, `2`, `2 - 2 = 0`, `-√2`, `√2 + -√2 = 0`, `√2 - 2`.
#guard match run wide leaves
    [.leaf 0, .mul 0 0, .rat 2, .sub 1 2, .neg 0, .add 0 4, .sub 0 2] with
  | .ok values => coeffsOf values ==
      [generatorPoly, DensePoly.C 2, DensePoly.C 2, 0, DensePoly.ofList [0, -1], 0,
        DensePoly.ofList [-2, 1]]
  | .error _ => false
open FieldProgram in
-- `1 / √2 = √2 / 2`.
#guard match run wide leaves [.leaf 0, .rat 1, .div 1 0] with
  | .ok values => coeffsOf values == [generatorPoly, DensePoly.C 1, DensePoly.ofList [0, 1 / 2]]
  | .error _ => false
open FieldProgram in
-- Edge: `√2 / (√2 - √2)` divides by the zero value of node 2, reported at node 3.
#guard run wide leaves [.leaf 0, .leaf 0, .sub 0 1, .div 0 2] matches .error (.zero 3)
open FieldProgram in
-- Adversarial: with no work allowed the product is refused, reporting its
-- `PolyQuot.productBits` estimate.
#guard match run ⟨2 ^ 20, 0⟩ leaves [.leaf 0, .mul 0 0] with
  | .error (.work n) => n == PolyQuot.productBits (get leaves 0) (get leaves 0)
  | _ => false
open FieldProgram in
-- Adversarial: with no work allowed the division is refused, reporting the
-- `PolyQuot.inverseBits` estimate of its inverse rather than that of its product.
#guard match run ⟨2 ^ 20, 0⟩ leaves [.leaf 0, .rat 1, .div 1 0] with
  | .error (.work n) => n == PolyQuot.inverseBits (get leaves 0)
  | _ => false
open FieldProgram in
-- Adversarial: with no bits allowed the leaf `√2` itself is refused.
#guard run ⟨0, 2 ^ 20⟩ leaves [.leaf 0] matches .error (.bits _)
open FieldProgram in
-- Limits equal to `need` let the guarded run reproduce the unguarded values (`run_eq`); the
-- one division is by `(√2 + 1 / 3) ^ 5 ≠ 0`.
#guard let nodes := [Node.leaf 0, .rat (1 / 3), .add 0 1, .pow 2 5, .div 0 3]
  match run (need leaves nodes) leaves nodes with
  | .ok values => values == plain leaves nodes
  | .error _ => false

/-! ## Original divisors

`Common.input` refuses the first original divisor whose program value is zero and
otherwise binds the coefficients, divisors and sentence. -/

/-- `√2`, `3`, `0`, `0`. -/
private def program : Array common.E :=
  FieldProgram.plain leaves [.leaf 0, .rat 3, .sub 0 0, .sub 1 1]
private def gtZero : RealFormula.QF 2 := .atom ⟨MvPoly.X 0, .gt⟩

-- Adversarial: the divisors at nodes 2 and 3 are both zero; the first is reported.
#guard common.input program #[0] [0, 3, 2] gtZero .forallReal matches .error (.divisor 3)
#guard common.input program #[0] [0, 2, 3] gtZero .forallReal matches .error (.divisor 2)
-- Typical: the coefficient (node 1, `3`), divisor (node 0, `√2`), formula and quantifier
-- are bound as given.
#guard match common.input program #[1] [0] gtZero .existsReal with
  | .ok input => input.values 0 == FieldProgram.get program 1 &&
      input.divisors == [FieldProgram.get program 0] && input.formula == gtZero &&
      input.quantifier == .existsReal
  | .error _ => false
-- Two coefficients and two divisors are bound in the order given.
#guard match common.input program #[1, 0] [1, 0] (.atom ⟨MvPoly.X 0, .gt⟩) .forallReal with
  | .ok input => input.values 0 == FieldProgram.get program 1 &&
      input.values 1 == FieldProgram.get program 0 &&
      input.divisors == [FieldProgram.get program 1, FieldProgram.get program 0]
  | .error _ => false
-- Edge: no coefficients and no divisors.
#guard match common.input program #[] [] .tt .forallReal with
  | .ok input => input.divisors.isEmpty && input.formula == .tt &&
      input.quantifier == .forallReal
  | .error _ => false

end Common

/-! ## Refutation replay

`FieldLiteral.throwRefuted` reports a false fixed-field verdict only once the refutation has
replayed. An ordinary failure of the replay is reported as a sentence that may be false, which
is not a verdict, with the replay's error appended; a failed invariant propagates unchanged,
and a declaration the replay adds is discarded. -/

section Refutation
open Lean Meta

/-- Run `action` and return the error it throws, with its text. The error is caught at the
underlying `EIO` layer, since Core's handlers rethrow interrupts; this test-only observer
performs no rollback. -/
private meta def caught (action : MetaM Unit) : MetaM (Option (Exception × String)) :=
  fun metaContext metaState coreContext coreState => do
    let result ← try
        action metaContext metaState coreContext coreState
        pure none
      catch error => pure (some error)
    match result with
    | none => pure none
    | some error =>
      let text ← (error.toMessageData.toString : MetaM String) metaContext metaState coreContext
        coreState
      pure (some (error, text))

/-- info: rcf: the universal sentence is false on the prepared cells -/
#guard_msgs in
run_meta do
  let some (_, text) ← caught (FieldLiteral.throwRefuted .forallReal (pure ())) |
    throwError "a replayed refutation returned"
  logInfo text

/-- info: rcf: the existential sentence is false on the prepared cells -/
#guard_msgs in
run_meta do
  let some (_, text) ← caught (FieldLiteral.throwRefuted .existsReal (pure ())) |
    throwError "a replayed refutation returned"
  logInfo text

/--
info: rcf: the existential sentence may be false on the prepared cells, but its refutation was not replayed
replay failed
-/
#guard_msgs in
run_meta do
  let some (_, text) ← caught
      (FieldLiteral.throwRefuted .existsReal (throwError "replay failed")) |
    throwError "a failed refutation returned"
  logInfo text

/-- info: invariant broken -/
#guard_msgs in
run_meta do
  let some (error, text) ← caught
      (FieldLiteral.throwRefuted .forallReal (Hex.RCF.throwInvariant m!"invariant broken")) |
    throwError "an invariant failure returned"
  unless Hex.RCF.invariant error do throwError "the invariant tag was lost: {text}"
  logInfo text

-- Exhaustion of the caller's heartbeats (here an injected heartbeat exception) and
-- interruption in the replay propagate as themselves, not as a sentence that may be false.
-- A fresh allowance exhausted inside the replay is an ordinary replay failure (SPEC).
/-- info: heartbeats: true, interrupt: true -/
#guard_msgs in
run_meta do
  let some (beats, _) ← caught (FieldLiteral.throwRefuted .forallReal
      (Core.throwMaxHeartbeat `rcf.conformance `maxHeartbeats 1)) |
    throwError "heartbeat exhaustion returned"
  let some (stop, _) ← caught (FieldLiteral.throwRefuted .forallReal throwInterruptException) |
    throwError "an interrupt returned"
  logInfo m!"heartbeats: {beats.isMaxHeartbeat}, interrupt: {stop.isInterrupt}"

-- The replay's declaration exists while it runs and is discarded afterwards, whether it
-- succeeds (a replayed verdict) or fails (not a verdict).
/--
info: [rcf: the universal sentence is false on the prepared cells,
 rcf: the universal sentence may be false on the prepared cells, but its refutation was not replayed
 replay failed]
-/
#guard_msgs in
run_meta do
  let name := `Hex.RCF.RealCoefficients.Conformance.replayScratch
  let declare : MetaM Unit := do
    addDecl (.defnDecl {
      name, levelParams := [], type := mkConst ``Nat, value := mkNatLit 0,
      hints := .abbrev, safety := .safe })
    unless (← getEnv).contains name do throwError "the replay's declaration was not added"
  let mut texts := #[]
  for fail in [false, true] do
    let replay := if fail then declare *> throwError "replay failed" else declare
    let some (_, text) ← caught (FieldLiteral.throwRefuted .forallReal replay) |
      throwError "throwRefuted returned"
    if (← getEnv).contains name then throwError "the replay's declaration survived"
    texts := texts.push text
  logInfo m!"{texts}"

end Refutation

/-! ## Complete production

`Coefficients.Coordinates.proveTotal` runs the unbounded producer and checks its frozen
certificate as `Coordinates.check` does. The committed true sentences get kernel-checked
proofs of the original goal and the committed false one the fixed-field false diagnostic,
never a proof; this end-to-end case observes the diagnostic, and the refutation-replay cases
above check how the report depends on the replay outcome. -/

section Total
open Lean Meta Qq

/-- Prepare `target` and prove it through `proveTotal`, with the bisection of the direct
isolation proposal disabled (`rcf.algebraic.directDepth 0`), as `FrozenReplay` does. A
proof is added as the theorem `name`, so the kernel checks it against `target`; otherwise
the error text is returned. -/
private meta def proveTotal (name : Name) (target : Q(Prop)) : MetaM (Option String) := do
  let .ok prepared ← Coefficients.prepare target | throwError "preparation declined"
  unless prepared.polynomial == SquareTwo.polynomial do
    throwError "the coefficient field is not ℚ(√2)"
  try
    let proof ← withOptions (fun o => o.set `rcf.algebraic.directDepth (0 : Nat))
      prepared.proveTotal
    addDecl (.thmDecl { name, levelParams := [], type := target, value := proof })
    pure none
  catch error => pure (some (← error.toMessageData.toString))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
/-- info: [none, none, some (rcf: the universal sentence is false on the prepared cells)] -/
#guard_msgs in
run_meta do
  -- `x ^ 2 ≥ 0` and `1 / √2 > 0`; the divisor `√2` is guarded.
  let guarded ← proveTotal `Hex.RCF.RealCoefficients.Conformance.totalGuarded
    q(∀ x : ℝ, x ^ 2 + 1 / Real.sqrt 2 > 0)
  -- `x = 2 ^ (1 / 4)` is a root of `x ^ 2 - √2`, outside `ℚ(√2)`.
  let root ← proveTotal `Hex.RCF.RealCoefficients.Conformance.totalRoot
    q(∃ x : ℝ, x ^ 2 = Real.sqrt 2)
  -- False at every `x`, since `x ^ 2 + √2 > 0`.
  let refuted ← proveTotal `Hex.RCF.RealCoefficients.Conformance.totalRefuted
    q(∀ x : ℝ, x ^ 2 + Real.sqrt 2 < 0)
  logInfo m!"{[guarded, root, refuted]}"

-- Both proofs use only the standard axioms.
run_meta do
  for name in [`Hex.RCF.RealCoefficients.Conformance.totalGuarded,
      `Hex.RCF.RealCoefficients.Conformance.totalRoot] do
    for axiomName in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on {axiomName}"

-- `Coordinates.checkDomains` validates prepared coordinates and retains no declarations;
-- `Coordinates.buildTotal` refuses coordinates whose divisor proofs were dropped, with the
-- same diagnostic.
/--
info: [none,
 none,
 some (rcf: prepared coefficient environment omitted an original divisor),
 some (rcf: prepared coefficient environment omitted an original divisor)]
-/
#guard_msgs in
run_meta do
  let domains (prepared : Coefficients.Coordinates) : MetaM (Option String) := do
    try prepared.checkDomains; pure none
    catch error => pure (some (← error.toMessageData.toString))
  let .ok guarded ← Coefficients.prepare q(∀ x : ℝ, x ^ 2 + 1 / Real.sqrt 2 > 0) |
    throwError "guarded preparation declined"
  let .ok plain ← Coefficients.prepare q(∀ x : ℝ, x ^ 2 + Real.sqrt 2 > 0) |
    throwError "preparation declined"
  -- Typical: one original divisor `√2` with its proof; edge: no divisor; adversarial: the
  -- proof of the original divisor dropped.
  let before := (← getEnv).constants.map₂.toList.length
  let dropped := {guarded with divisorProofs := #[]}
  let results := [← domains guarded, ← domains plain, ← domains dropped,
    ← (try discard dropped.buildTotal; pure none
      catch error => pure (some (← error.toMessageData.toString)))]
  unless (← getEnv).constants.map₂.toList.length == before do
    throwError "checkDomains retained declarations"
  logInfo m!"{results}"

end Total

/-! ## Frozen-certificate tampering

`Replay.checkCells` checks the exact input binding (`.binding`), then that every original
divisor has a recorded nonzero sign (`.divisor`), then the complete finite envelope of atom
rows, every retained sign certificate included (`.evidence`), before the strict fold.
`Finite.check` checks, in order, the precision request, the source binding, the registry and
its provider versions, the presence of every coefficient and guard enclosure, and then each
enclosure's subject and provider observations; each refusal below is the diagnostic of the
first check the mutation breaks. -/

section Tamper
open Lean Meta Qq Hex.OrderedFn.Oracle

private instance : SquareTwo.polynomial.CheckedIrreducible := SquareTwo.checked
private abbrev tamperHw : atomWitness SquareTwo.polynomial SquareTwo.square := by decide
private abbrev tamperHp : (mahlerPrec SquareTwo.polynomial : Int) ≤ SquareTwo.square.prec := by
  decide
private abbrev tamperRoot :=
  SimpleRoot.ofSquare SquareTwo.polynomial SquareTwo.square tamperHw tamperHp
private theorem tamperReal : SquareTwo.square.meetsRealAxis = true := by decide

private abbrev Frozen :=
  Replay.Certificate SquareTwo.polynomial SquareTwo.square tamperHw tamperHp Unit 1

/-- `√2` as a coordinate of `ℚ(√2)`. -/
private def rootTwo : PolyQuot SquareTwo.polynomial tamperRoot :=
  SquareTwo.coordinate SquareTwo.square tamperHw tamperHp

/-- `∃ x, x ^ 2 = √2` with the original divisor `√2`; true at `x = 2 ^ (1 / 4)`. -/
private def frozen : Replay.Input SquareTwo.polynomial SquareTwo.square tamperHw tamperHp Unit 1 :=
  ⟨fun _ => rootTwo, .atom ⟨MvPoly.X 1 ^ 2 - MvPoly.X 0, .eq⟩, .existsReal, [rootTwo], ()⟩

/-- Replay against `frozen` of its complete certificate after `tamper`. -/
private def replayed (tamper : Frozen → Frozen) : Option (Except Replay.Error Bool) :=
  match Replay.buildCellsTotal frozen tamperReal 0 with
  | .ok cert => some (Replay.checkCells frozen (tamper cert))
  | .error _ => none

-- Typical: the untampered certificate replays to the true verdict.
#guard replayed id == some (.ok true)
-- Adversarial: a certificate bound to the universal sentence is refused for the existential.
#guard replayed (fun c => {c with input := {frozen with quantifier := .forallReal}}) ==
  some (.error .binding)
-- Adversarial: the signs are removed, so the original divisor `√2` has no recorded sign.
#guard replayed (fun c => {c with data := {c.data with signs := {c.data.signs with entries := []}}}) ==
  some (.error .divisor)
-- Adversarial: the atom rows are removed.
#guard replayed (fun c =>
    {c with data := {c.data with rootSigns := {c.data.rootSigns with entries := []}}}) ==
  some (.error .evidence)
-- Adversarial: every root query recorded in the atom rows is shifted by one.
#guard replayed (fun c => {c with data := {c.data with rootSigns := {c.data.rootSigns with
    entries := c.data.rootSigns.entries.map fun row =>
      {row with evidence := row.evidence.map fun query => {query with value := query.value + 1}}}}}) ==
  some (.error .evidence)

/-- A caller constant `√3`, registered here so that the kernel of this module can check its
enclosure proofs. -/
@[irreducible] noncomputable def rootThree : ℝ := Real.sqrt 3

/-- The bounds `[1, 2]` for `√3`, at every request. -/
def rootThreeBounds (_ : Rat) : Bounds := ⟨1, 2, by decide⟩

@[rcf_constant] def rootThreeRegistration : Registration rootThree where
  version := 1
  approximation := rootThreeBounds
  containment δ _ := by
    simp only [rootThree, rootThreeBounds, Contains]
    constructor
    · norm_num [Real.le_sqrt]
    · norm_num [Real.sqrt_le_iff]

-- Each `Finite.check` mutation of a finite certificate for `rootThree` (registered at
-- version 1), with the diagnostic it is refused with; the untampered certificates are
-- accepted.
/--
info: [accepted,
 accepted,
 rcf: enclosure has a different provider subject,
 rcf: finite certificate swaps coefficient subjects,
 rcf: enclosure has a stale provider version,
 rcf: finite certificate has a stale provider version,
 rcf: enclosure has a different provider precision request,
 rcf: finite certificate has a different precision request,
 rcf: finite certificate omits source evidence,
 rcf: enclosure omits or transplants provider observations,
 rcf: enclosure repeats a provider observation]
-/
#guard_msgs in
run_meta do
  let refusal (action : MetaM Expr) : MetaM String := do
    try discard action; pure "accepted"
    catch error => error.toMessageData.toString
  let leaf ← Finite.prepare q(∀ x : ℝ, x ^ 2 + rootThree > 0)
  let leafCert ← Finite.build leaf
  let some evidence := leaf.coefficients[0]? | throwError "missing coefficient enclosure"
  let some observation := evidence.observations[0]? | throwError "missing provider observation"
  let observed (observations : Array Finite.Observation) := Finite.check leaf.source
    {leafCert with prepared := {leaf with coefficients := #[{evidence with observations}]}}
  let guarded ← Finite.prepare q(∀ x : ℝ, x ^ 2 + 1 / rootThree > 0)
  let guardedCert ← Finite.build guarded
  let retagged (prepared : Finite.Prepared) := Finite.check guarded.source
    {guardedCert with prepared}
  let results := [
    ← refusal (Finite.check leaf.source leafCert),
    ← refusal (Finite.check guarded.source guardedCert),
    -- Coefficient subjects.
    ← refusal (observed #[{observation with subject := q((2 : ℝ))}]),
    ← refusal (retagged {guarded with coefficients := guarded.coefficients.map fun evidence =>
      {evidence with source := q((2 : ℝ))}}),
    -- Provider versions.
    ← refusal (observed #[{observation with version := 999}]),
    ← refusal (retagged {guarded with registry := guarded.registry.map fun (name, _) =>
      (name, mkNatLit 999)}),
    -- Precision requests.
    ← refusal (observed #[{observation with request := 1}]),
    ← refusal (retagged {guarded with request := 1}),
    -- Divisor guards.
    ← refusal (retagged {guarded with guards := #[]}),
    -- Enclosure observations.
    ← refusal (observed #[]),
    ← refusal (observed #[observation, observation])]
  logInfo m!"{results}"

end Tamper

/-! ## Selected-root route

A source whose one coefficient is a bare `α.toReal` of a selected root, with
rational divisor guards, is passed by `CommonTactic.dispatch` to
`Tactic.proveSource` (SPEC § Headline correctness theorem). The proof term of
each case, with the auxiliary declarations of this module it reaches, must
contain `FieldBuild.Result.checkForall_sound` or
`FieldBuild.Result.checkExists_sound` and not the matching common-field lemma.
This checks which lemmas occur, not which application closes the goal. `α` is
the selected quartic root near `1.355` of `HexRCF.CertificationInputs`. -/

namespace SelectedRoot

open Lean Meta

/-- Whether the proof of `thm`, or of a declaration of this module that it reaches (the
auxiliary proofs `rcf` adds), uses `c`. -/
private meta def proofUses (thm c : Name) : MetaM Bool := do
  let env ← getEnv
  let mut todo := [thm]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | continue
    let some v := info.value? (allowOpaque := true) | continue
    for d in v.getUsedConstants do
      if d == c then return true
      if (env.getModuleIdxFor? d).isNone then todo := d :: todo
  return false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
-- `α > 0`, so `x ^ 2 + α > 0`.
theorem selectedForall : ∀ x : ℝ, x ^ 2 + Hex.RCF.CertificationInputs.realAlgebraic.toReal > 0 := by
  rcf

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
-- `√α` lies in `(1, 2)` since `1 < α < 4`.
theorem selectedExists :
    ∃ x : ℝ, x ^ 2 = Hex.RCF.CertificationInputs.realAlgebraic.toReal ∧ 1 < x ∧ x < 2 := by
  rcf

#guard_msgs in
run_meta do
  for (thm, used, unused) in [
      (``selectedForall, ``FieldBuild.Result.checkForall_sound, ``FieldCells.forall_formula),
      (``selectedExists, ``FieldBuild.Result.checkExists_sound, ``FieldCells.exists_formula)] do
    unless ← proofUses thm used do throwError "{thm}: no {used}"
    if ← proofUses thm unused then throwError "{thm}: uses {unused}"

end SelectedRoot


/-! ## Request retries

A polynomial certificate whose kernel replay reaches the maximum recursion depth is not
replayed again: its `PolynomialLiteral.replayKey`, the literal with each theorem constant
replaced by its statement, is recorded, and a later build with an equal key fails at once.
The cases check the key, which failures record one (`PolynomialLiteral.kernelDepth`), and
that Lean's own depth records none.
A provider failure that no request retries ends the handler in its first round, even when
another divisor's enclosure is deferred to the shared enclosures, in either divisor order. -/

namespace Retries

open Lean Meta Qq Hex.OrderedFn.Oracle

theorem orderOne : (1 : Nat) < 2 := by decide
theorem orderTwo : (1 : Nat) < 2 := by decide
theorem orderThree : (1 : Nat) < 3 := by decide
theorem orderSelf : orderOne = orderOne := rfl
theorem reflOne.{u} (α : Sort u) (a : α) : a = a := rfl
theorem reflTwo.{u} (α : Sort u) (a : α) : a = a := rfl
def one : Nat := 1

run_meta do
  let key (e : MetaM Expr) := do PolynomialLiteral.replayKey (← e)
  let pair (p q : Name) := mkAppM ``And.intro #[mkConst p, mkConst q]
  -- Proofs of one statement give equal keys, also at a universe level; proofs of
  -- different statements, or of one statement at different levels, do not.
  unless (← key (pair ``orderOne ``orderOne)).isSome &&
      (← key (pair ``orderOne ``orderOne)) == (← key (pair ``orderTwo ``orderOne)) do
    throwError "replayKey separates proofs of one statement"
  if (← key (pair ``orderOne ``orderOne)) == (← key (pair ``orderThree ``orderOne)) then
    throwError "replayKey identifies proofs of different statements"
  let refl (name : Name) (u : Level) := pure (mkConst name [u])
  unless (← key (refl ``reflOne 1)) == (← key (refl ``reflTwo 1)) do
    throwError "replayKey separates proofs of one instantiated statement"
  if (← key (refl ``reflOne 1)) == (← key (refl ``reflOne 2)) then
    throwError "replayKey identifies statements at different universe levels"
  -- A proof and its statement are distinguished.
  if (← key (pure (mkConst ``orderOne))) == (← key (inferType (mkConst ``orderOne))) then
    throwError "replayKey identifies a proof with its statement"
  -- A definition is kept as it is.
  unless (← key (pure (mkConst ``one))) == some (mkConst ``one) do
    throwError "replayKey replaced a definition"
  -- A statement that mentions a theorem gives no key.
  unless (← key (pure (mkConst ``orderSelf))).isNone do
    throwError "replayKey keyed a statement with a proof"

-- A recorded key matches an equal literal whose auxiliary theorems have other names, under
-- the same maximum recursion depth only.
run_meta do
  let literal (p : Name) := mkAppM ``And.intro #[mkConst p, mkConst ``orderThree]
  let some key ← PolynomialLiteral.replayKey (← literal ``orderOne) | throwError "no key"
  unless ← PolynomialLiteral.recorded #[(512, key)] 512 (← literal ``orderTwo) do
    throwError "recorded missed an equal literal"
  if ← PolynomialLiteral.recorded #[(512, key)] 1024 (← literal ``orderTwo) then
    throwError "recorded matched under another limit"
  if ← PolynomialLiteral.recorded #[(512, key)] 512 (← literal ``orderThree) then
    throwError "recorded matched a different literal"
  if ← PolynomialLiteral.recorded #[] 512 (← literal ``orderOne) then
    throwError "recorded matched with no key"

-- Only the kernel's maximum recursion depth records a key.
run_meta do
  let tagged (tag : Name) (text : String) : Exception := .error .missing (.tagged tag text)
  let kernel := "(kernel) deep recursion detected, use `set_option maxRecDepth <num>`"
  unless ← PolynomialLiteral.kernelDepth (tagged Retry.depthTag kernel) do
    throwError "kernelDepth missed the kernel's depth"
  let lean := "maximum recursion depth has been reached"
  if ← PolynomialLiteral.kernelDepth (tagged Retry.depthTag lean) then
    throwError "kernelDepth accepted Lean's depth"
  if ← PolynomialLiteral.kernelDepth (tagged Retry.retryTag kernel) then
    throwError "kernelDepth accepted a failure not tagged as the depth"

-- At `maxRecDepth 64` this cubic's replay reaches Lean's maximum recursion depth, not the
-- kernel's, so the build fails at the depth and records no key.
set_option Elab.async false in
set_option debug.skipKernelTC false in
run_meta do
  let prepared ← Finite.prepare q(∃ x : ℝ, x ^ 3 = rootThree)
  let keys ← IO.mkRef (#[] : Array (Nat × Expr))
  let error? ← tryCatchRuntimeEx
    (do
      let _ ← withOptions (maxRecDepth.set · 64) (Finite.build prepared (depthKeys := some keys))
      pure none)
    fun error => pure (some error)
  let some error := error? | throwError "the build passed at maxRecDepth 64"
  unless Retry.depthError error do throwError "the build failed without the depth"
  unless (← keys.get).isEmpty do throwError "Lean's depth recorded a key"

/-- A caller constant whose registration's containment is `sorryAx`. -/
@[irreducible] noncomputable def unproved : ℝ := Real.log 3

def unprovedBounds (_ : Rat) : Bounds := ⟨1, mkRat 6 5, by decide⟩

/-- `unprovedBounds`, counting its evaluations in the first seed of `IO.stdGenRef`. -/
unsafe def unprovedCounted (δ : Rat) : Bounds :=
  -- The update reads `δ` and its result picks the branch, so the compiler neither
  -- hoists nor drops it; the count is never zero.
  let count := unsafeBaseIO <| IO.stdGenRef.modifyGet fun g =>
    (g.s1 + δ.den, { g with s1 := g.s1 + 1 })
  if count == 0 then ⟨0, 2, by decide⟩ else unprovedBounds δ

@[implemented_by unprovedCounted] def unprovedApprox (δ : Rat) : Bounds := unprovedBounds δ

set_option warn.sorry false in
run_meta do
  let type := q(∀ δ : Rat, 0 < δ → Contains (unprovedApprox δ) unproved)
  let value ← mkSorry type false
  let name := `Hex.RCF.RealCoefficients.Conformance.Retries.unprovedContainment
  addDecl (.thmDecl { name, levelParams := [], type, value })

@[rcf_constant] def unprovedRegistration : Registration unproved where
  version := 1
  approximation := unprovedApprox
  containment := unprovedContainment

-- The axiom audit of the provider's containment fails, and the provider is queried once,
-- in either divisor order. With `1 / unproved` (the last two targets) the audit fails in
-- the first round while the other divisor's enclosure is deferred to the shared
-- enclosures, and no second round starts. In the first two the whole square root of
-- `rootThree + unproved` is deferred as well, so the audit fails in the round after the
-- shared enclosures are proved, and no further round starts.
set_option Elab.async false in
run_meta do
  let generator ← IO.stdGenRef.get
  for target in [q(∀ x : ℝ, x ^ 2 + 1 / Real.sqrt (rootThree + unproved)
        + 1 / Real.sqrt (rootThree + (2 : ℝ) ^ (1 / 3 : ℝ)) > 0),
      q(∀ x : ℝ, x ^ 2 + 1 / Real.sqrt (rootThree + (2 : ℝ) ^ (1 / 3 : ℝ))
        + 1 / Real.sqrt (rootThree + unproved) > 0),
      q(∀ x : ℝ, x ^ 2 + 1 / unproved + 1 / Real.sqrt (rootThree + (2 : ℝ) ^ (1 / 3 : ℝ)) > 0),
      q(∀ x : ℝ, x ^ 2 + 1 / Real.sqrt (rootThree + (2 : ℝ) ^ (1 / 3 : ℝ)) + 1 / unproved > 0)] do
    let start := (← IO.stdGenRef.get).s1
    let failure ← tryCatchRuntimeEx (do let _ ← Finite.handle target; pure "")
      fun error => error.toMessageData.toString
    unless (failure.splitOn "forbidden axiom sorryAx").length > 1 do
      throwError "unexpected outcome {failure}"
    let queries := (← IO.stdGenRef.get).s1 - start
    unless queries == 1 do throwError "the provider was queried {queries} times"
  IO.stdGenRef.set generator

end Retries

end Hex.RCF.RealCoefficients.Conformance
