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

Every expected value is derived from the contract in the library SPEC (a
completed square, a sign, a root, an exact field identity, an error the SPEC
names), never by running the operation. Sizes stay below the upper end of
SPEC/testing.md § Profile sizes: each tactic case and each frozen proof is
replayed by the kernel, so a goal costs kernel time that grows with the field
degree and the number of cells; the guarded frozen-replay source uses a
common field of degree 8 (`FrozenReplay`). Larger inputs belong to the
benchmarks (`bench/HexRCF`), not to this merge-gating module.

**Oracle:** none. No operation emits fixtures for an external oracle.

**Mode:** always.

**Covered operations:**

* `rcf` through `HexRealCoefficients.Basic` with exact algebraic
  coefficients, on the common-field route (`CommonTactic.dispatch`) and the
  single-generator route (`Tactic.single`) (`RealCoefficientTactic`,
  `RealCoefficientCommonField`, `AlgebraicRoots`, `FiniteDefault`), with
  registered constants (`Tactic.supplied`: `RegisteredConstants`,
  `MixedConstants`, `PolynomialTactic`, `NamedConstants`, `CoarseConstants`),
  and through `HexRealTactic` with the shipped `HexRealCoefficients.Pi`
  registration (`HexRealTactic.Pi`);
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
  `buildTotal`, `proveTotal` (below), `prove`, `transport` and `checkDomains`;
  `FieldBuild.produceWithin`, `FieldCells.produce`, `FieldCells.check`,
  `FieldCells.forall_formula`, `FieldCells.exists_formula`,
  `Replay.buildCellsTotal` and `Replay.checkCells` (`FrozenReplay`,
  `PipelineCases`, `FiniteCoordinates`, `FiniteProduction`, `FiniteFieldCells`,
  `PreparedCoefficients`);
* `FieldLiteral.throwRefuted`, the report of a false fixed-field verdict
  (below);
* the fixed-field API `Coefficients.prepareField`, the `Environment` methods
  `prove`, `proveReplay` and `proveTotalReplay`, `Replay.check` and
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
  is not a verdict, while heartbeat exhaustion, interruption and a failed
  invariant propagate, and the replay leaves no declarations;
* `CommonPrepare.prepare` accepts exactly the leaves whose source polynomial
  and square select their anchor, deduplicates repeated anchors, and gives
  each leaf its field polynomial evaluated at the anchor;
* `FieldProgram.run` computes the field arithmetic of its nodes, refuses a
  value above its bits limit, a product above its work limit and a division
  by zero at the dividing node, and agrees with the unguarded evaluation at
  limits `FieldProgram.need` (`FieldProgram.run_eq`);
* `Common.input` refuses the first original divisor whose value is zero;
* frozen certificates are rejected after tampering with signs, rows,
  coefficient subjects, provider versions, precision requests, divisor guards
  and enclosure observations;
* the request ladder is `2⁻⁴, 2⁻⁸, 2⁻¹⁶, 2⁻³², 2⁻⁶⁴`, each the square of the
  previous one;
* the shipped `π` enclosure is Mathlib's twenty-digit interval for requests at
  `2⁻⁶⁰` and above, and below it is a different, Machin-series enclosure of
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
* nested quantifiers rejected by the adapter, and zero and negative guard
  endpoints;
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

end Adapter

/-! ## Common-field preparation

`CommonPrepare.prepare` accepts a leaf exactly when its source polynomial vanishes at the
anchor and the anchor lies strictly inside the source square (`Leaf.Selects`). The anchor
here is `√2`, the selected positive root of `x ^ 2 - 2`. -/

section Common
open Hex

private def sqrtTwo : RealAlgebraicNumber :=
  Selected.real SquareTwo.polynomial SquareTwo.square (by decide +kernel) (by decide +kernel)
    (by rfl) (by decide) (by decide) SquareTwo.checked SquareTwo.squarefree (by decide +kernel)

private def generatorPoly : DensePoly Rat := DensePoly.ofList [0, 1]
private def sourcePoly : DensePoly Rat := DensePoly.ofList [-2, 0, 1]

/-- The source data of `√2` as a leaf whose value is `field (√2)`. -/
private def leaf (field : DensePoly Rat) (polynomial : DensePoly Rat := sourcePoly)
    (square : DyadicSquare := SquareTwo.square) : CommonPrepare.Leaf :=
  ⟨sqrtTwo, field, polynomial, square⟩

/-- The square of the conjugate root `-√2`. -/
private def conjugateSquare : DyadicSquare := ⟨Dyadic.ofInt (-181) >>> (7 : Int), 0, 8⟩

-- Typical: the anchor's own polynomial and square select it.
#guard CommonPrepare.prepare #[leaf generatorPoly] matches .ok _
-- Adversarial: `x ^ 2 - 3` does not vanish at `√2`.
#guard CommonPrepare.prepare #[leaf generatorPoly (DensePoly.ofList [-3, 0, 1])] matches
  .error .presentation
-- Adversarial: the square of the conjugate `-√2` does not contain `√2`.
#guard CommonPrepare.prepare #[leaf generatorPoly sourcePoly conjugateSquare] matches
  .error .presentation
-- Edge: a repeated anchor is deduplicated, so both leaves get the same coordinate.
#guard match CommonPrepare.prepare #[leaf generatorPoly, leaf generatorPoly] with
  | .ok c => c.coordinates.size == 2 && c.coordinates[0]? == c.coordinates[1]?
  | .error _ => false
-- The leaf value is `field` at the anchor: `x ^ 2` at `√2` is `2`.
#guard match CommonPrepare.prepare #[leaf (DensePoly.ofList [0, 0, 1])] with
  | .ok c => (c.values #[leaf (DensePoly.ofList [0, 0, 1])])[0]? == some (PolyQuot.ofRat 2)
  | .error _ => false

/-! ## Fixed-field programs

`FieldProgram.run` evaluates nodes in order. It declines a value above `Limits.bits`, a
product or inverse above `Limits.work`, and a division by a zero node, naming that node;
with limits at least `FieldProgram.need` it agrees with the unguarded `FieldProgram.plain`. -/

private def common : CommonPrepare.Common := CommonPrepare.common #[leaf generatorPoly]
private def leaves : Array common.E := common.values #[leaf generatorPoly]
private def wide : FieldProgram.Limits := ⟨2 ^ 20, 2 ^ 20⟩

open FieldProgram in
-- `√2 · √2 - 2 = 0`.
#guard match run wide leaves [.leaf 0, .mul 0 0, .rat 2, .sub 1 2] with
  | .ok values => values.size == 4 && values[3]? == some 0 && values[0]? != some 0
  | .error _ => false
open FieldProgram in
-- Edge: `√2 / (√2 - √2)` divides by the zero value of node 2, reported at node 3.
#guard run wide leaves [.leaf 0, .leaf 0, .sub 0 1, .div 0 2] matches .error (.zero 3)
open FieldProgram in
-- Adversarial: with no work allowed the product is refused before it runs.
#guard run ⟨2 ^ 20, 0⟩ leaves [.leaf 0, .mul 0 0] matches .error (.work _)
open FieldProgram in
-- Adversarial: with no bits allowed the leaf `√2` itself is refused.
#guard run ⟨0, 2 ^ 20⟩ leaves [.leaf 0] matches .error (.bits _)
open FieldProgram in
-- Limits equal to `need` let the guarded run reproduce the unguarded values (`run_eq`).
#guard let nodes := [Node.leaf 0, .rat (1 / 3), .add 0 1, .pow 2 5, .div 3 0]
  match run (need leaves nodes) leaves nodes with
  | .ok values => values == plain leaves nodes
  | .error _ => false

/-! ## Original divisors

`Common.input` refuses the first original divisor whose program value is zero and
otherwise binds the coefficients, divisors and sentence. -/

private def program : Array common.E :=
  FieldProgram.plain leaves [.leaf 0, .leaf 0, .sub 0 1]

#guard common.input program #[0] [0, 2] (.atom ⟨MvPoly.X 0, .gt⟩) .forallReal matches
  .error (.divisor 2)
#guard common.input program #[0] [0] (.atom ⟨MvPoly.X 0, .gt⟩) .forallReal matches .ok _
#guard common.input program #[] [] .tt .existsReal matches .ok _

end Common

/-! ## Refutation replay

`FieldLiteral.throwRefuted` reports a false fixed-field verdict only once the refutation has
replayed. An ordinary failure of the replay is reported as a sentence that may be false, which
is not a verdict, with the replay's error appended; a failed invariant propagates unchanged,
and the replay leaves no state. -/

section Refutation
open Lean Meta

/-- Run `action` and return the error it throws, with its text. -/
private meta def caught (action : MetaM Unit) : MetaM (Option (Exception × String)) :=
  tryCatchRuntimeEx (action *> pure none) fun error => do
    pure (some (error, ← error.toMessageData.toString))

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

-- Heartbeat exhaustion and interruption in the replay propagate as themselves, not as a
-- sentence that may be false.
/-- info: heartbeats: true, interrupt: true -/
#guard_msgs in
run_meta do
  let some (beats, _) ← caught (FieldLiteral.throwRefuted .forallReal
      (Core.throwMaxHeartbeat `rcf.conformance `maxHeartbeats 1)) |
    throwError "heartbeat exhaustion returned"
  let some (stop, _) ← caught (FieldLiteral.throwRefuted .forallReal throwInterruptException) |
    throwError "an interrupt returned"
  logInfo m!"heartbeats: {beats.isMaxHeartbeat}, interrupt: {stop.isInterrupt}"

-- The replay's declarations are discarded whether it succeeds or fails.
run_meta do
  let name := `Hex.RCF.RealCoefficients.Conformance.replayScratch
  let declare : MetaM Unit := addDecl (.defnDecl {
    name, levelParams := [], type := mkConst ``Nat, value := mkNatLit 0,
    hints := .abbrev, safety := .safe })
  for fail in [false, true] do
    let replay := if fail then declare *> throwError "replay failed" else declare
    let some _ ← caught (FieldLiteral.throwRefuted .forallReal replay) |
      throwError "throwRefuted returned"
    if (← getEnv).contains name then throwError "the replay's declaration survived"

end Refutation

/-! ## Complete production

`Coefficients.Coordinates.proveTotal` runs the unbounded producer and checks its frozen
certificate as `Coordinates.check` does: a true sentence gets a kernel-checked proof of the
original goal, and a false one the replayed false verdict, never a proof. -/

section Total
open Lean Meta Qq

/-- Prepare `target` and prove it with complete production, returning the error text. -/
private meta def proveTotal (target : Q(Prop)) : MetaM (Option String) := do
  let .ok prepared ← Coefficients.prepare target | throwError "preparation declined"
  try
    let proof ← prepared.proveTotal
    unless ← isDefEq (← inferType proof) target do throwError "proof of a different goal"
    pure none
  catch error => pure (some (← error.toMessageData.toString))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
/-- info: [none, none, some (rcf: the universal sentence is false on the prepared cells)] -/
#guard_msgs in
run_meta do
  -- `x ^ 2 ≥ 0` and `1 / √2 > 0`; the divisor `√2` is guarded.
  let guarded ← proveTotal q(∀ x : ℝ, x ^ 2 + 1 / Real.sqrt 2 > 0)
  -- `x = 2 ^ (1 / 4)` is a root of `x ^ 2 - √2`, outside `ℚ(√2)`.
  let root ← proveTotal q(∃ x : ℝ, x ^ 2 = Real.sqrt 2)
  -- False at every `x`, since `x ^ 2 + √2 > 0`.
  let refuted ← proveTotal q(∀ x : ℝ, x ^ 2 + Real.sqrt 2 < 0)
  logInfo m!"{[guarded, root, refuted]}"

end Total

end Hex.RCF.RealCoefficients.Conformance
