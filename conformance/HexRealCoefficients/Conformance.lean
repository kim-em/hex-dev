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
enclosures and the `RealFormula` adapter.

**Oracle:** none.

**Mode:** always.

**Covered operations:**

* `rcf` through `HexRealCoefficients.Basic` with exact algebraic
  coefficients (`RealCoefficientTactic`, `RealCoefficientCommonField`,
  `AlgebraicRoots`, `FiniteDefault`) and through `HexRealTactic` with the
  shipped `HexRealCoefficients.Pi` registration (`HexRealTactic.Pi`);
* `Reify.prepare`: coordinate order, shared-subject splitting and divisor
  inventory (`MaximalCoefficients`, `RealCoefficientsConformance`);
* `Coefficients.ofField`, `.toReal` coefficients and
  `RepresentationSpecialize.polynomial` (`FieldSelectionConformance`,
  `CheckedConversions`, `NativeSpecializeConformance`,
  `FieldSpecializeConformance`);
* `Coefficients.prepare`, `Coordinates.build`, `Coordinates.check`,
  `FieldCells.produce`, `FieldCells.check`, `FieldCells.forall_formula`,
  `FieldCells.exists_formula`, `Replay.buildCellsTotal` and
  `Replay.checkCells` (`FrozenReplay`, `PipelineCases`, `FiniteCoordinates`,
  `FiniteProduction`, `FiniteFieldCells`);
* the fixed-field API `Coefficients.prepareField`, `Replay.check`,
  `Replay.check_sound` (`PreparedCoefficients`) and the packet checkers
  `CellReplay`, `CompleteReplay`, `SectionReplay`, `PointReplay`
  (`CellReplay.Check`, `CellBuildConformance`, `SectionReplayConformance`,
  `PointReplayConformance`);
* `@[rcf_constant]` registration and `Finite.prepare`, `Finite.build`,
  `Finite.check`, `Finite.requests` and `AlgebraicBounds.enclose`
  (`RegisteredConstants`, `MixedConstants`, `PolynomialTactic`,
  `NamedConstants`, `CoarseConstants`, and below);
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
* cancelled and exactly zero divisors;
* empty half-open domains and empty formulas;
* singleton bounds, duplicate and missing providers, stale versions and
  resource declines;
* nested quantifiers rejected by the adapter, and zero and negative guard
  endpoints;
* the open-endpoint infinitesimal witness, and a negated formula whose row
  fails the truth premise.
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

end Hex.RCF.RealCoefficients.Conformance
