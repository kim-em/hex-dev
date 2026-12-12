/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Thresholds.Scan
public import HexGroebnerTheory.Refines.Thresholds.Gather
public import HexGroebnerTheory.Refines.Thresholds.Charges
public import HexGroebnerTheory.Refines.Thresholds.Need
public import HexGroebnerTheory.Refines.Thresholds.Step
public import HexGroebnerTheory.Refines.Thresholds.Reference
public import HexGroebnerTheory.Refines.Thresholds.Lift

/-! Explicit limit thresholds for the matrix kernel.

`Thresholds.threshold` computes, from the input shape alone, limits under
which the reference eliminator and the untraced native dispatch succeed on
admissible input (`Thresholds.reference_ok`, `Thresholds.run_ok`,
`Thresholds.eliminateWith_ok`, `Thresholds.reduceRowsWith_ok`), with every bounded counter
within the threshold. `Thresholds.Lift` restates the threshold through the
matrix limits that the symbolic solve derives from the F4 allowances. -/
