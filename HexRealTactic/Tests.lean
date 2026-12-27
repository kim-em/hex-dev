/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic.Tests.Powers
public import HexRealTactic.Tests.Methods
public import HexRealTactic.Tests.Hypotheses
public import HexRealTactic.Tests.Sharing
public import HexRealTactic.Tests.Transparency

/-!
# Tests of the `rcf` front-end

Representative goals of each method, the `method`, `methods` and hint options, and the errors
when no method proves the goal. Goals with closed real coefficients need the library
`HexRealCoefficients`; they are tested in `conformance/HexRealTactic/Coefficients.lean`. -/
