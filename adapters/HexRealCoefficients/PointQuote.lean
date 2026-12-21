/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.PointReplay
public meta import HexRealCoefficients.Quote

public meta section
/-! Quotation of ordinary-point acceptance: `finish` authenticates an accepted
`PointReplay.check` against the original source and quotes it as a proof of the
original goal, restoring the caller's state on failure. -/
namespace Hex.RCF.RealCoefficients.PointQuote
open Lean Meta

/-- Authenticate and quote an ordinary-point acceptance using the shared
original-source binding and state-restoration boundary. -/
def finish (target original checker accepted valuationIdentity : Expr)
    (guardIdentities : Array Expr := #[]) : MetaM Expr :=
  Quote.finish ``PointReplay.check ``PointReplay.check_sound 5
    target checker accepted valuationIdentity (some original) guardIdentities

end Hex.RCF.RealCoefficients.PointQuote
