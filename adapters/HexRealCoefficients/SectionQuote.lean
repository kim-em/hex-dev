/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.SectionReplay
public meta import HexRealCoefficients.Quote

public meta section
/-! Quotation of selected-section acceptance: `finish` authenticates an accepted
`SectionReplay.check` against the original source and quotes it as a proof of
the original goal, restoring the caller's state on failure. -/
namespace Hex.RCF.RealCoefficients.SectionQuote
open Lean Meta

/-- Authenticate and quote a selected-section acceptance using the shared
original-source binding and state-restoration boundary. -/
def finish (target checker accepted valuationIdentity : Expr)
    (guardIdentities : Array Expr := #[]) : MetaM Expr :=
  Quote.finish ``SectionReplay.check ``SectionReplay.check_sound 8
    target checker accepted valuationIdentity none guardIdentities

end Hex.RCF.RealCoefficients.SectionQuote
