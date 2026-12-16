/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexKroneckerTheory.ModSound
public import HexReflectTheory.Residue

public section

namespace Hex.Kronecker

open scoped HexModArithTheory.ZMod64

/-- Canonical machine residues give admissible integer literals to the Mod checks. -/
theorem residue_literal {p : Nat} [Hex.ZMod64.Bounds p] (a : Hex.ZMod64 p) :
    Expr.residues p (.int a.toNat) = true := by
  simp only [Expr.residues, Bool.and_eq_true_iff, decide_eq_true_eq]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr a.toNat_lt⟩

end Hex.Kronecker
