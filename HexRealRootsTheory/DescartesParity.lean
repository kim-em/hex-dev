/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Mathlib
public import TauCeti.Algebra.Polynomial.RealClosed.RuleOfSigns

public section

/-!
# Parity of Descartes sign variations

Mathlib's {name}`Polynomial.roots_countP_pos_le_signVariations` is the inequality half of
Descartes' rule of signs. Tau Ceti's
{name}`Polynomial.exists_signVariations_eq_countP_pos_add_two_mul` completes it over any real
closed field: the number of sign variations exceeds the number of positive roots (with
multiplicity) by an even number. This file states the real-polynomial consequences used by
the Descartes engine: the parity `signVariations_parity`, and the exact positive-root counts
`countP_pos_eq_zero_of_signVariations_eq_zero` and `countP_pos_eq_one_of_signVariations_eq_one`
when there are zero or one sign variations.
-/

namespace Polynomial

/-- **Descartes parity.** For a real polynomial the number of positive roots (with
multiplicity) and the number of sign variations of the coefficients have the same parity. -/
theorem signVariations_parity (P : ℝ[X]) (_hP : P ≠ 0) :
    P.roots.countP (0 < ·) ≡ P.signVariations [MOD 2] := by
  obtain ⟨k, hk⟩ := exists_signVariations_eq_countP_pos_add_two_mul P
  rw [hk, Nat.ModEq, Nat.add_mul_mod_self_left]

/-- No sign variations forces no positive roots. -/
theorem countP_pos_eq_zero_of_signVariations_eq_zero {P : ℝ[X]}
    (h : P.signVariations = 0) : P.roots.countP (0 < ·) = 0 :=
  Nat.le_zero.mp (h ▸ roots_countP_pos_le_signVariations P)

/-- Exactly one sign variation forces exactly one positive root. -/
theorem countP_pos_eq_one_of_signVariations_eq_one {P : ℝ[X]} (_hP : P ≠ 0)
    (h : P.signVariations = 1) : P.roots.countP (0 < ·) = 1 :=
  countP_pos_roots_eq_one_of_signVariations_eq_one h

end Polynomial
