/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.Yun
public import HexRealClosure.Yun
public meta import HexRealClosure.Yun
-- `import all` is limited to the libraries whose bodies these kernel reductions need.
import all Init.Data.Array.Basic
import all Init.Data.Rat.Basic
import all HexPoly.Dense
import all HexPoly.Operations
import all HexPoly.Instances
import all HexPoly.Euclid.DivGcd
import all HexPoly.Monic

/-!
# Kernel-checked Yun instances

Kernel-checked Yun decompositions over the rationals: zero and constant inputs, repeated factors, exact multiplicities including a zero root, and a round that emits no factor, with `Yun.check` rejecting forged decompositions.
-/

public section

/-! ## Instances

Instances for SPEC bullet 1 (Yun over `ℚ`). Fixtures from
`conformance/HexRealClosure/Conformance.lean`. -/

namespace Hex.RealClosure.KernelConformance

open Hex.RealClosure


@[expose] def q : DensePoly Rat := DensePoly.ofCoeffs #[0, 1]

@[expose] def entriesOf (f : DensePoly Rat) : Option (Rat × Array (Array Rat × Nat)) :=
  match Yun.decompose (K := Rat) f with
  | .zero => none
  | .factors u entries => some (u, entries.map fun entry => (entry.1.toArray, entry.2))

/-! ## 1a zero and constants -/

theorem zero_decompose : entriesOf 0 = none := by decide +kernel
theorem zero_check : Yun.check (0 : DensePoly Rat) (Yun.decompose 0) = true := by decide +kernel
theorem const_decompose : entriesOf (DensePoly.C (-5 / 2)) = some (-5 / 2, #[]) := by decide +kernel
theorem const_check : Yun.check (DensePoly.C (-5 / 2 : Rat)) (Yun.decompose (DensePoly.C (-5 / 2))) = true := by
  decide +kernel
/-- Negative: a nonzero constant is not the zero result. -/
theorem const_reject_zero : Yun.check (DensePoly.C (5 : Rat)) .zero = false := by decide +kernel
/-- Negative: zero is not a scalar times factors. -/
theorem zero_reject_factors : Yun.check (0 : DensePoly Rat) (.factors 1 #[]) = false := by decide +kernel
/-- Negative: a zero unit is rejected. -/
theorem const_reject_unit : Yun.check (DensePoly.C (5 : Rat)) (.factors 0 #[]) = false := by decide +kernel

/-! ## 1d zero roots, exact multiplicities: `X²(X - 1)³` -/

@[expose] def powers : DensePoly Rat := q * q * (q - 1) * (q - 1) * (q - 1)

theorem powers_decompose : entriesOf powers = some (1, #[(#[0, 1], 2), (#[-1, 1], 3)]) := by
  decide +kernel

theorem powers_check : Yun.check powers (.factors 1 #[(q, 2), (q - 1, 3)]) = true := by
  decide +kernel

/-- `0` is a root of `X²(X - 1)³` of multiplicity exactly `2`. -/
theorem powers_zero_multiplicity :
    Polynomial.rootMultiplicity 0 (HexPolyTheory.toPolynomial powers) = 2 :=
  Yun.check_rootMultiplicity powers 1 #[(q, 2), (q - 1, 3)] (q, 2) (by decide +kernel)
    powers_check 0 (by
      rw [Polynomial.IsRoot, HexPolyTheory.eval_toPolynomial]
      decide +kernel)

/-- Negative: the multiplicities swapped (the product changes). -/
theorem powers_reject_swap : Yun.check powers (.factors 1 #[(q, 3), (q - 1, 2)]) = false := by
  decide +kernel

/-- Negative: `X³` as `X · X²` reconstructs its input with squarefree monic factors in
increasing multiplicity, but the factors are not coprime. -/
theorem noncoprime_reject : Yun.check (q * q * q) (.factors 1 #[(q, 1), (q, 2)]) = false := by
  decide +kernel

/-! ## 1e no degree drop: `3X(X - 1)²(X + 2)⁴` -/

@[expose] def gapped : DensePoly Rat :=
  DensePoly.C 3 * q * (q - 1) ^ 2 * (q + DensePoly.C 2) ^ 4

theorem gapped_decompose :
    entriesOf gapped = some (3, #[(#[0, 1], 1), (#[-1, 1], 2), (#[2, 1], 4)]) := by
  decide +kernel

theorem gapped_check : Yun.check gapped (Yun.decompose gapped) = true := by decide +kernel

/-! ## 1b repeated factors, negatives -/

/-- Negative: `X` and `X - 1` exchanged between multiplicities `1` and `2`. -/
theorem gapped_reject_exchange :
    Yun.check gapped (.factors 3 #[(q - 1, 1), (q, 2), (q + DensePoly.C 2, 4)]) = false := by
  decide +kernel

/-- Negative: unsorted factor list. -/
theorem gapped_reject_unsorted :
    Yun.check gapped (.factors 3 #[(q - 1, 2), (q, 1), (q + DensePoly.C 2, 4)]) = false := by
  decide +kernel

@[expose] def doubleOne : DensePoly Rat := (q - 1) * (q - 1)

/-- Negative: `(X - 1)²` with multiplicity 1 reconstructs but is not squarefree. -/
theorem doubleOne_reject : Yun.check doubleOne (.factors 1 #[(doubleOne, 1)]) = false := by
  decide +kernel

/-- Degree 10: `X(X - 1)³(X + 1)²(X² - 2)(X² - 3)`. -/
@[expose] def tenth : DensePoly Rat :=
  q * (q - 1) * (q - 1) * (q - 1) * (q + 1) * (q + 1) * (q * q - DensePoly.C 2) *
    (q * q - DensePoly.C 3)

theorem tenth_decompose : entriesOf tenth =
    some (1, #[(#[0, 6, 0, -5, 0, 1], 1), (#[1, 1], 2), (#[-1, 1], 3)]) := by
  decide +kernel

/-! ## 1c structural leading cancellation `X² - X² + 2X - 1` -/

theorem cancel_decompose :
    entriesOf (q * q - q * q + DensePoly.C 2 * q - 1) = some (2, #[(#[-1 / 2, 1], 1)]) := by
  decide +kernel

end Hex.RealClosure.KernelConformance

namespace Hex.RealClosure.KernelConformance.FalseYun

@[expose] def yq : DensePoly Rat := DensePoly.ofCoeffs #[0, 1]
@[expose] def yp : DensePoly Rat := DensePoly.ofCoeffs #[1, 1]

/-- `X(X + 1)²` has the same degree sum, monic squarefree pairwise-coprime factors and
ordered multiplicities, but a false product identity; `Yun.check` rejects it. This
instance decides the product comparison separately and rewrites it into `Yun.check`. -/
theorem falseYun_rejected : Yun.check (yq * (yq - 1) * (yq - 1)) (.factors 1 #[(yq, 1), (yp, 2)]) = false := by
  have h : Yun.reconstruct (1 : Rat) #[(yq, 1), (yp, 2)] ≠ yq * (yq - 1) * (yq - 1) := by decide +kernel
  simp only [Yun.check, h, decide_false, Bool.and_false, Bool.false_and]
end Hex.RealClosure.KernelConformance.FalseYun
