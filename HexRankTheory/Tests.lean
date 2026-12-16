/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import HexRank
import HexRankTheory
import HexRankTheory.CarrierTests
import HexMatrix.Notation
import HexTruncatedSeries

/-! Build-only examples: a hand-written certificate discharged in the kernel,
the integer producer, the `Decidable` instance, and the scalar-extension
theorem at the two fraction-field instances a consumer meets. -/

open Hex Hex.Matrix HexMatrixTheory
open scoped Hex

/-- A `3 × 4` integer matrix of rank `2`. -/
def rankTestMatrix : Hex.Matrix Int 3 4 := #m[1, 2, 3, 4; 2, 4, 6, 8; 1, 0, 1, 0]

/-- A hand-written certificate for it. -/
def rankTestCert : RankCert Int 3 4 :=
  ⟨2, #v[0, 2], #v[0, 1], -2, #m[0, -2; -1, 1]⟩

example : (matrixEquiv rankTestMatrix).rank = 2 :=
  checkRank_sound (A := rankTestMatrix) (c := rankTestCert) (by decide +kernel)

example : (matrixEquiv rankTestMatrix).rank = 2 :=
  (Rank.rank_eq rankTestMatrix).symm.trans (by decide +kernel)

example : (matrixEquiv rankTestMatrix).rank = 2 := by decide +kernel

example (M : Matrix (Fin 3) (Fin 4) ℤ) : (M.map (algebraMap ℤ ℚ)).rank = M.rank :=
  rank_map_eq M

example (M : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) :
    (M.map (algebraMap (Polynomial ℚ) (RatFunc ℚ))).rank = M.rank :=
  rank_map_eq M

example [CommRing R] [IsDomain R] [DecidableEq R] (A : Hex.Matrix R 2 2) :
    ∃ c : RankCert R 2 2, checkRank A c = true :=
  exists_rankCert A

example [CommRing R] [IsDomain R] [DecidableEq R] (A : Hex.Matrix R 2 3) :
    ∃ L σ pivot, Echelon.Decomposition (matrixEquiv A) L σ pivot :=
  exists_decomposition A

/-- info: 'HexMatrixTheory.exists_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_decomposition

/-- info: 'HexMatrixTheory.rankCertWith_denom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rankCertWith_denom

/-- info: 'HexMatrixTheory.rankCertWith_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rankCertWith_adj


/-! # Echelon decompositions -/

section Echelon

/-- The pivot-block transform for `rankTestCert`: it clears column `0` of the
second pivot row. -/
def rankTestTransform : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -1, 1]

example : Echelon.Decomposition (matrixEquiv rankTestMatrix)
    (RankCert.transform (A := rankTestMatrix) (c := rankTestCert) (by decide +kernel)
      rankTestTransform)
    (RankCert.perm (A := rankTestMatrix) (c := rankTestCert) (by decide +kernel))
    (Decomposition.pivot rankTestCert.cols.get) :=
  RankCert.decomposition (A := rankTestMatrix) (c := rankTestCert) (by decide +kernel)
    rankTestTransform
    (fun i j h => by fin_cases i <;> fin_cases j <;> revert h <;> decide)
    (by decide +kernel) (by decide +kernel)

example : Finset.card ({i : Fin 3 | Decomposition.pivot rankTestCert.cols.get i ≠ ⊤} :
    Finset (Fin 3)) = 2 :=
  RankCert.decomposition_pivot_card (A := rankTestMatrix) (by decide +kernel)

example [CommRing R] [IsDomain R] [DecidableEq R] {A : Hex.Matrix R 2 3}
    {L : Matrix (Fin 2) (Fin 2) R} {σ : Equiv.Perm (Fin 2)} {pivot : Fin 2 → WithTop (Fin 3)}
    (hD : Echelon.Decomposition (matrixEquiv A) L σ pivot) :
    ∃ c : RankCert R 2 3, checkRank A c = true ∧
      c.rank = Finset.card ({i : Fin 2 | pivot i ≠ ⊤} : Finset (Fin 2)) :=
  exists_rankCert_of_decomposition hD

/-- `[[1, 1]]`. -/
def rankRowMatrix : Hex.Matrix Int 1 2 := #m[1, 1]

/-- A certificate for `[[1, 1]]` at column `1`. -/
def rankRowCert : RankCert Int 1 2 := ⟨1, #v[0], #v[1], 1, #m[1]⟩

-- The certificate checks, but no echelon decomposition of `[[1, 1]]` has its
-- pivot in column `1`.
example : checkRank rankRowMatrix rankRowCert = true := by decide +kernel

example {L : Matrix (Fin 1) (Fin 1) ℤ} {σ : Equiv.Perm (Fin 1)}
    {pivot : Fin 1 → WithTop (Fin 2)}
    (hD : Echelon.Decomposition (matrixEquiv rankRowMatrix) L σ pivot) : pivot 0 ≠ 1 := by
  intro h
  have hz := (hD.isPivotedBy.isPivotEntry 0).1 0 (by rw [h]; decide)
  have hσ : σ 0 = 0 := Subsingleton.elim _ _
  have h00 : (matrixEquiv rankRowMatrix).submatrix σ id 0 0 = 1 := by
    rw [Matrix.submatrix_apply, hσ]
    decide +kernel
  rw [Matrix.mul_apply, Fin.sum_univ_one, h00, mul_one] at hz
  exact hD.L_diag_ne_zero 0 hz

/-- `[[0, 1], [1, 0]]`. -/
def rankSwapMatrix : Hex.Matrix Int 2 2 := #m[0, 1; 1, 0]

-- Its canonical certificate takes the rows in elimination order `[1, 0]`.
example : (rankCert rankSwapMatrix).rows.toList = [1, 0] := by decide +kernel

-- No lower triangular `T` with nonzero diagonal makes `T * B` upper triangular
-- with nonzero diagonal: the `(1, 0)` entry of `T * B` is `T 1 1`.
example (T : Matrix (Fin 2) (Fin 2) ℤ) (hTd : ∀ i, T.diag i ≠ 0) :
    (T * matrixEquiv rankSwapMatrix) 1 0 ≠ 0 := by
  have h00 : matrixEquiv rankSwapMatrix 0 0 = 0 := by decide +kernel
  have h10 : matrixEquiv rankSwapMatrix 1 0 = 1 := by decide +kernel
  rw [Matrix.mul_apply, Fin.sum_univ_two, h00, h10, mul_zero, zero_add, mul_one]
  exact hTd 1

/-- `ℤ[x, y]/(x², y²)`, as truncated series in `y` over truncated series in `x`. -/
abbrev DualSq := Hex.TSeries (Hex.TSeries Int 2) 2

/-- `x`. -/
def dualX : DualSq := Hex.TSeries.C Hex.TSeries.X

/-- `y`. -/
def dualY : DualSq := Hex.TSeries.X

/-- `[[x, x], [y, y]]`. -/
def dualMatrix : Hex.Matrix DualSq 2 2 := #m[dualX, dualX; dualY, dualY]

/-- The non-domain certificate of hex-rank §Checking: `rows = [0, 1]`,
`cols = [0, 0]`, `adj = [[y, x], [0, 0]]`, `denom = xy`. -/
def dualCert : RankCert DualSq 2 2 := ⟨2, #v[0, 1], #v[0, 0], dualX * dualY, #m[dualY, dualX; 0, 0]⟩

-- `checkRank` accepts it over this non-domain, with a repeated column index.
example : checkRank dualMatrix dualCert = true := by decide +kernel

example : ¬ Function.Injective dualCert.cols.get := fun h =>
  absurd (h (a₁ := ⟨0, by decide⟩) (a₂ := ⟨1, by decide⟩) rfl) (by decide)

-- Its rows are distinct, as for every checked certificate.
example : Function.Injective dualCert.rows.get := by decide

/-- info: 'HexMatrixTheory.RankCert.decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RankCert.decomposition

example : ∃ L σ pivot, Echelon.Decomposition (matrixEquiv rankRowMatrix) L σ pivot ∧
    Finset.card ({i : Fin 1 | pivot i ≠ ⊤} : Finset (Fin 1)) = 1 :=
  exists_decomposition_of_checkRank (c := rankRowCert) (by decide +kernel)

/-- info: 'HexMatrixTheory.exists_decomposition_of_checkRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_decomposition_of_checkRank

/-- info: 'HexMatrixTheory.exists_rankCert_of_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rankCert_of_decomposition

end Echelon

/-! # The `rank` tactic -/

section RankTactic

/-- The `3 × 4` matrix of rank `2` as a Mathlib literal. -/
def rankTestLit : Matrix (Fin 3) (Fin 4) ℤ := !![1, 2, 3, 4; 2, 4, 6, 8; 1, 0, 1, 0]

example : rankTestLit.rank = 2 := by rank
example : 2 = rankTestLit.rank := by rank
example : rankTestLit.rank ≤ 2 := by rank
example : rankTestLit.rank ≤ 3 := by rank
example : 2 ≤ rankTestLit.rank := by rank
example : rankTestLit.rank ≥ 1 := by rank
example : 3 ≥ rankTestLit.rank := by rank
example : Matrix.rank (R := ℤ) !![1 - 1, 2; 3, 4] = 2 := by rank
example : Matrix.rank (Matrix.of ![![(1 : ℤ), 0], ![0, 1]]) = 2 := by rank
example : Matrix.rank (R := ℤ) !![] = 0 := by rank
example : Matrix.rank (R := ℤ) !![,,,] = 0 := by rank
example : Matrix.rank (R := ℤ) !![;;;] = 0 := by rank
example : Matrix.rank (R := ℤ) !![0, 0; 0, 0] = 0 := by rank
example : Matrix.rank (R := ℤ) !![1, 2, 3; 2, 4, 6] = 1 := by rank
example : Matrix.rank (R := ℤ) !![1; 2; 3] = 1 := by rank
example : Matrix.rank (R := ℤ) !![0, 1; 0, 0] = 1 := by rank

/-- The rank-`1` matrix as a `fun i j => …` literal. -/
def rankFromFn : Matrix (Fin 3) (Fin 3) ℤ := fun i j => (i.val : ℤ) * j.val

example : rankFromFn.rank = 1 := by rank
example : Matrix.rank (fun i j : Fin 2 => if i = j then (2 : ℤ) else 0) = 2 := by rank

/-- The rank-`2` matrix as a row-major array literal. -/
def rankOfArray : Matrix (Fin 2) (Fin 3) ℤ := Matrix.ofArray #[1, 2, 3, 2, 4, 7] rfl

example : rankOfArray.rank = 2 := by rank
example : Matrix.rank (Matrix.ofArray (m := 2) (n := 2) #[(1 : ℤ), 2, 2, 4] rfl) = 1 := by rank

/-- A `16 × 16` matrix of full rank. -/
def dense16 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-9, 2, 8, -1, -6, -2, -1, -8, 2, 1, 9, -6, 9, 8, -5, 0;
    2, 2, 9, -4, 4, -7, 7, 3, 6, 2, -2, -6, -5, -8, 0, 8;
    -1, 2, -6, 1, -5, -4, 8, 2, 3, -5, 8, 3, -8, -8, -7, 9;
    -6, 0, -6, 4, 8, -7, -2, 1, 4, 9, -9, 6, 3, -7, -5, -3;
    1, -7, 8, -2, -5, 3, 8, 5, 4, 7, -9, 3, 4, -3, -3, -3;
    -9, -7, -1, 4, -7, -2, 7, 5, 9, -7, 4, 1, 8, 1, 0, -7;
    -5, 2, -4, 4, 4, -1, -9, 3, 2, -7, -5, -2, -7, -8, 3, 4;
    5, -4, -1, -2, 4, 5, 1, 5, -7, -3, -6, 4, -9, -8, -5, 9;
    9, -7, -2, -7, -2, -1, 6, 2, -6, -9, 4, -6, 9, 9, 1, 7;
    2, 0, 4, 2, 5, 0, 8, 7, -7, -5, -4, -2, 1, -6, 4, -6;
    9, 6, 3, -2, 4, 2, 6, 9, -4, 4, -7, 6, 4, -1, 5, 8;
    2, 3, 6, -7, 4, 3, -7, 2, -3, 3, -9, 7, 0, -2, 2, 5;
    -8, 4, 1, -6, 5, -6, -6, -2, -9, 5, 5, 9, -9, -5, 0, 1;
    -5, 2, 8, -2, 0, -3, -8, -5, -1, -3, 2, 3, 3, -6, 6, -8;
    8, 5, 6, -4, -2, -5, 8, 0, -9, 3, -6, -8, 3, -8, 1, -5;
    3, -4, -2, -6, -9, 9, 6, -4, -3, -1, 8, -8, -4, 1, -8, 6]

example : dense16.rank = 16 := by rank

/-- A `32 × 32` matrix of rank `2`. -/
def lowRank32 : Matrix (Fin 32) (Fin 32) ℤ :=
  !![5, 0, 1, -1, 1, 5, 0, 0, 6, -3, 0, -2, 0, -2, 3, -2, -1, 1, -2, 4, 3, -3, 0, 4, 2, 3, 0, -3, -4, -3, 4, -2;
    -1, -9, -2, -4, -5, -4, -6, -3, -3, 0, 6, 4, -6, 7, -6, 7, -4, 1, 4, 1, -3, 0, -3, -5, -4, -6, 9, -3, -1, -3, -5, -2;
    4, 6, 2, 2, 4, 6, 4, 2, 6, -2, -4, -4, 4, -6, 6, -6, 2, 0, -4, 2, 4, -2, 2, 6, 4, 6, -6, 0, -2, 0, 6, 0;
    10, 0, 2, -2, 2, 10, 0, 0, 12, -6, 0, -4, 0, -4, 6, -4, -2, 2, -4, 8, 6, -6, 0, 8, 4, 6, 0, -6, -8, -6, 8, -4;
    10, 0, 2, -2, 2, 10, 0, 0, 12, -6, 0, -4, 0, -4, 6, -4, -2, 2, -4, 8, 6, -6, 0, 8, 4, 6, 0, -6, -8, -6, 8, -4;
    7, 3, 2, 0, 3, 8, 2, 1, 9, -4, -2, -4, 2, -5, 6, -5, 0, 1, -4, 5, 5, -4, 1, 7, 4, 6, -3, -3, -5, -3, 7, -2;
    4, -9, -1, -5, -4, 1, -6, -3, 3, -3, 6, 2, -6, 5, -3, 5, -5, 2, 2, 5, 0, -3, -3, -1, -2, -3, 9, -6, -5, -6, -1, -4;
    11, -6, 1, -5, -1, 9, -4, -2, 12, -7, 4, -2, -4, 0, 3, 0, -5, 3, -2, 10, 5, -7, -2, 6, 2, 3, 6, -9, -10, -9, 6, -6;
    3, -3, 0, -2, -1, 2, -2, -1, 3, -2, 2, 0, -2, 1, 0, 1, -2, 1, 0, 3, 1, -2, -1, 1, 0, 0, 3, -3, -3, -3, 1, -2;
    1, 9, 2, 4, 5, 4, 6, 3, 3, 0, -6, -4, 6, -7, 6, -7, 4, -1, -4, -1, 3, 0, 3, 5, 4, 6, -9, 3, 1, 3, 5, 2;
    4, -9, -1, -5, -4, 1, -6, -3, 3, -3, 6, 2, -6, 5, -3, 5, -5, 2, 2, 5, 0, -3, -3, -1, -2, -3, 9, -6, -5, -6, -1, -4;
    -13, 3, -2, 4, -1, -12, 2, 1, -15, 8, -2, 4, 2, 3, -6, 3, 4, -3, 4, -11, -7, 8, 1, -9, -4, -6, -3, 9, 11, 9, -9, 6;
    0, 15, 3, 7, 8, 5, 10, 5, 3, 1, -10, -6, 10, -11, 9, -11, 7, -2, -6, -3, 4, 1, 5, 7, 6, 9, -15, 6, 3, 6, 7, 4;
    9, -9, 0, -6, -3, 6, -6, -3, 9, -6, 6, 0, -6, 3, 0, 3, -6, 3, 0, 9, 3, -6, -3, 3, 0, 0, 9, -9, -9, -9, 3, -6;
    15, 0, 3, -3, 3, 15, 0, 0, 18, -9, 0, -6, 0, -6, 9, -6, -3, 3, -6, 12, 9, -9, 0, 12, 6, 9, 0, -9, -12, -9, 12, -6;
    -9, 9, 0, 6, 3, -6, 6, 3, -9, 6, -6, 0, 6, -3, 0, -3, 6, -3, 0, -9, -3, 6, 3, -3, 0, 0, -9, 9, 9, 9, -3, 6;
    -5, 15, 2, 8, 7, 0, 10, 5, -3, 4, -10, -4, 10, -9, 6, -9, 8, -3, -4, -7, 1, 4, 5, 3, 4, 6, -15, 9, 7, 9, 3, 6;
    3, -3, 0, -2, -1, 2, -2, -1, 3, -2, 2, 0, -2, 1, 0, 1, -2, 1, 0, 3, 1, -2, -1, 1, 0, 0, 3, -3, -3, -3, 1, -2;
    9, 6, 3, 1, 5, 11, 4, 2, 12, -5, -4, -6, 4, -8, 9, -8, 1, 1, -6, 6, 7, -5, 2, 10, 6, 9, -6, -3, -6, -3, 10, -2;
    13, -3, 2, -4, 1, 12, -2, -1, 15, -8, 2, -4, -2, -3, 6, -3, -4, 3, -4, 11, 7, -8, -1, 9, 4, 6, 3, -9, -11, -9, 9, -6;
    12, 3, 3, -1, 4, 13, 2, 1, 15, -7, -2, -6, 2, -7, 9, -7, -1, 2, -6, 9, 8, -7, 1, 11, 6, 9, -3, -6, -9, -6, 11, -4;
    -11, 6, -1, 5, 1, -9, 4, 2, -12, 7, -4, 2, 4, 0, -3, 0, 5, -3, 2, -10, -5, 7, 2, -6, -2, -3, -6, 9, 10, 9, -6, 6;
    4, -9, -1, -5, -4, 1, -6, -3, 3, -3, 6, 2, -6, 5, -3, 5, -5, 2, 2, 5, 0, -3, -3, -1, -2, -3, 9, -6, -5, -6, -1, -4;
    9, 6, 3, 1, 5, 11, 4, 2, 12, -5, -4, -6, 4, -8, 9, -8, 1, 1, -6, 6, 7, -5, 2, 10, 6, 9, -6, -3, -6, -3, 10, -2;
    -11, 6, -1, 5, 1, -9, 4, 2, -12, 7, -4, 2, 4, 0, -3, 0, 5, -3, 2, -10, -5, 7, 2, -6, -2, -3, -6, 9, 10, 9, -6, 6;
    4, 6, 2, 2, 4, 6, 4, 2, 6, -2, -4, -4, 4, -6, 6, -6, 2, 0, -4, 2, 4, -2, 2, 6, 4, 6, -6, 0, -2, 0, 6, 0;
    1, -6, -1, -3, -3, -1, -4, -2, 0, -1, 4, 2, -4, 4, -3, 4, -3, 1, 2, 2, -1, -1, -2, -2, -2, -3, 6, -3, -2, -3, -2, -2;
    -15, 0, -3, 3, -3, -15, 0, 0, -18, 9, 0, 6, 0, 6, -9, 6, 3, -3, 6, -12, -9, 9, 0, -12, -6, -9, 0, 9, 12, 9, -12, 6;
    5, -15, -2, -8, -7, 0, -10, -5, 3, -4, 10, 4, -10, 9, -6, 9, -8, 3, 4, 7, -1, -4, -5, -3, -4, -6, 15, -9, -7, -9, -3, -6;
    0, 15, 3, 7, 8, 5, 10, 5, 3, 1, -10, -6, 10, -11, 9, -11, 7, -2, -6, -3, 4, 1, 5, 7, 6, 9, -15, 6, 3, 6, 7, 4;
    -8, 3, -1, 3, 0, -7, 2, 1, -9, 5, -2, 2, 2, 1, -3, 1, 3, -2, 2, -7, -4, 5, 1, -5, -2, -3, -3, 6, 7, 6, -5, 4;
    1, -6, -1, -3, -3, -1, -4, -2, 0, -1, 4, 2, -4, 4, -3, 4, -3, 1, 2, 2, -1, -1, -2, -2, -2, -3, 6, -3, -2, -3, -2, -2]

example : lowRank32.rank = 2 := by rank
example : lowRank32.rank ≤ 2 := by rank

/-- error: rank: the target is false: the rank is 2 -/
#guard_msgs in
example : Matrix.rank (R := ℤ) !![1, 2; 3, 4] = 1 := by rank

/--
error: rank: not applicable: the matrix
  !![a, 1; 1, a]
must be a closed term
-/
#guard_msgs in
example (a : ℤ) : Matrix.rank !![a, 1; 1, a] = 2 := by rank

/--
error: rank: not applicable: only integer and rational matrices are supported; the entry type is
  ℝ
-/
#guard_msgs in
example : Matrix.rank (R := ℝ) !![1, 2; 3, 4] = 2 := by rank

theorem rationalRank : Matrix.rank (R := ℚ) !![1 / 2, 1; 1, 2] = 1 := by rank

example : 1 = Matrix.rank (R := ℚ) !![1 / 2, 1; 1, 2] := by rank
example : Matrix.rank (R := ℚ) !![1 / 2, 1; 1, 2] ≤ 2 := by rank
example : 1 ≤ Matrix.rank (R := ℚ) !![1 / 2, 1; 1, 2] := by rank
example : Matrix.rank (R := ℚ) !![0, 1 / 3, -2 / 5; 1 / 2, 0, 1 / 7] = 2 := by rank
example : Matrix.rank (R := ℚ) !![0, 0; 0, 0] = 0 := by rank
example : Matrix.rank (fun (_ : Fin 0) (_ : Fin 3) => (0 : ℚ)) = 0 := by rank
example : Matrix.rank (fun (_ : Fin 3) (_ : Fin 0) => (0 : ℚ)) = 0 := by rank
example : Matrix.rank (fun (i j : Fin 2) => ((i.val + j.val : ℕ) : ℚ) / 3) = 2 := by rank
example : Matrix.rank (R := ℚ) (Matrix.of ![![1 / 2, 1], ![1, 2]]) = 1 := by rank

/-- info: '_private.HexRankTheory.Tests.0.rationalRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rationalRank

/-- error: rank: the target is false: the rank is 1 -/
#guard_msgs in
example : Matrix.rank (R := ℚ) !![1 / 2, 1; 1, 2] = 2 := by rank

/--
error: rank: not applicable: the matrix is not a closed `!![…]`, `Matrix.of ![…]`, `fun i j => …` or `Matrix.ofArray` literal
  1 * 1
-/
#guard_msgs in
example : Matrix.rank ((1 : Matrix (Fin 2) (Fin 2) ℤ) * 1) = 2 := by rank

end RankTactic

/-! # Handler diagnostics and composition -/

/--
error: rank: not applicable: the bound
  r
must be a closed term
-/
#guard_msgs in
example (r : ℕ) : Matrix.rank (R := ℤ) !![1] = r := by rank

/-- error: rank: not applicable: the goal is not `A.rank = r`, `A.rank ≤ r` or `r ≤ A.rank` for a Mathlib matrix `A` -/
#guard_msgs in
example : True := by rank

open Lean Elab Tactic

-- Check the shipped order before adding any test handlers.
run_cmd do
  let handlers := (tacticElabAttribute.getEntries (← getEnv)
    ``HexMatrixTheory.Rank.rankTac).map (·.declName)
  unless handlers ==
      [``HexMatrixTheory.Rank.evalQuadraticRank,
        ``HexMatrixTheory.Rank.evalRankTac, ``HexMatrixTheory.Rank.rankFallback] do
    throwError "unexpected shipped rank handler order: {handlers}"

/-! Numeric delegation must be tested with the numeric handler first. A stub
registered later without re-registering the numeric handler would run first. -/
section Delegation

@[no_fallback]
private meta def rankStub : Tactic := fun _ => do
  logInfo "rank stub"
  evalTactic (← `(tactic| assumption))

attribute [local tactic HexMatrixTheory.Rank.rankTac] rankStub
attribute [local tactic HexMatrixTheory.Rank.rankTac] HexMatrixTheory.Rank.evalRankTac

run_cmd do
  let handlers := (tacticElabAttribute.getEntries (← getEnv)
    ``HexMatrixTheory.Rank.rankTac).map (·.declName)
  unless handlers ==
      [``HexMatrixTheory.Rank.evalRankTac, ``rankStub,
        ``HexMatrixTheory.Rank.evalQuadraticRank, ``HexMatrixTheory.Rank.evalRankTac, ``HexMatrixTheory.Rank.rankFallback] do
    throwError "unexpected rank handler order: {handlers}"

/-- info: rank stub -/
#guard_msgs in
example (a : ℤ) (h : Matrix.rank !![a, 1; 1, a] = 2) : Matrix.rank !![a, 1; 1, a] = 2 := by rank

/-- info: rank stub -/
#guard_msgs in
example (r : ℕ) (h : Matrix.rank (R := ℤ) !![1] = r) : Matrix.rank (R := ℤ) !![1] = r := by rank

/-- info: rank stub -/
#guard_msgs in
example (h : Matrix.rank (R := ℝ) !![1] = 1) : Matrix.rank (R := ℝ) !![1] = 1 := by rank

/-- info: rank stub -/
#guard_msgs in
example (h : Matrix.rank ((1 : Matrix (Fin 2) (Fin 2) ℤ) * 1) = 2) :
    Matrix.rank ((1 : Matrix (Fin 2) (Fin 2) ℤ) * 1) = 2 := by rank

/-- info: rank stub -/
#guard_msgs in
example (h : True) : True := by rank

-- The stub could close this goal from its hypothesis if numeric errors fell
-- through. The numeric error must be preserved, with no stub message.
/-- error: rank: the target is false: the rank is 2 -/
#guard_msgs in
example (h : Matrix.rank (R := ℤ) !![1, 2; 3, 4] = 1) :
    Matrix.rank (R := ℤ) !![1, 2; 3, 4] = 1 := by rank

-- The stub could solve from the hypothesis, so its message would expose an
-- incorrect order even on numeric success.
#guard_msgs in
example (_h : Matrix.rank (R := ℤ) !![1] = 1) :
    Matrix.rank (R := ℤ) !![1] = 1 := by rank

/-- A closed entry outside the entry evaluator's capabilities. -/
opaque rankEntry : ℤ := 1

/--
error: the following entry cannot be simplified to a numeral
  rankEntry
-/
#guard_msgs in
example (h : Matrix.rank !![rankEntry] = 1) : Matrix.rank !![rankEntry] = 1 := by rank

end Delegation

section Configuration

-- the packed lower bound is the default; `-packing` takes the plain checker,
-- with the same certificate and outcomes
example : Matrix.rank (R := ℤ) !![1, 2, 3; 2, 4, 6; 1, 0, 1] = 2 := by rank -packing
example : Matrix.rank (R := ℤ) !![1, 2, 3; 2, 4, 6; 1, 0, 1] = 2 := by rank +packing
example : Matrix.rank (R := ℤ) !![1, 2, 3; 2, 4, 6; 1, 0, 1] ≤ 2 := by rank -packing
example : 2 ≤ Matrix.rank (R := ℤ) !![1, 2, 3; 2, 4, 6; 1, 0, 1] := by
  rank (config := { packing := false })
example : Matrix.rank (R := ℤ) !![1, 2; 3, 4] = 2 := by rank -packing

/-- error: rank: the target is false: the rank is 2 -/
#guard_msgs in
example : Matrix.rank (R := ℤ) !![1, 2, 3; 2, 4, 6; 1, 0, 1] = 3 := by rank -packing

end Configuration

section ExtensionErrors

-- A downstream extension must commit its own in-fragment errors too.
@[no_fallback]
private meta def rankDecline : Tactic := fun _ =>
  throwError "rank: test capability decline"

attribute [local tactic HexMatrixTheory.Rank.rankTac] rankDecline

/-- error: rank: test capability decline -/
#guard_msgs in
example : True := by rank

end ExtensionErrors
