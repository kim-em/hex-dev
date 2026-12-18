/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRankTheory.RowProfile
public import HexRankTheory.Sound
public import Mathlib.LinearAlgebra.Matrix.Echelon.Decomposition

public section

/-!
# Echelon decompositions from the producer

Echelon decompositions from the producer, and the producer's normalisation.

Let `ρ` and `γ` be the pivot rows and columns of `rowReduceWith`, and `S_k`
the state just before pivot column `γ k` is scanned. That state has the
first `k` pivots, its search finds row `ρ k`, and by the loop invariant the
eliminated row `ρ k` of `S_k` is `d_k • A[ρ k] - A[ρ k, γ<k] * adjugate B_k * P_k`:
a combination of `A[ρ k]` with coefficient `d_k = det B_k ≠ 0` and of the
earlier pivot rows, zero before column `γ k` and nonzero at it. A non-pivot
row `i` eliminated by the final block is zero. Ordering the rows of `A` as
`ρ 0, …, ρ (r - 1)` and then the non-pivot rows, these combinations are the
rows of a lower triangular matrix `L` with nonzero diagonal, and
`L * A.submatrix σ id` is in echelon form with pivots `γ`
(`exists_decomposition`).

With an exact quotient over a nontrivial ring the second pass over `[B | 1]`
chooses its pivot rows
in the order `0, 1, …, r - 1`: before column `k` its pivot rows are `0, …, k - 1`,
and the eliminated entry of row `k` there is the leading `(k + 1) × (k + 1)`
minor of `B`, which is nonzero. So the certificate's `denom` and `adj` are
exactly `det B` and `adjugate B` (`rankCertWith_denom`, `rankCertWith_adj`).
-/

open Matrix

namespace HexMatrixTheory

universe u

variable {R : Type u} [CommRing R] [DecidableEq R] {n m : Nat}

namespace RowReduce

/-- A state of the pass has at most as many pivots as the whole pass. -/
theorem rank_reduceCols_le (quot : R → R → R) (A : Hex.Matrix R n m) {t : Nat} (ht : t ≤ m) :
    (reduceCols quot A t).profile.rank ≤ (Hex.Matrix.rowReduceWith quot A).profile.rank := by
  have h := (reduceCols_prefix quot A ht (le_refl m)).1.length_le
  rw [← rowReduceWith_eq_reduceCols] at h
  simpa using h

/-- The pivot rows of a state are the first pivot rows of the whole pass. -/
theorem reduceCols_rows_get (quot : R → R → R) (A : Hex.Matrix R n m) {t : Nat} (ht : t ≤ m)
    (l : Fin (reduceCols quot A t).profile.rank) :
    (reduceCols quot A t).profile.rows.get l =
      (Hex.Matrix.rowReduceWith quot A).profile.rows.get
        (Fin.castLE (rank_reduceCols_le quot A ht) l) := by
  have h := (reduceCols_prefix quot A ht (le_refl m)).1
  rw [← rowReduceWith_eq_reduceCols] at h
  have h' := h.getElem (i := l.val) (by simp)
  simpa [Vector.get] using h'

/-- The pivot columns of a state are the first pivot columns of the whole pass. -/
theorem reduceCols_cols_get (quot : R → R → R) (A : Hex.Matrix R n m) {t : Nat} (ht : t ≤ m)
    (l : Fin (reduceCols quot A t).profile.rank) :
    (reduceCols quot A t).profile.cols.get l =
      (Hex.Matrix.rowReduceWith quot A).profile.cols.get
        (Fin.castLE (rank_reduceCols_le quot A ht) l) := by
  have h := (reduceCols_prefix quot A ht (le_refl m)).2
  rw [← rowReduceWith_eq_reduceCols] at h
  have h' := h.getElem (i := l.val) (by simp)
  simpa [Vector.get] using h'

variable {quot : R → R → R}

/-- Just before pivot column `k` is scanned, the state has exactly `k` pivots. -/
theorem rank_reduceCols_cols (hquot : ∀ a b : R, b ≠ 0 → quot (a * b) b = a)
    (h1 : (1 : R) ≠ 0) (A : Hex.Matrix R n m)
    (k : Fin (Hex.Matrix.rowReduceWith quot A).profile.rank) :
    (reduceCols quot A ((Hex.Matrix.rowReduceWith quot A).profile.cols.get k).val).profile.rank =
      k.val := by
  have hj := ((Hex.Matrix.rowReduceWith quot A).profile.cols.get k).isLt.le
  have hS := inv_reduceCols hquot h1 A hj
  have hD := inv_rowReduceWith hquot h1 A
  apply le_antisymm
  · by_contra hlt
    have h := hS.cols_lt ⟨k.val, by omega⟩
    rw [reduceCols_cols_get quot A hj] at h
    exact lt_irrefl _ h
  · rcases Nat.eq_zero_or_pos k.val with hk | hk
    · omega
    · let k' : Fin (Hex.Matrix.rowReduceWith quot A).profile.rank := ⟨k.val - 1, by omega⟩
      have hlt : ((Hex.Matrix.rowReduceWith quot A).profile.cols.get k').val <
          ((Hex.Matrix.rowReduceWith quot A).profile.cols.get k).val :=
        hD.cols_mono (show k' < k by rw [Fin.lt_def]; simp only [k']; omega)
      have hmem : (Hex.Matrix.rowReduceWith quot A).profile.cols.get k' ∈
          (reduceCols quot A m).profile.cols.toList := by
        rw [← rowReduceWith_eq_reduceCols]
        exact (mem_toList_iff _ _).mpr ⟨k', rfl⟩
      obtain ⟨l, hl⟩ :=
        (mem_toList_iff _ _).mp (mem_reduceCols_cols_of_lt A hj (le_refl m) hlt hmem)
      rw [reduceCols_cols_get quot A hj] at hl
      have := congrArg Fin.val (hD.cols_mono.injective hl)
      simp only [Fin.val_castLE, k'] at this
      omega

/-- The leading block of the pivot block over the first pivots of a state is
nonsingular. -/
theorem det_prefix_ne_zero_of_eq (hquot : ∀ a b : R, b ≠ 0 → quot (a * b) b = a)
    (h1 : (1 : R) ≠ 0) (A : Hex.Matrix R n m) {t : Nat} (ht : t ≤ m) {a : Nat}
    (ha : a ≤ (Hex.Matrix.rowReduceWith quot A).profile.rank)
    (e : (reduceCols quot A t).profile.rank = a) :
    ((matrixEquiv A).submatrix
      (fun x : Fin a => (Hex.Matrix.rowReduceWith quot A).profile.rows.get (Fin.castLE ha x))
      (fun x : Fin a => (Hex.Matrix.rowReduceWith quot A).profile.cols.get (Fin.castLE ha x))).det
      ≠ 0 := by
  subst e
  have hS := inv_reduceCols hquot h1 A ht
  have e1 : (fun x => (Hex.Matrix.rowReduceWith quot A).profile.rows.get (Fin.castLE ha x)) =
      (reduceCols quot A t).profile.rows.get :=
    funext fun l => (reduceCols_rows_get quot A ht l).symm
  have e2 : (fun x => (Hex.Matrix.rowReduceWith quot A).profile.cols.get (Fin.castLE ha x)) =
      (reduceCols quot A t).profile.cols.get :=
    funext fun l => (reduceCols_cols_get quot A ht l).symm
  rw [e1, e2]
  have h := hS.denom_ne
  rw [hS.denom_eq] at h
  exact h

/-- Every leading block of the pivot block is nonsingular. -/
theorem det_prefix_ne_zero (hquot : ∀ a b : R, b ≠ 0 → quot (a * b) b = a)
    (h1 : (1 : R) ≠ 0) (A : Hex.Matrix R n m) {a : Nat}
    (ha : a ≤ (Hex.Matrix.rowReduceWith quot A).profile.rank) :
    ((matrixEquiv A).submatrix
      (fun x : Fin a => (Hex.Matrix.rowReduceWith quot A).profile.rows.get (Fin.castLE ha x))
      (fun x : Fin a => (Hex.Matrix.rowReduceWith quot A).profile.cols.get (Fin.castLE ha x))).det
      ≠ 0 := by
  by_cases ha' : a < (Hex.Matrix.rowReduceWith quot A).profile.rank
  · exact det_prefix_ne_zero_of_eq hquot h1 A
      ((Hex.Matrix.rowReduceWith quot A).profile.cols.get ⟨a, ha'⟩).isLt.le ha
      (rank_reduceCols_cols hquot h1 A ⟨a, ha'⟩)
  · exact det_prefix_ne_zero_of_eq hquot h1 A (le_refl m) ha
      (by rw [← rowReduceWith_eq_reduceCols]; omega)

omit [DecidableEq R] in
/-- A non-pivot entry of a state is the bordered determinant of its pivot
block. -/
theorem Inv.entry_eq_det [IsDomain R] {A : Matrix (Fin n) (Fin m) R} {t : Nat}
    {S : Hex.Matrix.ReducedForm R n m} (hS : Inv A t S) {i : Fin n}
    (hi : i ∉ S.profile.rows.toList) (j : Fin m) :
    matrixEquiv S.matrix i j =
      (A.submatrix (Fin.snoc S.profile.rows.get i) (Fin.snoc S.profile.cols.get j)).det := by
  have hB : (A.submatrix S.profile.rows.get S.profile.cols.get).det ≠ 0 := by
    have h := hS.denom_ne
    rw [hS.denom_eq] at h
    exact h
  rw [det_submatrix_snoc A _ _ i j hB, congrFun (hS.other_row i hi) j, hS.denom_eq]
  simp only [block, coeff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    Matrix.vecMul, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  ring

omit [DecidableEq R] in
/-- The lower factor: given, for each row `i`, a state `S i` whose pivot rows
come before `i` in the row order `σ` and do not contain `σ i`, the rows
`d • A[σ i] - A[σ i, cols] * adjugate B * P` of the states are the rows of
`L * A.submatrix σ id` for a lower triangular `L` with nonzero diagonal. -/
theorem exists_lower (A : Matrix (Fin n) (Fin m) R) (σ : Equiv.Perm (Fin n))
    (S : Fin n → Hex.Matrix.ReducedForm R n m) (hS : ∀ i, ∃ t, Inv A t (S i))
    (hnot : ∀ i, σ i ∉ (S i).profile.rows.toList)
    (hlt : ∀ i l, σ.symm ((S i).profile.rows.get l) < i) :
    ∃ L : Matrix (Fin n) (Fin n) R, L.IsLowerTriangular ∧ (∀ i, L.diag i ≠ 0) ∧
      L * A.submatrix σ id = Matrix.of fun i => matrixEquiv (S i).matrix (σ i) := by
  classical
  let w : ∀ i, Fin (S i).profile.rank → R := fun i =>
    (fun l => A (σ i) ((S i).profile.cols.get l)) ᵥ* (block A (S i)).adjugate
  let c : Fin n → Fin n → R := fun i x =>
    (if x = σ i then (S i).denom else 0) -
      ∑ l, if x = (S i).profile.rows.get l then w i l else 0
  refine ⟨Matrix.of fun i j => c i (σ j), ?_, ?_, ?_⟩
  · intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    simp only [Matrix.of_apply, c]
    rw [ite_eq_right (fun h => (ne_of_lt hij').symm (σ.injective h)), zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun l _ => ite_eq_right fun h => ?_
    have := hlt i l
    rw [← h, Equiv.symm_apply_apply] at this
    exact lt_asymm this hij'
  · intro i
    obtain ⟨t, hSi⟩ := hS i
    simp only [Matrix.diag_apply, Matrix.of_apply, c]
    rw [Finset.sum_eq_zero fun l _ =>
      ite_eq_right fun h => hnot i ((mem_toList_iff _ _).mpr ⟨l, h.symm⟩), sub_zero]
    exact hSi.denom_ne
  · ext i j
    obtain ⟨t, hSi⟩ := hS i
    rw [Matrix.mul_apply, Matrix.of_apply, congrFun (hSi.other_row (σ i) (hnot i)) j]
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    rw [Equiv.sum_comp σ (fun x => c i x * A x j)]
    simp only [c, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [coeff, ← Matrix.vecMul_vecMul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
      Matrix.submatrix_apply, id_eq, w]

/-- The producer's pivots give an echelon decomposition: with an exact
quotient, the rows eliminated just before each pivot step, followed by the
non-pivot rows eliminated by the final block, are the rows of
`L * A.submatrix σ id` for a lower triangular `L` with nonzero diagonal, in
echelon form with the producer's pivot columns. -/
theorem exists_decomposition (hquot : ∀ a b : R, b ≠ 0 → quot (a * b) b = a)
    (h1 : (1 : R) ≠ 0) (A : Hex.Matrix R n m) :
    ∃ L σ pivot, Echelon.Decomposition (matrixEquiv A) L σ pivot := by
  classical
  have := isDomain_of_quot quot hquot h1
  have hD := inv_rowReduceWith hquot h1 A
  have hinj := rowReduceWith_rows_injective hquot h1 A
  have hrn : (Hex.Matrix.rowReduceWith quot A).profile.rank ≤ n := by
    simpa using Fintype.card_le_of_injective _ hinj
  -- the row order: pivot rows first, in elimination order
  let e : {i : Fin n // i.val < (Hex.Matrix.rowReduceWith quot A).profile.rank} ≃
      {x : Fin n // x ∈ (Hex.Matrix.rowReduceWith quot A).profile.rows.toList} :=
    Equiv.ofBijective
      (fun i => ⟨(Hex.Matrix.rowReduceWith quot A).profile.rows.get ⟨i.val.val, i.property⟩,
        (mem_toList_iff _ _).mpr ⟨_, rfl⟩⟩)
      ⟨fun a b hab => by
        have := hinj (congrArg Subtype.val hab)
        exact Subtype.ext (Fin.ext (by simpa using congrArg Fin.val this)),
       fun x => by
        obtain ⟨k, hk⟩ := (mem_toList_iff _ _).mp x.property
        exact ⟨⟨⟨k.val, by omega⟩, k.isLt⟩, Subtype.ext hk⟩⟩
  let σ : Equiv.Perm (Fin n) := e.extendSubtype
  have hσ : ∀ (i : Fin n) (h : i.val < (Hex.Matrix.rowReduceWith quot A).profile.rank),
      σ i = (Hex.Matrix.rowReduceWith quot A).profile.rows.get ⟨i.val, h⟩ := fun i h => by
    rw [Equiv.extendSubtype_apply_of_mem e i h]
    rfl
  have hσ' : ∀ i : Fin n, ¬ i.val < (Hex.Matrix.rowReduceWith quot A).profile.rank →
      σ i ∉ (Hex.Matrix.rowReduceWith quot A).profile.rows.toList :=
    fun i h => Equiv.extendSubtype_not_mem e i h
  have hσsymm : ∀ k : Fin (Hex.Matrix.rowReduceWith quot A).profile.rank,
      σ.symm ((Hex.Matrix.rowReduceWith quot A).profile.rows.get k) = ⟨k.val, by omega⟩ :=
    fun k => by rw [Equiv.symm_apply_eq, hσ _ k.isLt]
  -- the state that eliminates each row
  let S : Fin n → Hex.Matrix.ReducedForm R n m := fun i =>
    if h : i.val < (Hex.Matrix.rowReduceWith quot A).profile.rank then
      reduceCols quot A ((Hex.Matrix.rowReduceWith quot A).profile.cols.get ⟨i.val, h⟩).val
    else Hex.Matrix.rowReduceWith quot A
  have hSpos : ∀ (i : Fin n) (h : i.val < (Hex.Matrix.rowReduceWith quot A).profile.rank),
      S i = reduceCols quot A ((Hex.Matrix.rowReduceWith quot A).profile.cols.get ⟨i.val, h⟩).val :=
    fun _ h => dite_eq_left h
  have hSneg : ∀ i : Fin n, ¬ i.val < (Hex.Matrix.rowReduceWith quot A).profile.rank →
      S i = Hex.Matrix.rowReduceWith quot A :=
    fun _ h => dite_eq_right h
  have hfind : ∀ (i : Fin n) (h : i.val < (Hex.Matrix.rowReduceWith quot A).profile.rank),
      Hex.Matrix.findPivotRow? (S i).matrix (S i).profile.rows.toList
        ((Hex.Matrix.rowReduceWith quot A).profile.cols.get ⟨i.val, h⟩) =
        some (σ i) := fun i h => by
    rw [hσ i h, hSpos i h]
    exact findPivotRow?_reduceCols_eq hquot h1 A ⟨i.val, h⟩
  have hInvpos : ∀ (i : Fin n) (h : i.val < (Hex.Matrix.rowReduceWith quot A).profile.rank),
      Inv (matrixEquiv A) ((Hex.Matrix.rowReduceWith quot A).profile.cols.get ⟨i.val, h⟩).val
        (S i) := fun i h => by
    rw [hSpos i h]
    exact inv_reduceCols hquot h1 A
      ((Hex.Matrix.rowReduceWith quot A).profile.cols.get ⟨i.val, h⟩).isLt.le
  have hInvneg : ∀ i : Fin n, ¬ i.val < (Hex.Matrix.rowReduceWith quot A).profile.rank →
      Inv (matrixEquiv A) m (S i) := fun i h => by
    rw [hSneg i h]
    exact hD
  have hInv : ∀ i, ∃ t, Inv (matrixEquiv A) t (S i) := fun i => by
    by_cases h : i.val < (Hex.Matrix.rowReduceWith quot A).profile.rank
    · exact ⟨_, hInvpos i h⟩
    · exact ⟨_, hInvneg i h⟩
  have hnot : ∀ i, σ i ∉ (S i).profile.rows.toList := fun i => by
    by_cases h : i.val < (Hex.Matrix.rowReduceWith quot A).profile.rank
    · exact (Hex.Matrix.findPivotRow?_some (hfind i h)).1
    · rw [hSneg i h]
      exact hσ' i h
  have hlt : ∀ i l, σ.symm ((S i).profile.rows.get l) < i := by
    intro i
    by_cases h : i.val < (Hex.Matrix.rowReduceWith quot A).profile.rank
    · rw [hSpos i h]
      intro l
      have hj := ((Hex.Matrix.rowReduceWith quot A).profile.cols.get ⟨i.val, h⟩).isLt.le
      rw [reduceCols_rows_get quot A hj, hσsymm, Fin.lt_def]
      have hr : _ = i.val := rank_reduceCols_cols hquot h1 A ⟨i.val, h⟩
      have := l.isLt
      simp only [Fin.val_castLE]
      omega
    · rw [hSneg i h]
      intro l
      rw [hσsymm, Fin.lt_def]
      have := l.isLt
      simp only
      omega
  obtain ⟨L, hL, hdiag, hLA⟩ := exists_lower (matrixEquiv A) σ S hInv hnot hlt
  -- the pivots
  let pivot : Fin n → WithTop (Fin m) := fun i =>
    if h : i.val < (Hex.Matrix.rowReduceWith quot A).profile.rank then
      (((Hex.Matrix.rowReduceWith quot A).profile.cols.get ⟨i.val, h⟩ : Fin m) : WithTop (Fin m))
    else ⊤
  refine ⟨L, σ, pivot, ⟨?_, hL, hdiag⟩⟩
  rw [hLA, Matrix.isPivotedBy_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    by_cases hb : b.val < (Hex.Matrix.rowReduceWith quot A).profile.rank
    · have ha : a.val < (Hex.Matrix.rowReduceWith quot A).profile.rank :=
        lt_of_le_of_lt (Fin.le_def.mp hab) hb
      simp only [pivot, dite_eq_left ha, dite_eq_left hb]
      exact WithTop.coe_le_coe.mpr (hD.cols_mono.monotone (Fin.le_def.mpr (Fin.le_def.mp hab)))
    · simp only [pivot, dite_eq_right hb]
      exact le_top
  · intro a ha b hb hab
    have hval : ∀ i : Fin n, pivot i ≠ ⊤ → i.val < (Hex.Matrix.rowReduceWith quot A).profile.rank :=
      fun i hi => by
        by_contra h
        exact hi (by simp only [pivot, dite_eq_right h])
    have ha' := hval a ha
    have hb' := hval b hb
    simp only [pivot, dite_eq_left ha', dite_eq_left hb']
    exact WithTop.coe_lt_coe.mpr (hD.cols_mono (Fin.lt_def.mpr (Fin.lt_def.mp hab)))
  · intro i
    by_cases h : i.val < (Hex.Matrix.rowReduceWith quot A).profile.rank
    · have hSi := hInvpos i h
      simp only [pivot, dite_eq_left h, Matrix.of_apply]
      refine ⟨fun j hj => ?_, fun c hc => ?_⟩
      · exact hSi.cleared (σ i) (hnot i) j (Fin.lt_def.mp (WithTop.coe_lt_coe.mp hj))
      · rw [← WithTop.coe_eq_coe.mp hc, matrixEquiv_apply]
        exact (Hex.Matrix.findPivotRow?_some (hfind i h)).2.1
    · have hSi := hInvneg i h
      simp only [pivot, dite_eq_right h, Matrix.of_apply]
      refine ⟨fun j _ => hSi.cleared (σ i) (hnot i) j j.isLt, fun c hc => ?_⟩
      exact absurd hc WithTop.top_ne_coe

/-- The pass over `[B | 1]`, when every leading block of `B` is nonsingular,
has full rank, pivot columns `0, …, r - 1`, and pivot rows `0, …, r - 1` in
that order: before column `k` its pivot rows are `0, …, k - 1`, and the
eliminated entry of row `k` there is the leading `(k + 1) × (k + 1)` minor of
`B`, so the least-index search selects row `k`. -/
theorem augment_profile (hquot : ∀ a b : R, b ≠ 0 → quot (a * b) b = a) (h1 : (1 : R) ≠ 0)
    {r : Nat} (B : Hex.Matrix R r r)
    (hB : ∀ a (ha : a ≤ r), ((matrixEquiv B).submatrix (Fin.castLE ha) (Fin.castLE ha)).det ≠ 0) :
    (Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.rank = r ∧
    (∀ k, ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.cols.get k).val =
      k.val) ∧
    (∀ k, ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.rows.get k).val =
      k.val) := by
  have := isDomain_of_quot quot hquot h1
  have hS₂ := inv_rowReduceWith hquot h1 (Hex.Matrix.augmentIdentity B)
  have hrank : (Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.rank = r :=
    hS₂.rank_eq.symm.trans (rank_augmentIdentity B)
  have hdetB : (matrixEquiv B).det ≠ 0 := by simpa using hB r le_rfl
  have hcols : ∀ k,
      ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.cols.get k).val =
        k.val := by
    have hmem := fun c => augment_col_mem_cols hquot h1 B hdetB c
    have hS₂' := hS₂
    have hrank' := hrank
    generalize Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B) = X
      at hmem hS₂' hrank' ⊢
    obtain ⟨⟨r₂, rows₂, cols₂⟩, d₂, M₂⟩ := X
    simp only at hmem hS₂' hrank' ⊢
    subst r₂
    intro k
    rw [strictMono_eq_castAdd cols₂.get hS₂'.cols_mono
      (fun c => (mem_toList_iff cols₂ _).mp (hmem c)) k]
    rfl
  refine ⟨hrank, hcols, ?_⟩
  have main : ∀ N, ∀ k : Fin (Hex.Matrix.rowReduceWith quot
      (Hex.Matrix.augmentIdentity B)).profile.rank, k.val < N →
      ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.rows.get k).val =
        k.val := by
    intro N
    induction N with
    | zero => intro k hk; omega
    | succ N ih =>
      intro k hk
      have hk' : k.val < r := by have := k.isLt; omega
      have hj :=
        ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.cols.get k).isLt.le
      have hSr := rank_reduceCols_cols hquot h1 (Hex.Matrix.augmentIdentity B) k
      have hSinv := inv_reduceCols hquot h1 (Hex.Matrix.augmentIdentity B) hj
      obtain ⟨hpn, -, hleast⟩ := Hex.Matrix.findPivotRow?_some
        (findPivotRow?_reduceCols_eq hquot h1 (Hex.Matrix.augmentIdentity B) k)
      have hSrows : ∀ l, ((reduceCols quot (Hex.Matrix.augmentIdentity B)
          ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.cols.get
            k).val).profile.rows.get l).val = l.val := fun l => by
        have hl := l.isLt
        rw [reduceCols_rows_get quot _ hj l,
          ih (Fin.castLE (rank_reduceCols_le quot _ hj) l) (by simp only [Fin.val_castLE]; omega),
          Fin.val_castLE]
      have hScols : ∀ l, ((reduceCols quot (Hex.Matrix.augmentIdentity B)
          ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.cols.get
            k).val).profile.cols.get l).val = l.val := fun l => by
        rw [reduceCols_cols_get quot _ hj l, hcols, Fin.val_castLE]
      have hnotS : ∀ x : Fin r, x ∈ (reduceCols quot (Hex.Matrix.augmentIdentity B)
          ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.cols.get
            k).val).profile.rows.toList → x.val < k.val := by
        intro x hx
        obtain ⟨l, rfl⟩ := (mem_toList_iff _ _).mp hx
        have := l.isLt
        rw [hSrows]
        omega
      have hge : k.val ≤
          ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.rows.get k).val := by
        by_contra hlt
        apply hpn
        refine (mem_toList_iff _ _).mpr ⟨⟨((Hex.Matrix.rowReduceWith quot
          (Hex.Matrix.augmentIdentity B)).profile.rows.get k).val, by omega⟩, Fin.ext ?_⟩
        rw [hSrows]
      have hle :
          ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.rows.get k).val ≤
            k.val := by
        by_contra hgt
        let i : Fin r := ⟨k.val, hk'⟩
        have hi : i ∉ (reduceCols quot (Hex.Matrix.augmentIdentity B)
            ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.cols.get
              k).val).profile.rows.toList := fun h => by
          have := hnotS i h
          simp only [i] at this
          omega
        have h0 := hleast i (Fin.lt_def.mpr (Nat.lt_of_not_le hgt)) hi
        have hdet := hSinv.entry_eq_det hi
          ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.cols.get k)
        rw [matrixEquiv_apply, h0] at hdet
        have ha : (reduceCols quot (Hex.Matrix.augmentIdentity B)
            ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.cols.get
              k).val).profile.rank + 1 ≤ r := by omega
        apply hB _ ha
        have hsub : (matrixEquiv (Hex.Matrix.augmentIdentity B)).submatrix
            (Fin.snoc (reduceCols quot (Hex.Matrix.augmentIdentity B)
              ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.cols.get
                k).val).profile.rows.get i)
            (Fin.snoc (reduceCols quot (Hex.Matrix.augmentIdentity B)
              ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.cols.get
                k).val).profile.cols.get
              ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.cols.get k)) =
            (matrixEquiv B).submatrix (Fin.castLE ha) (Fin.castLE ha) := by
          ext x y
          rw [Matrix.submatrix_apply, Matrix.submatrix_apply]
          have hx : (Fin.snoc (reduceCols quot (Hex.Matrix.augmentIdentity B)
              ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.cols.get
                k).val).profile.rows.get i : Fin (_ + 1) → Fin r) x = Fin.castLE ha x := by
            apply Fin.ext
            induction x using Fin.lastCases with
            | last => simp only [Fin.snoc_last, Fin.val_castLE, Fin.val_last, i, hSr]
            | cast x => simp only [Fin.snoc_castSucc, hSrows, Fin.val_castLE, Fin.val_castSucc]
          have hy : (Fin.snoc (reduceCols quot (Hex.Matrix.augmentIdentity B)
              ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.cols.get
                k).val).profile.cols.get
              ((Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).profile.cols.get k) :
                Fin (_ + 1) → Fin (r + r)) y = Fin.castAdd r (Fin.castLE ha y) := by
            apply Fin.ext
            induction y using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_last, Fin.val_castAdd, Fin.val_castLE, Fin.val_last]
              rw [hSr]
              exact hcols k
            | cast y => simp only [Fin.snoc_castSucc, hScols, Fin.val_castAdd, Fin.val_castLE,
                Fin.val_castSucc]
          rw [hx, hy, matrixEquiv_augmentIdentity_castAdd]
        rw [← hsub]
        exact hdet.symm
      omega
  exact fun k => main _ k k.isLt

/-- When every leading block of `B` is nonsingular, the pass over `[B | 1]`
yields exactly `det B` and `adjugate B`. -/
theorem augment_denom_adj (hquot : ∀ a b : R, b ≠ 0 → quot (a * b) b = a) (h1 : (1 : R) ≠ 0)
    {r : Nat} (B : Hex.Matrix R r r)
    (hB : ∀ a (ha : a ≤ r), ((matrixEquiv B).submatrix (Fin.castLE ha) (Fin.castLE ha)).det ≠ 0) :
    (Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B)).denom = (matrixEquiv B).det ∧
      matrixEquiv (Hex.Matrix.adjugateOf
        (Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B))) =
        (matrixEquiv B).adjugate := by
  obtain ⟨hrank, hcols, hrows⟩ := augment_profile hquot h1 B hB
  have hS₂ := inv_rowReduceWith hquot h1 (Hex.Matrix.augmentIdentity B)
  generalize Hex.Matrix.rowReduceWith quot (Hex.Matrix.augmentIdentity B) = D₂
    at hrank hcols hrows hS₂ ⊢
  obtain ⟨⟨r₂, rows₂, cols₂⟩, d₂, M₂⟩ := D₂
  simp only at hrank hcols hrows hS₂ ⊢
  subst r₂
  have hrows' : ∀ k, rows₂.get k = k := fun k => Fin.ext (hrows k)
  have hcols' : ∀ k, cols₂.get k = Fin.castAdd r k := fun k => Fin.ext (hcols k)
  have hblock : block (matrixEquiv (Hex.Matrix.augmentIdentity B))
      ⟨⟨r, rows₂, cols₂⟩, d₂, M₂⟩ = matrixEquiv B := by
    ext a b
    simp only [block, Matrix.submatrix_apply, hrows', hcols', matrixEquiv_augmentIdentity_castAdd]
  refine ⟨?_, ?_⟩
  · rw [← hblock]
    exact hS₂.denom_eq
  · ext k l
    rw [Hex.Matrix.adjugateOf, matrixEquiv_ofFn, pivotRowAt_eq, Hex.Matrix.getElem_pair_eq_nested,
      ← matrixEquiv_apply]
    have h := congrFun (hS₂.pivot_row k) ⟨r + l.val, by omega⟩
    rw [h]
    simp only [coeff, hblock, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    have hnat : (⟨r + l.val, by omega⟩ : Fin (r + r)) = Fin.natAdd r l := rfl
    simp only [hnat, matrixEquiv_augmentIdentity_natAdd, hrows', mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Every leading block of the producer's pivot block is nonsingular. -/
theorem det_selectedSubmatrix_lead_ne_zero (hquot : ∀ a b : R, b ≠ 0 → quot (a * b) b = a)
    (h1 : (1 : R) ≠ 0) (A : Hex.Matrix R n m) (a : Nat)
    (ha : a ≤ (Hex.Matrix.rowReduceWith quot A).profile.rank) :
    ((matrixEquiv (Hex.Matrix.selectedSubmatrix A (Hex.Matrix.rowReduceWith quot A).profile.rows
      (Hex.Matrix.rowReduceWith quot A).profile.cols)).submatrix
        (Fin.castLE ha) (Fin.castLE ha)).det ≠ 0 := by
  rw [matrixEquiv_selectedSubmatrix]
  exact det_prefix_ne_zero hquot h1 A ha

end RowReduce

open RowReduce

/-- Every matrix over a domain has an echelon decomposition: a lower
triangular `L` with nonzero diagonal and a row permutation `σ` with
`L * A.submatrix σ id` in echelon form. -/
theorem exists_decomposition [IsDomain R] (A : Hex.Matrix R n m) :
    ∃ L σ pivot, Echelon.Decomposition (matrixEquiv A) L σ pivot := by
  classical
  let quot : R → R → R := fun a b => if h : ∃ q, a = q * b then h.choose else 0
  have hquot : ∀ a b : R, b ≠ 0 → quot (a * b) b = a := by
    intro a b hb
    have h : ∃ q, a * b = q * b := ⟨a, rfl⟩
    simp only [quot, dite_eq_left h]
    exact mul_right_cancel₀ hb h.choose_spec.symm
  exact RowReduce.exists_decomposition hquot one_ne_zero A

/-- A checked certificate over a domain has an echelon decomposition with
`c.rank` pivots. The decomposition comes from the producer, not from the
certificate's own index sets, which need not be those of any echelon form. -/
theorem exists_decomposition_of_checkRank [IsDomain R] {A : Hex.Matrix R n m}
    {c : Hex.Matrix.RankCert R n m} (h : Hex.Matrix.checkRank A c = true) :
    ∃ L σ pivot, Echelon.Decomposition (matrixEquiv A) L σ pivot ∧
      Finset.card ({i : Fin n | pivot i ≠ ⊤} : Finset (Fin n)) = c.rank := by
  obtain ⟨L, σ, pivot, hD⟩ := exists_decomposition A
  exact ⟨L, σ, pivot, hD, hD.rank_eq.symm.trans (checkRank_sound h)⟩

/-- With an exact quotient over a nontrivial ring, the certificate's
denominator is exactly the
determinant of its block `B`. -/
theorem rankCertWith_denom {quot : R → R → R} (hquot : ∀ a b : R, b ≠ 0 → quot (a * b) b = a)
    (h1 : (1 : R) ≠ 0) (A : Hex.Matrix R n m) :
    (Hex.Matrix.rankCertWith quot A).denom =
      (matrixEquiv (Hex.Matrix.selectedSubmatrix A (Hex.Matrix.rankCertWith quot A).rows
        (Hex.Matrix.rankCertWith quot A).cols)).det :=
  (augment_denom_adj hquot h1 _ (det_selectedSubmatrix_lead_ne_zero hquot h1 A)).1

/-- With an exact quotient over a nontrivial ring, the certificate's `adj` is
exactly the adjugate of
its block `B`. -/
theorem rankCertWith_adj {quot : R → R → R} (hquot : ∀ a b : R, b ≠ 0 → quot (a * b) b = a)
    (h1 : (1 : R) ≠ 0) (A : Hex.Matrix R n m) :
    matrixEquiv (Hex.Matrix.rankCertWith quot A).adj =
      (matrixEquiv (Hex.Matrix.selectedSubmatrix A (Hex.Matrix.rankCertWith quot A).rows
        (Hex.Matrix.rankCertWith quot A).cols)).adjugate :=
  (augment_denom_adj hquot h1 _ (det_selectedSubmatrix_lead_ne_zero hquot h1 A)).2

end HexMatrixTheory
