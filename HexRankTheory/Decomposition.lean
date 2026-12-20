/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRankTheory.Sound
public import HexRankTheory.Cert
public import Mathlib.LinearAlgebra.Matrix.Echelon.Decomposition

public section

/-!
# Rank certificates and echelon decompositions

A checked rank certificate together with a lower triangular transform `T` of
its pivot rows with nonzero diagonal, putting them in echelon form at the
certificate's columns,
gives Mathlib's `Echelon.Decomposition`: the permutation brings the pivot rows
to the top in certificate order, and the remaining rows are cleared by the
certificate's all-column identity. Conversely a decomposition determines the
rank, so a checking certificate of that rank exists.
-/

namespace HexMatrixTheory

open Matrix

universe u

variable {R : Type u} [CommRing R] {n m r : Nat}

namespace Decomposition

/-- A sum over `Fin n` of terms supported on the first `r` indices is a sum
over `Fin r`. -/
theorem sum_dite_lt {R : Type*} [AddCommMonoid R] (h : r ≤ n) (f : Fin r → R) :
    (∑ k : Fin n, if hk : k.val < r then f ⟨k.val, hk⟩ else 0) = ∑ k : Fin r, f k := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb h)))
    (fun k _ hk => ?_), Finset.sum_map]
  · exact Finset.sum_congr rfl fun k _ => by simp
  · rw [dite_eq_right_iff]
    intro hk'
    exact absurd (Finset.mem_map.mpr ⟨(⟨k.val, hk'⟩ : Fin r), Finset.mem_univ _, Fin.ext rfl⟩) hk

variable (M : Matrix (Fin n) (Fin m) R) {rows : Fin r → Fin n}
  {cols : Fin r → Fin m} {d : R} {adj : Matrix (Fin r) (Fin r) R}

/-- The rows of a certificate with `B * adj = d • 1` and `d ≠ 0` are distinct:
two equal rows of `B` give two equal rows of `d • 1`. No domain hypothesis is
needed. -/
theorem rows_injective (hd : d ≠ 0) (h2 : M.submatrix rows cols * adj = d • 1) :
    Function.Injective rows := by
  intro i j hij
  by_contra hne
  have h := congrFun (congrFun h2 i) i
  have h' := congrFun (congrFun h2 j) i
  simp only [Matrix.mul_apply, submatrix_apply, hij, Matrix.smul_apply, one_apply_eq,
    one_apply_ne (Ne.symm hne), smul_eq_mul, mul_one, mul_zero] at h h'
  exact hd (h.symm.trans h')

/-- Positions `k < r` of `Fin n`, as `Fin r`. -/
def firstEquiv (hr : r ≤ n) : {i : Fin n // i.val < r} ≃ Fin r where
  toFun i := ⟨i.1.val, i.2⟩
  invFun k := ⟨⟨k.val, k.2.trans_le hr⟩, k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Injective rows fit: `r ≤ n`. -/
theorem le_of_injective (hinj : Function.Injective rows) : r ≤ n := by
  simpa using Fintype.card_le_of_injective rows hinj

/-- The permutation of `Fin n` sending position `k < r` to `rows k`. -/
noncomputable def perm (hinj : Function.Injective rows) : Equiv.Perm (Fin n) :=
  Equiv.extendSubtype ((firstEquiv (le_of_injective hinj)).trans (Equiv.ofInjective rows hinj))

/-- `perm` sends position `k < r` to `rows k`. -/
theorem perm_lt (hinj : Function.Injective rows) (k : Fin n) (hk : k.val < r) :
    perm hinj k = rows ⟨k.val, hk⟩ := by
  unfold perm
  rw [Equiv.extendSubtype_apply_of_mem _ k hk]
  rfl

/-- The pivot of position `k`: the certificate's column for `k < r`, else `⊤`. -/
def pivot (cols : Fin r → Fin m) (k : Fin n) : WithTop (Fin m) :=
  if hk : k.val < r then (cols ⟨k.val, hk⟩ : WithTop (Fin m)) else ⊤

/-- The transform: the block `T` on the pivot positions `i, k < r`, zero for
`i < r ≤ k`, and for a position `i ≥ r` the row `-(M[σ i, cols] * adj)` on the
pivot positions and `d` on the diagonal. Its product with `M.submatrix σ id`
has the rows of `T * P` at the pivot positions (`mul_lt`), and elsewhere the
rows `d • M[σ i, :] - M[σ i, cols] * adj * P`, which vanish by the
certificate's third identity (`mul_ge`). -/
noncomputable def transform (σ : Equiv.Perm (Fin n)) (cols : Fin r → Fin m) (d : R)
    (adj : Matrix (Fin r) (Fin r) R) (T : Matrix (Fin r) (Fin r) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k =>
    if hi : i.val < r then
      if hk : k.val < r then T ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0
    else if hk : k.val < r then -(∑ l, M (σ i) (cols l) * adj l ⟨k.val, hk⟩)
    else if i = k then d else 0


variable {M}

/-- The pivot-pivot block of `transform` is `T`. -/
theorem transform_lt_lt {σ : Equiv.Perm (Fin n)} {T : Matrix (Fin r) (Fin r) R} {i k : Fin n}
    (hi : i.val < r) (hk : k.val < r) :
    transform M σ cols d adj T i k = T ⟨i.val, hi⟩ ⟨k.val, hk⟩ := by
  simp [transform, hi, hk]

/-- The pivot-rows, non-pivot-columns block of `transform` is zero. -/
theorem transform_lt_ge {σ : Equiv.Perm (Fin n)} {T : Matrix (Fin r) (Fin r) R} {i k : Fin n}
    (hi : i.val < r) (hk : ¬ k.val < r) : transform M σ cols d adj T i k = 0 := by
  simp [transform, hi, hk]

/-- The non-pivot-rows, pivot-columns block of `transform` is `-M[σ i, cols] * adj`. -/
theorem transform_ge_lt {σ : Equiv.Perm (Fin n)} {T : Matrix (Fin r) (Fin r) R} {i k : Fin n}
    (hi : ¬ i.val < r) (hk : k.val < r) :
    transform M σ cols d adj T i k = -(∑ l, M (σ i) (cols l) * adj l ⟨k.val, hk⟩) := by
  simp [transform, hi, hk]

/-- The non-pivot block of `transform` is `d • 1`. -/
theorem transform_ge_ge {σ : Equiv.Perm (Fin n)} {T : Matrix (Fin r) (Fin r) R} {i k : Fin n}
    (hi : ¬ i.val < r) (hk : ¬ k.val < r) :
    transform M σ cols d adj T i k = if i = k then d else 0 := by
  simp [transform, hi, hk]

/-- The pivot rows of `transform * M.submatrix σ id` are `T * P`. -/
theorem mul_lt {σ : Equiv.Perm (Fin n)} {T : Matrix (Fin r) (Fin r) R} (hr : r ≤ n)
    (hσ : ∀ (k : Fin n) (hk : k.val < r), σ k = rows ⟨k.val, hk⟩) (i : Fin n) (hi : i.val < r)
    (j : Fin m) :
    (transform M σ cols d adj T * M.submatrix σ id) i j =
      (T * M.submatrix rows id) ⟨i.val, hi⟩ j := by
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← sum_dite_lt hr (fun k => T ⟨i.val, hi⟩ k * M.submatrix rows id k j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k.val < r
  · rw [transform_lt_lt hi hk]
    simp [hk, hσ k hk]
  · rw [transform_lt_ge hi hk]
    simp [hk]

/-- The non-pivot rows of `transform * M.submatrix σ id` vanish, by identity 3. -/
theorem mul_ge {σ : Equiv.Perm (Fin n)} {T : Matrix (Fin r) (Fin r) R} (hr : r ≤ n)
    (hσ : ∀ (k : Fin n) (hk : k.val < r), σ k = rows ⟨k.val, hk⟩)
    (h3 : d • M = M.submatrix id cols * (adj * M.submatrix rows id)) (i : Fin n)
    (hi : ¬ i.val < r) (j : Fin m) :
    (transform M σ cols d adj T * M.submatrix σ id) i j = 0 := by
  have h3' := congrFun (congrFun h3 (σ i)) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, submatrix_apply, id] at h3'
  have hsplit : ∀ k : Fin n, transform M σ cols d adj T i k * M.submatrix σ id k j =
      (if hk : k.val < r then
        -(∑ l, M (σ i) (cols l) * adj l ⟨k.val, hk⟩) * M (rows ⟨k.val, hk⟩) j else 0) +
      (if i = k then d * M (σ k) j else 0) := by
    intro k
    by_cases hk : k.val < r
    · have hik : i ≠ k := fun h => hi (h ▸ hk)
      rw [transform_ge_lt hi hk]
      simp [hk, hik, hσ k hk]
    · rw [transform_ge_ge hi hk]
      by_cases hik : i = k <;> simp [hk, hik]
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib,
    sum_dite_lt hr (fun k => -(∑ l, M (σ i) (cols l) * adj l k) * M (rows k) j),
    Finset.sum_ite_eq Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [h3']
  simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun x y => M (σ i) (cols y) * (adj y x * M (rows x) j))]
  exact neg_add_cancel (∑ x, ∑ y, M (σ i) (cols x) * (adj x y * M (rows y) j))

/-- `pivot` at a position `i < r` is the certificate column. -/
theorem pivot_lt {i : Fin n} (hi : i.val < r) : pivot cols i = (cols ⟨i.val, hi⟩ : WithTop _) := by
  simp [pivot, hi]

/-- `pivot` at a position `i ≥ r` is `⊤`. -/
theorem pivot_ge {i : Fin n} (hi : ¬ i.val < r) : pivot cols i = ⊤ := by
  simp [pivot, hi]

/-- A position with a pivot is below `r`. -/
theorem lt_of_pivot_ne_top {i : Fin n} (hi : pivot cols i ≠ ⊤) : i.val < r := by
  by_contra h
  exact hi (pivot_ge h)

variable (M)

/-- A checked certificate identity triple and a lower triangular transform `T`
of the pivot rows, with nonzero diagonal and `T * P` pivoted at the certificate
columns, give an echelon decomposition of `M`. -/
theorem of_identities (hd : d ≠ 0) (h2 : M.submatrix rows cols * adj = d • 1)
    (h3 : d • M = M.submatrix id cols * (adj * M.submatrix rows id))
    (T : Matrix (Fin r) (Fin r) R) (hT : T.IsLowerTriangular) (hTd : ∀ i, T.diag i ≠ 0)
    (hTP : (T * M.submatrix rows id).IsPivotedBy fun k => (cols k : WithTop (Fin m))) :
    Echelon.Decomposition M (transform M (perm (rows_injective M hd h2)) cols d adj T)
      (perm (rows_injective M hd h2)) (pivot cols) := by
  have hr := le_of_injective (rows_injective M hd h2)
  have hσ := perm_lt (rows_injective M hd h2)
  refine ⟨?_, ?_, ?_⟩
  · rw [isPivotedBy_iff]
    refine ⟨fun a b hab => ?_, fun a ha b hb hab => ?_, fun i => ?_⟩
    · by_cases hb : b.val < r
      · have ha : a.val < r := lt_of_le_of_lt (Fin.le_def.mp hab) hb
        rw [pivot_lt ha, pivot_lt hb]
        exact hTP.monotone (Fin.mk_le_mk.mpr hab)
      · rw [pivot_ge hb]
        exact le_top
    · have ha' := lt_of_pivot_ne_top ha
      have hb' := lt_of_pivot_ne_top hb
      rw [pivot_lt ha', pivot_lt hb']
      exact hTP.strictMonoOn (by simp) (by simp) (Fin.mk_lt_mk.mpr hab)
    · by_cases hi : i.val < r
      · have he := hTP.isPivotEntry ⟨i.val, hi⟩
        rw [pivot_lt hi]
        simp only [mul_lt hr hσ i hi]
        exact he
      · rw [pivot_ge hi]
        simp [mul_ge hr hσ h3 i hi]
  · intro i k hik
    have hik' : i < k := hik
    by_cases hi : i.val < r <;> by_cases hk : k.val < r
    · rw [transform_lt_lt hi hk]
      exact hT (show (⟨i.val, hi⟩ : Fin r) < ⟨k.val, hk⟩ from hik')
    · exact transform_lt_ge hi hk
    · exact absurd (lt_trans (Fin.lt_def.mp hik') hk) hi
    · rw [transform_ge_ge hi hk]
      simp [ne_of_lt hik']
  · intro i
    rw [Matrix.diag_apply]
    by_cases hi : i.val < r
    · rw [transform_lt_lt hi hi]
      exact hTd _
    · rw [transform_ge_ge hi hi]
      simpa using hd

/-- The number of pivots is the number of selected rows. -/
theorem card_pivot (h : r ≤ n) :
    Finset.card ({i : Fin n | pivot cols i ≠ ⊤} : Finset (Fin n)) = r := by
  have : ({i : Fin n | pivot cols i ≠ ⊤} : Finset (Fin n)) =
      Finset.univ.map (Fin.castLEEmb h) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val, lt_of_pivot_ne_top hi⟩, Fin.ext rfl⟩
    · rintro ⟨k, rfl⟩
      rw [pivot_lt (by simp)]
      exact WithTop.coe_ne_top
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

end Decomposition

namespace RankCert

variable [DecidableEq R] {A : Hex.Matrix R n m} {c : Hex.Matrix.RankCert R n m}

/-- The rows of a checked certificate are distinct, over any commutative ring. -/
theorem rows_injective (h : Hex.Matrix.checkRank A c = true) : Function.Injective c.rows.get :=
  have ⟨hd, h2, _⟩ := (checkRank_iff_matrixEquiv A c).mp h
  Decomposition.rows_injective _ hd h2

/-- The permutation of a checked certificate: position `k < c.rank` goes to
`c.rows[k]`. -/
noncomputable def perm (h : Hex.Matrix.checkRank A c = true) : Equiv.Perm (Fin n) :=
  Decomposition.perm (rows_injective h)

/-- The transform of a checked certificate with lower triangular pivot-block
transform `T`. -/
noncomputable def transform (h : Hex.Matrix.checkRank A c = true)
    (T : Matrix (Fin c.rank) (Fin c.rank) R) : Matrix (Fin n) (Fin n) R :=
  Decomposition.transform (matrixEquiv A) (perm h) c.cols.get c.denom (matrixEquiv c.adj) T

/-- A checked certificate and a lower triangular transform `T` of its pivot
rows with nonzero diagonal, putting them in echelon form at the certificate's
columns, give an echelon decomposition of `A`. -/
theorem decomposition (h : Hex.Matrix.checkRank A c = true)
    (T : Matrix (Fin c.rank) (Fin c.rank) R) (hT : T.IsLowerTriangular)
    (hTd : ∀ i, T.diag i ≠ 0)
    (hTP : (T * (matrixEquiv A).submatrix c.rows.get id).IsPivotedBy
      fun k => (c.cols.get k : WithTop (Fin m))) :
    Echelon.Decomposition (matrixEquiv A) (transform h T) (perm h)
      (Decomposition.pivot c.cols.get) :=
  have ⟨hd, h2, h3⟩ := (checkRank_iff_matrixEquiv A c).mp h
  Decomposition.of_identities _ hd h2 h3 T hT hTd hTP

/-- The decomposition of a checked certificate has `c.rank` pivots. -/
theorem decomposition_pivot_card (h : Hex.Matrix.checkRank A c = true) :
    Finset.card ({i : Fin n | Decomposition.pivot c.cols.get i ≠ ⊤} : Finset (Fin n)) =
      c.rank :=
  Decomposition.card_pivot (Decomposition.le_of_injective (rows_injective h))

end RankCert

/-- An echelon decomposition of `A` determines its rank, so a checking
certificate of that rank exists. -/
theorem exists_rankCert_of_decomposition [IsDomain R] [DecidableEq R] {A : Hex.Matrix R n m}
    {L : Matrix (Fin n) (Fin n) R} {σ : Equiv.Perm (Fin n)} {pivot : Fin n → WithTop (Fin m)}
    (hD : Echelon.Decomposition (matrixEquiv A) L σ pivot) :
    ∃ c : Hex.Matrix.RankCert R n m, Hex.Matrix.checkRank A c = true ∧
      c.rank = Finset.card ({i : Fin n | pivot i ≠ ⊤} : Finset (Fin n)) := by
  obtain ⟨c, hc⟩ := exists_rankCert A
  exact ⟨c, hc, (checkRank_sound hc).symm.trans hD.rank_eq⟩

end HexMatrixTheory
