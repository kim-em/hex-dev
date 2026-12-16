/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRank.Kernel
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Block
public import HexMatrixTheory.Literal
public import HexMatrixTheory.Packed
public import Mathlib.Data.ZMod.Basic

public section

/-!
Soundness of the kernel certificate: a passing `checkRankList` on the rows of
a Mathlib matrix determines `Matrix.rank`.

The row list is identified with the Mathlib matrix through `ofLists` of the
shared literal layer (`HexMatrixTheory.Literal`), so the kernel never
evaluates an entry through `Matrix.of`/`vecCons` inside the arithmetic.
-/

open Matrix

namespace HexMatrixTheory

open Hex.Matrix Hex.Matrix.RankWitness Hex.Matrix.Packed

/-! # The checker's primitives -/

private theorem natMod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
private theorem intMul_eq (a b : Int) : Int.mul a b = a * b := rfl
private theorem intAdd_eq (a b : Int) : Int.add a b = a + b := rfl

/-- `allLt k l` holds exactly when every entry of `l` is below `k`. -/
theorem allLt_iff (k : Nat) (l : List Nat) : allLt k l = true ↔ ∀ i ∈ l, i < k := by
  induction l with
  | nil => simp [allLt]
  | cons a l ih => simp [allLt, ih]

/-- `memNat` decides list membership. -/
theorem memNat_iff (i : Nat) (l : List Nat) : memNat i l = true ↔ i ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons a l ih => simp [memNat, ih]

/-- `rowsLen m L` holds exactly when every row of `L` has length `m`. -/
theorem Rank.rowsLen_iff (m : Nat) (L : List (List Int)) : rowsLen m L = true ↔ ∀ r ∈ L, r.length = m := by
  induction L with
  | nil => simp [rowsLen]
  | cons r L ih => simp [rowsLen, ih]

/-- `beqInt` decides equality of integer lists. -/
theorem beqInt_iff (a b : List Int) : beqInt a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [beqInt]
  | cons x xs ih => cases b <;> simp [beqInt, ih]

/-- `zeroRow M b cs` holds exactly when `b` is orthogonal modulo `M` to every column in `cs`. -/
theorem zeroRow_iff (M : Nat) (b : List Nat) (cs : List (List Nat)) :
    zeroRow M b cs = true ↔ ∀ c ∈ cs, dotNat b c % M = 0 := by
  induction cs with
  | nil => simp [zeroRow]
  | cons c cs ih => simp [zeroRow, ih, natMod_eq]

/-- `unitDiag M b c` holds exactly when the dot product of `b` and `c` is `1` modulo `M`. -/
theorem unitDiag_iff (M : Nat) (b c : List Nat) : unitDiag M b c = true ↔ dotNat b c % M = 1 := by
  simp [unitDiag, natMod_eq]

/-- A passing lower-block check gives a unit diagonal and zeros above it, modulo `M`. -/
theorem lowerCheck_spec (M : Nat) (bs cs : List (List Nat)) (h : lowerCheck M bs cs = true) :
    bs.length = cs.length ∧ ∀ (i : Nat) (hi : i < bs.length),
      dotNat bs[i] (cs.getD i []) % M = 1 ∧ ∀ j, i < j → dotNat bs[i] (cs.getD j []) % M = 0 := by
  induction bs generalizing cs with
  | nil =>
    cases cs with
    | nil => simp
    | cons c cs => simp [lowerCheck] at h
  | cons b bs ih =>
    cases cs with
    | nil => simp [lowerCheck] at h
    | cons c cs =>
      simp only [lowerCheck, Bool.and_eq_true] at h
      obtain ⟨⟨hd, hz⟩, ht⟩ := h
      obtain ⟨hlen, hrest⟩ := ih cs ht
      refine ⟨by simpa using hlen, fun i hi => ?_⟩
      cases i with
      | zero =>
        refine ⟨by simpa [unitDiag_iff] using hd, fun j hj => ?_⟩
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simp only [List.getD_cons_succ, List.getElem_cons_zero]
        by_cases hjl : j < cs.length
        · rw [getD_eq_getElem' _ _ _ hjl]
          exact (zeroRow_iff M b cs).mp hz _ (List.getElem_mem hjl)
        · rw [getD_eq_default' _ _ _ (by omega)]
          simp
      | succ i =>
        obtain ⟨h1, h2⟩ := hrest i (by simpa using hi)
        refine ⟨by simpa using h1, fun j hj => ?_⟩
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simpa using h2 j (by omega)

/-- Scaling a row preserves its length. -/
theorem scaleRow_length (d : Int) (a : List Int) : (scaleRow d a).length = a.length := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Each entry of a scaled row is the scaled entry. -/
theorem scaleRow_getD (d : Int) (a : List Int) (j : Nat) :
    (scaleRow d a).getD j 0 = d * a.getD j 0 := by
  induction a generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp only [scaleRow_cons, List.getD_cons_zero, intMul_eq]
    | succ j => simp only [scaleRow_cons, List.getD_cons_succ, ih]

/-- The row update has the length of the shorter input. -/
theorem addScaled_length (z : Int) (p a : List Int) :
    (addScaled z p a).length = min p.length a.length := by
  induction p generalizing a with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | nil => simp
    | cons y ys => simp [ih]

/-- Each entry of `addScaled z p a` is `z * p j + a j`. -/
theorem addScaled_getD (z : Int) (p a : List Int) (j : Nat) (hj : j < p.length)
    (hj' : j < a.length) : (addScaled z p a).getD j 0 = z * p.getD j 0 + a.getD j 0 := by
  induction p generalizing a j with
  | nil => simp at hj
  | cons x xs ih =>
    cases a with
    | nil => simp at hj'
    | cons y ys =>
      cases j with
      | zero => simp only [addScaled_cons_cons, List.getD_cons_zero, intMul_eq, intAdd_eq]
      | succ j =>
        simp only [addScaled_cons_cons, List.getD_cons_succ]
        exact ih _ _ (by simpa using hj) (by simpa using hj')

/-- `zeros m` has length `m`. -/
theorem zeros_length (m : Nat) : (zeros m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [zeros, ih]

/-- Every entry of `zeros m` is zero. -/
theorem zeros_getD (m j : Nat) : (zeros m).getD j 0 = 0 := by
  induction m generalizing j with
  | zero => simp [zeros]
  | succ m ih =>
    cases j with
    | zero => simp only [zeros, List.getD_cons_zero]
    | succ j => simp only [zeros, List.getD_cons_succ, ih]

/-- A linear combination of rows of length `m` has length `m`. -/
theorem combo_length (m : Nat) (z : List Int) (P : List (List Int))
    (hP : ∀ p ∈ P, p.length = m) : (combo m z P).length = m := by
  induction P generalizing z with
  | nil => cases z <;> simp [combo, zeros_length]
  | cons p ps ih =>
    cases z with
    | nil => simp [combo, zeros_length]
    | cons z zs =>
      have := ih zs fun q hq => hP q (List.mem_cons_of_mem _ hq)
      simp [combo, addScaled_length, this, hP p (List.mem_cons_self ..)]

/-- Each entry of `combo m z P` is the `z`-weighted sum of the corresponding entries of `P`. -/
theorem combo_getD (m : Nat) (z : List Int) (P : List (List Int))
    (hP : ∀ p ∈ P, p.length = m) (j : Nat) (hj : j < m) :
    (combo m z P).getD j 0 = ∑ l : Fin P.length, z.getD l 0 * (P[l]).getD j 0 := by
  induction P generalizing z with
  | nil =>
    cases z <;> simp only [combo, zeros_getD, List.length_nil, Finset.univ_eq_empty,
      Finset.sum_empty]
  | cons p ps ih =>
    have hps : ∀ q ∈ ps, q.length = m := fun q hq => hP q (List.mem_cons_of_mem _ hq)
    cases z with
    | nil => simp only [combo, zeros_getD, List.getD_nil, zero_mul, Finset.sum_const_zero]
    | cons z zs =>
      rw [combo, addScaled_getD _ _ _ _ (by rw [hP p (List.mem_cons_self ..)]; exact hj)
        (by rw [combo_length _ _ _ hps]; exact hj), ih zs hps]
      show _ = ∑ l : Fin (ps.length + 1), _
      rw [Fin.sum_univ_succ]
      simp [List.getElem_cons_succ]

/-- A passing row check places each scanned row among the pivot rows or writes its `d`-multiple as a combination of `P`. -/
theorem rowsCheck_spec (d : Int) (rows : List Nat) (P : List (List Int)) (m : Nat) :
    ∀ (i : Nat) (as zs : List (List Int)), rowsCheck d rows P m i as zs = true →
      ∀ (t : Nat) (ht : t < as.length),
        memNat (i + t) rows = true ∨ ∃ z, scaleRow d as[t] = combo m z P := by
  intro i as
  induction as generalizing i with
  | nil => intro zs _ t ht; simp at ht
  | cons a as ih =>
    intro zs h t ht
    cases hm : memNat i rows with
    | true =>
      simp only [rowsCheck, hm, Bool.cond_true] at h
      cases t with
      | zero => exact Or.inl (by simpa using hm)
      | succ t =>
        have := ih (i + 1) zs h t (by simpa using ht)
        rwa [Nat.add_assoc, Nat.add_comm 1 t] at this
    | false =>
      simp only [rowsCheck, hm, Bool.cond_false] at h
      cases zs with
      | nil => simp at h
      | cons z zs =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hz, hrest⟩ := h
        cases t with
        | zero => exact Or.inr ⟨z, (beqInt_iff _ _).mp hz⟩
        | succ t =>
          have := ih (i + 1) zs hrest t (by simpa using ht)
          rwa [Nat.add_assoc, Nat.add_comm 1 t] at this

/-- `nthRow` is `List.getD` with the empty row as default. -/
theorem Rank.nthRow_eq_getD (A : List (List Int)) (i : Nat) : nthRow A i = A.getD i [] := by
  induction A generalizing i with
  | nil => simp [nthRow]
  | cons a as ih =>
    cases i with
    | zero => simp [nthRow]
    | succ i => simp only [nthRow, List.getD_cons_succ, ih]

/-- `nthInt` is `List.getD` with default `0`. -/
theorem Rank.nthInt_eq_getD (a : List Int) (j : Nat) : nthInt a j = a.getD j 0 := by
  induction a generalizing j with
  | nil => simp [nthInt]
  | cons x xs ih =>
    cases j with
    | zero => simp [nthInt]
    | succ j => simp only [nthInt, List.getD_cons_succ, ih]

/-- `pivotRows A rows` has one row for each selected index. -/
theorem pivotRows_length (A : List (List Int)) (rows : List Nat) :
    (pivotRows A rows).length = rows.length := List.length_map ..

/-- The `l`-th row of `pivotRows A rows` is row `rows[l]` of `A`. -/
theorem pivotRows_getElem (A : List (List Int)) (rows : List Nat) (l : Nat)
    (hl : l < (pivotRows A rows).length) :
    (pivotRows A rows)[l] = A.getD (rows[l]'(by simpa [pivotRows] using hl)) [] := by
  simp only [pivotRows, List.getElem_map, Rank.nthRow_eq_getD]

/-- The residue of `0` is `0`. -/
theorem residue_zero (M : Nat) : residue M 0 = 0 := by
  have h : Int.emod 0 (Int.ofNat M) = 0 := Int.zero_emod _
  show Int.toNat (Int.emod 0 (Int.ofNat M)) = 0
  rw [h]
  rfl

/-- `zerosLike cs` is the zero list of the same length as `cs`. -/
theorem zerosLike_eq (cs : List Nat) : zerosLike cs = cs.map fun _ => 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [zerosLike, ih]

/-- `strictInc` decides that a list is strictly increasing. -/
theorem strictInc_iff (l : List Nat) : strictInc l = true ↔ l.Pairwise (· < ·) := by
  induction l with
  | nil => simp [strictInc]
  | cons a l ih =>
    cases l with
    | nil => simp [strictInc]
    | cons b l =>
      rw [List.pairwise_cons, List.pairwise_cons]
      simp only [strictInc, Bool.and_eq_true, Nat.blt_eq, ih, List.pairwise_cons, List.mem_cons,
        forall_eq_or_imp]
      constructor
      · rintro ⟨hab, hb, hl⟩
        exact ⟨⟨hab, fun x hx => lt_trans hab (hb x hx)⟩, hb, hl⟩
      · rintro ⟨⟨hab, _⟩, hb, hl⟩
        exact ⟨hab, hb, hl⟩

/-- The one-pass read agrees with indexed reads when the positions increase
and start at or after the head's position `k`. -/
theorem pickCols_eq (M : Nat) (row : List Int) (cols : List Nat) (k : Nat)
    (hinc : cols.Pairwise (· < ·)) (hk : ∀ c ∈ cols, k ≤ c) :
    pickCols M cols k row = cols.map fun j => residue M (row.getD (j - k) 0) := by
  induction row generalizing cols k with
  | nil =>
    cases cols with
    | nil => rfl
    | cons c cs => simp [pickCols, zerosLike_eq, residue_zero]
  | cons a as ih =>
    cases cols with
    | nil => rfl
    | cons c cs =>
      have hkc : k ≤ c := hk c (List.mem_cons_self ..)
      have hcs : ∀ d ∈ cs, c < d := (List.pairwise_cons.mp hinc).1
      have hinc' : cs.Pairwise (· < ·) := (List.pairwise_cons.mp hinc).2
      by_cases hck : c = k
      · subst hck
        have hbeq : Nat.beq c c = true := by
          cases h : Nat.beq c c with
          | true => rfl
          | false => exact absurd rfl (Nat.ne_of_beq_eq_false h)
        simp only [pickCols, hbeq, Bool.cond_true, List.map_cons, Nat.sub_self,
          List.getD_cons_zero]
        rw [ih cs (c + 1) hinc' (fun d hd => hcs d hd)]
        congr 1
        apply List.map_congr_left
        intro j hj
        have : c + 1 ≤ j := hcs j hj
        rw [show j - c = (j - (c + 1)) + 1 by omega, List.getD_cons_succ]
      · have hbeq : Nat.beq c k = false := by
          cases h : Nat.beq c k with
          | true => exact absurd (Nat.eq_of_beq_eq_true h) hck
          | false => rfl
        simp only [pickCols, hbeq, Bool.cond_false]
        have hk1 : ∀ d ∈ c :: cs, k + 1 ≤ d := by
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · omega
          · have := hcs d hd'
            omega
        rw [ih (c :: cs) (k + 1) hinc hk1]
        apply List.map_congr_left
        intro j hj
        have := hk1 j hj
        rw [show j - k = (j - (k + 1)) + 1 by omega, List.getD_cons_succ]

/-- The selected block has one row for each selected row index. -/
theorem block_length (M : Nat) (A : List (List Int)) (rows cols : List Nat) :
    (block M A rows cols).length = rows.length := List.length_map ..

/-- Row `i` of the selected block holds the residues of the selected entries of row `rows[i]`. -/
theorem block_getElem (M : Nat) (A : List (List Int)) (rows cols : List Nat)
    (hinc : cols.Pairwise (· < ·)) (i : Nat) (hi : i < (block M A rows cols).length) :
    (block M A rows cols)[i] =
      cols.map fun j => residue M ((A.getD (rows[i]'(by simpa [block] using hi)) []).getD j 0) := by
  simp only [block, List.getElem_map, Rank.nthRow_eq_getD]
  rw [pickCols_eq M _ cols 0 hinc (fun _ _ => Nat.zero_le _)]
  simp

/-- For nonzero `M`, the residue of `a` maps to `a` in `ZMod M`. -/
theorem residue_cast (M : Nat) (hM : M ≠ 0) (a : Int) :
    ((residue M a : Nat) : ZMod M) = (a : ZMod M) := by
  have h1 : Int.emod a (Int.ofNat M) = a % (M : ℤ) := rfl
  have h2 : ((a % (M : ℤ)).toNat : ℤ) = a % (M : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM))
  rw [residue, h1, ← Int.cast_natCast, h2, ZMod.intCast_mod]

/-- `combo_getD` for a combination of `r` rows, indexed by `Fin r` and read with `List.getD`. -/
theorem combo_getD' (m : Nat) (z : List Int) (P : List (List Int))
    (hP : ∀ p ∈ P, p.length = m) (j : Nat) (hj : j < m) (r : Nat) (hr : P.length = r) :
    (combo m z P).getD j 0 = ∑ l : Fin r, z.getD l 0 * (P.getD l []).getD j 0 := by
  subst hr
  rw [combo_getD m z P hP j hj]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [getD_eq_getElem' _ _ _ l.isLt]
  rfl

/-! # Packed evaluation

The packed lower bound agrees with the plain one under the bounds the
packed checker verifies, through `dotPacked_eq` of
`HexMatrixTheory.Packed`. -/

/-- `allLtRows k rs` holds exactly when every entry of every row of `rs` is below `k`. -/
theorem allLtRows_iff (k : Nat) (rs : List (List Nat)) :
    allLtRows k rs = true ↔ ∀ r ∈ rs, ∀ x ∈ r, x < k := by
  induction rs with
  | nil => simp [allLtRows]
  | cons r rs ih => simp [allLtRows, allLt_iff, ih]

/-- For positive `M`, the residue lies below `M`. -/
theorem residue_lt (M : Nat) (hM : 0 < M) (a : Int) : residue M a < M := by
  have hpos : (0 : Int) < (M : Int) := by exact_mod_cast hM
  have h0 : 0 ≤ a % (M : Int) := Int.emod_nonneg a (by omega)
  have h1 : a % (M : Int) < (M : Int) := Int.emod_lt_of_pos a hpos
  show (a % (M : Int)).toNat < M
  exact (Int.toNat_lt h0).mpr h1

/-- The packed zero-row check agrees with `zeroRow` when no packed dot product overflows its field width. -/
theorem zeroRowPacked_eq (M W r : Nat) (hM : 0 < M) (hW : r * (M * M) < 2 ^ W) (b : List Nat)
    (hb : b.length = r) (hbM : ∀ x ∈ b, x < M) (cs : List (List Nat))
    (hcs : ∀ c ∈ cs, ∀ x ∈ c, x < M) :
    zeroRowPacked M W r (packRow W b) (packCols W r cs) = zeroRow M b cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [packCols, zeroRowPacked, zeroRow, packCol_eq]
    rw [dotPacked_eq M W r b _ hb (padded_length r c) hbM
      (padded_lt M r hM c (hcs c (by simp))) hW, dotNat_pad b c r hb,
      ih (fun c hc => hcs c (by simp [hc]))]

/-- The packed lower-block check agrees with `lowerCheck` when no packed dot product overflows its field width. -/
theorem lowerCheckPacked_eq (M W r : Nat) (hM : 0 < M) (hW : r * (M * M) < 2 ^ W)
    (bs : List (List Nat)) (hbs : ∀ b ∈ bs, b.length = r ∧ ∀ x ∈ b, x < M)
    (cs : List (List Nat)) (hcs : ∀ c ∈ cs, ∀ x ∈ c, x < M) :
    lowerCheckPacked M W r (packRows W bs) (packCols W r cs) = lowerCheck M bs cs := by
  induction bs generalizing cs with
  | nil => cases cs <;> rfl
  | cons b bs ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      obtain ⟨hb, hbM⟩ := hbs b (by simp)
      simp only [packRows, packCols, lowerCheckPacked, lowerCheck, unitDiag, packCol_eq]
      rw [dotPacked_eq M W r b _ hb (padded_length r c) hbM
        (padded_lt M r hM c (hcs c (by simp))) hW, dotNat_pad b c r hb,
        zeroRowPacked_eq M W r hM hW b hb hbM cs (fun c hc => hcs c (by simp [hc])),
        ih (fun b hb => hbs b (by simp [hb])) cs (fun c hc => hcs c (by simp [hc]))]

/-- A passing packed row-span check gives `d * a j = z ⬝ cs[j]` for each column `cs[j]`. -/
theorem rowSpanPacked_spec (W r k : Nat) (hW : r * (k * k) < 2 ^ W) (d : Int) (z : List Int)
    (hz : ∀ x ∈ z, x.natAbs < k) :
    ∀ (a : List Int) (cs : List (List Int)), (∀ c ∈ cs, c.length = r ∧ ∀ x ∈ c, x.natAbs < k) →
      rowSpanPacked W r d (packSignedCut W r z) a (packSignedCols W r cs) = true →
      a.length = cs.length ∧ ∀ j, j < a.length → d * a.getD j 0 = dotInt z (cs.getD j []) := by
  intro a
  induction a with
  | nil =>
    intro cs _ h
    cases cs with
    | nil => simp
    | cons => exact nomatch h
  | cons x xs ih =>
    intro cs hcs h
    cases cs with
    | nil => exact nomatch h
    | cons c cs =>
      simp only [packSignedCols, rowSpanPacked, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hx, hrest⟩ := h
      obtain ⟨hcl, hcb⟩ := hcs c (by simp)
      obtain ⟨hlen, hj⟩ := ih cs (fun c hc => hcs c (by simp [hc])) hrest
      refine ⟨by simpa using hlen, fun j hj' => ?_⟩
      cases j with
      | zero =>
        simp only [List.getD_cons_zero]
        rw [← dotIntPacked_eq W r k z c hcl hz hcb hW]
        exact hx
      | succ j =>
        simp only [List.getD_cons_succ]
        exact hj j (by simpa using hj')

/-- A passing packed row check implies the unpacked row check, under the field-width bound. -/
theorem rowsCheckPacked_imp (W r k m : Nat) (hW : r * (k * k) < 2 ^ W) (hk : 0 < k) (d : Int)
    (rows : List Nat) (P : List (List Int)) (hPlen : P.length = r) (hP : ∀ p ∈ P, p.length = m)
    (hPb : ∀ p ∈ P, ∀ x ∈ p, x.natAbs < k) :
    ∀ (i : Nat) (as zs : List (List Int)), (∀ z ∈ zs, ∀ x ∈ z, x.natAbs < k) →
      rowsCheckPacked W r d rows (packSignedCols W r (columns m P)) i as zs = true →
      rowsCheck d rows P m i as zs = true := by
  have hcols : ∀ c ∈ columns m P, c.length = r ∧ ∀ x ∈ c, x.natAbs < k := fun c hc =>
    ⟨by rw [(columns_bound m k hk P hPb c hc).1, hPlen], (columns_bound m k hk P hPb c hc).2⟩
  intro i as
  induction as generalizing i with
  | nil =>
    intro zs _ h
    cases zs with
    | nil => rfl
    | cons => simp [rowsCheckPacked] at h
  | cons a as ih =>
    intro zs hzs h
    simp only [rowsCheckPacked] at h
    simp only [rowsCheck]
    cases hmem : memNat i rows with
    | true =>
      simp only [hmem, Bool.cond_true] at h ⊢
      exact ih (i + 1) zs hzs h
    | false =>
      simp only [hmem, Bool.cond_false] at h ⊢
      cases zs with
      | nil => simp at h
      | cons z zs' =>
        simp only [Bool.and_eq_true] at h ⊢
        obtain ⟨hrow, hrest⟩ := h
        refine ⟨?_, ih (i + 1) zs' (fun z hz => hzs z (by simp [hz])) hrest⟩
        rw [beqInt_iff]
        have hz : ∀ x ∈ z, x.natAbs < k := hzs z (by simp)
        obtain ⟨hlen, hj⟩ := rowSpanPacked_spec W r k hW d z hz a (columns m P) hcols hrow
        rw [columns_length] at hlen
        apply list_ext_getD
        · rw [scaleRow_length, combo_length m z P hP, hlen]
        · intro j hj'
          rw [scaleRow_length] at hj'
          rw [scaleRow_getD, combo_getD m z P hP j (by omega), hj j hj',
            columns_getD m P j (by omega), dotInt_eq_sum_right z _ P.length (column_length j P)]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [column_getD, getD_eq_getElem' _ _ _ l.isLt]
          rfl

/-- A passing packed check is a passing plain check. -/
theorem checkRankList_of_packed (W k n m : Nat) (L : List (List Int)) (c : RankWitness)
    (h : checkRankListPacked W k n m L c = true) : checkRankList n m L c = true := by
  simp only [checkRankListPacked, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hinc⟩, h8⟩, hvt⟩, hW⟩, hlow⟩, hk⟩,
    hA⟩, hz⟩, hWk⟩, hrows⟩ := h
  simp only [checkRankList, Bool.and_eq_true]
  have h10 : rowsCheck c.denom c.rows (pivotRows L c.rows) m 0 L c.z = true := by
    have hk' : 0 < k := by simpa using hk
    have hWk' : c.rank * (k * k) < 2 ^ W := by simpa using hWk
    have hA' := (allAbsLtRows_iff _ _).mp hA
    have hz' := (allAbsLtRows_iff _ _).mp hz
    have hLrows : ∀ x ∈ L, x.length = m := (Rank.rowsLen_iff m L).mp h2
    have hLlen : L.length = n := by simpa using h1
    have hrowsLt : ∀ i ∈ c.rows, i < n := (allLt_iff _ _).mp h6
    have hrowsLen : c.rows.length = c.rank := by simpa using h4
    have hPmem : ∀ p ∈ pivotRows L c.rows, p ∈ L := by
      intro p hp
      obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hp
      rw [pivotRows_getElem]
      have hlt : c.rows[l]'(by simpa [pivotRows] using hl) < n :=
        hrowsLt _ (List.getElem_mem _)
      rw [getD_eq_getElem' _ _ _ (by omega)]
      exact List.getElem_mem _
    exact rowsCheckPacked_imp W c.rank k m hWk' hk' c.denom c.rows (pivotRows L c.rows)
      (by rw [pivotRows_length, hrowsLen]) (fun p hp => hLrows p (hPmem p hp))
      (fun p hp => hA' p (hPmem p hp)) 0 L c.z hz' hrows
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hinc⟩, h8⟩, ?_⟩, h10⟩
  have hM : 1 < c.modulus := by simpa using h3
  have hcolsLen : c.cols.length = c.rank := by simpa using h5
  have hcolsInc := (strictInc_iff _).mp hinc
  have hW' : c.rank * (c.modulus * c.modulus) < 2 ^ W := by simpa using hW
  have hvt' := (allLtRows_iff _ _).mp hvt
  have hbs : ∀ b ∈ block c.modulus L c.rows c.cols, b.length = c.rank ∧ ∀ x ∈ b, x < c.modulus := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    rw [block_getElem _ _ _ _ hcolsInc]
    refine ⟨by simp [hcolsLen], ?_⟩
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact residue_lt _ (by omega) _
  rw [← lowerCheckPacked_eq c.modulus W c.rank (by omega) hW' _ hbs _ hvt']
  exact hlow

/-! # Soundness -/

/-- A passing kernel check determines the rank of the row list's matrix. -/
theorem rank_eq_of_checkList (n m : Nat) (L : List (List Int)) (c : RankWitness)
    (h : checkRankList n m L c = true) : (ofLists n m L).rank = c.rank := by
  classical
  simp only [checkRankList, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hinc⟩, h8⟩, h9⟩, h10⟩ := h
  set r := c.rank with hr
  have hLlen : L.length = n := by simpa using h1
  have hLrows : ∀ x ∈ L, x.length = m := (Rank.rowsLen_iff m L).mp h2
  have hM : 1 < c.modulus := by simpa using h3
  have hrowsLen : c.rows.length = r := by simpa using h4
  have hcolsLen : c.cols.length = r := by simpa using h5
  have hrowsLt : ∀ i ∈ c.rows, i < n := (allLt_iff _ _).mp h6
  have hcolsLt : ∀ j ∈ c.cols, j < m := (allLt_iff _ _).mp h7
  have hcolsInc : c.cols.Pairwise (· < ·) := (strictInc_iff _).mp hinc
  have hd : c.denom ≠ 0 := by simpa using h8
  set A := ofLists n m L with hA
  have hentry : ∀ (i : Fin n) (j : Fin m), A i j = (L.getD i []).getD j 0 := ofLists_apply n m L
  have hrowsMem : ∀ k : Fin r, c.rows.getD k 0 ∈ c.rows := fun k => by
    rw [getD_eq_getElem' _ _ _ (by omega)]
    exact List.getElem_mem _
  have hcolsMem : ∀ k : Fin r, c.cols.getD k 0 ∈ c.cols := fun k => by
    rw [getD_eq_getElem' _ _ _ (by omega)]
    exact List.getElem_mem _
  let rowF : Fin r → Fin n := fun k => ⟨c.rows.getD k 0, hrowsLt _ (hrowsMem k)⟩
  let colF : Fin r → Fin m := fun k => ⟨c.cols.getD k 0, hcolsLt _ (hcolsMem k)⟩
  -- the lower bound, modulo `c.modulus`
  have hlow : r ≤ A.rank := by
    set M := c.modulus with hMdef
    have : Fact (1 < M) := ⟨hM⟩
    have hM0 : M ≠ 0 := by omega
    let B : Matrix (Fin r) (Fin r) ℤ := A.submatrix rowF colF
    let Bz : Matrix (Fin r) (Fin r) (ZMod M) := B.map (Int.cast : ℤ → ZMod M)
    let V : Matrix (Fin r) (Fin r) (ZMod M) := fun k j => ((c.vt.getD j []).getD k 0 : ZMod M)
    obtain ⟨_, hspec⟩ := lowerCheck_spec M _ _ h9
    have hblen : (block M L c.rows c.cols).length = r := by rw [block_length, hrowsLen]
    have hmul : ∀ i j : Fin r, (Bz * V) i j =
        ((dotNat ((block M L c.rows c.cols)[i.val]'(by omega)) (c.vt.getD j []) : ℕ) : ZMod M) := by
      intro i j
      rw [Matrix.mul_apply,
        dotNat_eq_sum' _ _ r (by rw [block_getElem _ _ _ _ hcolsInc]; simp [hcolsLen]),
        Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.cast_mul, block_getElem _ _ _ _ hcolsInc, getD_eq_getElem' _ _ _ (by simp; omega),
        List.getElem_map,
        residue_cast M hM0]
      simp only [Bz, B, V, Matrix.map_apply, Matrix.submatrix_apply, hentry, rowF, colF]
      rw [getD_eq_getElem' c.cols _ _ (by omega), getD_eq_getElem' c.rows _ _ (by omega)]
    have hdiag : ∀ i, (Bz * V) i i = 1 := fun i => by
      rw [hmul]
      have := congrArg (Nat.cast : ℕ → ZMod M) (hspec i (by omega)).1
      rwa [ZMod.natCast_mod, Nat.cast_one] at this
    have hupper : ∀ i j, i < j → (Bz * V) i j = 0 := fun i j hij => by
      rw [hmul]
      have := congrArg (Nat.cast : ℕ → ZMod M) ((hspec i (by omega)).2 j hij)
      rwa [ZMod.natCast_mod, Nat.cast_zero] at this
    have htri : (Bz * V).IsLowerTriangular := fun i j hij =>
      hupper i j (by simpa using hij)
    have hdet : (Bz * V).det = 1 := by
      rw [Matrix.det_of_isLowerTriangular _ htri]
      simp [hdiag]
    have hBz : Bz.det ≠ 0 := by
      intro h0
      rw [Matrix.det_mul, h0, zero_mul] at hdet
      exact zero_ne_one hdet
    have hB : B.det ≠ 0 := by
      intro h0
      apply hBz
      show (B.map fun x => (x : ZMod M)).det = 0
      rw [← Int.cast_det, h0, Int.cast_zero]
    calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
      _ = B.rank := (Matrix.rank_of_det_ne_zero hB).symm
      _ ≤ A.rank := Matrix.rank_submatrix_le _ _ _
  -- the upper bound, over `Int`
  have hup : A.rank ≤ r := by
    let P : Matrix (Fin r) (Fin m) ℤ := A.submatrix rowF id
    have hP' : ∀ p ∈ pivotRows L c.rows, p.length = m := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi' : i < L.length := by rw [hLlen]; exact hrowsLt i hi
      rw [Rank.nthRow_eq_getD, getD_eq_getElem' _ _ _ hi']
      exact hLrows _ (List.getElem_mem _)
    have key : ∀ i : Fin n, ∃ w : Fin r → ℤ,
        ∀ j : Fin m, c.denom * A i j = ∑ l, w l * A (rowF l) j := by
      intro i
      rcases rowsCheck_spec c.denom c.rows _ m 0 L c.z h10 i (by omega) with hmem | ⟨z, hz⟩
      · rw [Nat.zero_add, memNat_iff] at hmem
        obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp hmem
        let k0 : Fin r := ⟨k, by omega⟩
        have hrowFk : rowF k0 = i := by
          apply Fin.ext
          show c.rows.getD k 0 = i
          rw [getD_eq_getElem' _ _ _ hk, hki]
        refine ⟨fun l => if l = k0 then c.denom else 0, fun j => ?_⟩
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hrowFk]
      · refine ⟨fun l => z.getD l 0, fun j => ?_⟩
        have hzj : (scaleRow c.denom (L[(i : Nat)]'(by omega))).getD j 0 =
            (combo m z (pivotRows L c.rows)).getD j 0 := by rw [hz]
        rw [scaleRow_getD, combo_getD' m z _ hP' j j.isLt r (by rw [pivotRows_length, hrowsLen]),
          ← getD_eq_getElem' L i [] (by omega)] at hzj
        rw [hentry, hzj]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hentry]
        congr 2
        show (pivotRows L c.rows).getD l [] = L.getD (c.rows.getD l 0) []
        rw [getD_eq_getElem' _ _ _ (by rw [pivotRows_length]; omega), pivotRows_getElem,
          getD_eq_getElem' c.rows _ _ (by omega)]
    let W : Matrix (Fin n) (Fin r) ℤ := Matrix.of fun i l => Classical.choose (key i) l
    have hW : c.denom • A = W * P := by
      ext i j
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      simp only [W, P, Matrix.of_apply, Matrix.submatrix_apply, id]
      exact Classical.choose_spec (key i) j
    calc A.rank = (c.denom • A).rank :=
          (Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hd)).symm
      _ = (W * P).rank := by rw [hW]
      _ ≤ P.rank := Matrix.rank_mul_le_right _ _
      _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_height _
      _ = r := Fintype.card_fin r
  exact le_antisymm hup hlow

/-- `rank_eq_of_checkList` for a matrix identified with its row list; the
tactic supplies `hA` by `rfl`, which the kernel checks one entry at a time. -/
theorem rank_eq_of_checkList' {n m : Nat} (A : Matrix (Fin n) (Fin m) ℤ)
    (L : List (List Int)) (c : RankWitness) (hA : A = ofLists n m L)
    (h : checkRankList n m L c = true) : A.rank = c.rank :=
  hA ▸ rank_eq_of_checkList n m L c h

/-- The upper bound as a standalone inequality. -/
theorem rank_le_of_checkList' {n m : Nat} (A : Matrix (Fin n) (Fin m) ℤ)
    (L : List (List Int)) (c : RankWitness) (hA : A = ofLists n m L)
    (h : checkRankList n m L c = true) {r : Nat} (hr : c.rank ≤ r) : A.rank ≤ r :=
  (rank_eq_of_checkList' A L c hA h).le.trans hr

/-- The lower bound as a standalone inequality. -/
theorem le_rank_of_checkList' {n m : Nat} (A : Matrix (Fin n) (Fin m) ℤ)
    (L : List (List Int)) (c : RankWitness) (hA : A = ofLists n m L)
    (h : checkRankList n m L c = true) {r : Nat} (hr : r ≤ c.rank) : r ≤ A.rank :=
  hr.trans (rank_eq_of_checkList' A L c hA h).ge


/-- `rank_eq_of_checkList` through the packed check. -/
theorem rank_eq_of_checkListPacked (W k n m : Nat) (L : List (List Int)) (c : RankWitness)
    (h : checkRankListPacked W k n m L c = true) : (ofLists n m L).rank = c.rank :=
  rank_eq_of_checkList n m L c (checkRankList_of_packed W k n m L c h)

/-- `rank_eq_of_checkListPacked` for a matrix equal to the matrix of a row list. -/
theorem rank_eq_of_checkListPacked' {n m : Nat} (A : Matrix (Fin n) (Fin m) ℤ)
    (L : List (List Int)) (c : RankWitness) (W k : Nat) (hA : A = ofLists n m L)
    (h : checkRankListPacked W k n m L c = true) : A.rank = c.rank :=
  hA ▸ rank_eq_of_checkListPacked W k n m L c h

/-- A passing packed check bounds the rank above by any `r ≥ c.rank`. -/
theorem rank_le_of_checkListPacked' {n m : Nat} (A : Matrix (Fin n) (Fin m) ℤ)
    (L : List (List Int)) (c : RankWitness) (W k : Nat) (hA : A = ofLists n m L)
    (h : checkRankListPacked W k n m L c = true) {r : Nat} (hr : c.rank ≤ r) : A.rank ≤ r :=
  (rank_eq_of_checkListPacked' A L c W k hA h).le.trans hr

/-- A passing packed check bounds the rank below by any `r ≤ c.rank`. -/
theorem le_rank_of_checkListPacked' {n m : Nat} (A : Matrix (Fin n) (Fin m) ℤ)
    (L : List (List Int)) (c : RankWitness) (W k : Nat) (hA : A = ofLists n m L)
    (h : checkRankListPacked W k n m L c = true) {r : Nat} (hr : r ≤ c.rank) : r ≤ A.rank :=
  hr.trans (rank_eq_of_checkListPacked' A L c W k hA h).ge

end HexMatrixTheory
