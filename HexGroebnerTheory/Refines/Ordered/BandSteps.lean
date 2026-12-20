/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Ordered.Band

@[expose] public section

/-! The transitions of band reduction: each loop step of
`Native.Signature.bandPortable` preserves its invariant. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Ordered
open Hex.Groebner Native

namespace Band
variable {B : Band}

/-! Scattering the band rows. -/

theorem fill_start {c first last : Nat} {d0 : Array (Array Nat)} (h : B.Init c first last d0)
    (hc : c < B.rows.size) : B.Fill c 0 d0 d0 where
  size := rfl
  row_size _ _ := rfl
  other _ _ := rfl
  i_le := Nat.zero_le _
  vec := by
    rw [Finset.sum_range_zero]
    exact denseVec_eq_zero fun j _ => by rw [h.later c hc le_rfl j, Nat.cast_zero]
  cell _ _ := rfl
  written _ h := absurd h (Nat.not_lt_zero _)

theorem fill_step {c first last i : Nat} {d0 dense : Array (Array Nat)} (h0 : B.Init c first last d0)
    (pre : B.Pre) (hc : c < B.rows.size) (h : B.Fill c i d0 dense) (hi : i < B.rows[c]!.1.size / 4) :
    B.Fill c (i + 1) d0 (dense.modify c fun x =>
      x.set! (read B.rows[c]!.1 4 (4 * i)) (read B.rows[c]!.2 B.w (B.w * i))) := by
  have hcan := pre.canon c hc
  have hcs : c < dense.size := by rw [h.size, h0.size]; exact hc
  have hrow : dense[c]!.size = B.columns := by rw [h.row_size c hcs, h0.row_size c hc]
  have hcol : col B.rows[c]!.1 i < dense[c]!.size := hrow ▸ hcan.col_lt i hi
  have hne : ∀ i' < i, col B.rows[c]!.1 i' ≠ col B.rows[c]!.1 i := fun i' hi' =>
    Nat.ne_of_lt (hcan.increasing i' i hi' hi)
  have hold : (dense[c]!)[col B.rows[c]!.1 i]! = 0 := by
    rw [h.cell _ hne, h0.later c hc le_rfl]
  have hget : ∀ b, (dense.modify c fun x =>
      x.set! (read B.rows[c]!.1 4 (4 * i)) (read B.rows[c]!.2 B.w (B.w * i)))[b]! =
      if b = c then (dense[c]!).set! (col B.rows[c]!.1 i) (val B.w B.rows[c]!.2 i) else dense[b]! := by
    intro b
    rw [get!_modify]
    by_cases hb : b = c
    · subst hb; simp [hcs]
    · simp [hb]
  refine ⟨by simp [h.size], fun b hb => ?_, fun b hb => ?_, hi, ?_, fun j hj => ?_, fun i' hi' => ?_⟩
  · rw [hget]
    split_ifs with hbc
    · subst hbc; simp [h.row_size b (by simpa using hb)]
    · exact h.row_size b (by simpa using hb)
  · rw [hget, ite_eq_right hb, h.other b hb]
  · rw [hget, ite_eq_left rfl, denseVec_set _ hcol, h.vec, Finset.sum_range_succ, hold]
    simp
  · rw [hget, ite_eq_left rfl, get!_set!, ite_eq_right (fun e => hj i (Nat.lt_succ_self i) e.1.symm)]
    exact h.cell j fun i' hi' => hj i' (Nat.lt_succ_of_lt hi')
  · rw [hget, ite_eq_left rfl, get!_set!]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | rfl
    · rw [ite_eq_right (fun e => hne i' hi' e.1)]
      exact h.written i' hi'
    · rw [ite_eq_left ⟨rfl, hcol⟩]

theorem init_step {c first last : Nat} {d0 dense : Array (Array Nat)} (h0 : B.Init c first last d0)
    (pre : B.Pre) (hc : c < B.rows.size) (h : B.Fill c (B.rows[c]!.1.size / 4) d0 dense) :
    B.Init (c + 1) (min first (read B.rows[c]!.1 4 0))
      (max last (read B.rows[c]!.1 4 (4 * (B.rows[c]!.1.size / 4 - 1)))) dense := by
  have hcan := pre.canon c hc
  have hpos := pre.pos c hc
  have hmem : ∀ j, j ∈ (List.range (B.rows[c]!.1.size / 4)).map (col B.rows[c]!.1) ∨
      (dense[c]!)[j]! = 0 := by
    intro j
    by_cases hj : ∃ i' < B.rows[c]!.1.size / 4, col B.rows[c]!.1 i' = j
    · obtain ⟨i', hi', rfl⟩ := hj
      exact Or.inl (List.mem_map.mpr ⟨i', List.mem_range.mpr hi', rfl⟩)
    · push Not at hj
      exact Or.inr (by rw [h.cell j hj, h0.later c hc le_rfl])
  refine ⟨by rw [h.size, h0.size], fun b hb => ?_, fun b hb j hj => ?_, fun b hb hcb j => ?_,
    fun b hb => ?_, fun b hb j hj => ?_, ?_, fun b hb => ?_⟩
  · rw [h.row_size b (by rw [h.size, h0.size]; exact hb), h0.row_size b hb]
  · by_cases hbc : b = c
    · subst hbc
      by_cases hj' : ∃ i' < B.rows[b]!.1.size / 4, col B.rows[b]!.1 i' = j
      · obtain ⟨i', hi', rfl⟩ := hj'
        rw [h.written i' hi']; exact hcan.val_lt i' hi'
      · push Not at hj'
        rw [h.cell j hj']; exact h0.cell b hb j hj
    · rw [h.other b hbc]; exact h0.cell b hb j hj
  · rw [h.other b (by omega)]; exact h0.later b hb (by omega) j
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · rw [h.other b (by omega)]; exact h0.vec b hb
    · rw [h.vec]; rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · rw [h.other b (by omega)]; exact h0.outside b hb j hj
    · rw [h.cell j]
      · exact h0.later b hc le_rfl j
      · intro i' hi' he
        subst he
        rcases hj with hj | hj
        · rcases Nat.eq_zero_or_pos i' with h0' | h0'
          · subst h0'; exact lt_irrefl _ hj
          · exact absurd (hcan.increasing 0 i' h0' hi') (by unfold head at hj; omega)
        · rcases Nat.lt_or_ge i' (B.rows[b]!.1.size / 4 - 1) with h1 | h1
          · exact absurd (hcan.increasing i' _ h1 (by omega)) (by unfold tail at hj; omega)
          · have : i' = B.rows[b]!.1.size / 4 - 1 := by omega
            subst this; exact lt_irrefl _ hj
  · exact le_trans (min_le_left _ _) h0.first_le
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · exact ⟨le_trans (min_le_left _ _) (h0.bounds b hb).1, le_trans (h0.bounds b hb).2 (le_max_left _ _)⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩

theorem init_start (pre : B.Pre) :
    B.Init 0 B.columns 0 (Array.replicate B.rows.size (Array.replicate B.columns 0)) := by
  have hp := pre.prime.two_le
  refine ⟨by simp, fun b hb => by rw [get!_replicate _ _ _ hb]; simp, fun b hb j hj => ?_,
    fun b hb _ j => ?_, fun b hb => absurd hb (Nat.not_lt_zero _),
    fun b hb => absurd hb (Nat.not_lt_zero _), le_rfl, fun b hb => absurd hb (Nat.not_lt_zero _)⟩
  · rw [get!_replicate _ _ _ hb, get!_replicate _ _ _ hj]; omega
  · rw [get!_replicate _ _ _ hb]
    by_cases hj : j < B.columns
    · rw [get!_replicate _ _ _ hj]
    · rw [getElem!_neg _ j (by simpa using hj)]; rfl

/-! The column loop: start, skipped columns, and its end. -/

theorem cols_start {first last : Nat} {dense : Array (Array Nat)}
    (h : B.Init B.rows.size first last dense) :
    B.Cols first 0 last dense (Array.replicate B.rows.size (Array.replicate B.rows.size 0))
      (Array.replicate B.rows.size 0) (Array.replicate B.rows.size 0)
      (Array.replicate B.rows.size false) (Array.replicate B.rows.size #[]) := by
  have hout : ∀ b < B.rows.size, (Array.replicate B.rows.size (#[] : Array (Nat × Nat)))[b]! = #[] :=
    fun b hb => get!_replicate _ _ _ hb
  refine ⟨⟨by simpa using h.size, h.row_size, by simp, fun b hb => by rw [get!_replicate _ _ _ hb]; simp,
      by simp, by simp, by simp, by simp, h.cell⟩, ⟨fun b hb => ?_, fun b hb hne => absurd (hout b hb) hne,
      fun a ha b _ _ hne => absurd (hout a ha) hne⟩, fun b hb j hj hor => ?_, fun b hb => ?_,
      fun b hb => ?_, fun b hb a ha hne => ?_⟩
  · rw [get!_replicate _ _ _ hb, hout b hb]; simp
  · apply h.outside b hb j
    rcases hor with hor | ⟨_, hor⟩ | hor | hor
    · exact Or.inl (lt_of_lt_of_le hor (h.bounds b hb).1)
    · exact absurd hor (Nat.not_lt_zero _)
    · exact Or.inr (lt_of_le_of_lt (h.bounds b hb).2 hor)
    · exact Or.inl hor
  · unfold Ident
    rw [h.vec b hb, hout b hb]
    rw [Finset.sum_eq_zero (fun a ha => by rw [hout a (lt_trans (Finset.mem_range.mp ha) hb)]; simp)]
    simp
  · rw [hout b hb]
    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  · rw [get!_replicate _ _ _ hb, get!_replicate _ _ _ ha] at hne
    exact absurd rfl hne

/-- Rows past column `k` stay past it at later columns. -/
theorem Entries.mono {b k k' : Nat} {out : Array (Nat × Nat)} (h : B.Entries b k out) (hk : k ≤ k') :
    B.Entries b k' out :=
  ⟨h.sorted, h.head_le, fun x hx => lt_of_lt_of_le (h.lt x hx) hk, h.pos, h.val_lt, h.free⟩

/-- A column whose dense cells are all zero is skipped. -/
theorem cols_skip {k last : Nat} {dense rel : Array (Array Nat)} {e inv : Array Nat}
    {lead : Array Bool} {out : Array (Array (Nat × Nat))}
    (h : B.Cols k 0 last dense rel e inv lead out)
    (hall : ((Array.range B.rows.size).all fun b => (dense[b]!)[k]! == 0) = true) :
    B.Cols (k + 1) 0 last dense rel e inv lead out := by
  have hz : ∀ b < B.rows.size, (dense[b]!)[k]! = 0 := by
    intro b hb
    have := Array.all_eq_true.mp hall b (by simpa using hb)
    simpa [hb] using this
  refine ⟨h.shape, h.leads, fun b hb j hj hor => ?_, h.ident, fun b hb => (h.entries b hb).mono (by omega),
    fun b hb a ha hne => ?_⟩
  · rcases hor with hor | ⟨_, hor⟩ | hor | hor
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hor with hor | rfl
      · exact h.zero b hb j hj (Or.inl hor)
      · exact hz b hb
    · exact absurd hor (Nat.not_lt_zero _)
    · exact h.zero b hb j hj (Or.inr (Or.inr (Or.inl hor)))
    · exact h.zero b hb j hj (Or.inr (Or.inr (Or.inr hor)))
  · obtain ⟨h1, h2, h3, h4⟩ := h.multiples b hb a ha hne
    exact ⟨h1, h2, h3, by omega⟩

/-- Past the last nonzero column, every later column is skipped. -/
theorem cols_break {k last : Nat} {dense rel : Array (Array Nat)} {e inv : Array Nat}
    {lead : Array Bool} {out : Array (Array (Nat × Nat))}
    (h : B.Cols k 0 last dense rel e inv lead out) (hk : last < k) (hkc : k ≤ B.columns) :
    B.Cols B.columns 0 last dense rel e inv lead out := by
  refine ⟨h.shape, h.leads, fun b hb j hj _ => ?_, h.ident, fun b hb => (h.entries b hb).mono hkc,
    fun b hb a ha hne => ?_⟩
  · rcases Nat.lt_or_ge j k with hjk | hjk
    · exact h.zero b hb j hj (Or.inl hjk)
    · exact h.zero b hb j hj (Or.inr (Or.inr (Or.inl (by omega))))
  · obtain ⟨h1, h2, h3, h4⟩ := h.multiples b hb a ha hne
    exact ⟨h1, h2, h3, by omega⟩

/-! Dense cell updates. -/

theorem row_update {dense : Array (Array Nat)} {c j : Nat} (g : Array Nat → Nat) (hc : c < dense.size)
    (b : Nat) : (dense.modify c fun d => d.set! j (g d))[b]! =
      if b = c then (dense[c]!).set! j (g dense[c]!) else dense[b]! := by
  rw [get!_modify]
  by_cases hb : b = c
  · subst hb; simp [hc]
  · simp [hb]

theorem cell_update {dense : Array (Array Nat)} {c j : Nat} (g : Array Nat → Nat) (hc : c < dense.size)
    (hj : j < dense[c]!.size) (b j' : Nat) :
    ((dense.modify c fun d => d.set! j (g d))[b]!)[j']! =
      if b = c ∧ j' = j then g dense[c]! else (dense[b]!)[j']! := by
  rw [row_update g hc]
  by_cases hb : b = c
  · subst hb
    rw [ite_eq_left rfl, get!_set!]
    by_cases hj' : j' = j
    · simp [hj', hj]
    · simp [hj']
  · simp [hb]

theorem Shape.update {dense rel : Array (Array Nat)} {e inv : Array Nat} {lead : Array Bool}
    {out : Array (Array (Nat × Nat))} (h : B.Shape dense rel e inv lead out) {c j : Nat}
    (g : Array Nat → Nat) (hc : c < B.rows.size) (hj : j < B.columns) (hg : g dense[c]! < B.p) :
    B.Shape (dense.modify c fun d => d.set! j (g d)) rel e inv lead out := by
  have hc' : c < dense.size := by rw [h.dense_size]; exact hc
  refine ⟨by simp [h.dense_size], fun b hb => ?_, h.rel_size, h.rel_row, h.e_size, h.inv_size, h.lead_size,
    h.out_size, fun b hb j' hj' => ?_⟩
  · rw [row_update g hc']
    split_ifs with hbc
    · subst hbc; simp [h.row_size b hb]
    · exact h.row_size b hb
  · rw [cell_update g hc' (by rw [h.row_size c hc]; exact hj)]
    split_ifs
    · exact hg
    · exact h.cell b hb j' hj'

theorem denseVec_update {dense : Array (Array Nat)} {c j : Nat} (g : Array Nat → Nat)
    (hc : c < dense.size) (hj : j < dense[c]!.size) :
    denseVec B.p (dense.modify c fun d => d.set! j (g d))[c]! =
      denseVec B.p dense[c]! + Finsupp.single j ((g dense[c]! : ZMod B.p) - ((dense[c]!)[j]! : ZMod B.p)) := by
  rw [row_update g hc, ite_eq_left rfl, denseVec_set _ hj]

/-- Rows other than `c` keep their identity under an update of row `c`. -/
theorem Ident.update {dense rel : Array (Array Nat)} {out : Array (Array (Nat × Nat))} {b c j : Nat}
    {x : ℕ →₀ ZMod B.p} (g : Array Nat → Nat) (hc : c < dense.size) (hbc : b ≠ c)
    (h : B.Ident dense rel out b x) : B.Ident (dense.modify c fun d => d.set! j (g d)) rel out b x := by
  unfold Ident at h ⊢
  rwa [row_update g hc, ite_eq_right hbc]

/-! Pivot columns. -/

/-- The pivot of a column with a nonzero slot. -/
theorem pivot_facts (pre : B.Pre) {k : Nat} (hk : k < B.columns) (hs : slotAt B.slot k ≠ 0) :
    slotAt B.slot k - 1 < B.pivots.size ∧ col B.pivots[slotAt B.slot k - 1]! 0 = k ∧
      Canon B.p B.w B.columns B.pivots[slotAt B.slot k - 1]! B.pivotVs[slotAt B.slot k - 1]! ∧
      0 < B.pivots[slotAt B.slot k - 1]!.size / 4 ∧ val B.w B.pivotVs[slotAt B.slot k - 1]! 0 = 1 ∧
      B.pre (slotAt B.slot k) (B.pivots[slotAt B.slot k - 1]!.size / 4) ∈ B.span := by
  obtain ⟨hle, hlead⟩ := pre.table.lead_slot k hk
  have hlt : slotAt B.slot k - 1 < B.pivots.size := by omega
  exact ⟨hlt, hlead hs, pre.table.canon _ hlt, pre.table.pos _ hlt, pre.table.monic _ hlt,
    Submodule.subset_span ⟨_, hlt, rfl⟩⟩

theorem Cols.widen {k c L L' : Nat} {dense rel : Array (Array Nat)} {e inv : Array Nat}
    {lead : Array Bool} {out : Array (Array (Nat × Nat))}
    (h : B.Cols k c L dense rel e inv lead out) (hL : L ≤ L') :
    B.Cols k c L' dense rel e inv lead out :=
  ⟨h.shape, h.leads, fun b hb j hj hor => h.zero b hb j hj (by omega), h.ident, h.entries, h.multiples⟩

/-- The pivot loop ends with every row past column `k`. -/
theorem apply_done {k L : Nat} {dense rel : Array (Array Nat)} {e inv : Array Nat}
    {lead : Array Bool} {out : Array (Array (Nat × Nat))}
    (h : B.Cols k B.rows.size L dense rel e inv lead out) :
    B.Cols (k + 1) 0 L dense rel e inv lead out := by
  refine ⟨h.shape, h.leads, fun b hb j hj hor => h.zero b hb j hj ?_, h.ident,
    fun b hb => (h.entries b hb).mono (by omega), fun b hb a ha hne => ?_⟩
  · rcases hor with hor | ⟨_, hor⟩ | hor | hor
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hor with hor | rfl
      · exact Or.inl hor
      · exact Or.inr (Or.inl ⟨rfl, hb⟩)
    · exact absurd hor (Nat.not_lt_zero _)
    · exact Or.inr (Or.inr (Or.inl hor))
    · exact Or.inr (Or.inr (Or.inr hor))
  · obtain ⟨h1, h2, h3, h4⟩ := h.multiples b hb a ha hne
    exact ⟨h1, h2, h3, by omega⟩

/-- Rewriting a dense cell that already holds the value changes nothing. -/
theorem modify_set_self {dense : Array (Array Nat)} {c k : Nat} (hk : (dense[c]!)[k]! = 0) :
    (dense.modify c fun x => x.set! k 0) = dense := by
  apply Array.ext (by simp)
  intro b h1 h2
  rw [Array.getElem_modify]
  split_ifs with hb
  · subst hb
    rw [← getElem!_pos dense _ h2]
    apply Array.ext (by simp)
    intro j hj1 hj2
    simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hj2]
    split_ifs with hj
    · subst hj
      rw [getElem!_pos (dense[c]!) _ hj2] at hk
      exact hk.symm
    · rfl
  · rfl

/-- A row with a zero entry at a pivot column skips it. -/
theorem apply_zero {k c L : Nat} {dense rel : Array (Array Nat)} {e inv : Array Nat}
    {lead : Array Bool} {out : Array (Array (Nat × Nat))}
    (h : B.Cols k c L dense rel e inv lead out) (hk : (dense[c]!)[k]! = 0) :
    B.Cols k (c + 1) L (dense.modify c fun x => x.set! k 0) rel e inv lead out := by
  rw [modify_set_self hk]
  refine ⟨h.shape, h.leads, fun b hb j hj hor => ?_, h.ident, h.entries, h.multiples⟩
  rcases hor with hor | ⟨rfl, hor⟩ | hor | hor
  · exact h.zero b hb j hj (Or.inl hor)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hor with hor | rfl
    · exact h.zero b hb _ hj (Or.inr (Or.inl ⟨rfl, hor⟩))
    · exact hk
  · exact h.zero b hb j hj (Or.inr (Or.inr (Or.inl hor)))
  · exact h.zero b hb j hj (Or.inr (Or.inr (Or.inr hor)))

theorem pre_one {s k : Nat} (hlead : col B.pivots[s - 1]! 0 = k) (hmon : val B.w B.pivotVs[s - 1]! 0 = 1) :
    B.pre s 1 = Finsupp.single k 1 := by
  simp [pre, hlead, hmon]

/-- A nonzero entry at a pivot column starts the pivot's subtraction. -/
theorem tail_start (pre : B.Pre) {k c L : Nat} {dense rel : Array (Array Nat)} {e inv : Array Nat}
    {lead : Array Bool} {out : Array (Array (Nat × Nat))}
    (h : B.Cols k c L dense rel e inv lead out) (hc : c < B.rows.size) (hk : k < B.columns)
    (hs : slotAt B.slot k ≠ 0)
    (hL : col B.pivots[slotAt B.slot k - 1]! (B.pivots[slotAt B.slot k - 1]!.size / 4 - 1) ≤ L)
    (hv : (dense[c]!)[k]! ≠ 0) :
    B.Tail k c L (slotAt B.slot k) ((dense[c]!)[k]!) 1 (dense.modify c fun x => x.set! k 0)
      rel e inv lead out := by
  obtain ⟨-, hlead, -, -, hmon, -⟩ := pivot_facts pre hk hs
  have hc' : c < dense.size := by rw [h.shape.dense_size]; exact hc
  have hkc : k < dense[c]!.size := by rw [h.shape.row_size c hc]; exact hk
  have hfun : (fun x : Array Nat => x.set! k 0) = fun d => d.set! k ((fun _ => 0) d) := rfl
  have hhead : B.head c ≤ k := by
    by_contra hlt
    exact hv (h.zero c hc k hk (Or.inr (Or.inr (Or.inr (by omega)))))
  rw [hfun]
  refine ⟨hc, hk, rfl, hs, h.shape.cell c hc k hk, hhead, hL, le_rfl,
    h.shape.update _ hc hk (by have := pre.prime.two_le; simp; omega), h.leads,
    fun b hb j hj hor => ?_, fun b hb hbc => (h.ident b hb).update _ hc' hbc, ?_, h.entries, h.multiples⟩
  · rw [cell_update _ hc' hkc]
    split_ifs with hbj
    · rfl
    · rcases hor with hor | ⟨rfl, hor⟩ | hor | hor
      · exact h.zero b hb j hj (Or.inl hor)
      · rcases Nat.lt_or_ge b c with hbc | hbc
        · exact h.zero b hb _ hj (Or.inr (Or.inl ⟨rfl, hbc⟩))
        · exact absurd ⟨by omega, rfl⟩ hbj
      · exact h.zero b hb j hj (Or.inr (Or.inr (Or.inl hor)))
      · exact h.zero b hb j hj (Or.inr (Or.inr (Or.inr hor)))
  · have hi := h.ident c hc
    unfold Ident at hi ⊢
    rw [denseVec_update _ hc' hkc, pre_one hlead hmon]
    convert hi using 2
    simp only [Nat.cast_zero, zero_sub, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_neg]
    abel

/-- One more pivot entry subtracted from row `c`. -/
theorem tail_step (pre : B.Pre) {k c L s v i : Nat} {dense rel : Array (Array Nat)} {e inv : Array Nat}
    {lead : Array Bool} {out : Array (Array (Nat × Nat))}
    (h : B.Tail k c L s v i dense rel e inv lead out) (hi : i < B.pivots[s - 1]!.size / 4) :
    B.Tail k c L s v (i + 1) (dense.modify c fun d =>
      d.set! (read B.pivots[s - 1]! 4 (4 * i))
        ((d[read B.pivots[s - 1]! 4 (4 * i)]! + (B.p - v) * read B.pivotVs[s - 1]! B.w (B.w * i)) % B.p))
      rel e inv lead out := by
  have hs := h.slot
  subst hs
  obtain ⟨-, hlead, hcan, -, -, -⟩ := pivot_facts pre h.k_lt h.s_ne
  have hp := pre.prime.two_le
  set j := col B.pivots[slotAt B.slot k - 1]! i with hjdef
  have hjc : j < B.columns := hcan.col_lt i hi
  have hjk : k < j := by
    have := hcan.increasing 0 i (by have := h.i_pos; omega) hi
    rw [hlead] at this; exact this
  have hjL : j ≤ L := by
    refine le_trans ?_ h.L_ge
    rcases Nat.lt_or_ge i (B.pivots[slotAt B.slot k - 1]!.size / 4 - 1) with h1 | h1
    · exact le_of_lt (hcan.increasing _ _ h1 (by omega))
    · rw [hjdef, show i = B.pivots[slotAt B.slot k - 1]!.size / 4 - 1 by omega]
  have hc' : c < dense.size := by rw [h.shape.dense_size]; exact h.c_lt
  have hjd : j < dense[c]!.size := by rw [h.shape.row_size c h.c_lt]; exact hjc
  refine ⟨h.c_lt, h.k_lt, rfl, h.s_ne, h.v_lt, h.head_le, h.L_ge, by omega,
    h.shape.update _ h.c_lt hjc (Nat.mod_lt _ (by omega)), h.leads, fun b hb j' hj' hor => ?_,
    fun b hb hbc => (h.ident b hb hbc).update _ hc' hbc, ?_, h.entries, h.multiples⟩
  · rw [cell_update _ hc' hjd]
    split_ifs with hbj
    · obtain ⟨rfl, rfl⟩ := hbj
      have := h.head_le
      omega
    · exact h.zero b hb j' hj' hor
  · have hi' := h.ident_row
    unfold Ident at hi' ⊢
    rw [denseVec_update _ hc' hjd, update_cast _ _ _ (le_of_lt h.v_lt)]
    have hpre : B.pre (slotAt B.slot k) (i + 1) = B.pre (slotAt B.slot k) i +
        Finsupp.single j (val B.w B.pivotVs[slotAt B.slot k - 1]! i : ZMod B.p) := by
      rw [Band.pre, Finset.sum_range_succ]; rfl
    rw [hpre]
    convert hi' using 2
    rw [show ∀ a b c : ZMod B.p, a - b * c - a = -(b * c) from fun a b c => by ring,
      Finsupp.single_neg, smul_add, Finsupp.smul_single, smul_eq_mul]
    abel

/-- Row `c` has subtracted the whole pivot. -/
theorem tail_done (pre : B.Pre) {k c L s v i : Nat} {dense rel : Array (Array Nat)} {e inv : Array Nat}
    {lead : Array Bool} {out : Array (Array (Nat × Nat))}
    (h : B.Tail k c L s v i dense rel e inv lead out) (hi : i = B.pivots[s - 1]!.size / 4) :
    B.Cols k (c + 1) L dense rel e inv lead out := by
  have hs := h.slot
  subst hs hi
  obtain ⟨-, -, -, -, -, hspan⟩ := pivot_facts pre h.k_lt h.s_ne
  refine ⟨h.shape, h.leads, fun b hb j hj hor => h.zero b hb j hj ?_, fun b hb => ?_, h.entries,
    h.multiples⟩
  · rcases hor with hor | ⟨rfl, hor⟩ | hor | hor
    · exact Or.inl hor
    · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl hor))
    · exact Or.inr (Or.inr (Or.inr hor))
  · by_cases hbc : b = c
    · subst hbc
      have hi' := h.ident_row
      unfold Ident at hi' ⊢
      have := B.span.add_mem hi' (B.span.smul_mem ((v : ZMod B.p)) hspan)
      convert this using 1
      abel
    · exact h.ident b hb hbc

end Band

end HexGroebnerTheory.Refines.Ordered
