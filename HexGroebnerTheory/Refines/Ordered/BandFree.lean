/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Ordered.BandSteps

@[expose] public section

/-! The transitions of band reduction at a column without a pivot.

Row `c` reads its value `v` at the free column `k`, corrected by the multiples
`rel c a` of the values `e a` the earlier band rows recorded there. Then it
cancels `v` against the row that owns column `k`, recording a new multiple;
takes column `k` as its leading column; records `v` as a tail entry; or records
nothing, when `v` is zero. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Ordered
open Hex.Groebner Native

namespace Band
variable {B : Band}

theorem free_start {k last : Nat} {dense rel : Array (Array Nat)} {e inv : Array Nat}
    {lead : Array Bool} {out : Array (Array (Nat × Nat))}
    (h : B.Cols k 0 last dense rel e inv lead out) :
    B.Free k 0 B.rows.size last dense rel e inv lead out := by
  refine ⟨h.shape, h.leads, h.zero, fun b hb => ?_, fun b hb => ?_, fun b hb a ha hne => ?_,
    fun a ha => absurd ha (Nat.not_lt_zero _), Or.inl ⟨rfl, fun a ha => absurd ha (Nat.not_lt_zero _)⟩,
    Nat.zero_le _⟩
  · have := h.ident b hb
    simpa using this
  · simpa using h.entries b hb
  · simpa using h.multiples b hb a ha hne

theorem free_done {k owner last : Nat} {dense rel : Array (Array Nat)} {e inv : Array Nat}
    {lead : Array Bool} {out : Array (Array (Nat × Nat))}
    (h : B.Free k B.rows.size owner last dense rel e inv lead out) :
    B.Cols (k + 1) 0 last dense rel e inv lead out := by
  refine ⟨h.shape, h.leads, fun b hb j hj hor => h.zero b hb j hj ?_, fun b hb => ?_,
    fun b hb => ?_, fun b hb a ha hne => ?_⟩
  · rcases hor with hor | ⟨_, hor⟩ | hor | hor
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hor with hor | rfl
      · exact Or.inl hor
      · exact Or.inr (Or.inl ⟨rfl, hb⟩)
    · exact absurd hor (Nat.not_lt_zero _)
    · exact Or.inr (Or.inr (Or.inl hor))
    · exact Or.inr (Or.inr (Or.inr hor))
  · have := h.ident b hb
    rw [ite_eq_right (by omega)] at this
    simpa using this
  · have := h.entries b hb
    rwa [ite_eq_left hb] at this
  · have := h.multiples b hb a ha hne
    rwa [ite_eq_left hb] at this

/-! The correction loop. -/

theorem fix_start {v : Nat} (hv : v < B.p) (rel : Array (Array Nat)) (e : Array Nat) (c : Nat) :
    v < B.p ∧ (v : ZMod B.p) = (v : ZMod B.p) -
      ∑ a' ∈ Finset.range ([] : List Nat).length, ((rel[c]!)[a']! : ZMod B.p) * (e[a']! : ZMod B.p) := by
  simpa using hv

theorem fix_sub {v0 v a : Nat} {rel : Array (Array Nat)} {e : Array Nat} {c : Nat}
    (h : v < B.p ∧ (v : ZMod B.p) = (v0 : ZMod B.p) -
      ∑ a' ∈ Finset.range a, ((rel[c]!)[a']! : ZMod B.p) * (e[a']! : ZMod B.p)) :
    (v + B.p - (rel[c]!)[a]! * e[a]! % B.p) % B.p < B.p ∧
      (((v + B.p - (rel[c]!)[a]! * e[a]! % B.p) % B.p : Nat) : ZMod B.p) = (v0 : ZMod B.p) -
        ∑ a' ∈ Finset.range (a + 1), ((rel[c]!)[a']! : ZMod B.p) * (e[a']! : ZMod B.p) := by
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  rw [sub_cast _ _ _ h.1, h.2, Finset.sum_range_succ]
  ring

theorem fix_skip {v0 v a : Nat} {rel : Array (Array Nat)} {e : Array Nat} {c : Nat}
    (h : v < B.p ∧ (v : ZMod B.p) = (v0 : ZMod B.p) -
      ∑ a' ∈ Finset.range a, ((rel[c]!)[a']! : ZMod B.p) * (e[a']! : ZMod B.p))
    (hz : ¬((rel[c]!)[a]! != 0 && e[a]! != 0) = true) :
    v < B.p ∧ (v : ZMod B.p) = (v0 : ZMod B.p) -
      ∑ a' ∈ Finset.range (a + 1), ((rel[c]!)[a']! : ZMod B.p) * (e[a']! : ZMod B.p) := by
  refine ⟨h.1, ?_⟩
  rw [h.2, Finset.sum_range_succ]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and_or, not_not] at hz
  rcases hz with hz | hz <;> simp [hz]

/-! Facts shared by the row steps. -/

theorem push_first {out : Array (Nat × Nat)} (h : out ≠ #[]) (y : Nat × Nat) :
    (out.push y)[0]! = out[0]! := by
  have hpos : 0 < out.size := by
    rcases Nat.eq_zero_or_pos out.size with h0 | h0
    · exact absurd (Array.eq_empty_of_size_eq_zero h0) h
    · exact h0
  rw [getElem!_pos (out.push y) 0 (by simp), getElem!_pos out 0 hpos, Array.getElem_push_lt]

theorem ent_push {out : Array (Array (Nat × Nat))} {c : Nat} (hc : c < out.size) (y : Nat × Nat)
    (a : Nat) : entriesVec B.p (out.modify c fun x => x.push y)[a]!.toList =
      entriesVec B.p out[a]!.toList + if a = c then Finsupp.single y.1 (y.2 : ZMod B.p) else 0 := by
  rw [get!_modify]
  by_cases ha : a = c
  · subst ha; simp [hc]
  · simp [ha]

theorem Entries.push {b k : Nat} {out : Array (Nat × Nat)} (h : B.Entries b k out) {v : Nat}
    (hhead : B.head b ≤ k) (hv : 0 < v) (hvp : v < B.p) (hfree : slotAt B.slot k = 0) :
    B.Entries b (k + 1) (out.push (k, v)) := by
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Array.toList_push, List.pairwise_append]
    exact ⟨h.sorted, List.pairwise_singleton _ _, fun x hx y hy => by
      rw [List.mem_singleton.mp hy]; exact h.lt x (by simpa using hx)⟩
  all_goals rcases Array.mem_push.mp hx with hx | rfl
  · exact h.head_le x hx
  · exact hhead
  · exact lt_trans (h.lt x hx) (Nat.lt_succ_self k)
  · exact Nat.lt_succ_self k
  · exact h.pos x hx
  · exact hv
  · exact h.val_lt x hx
  · exact hvp
  · exact h.free x hx
  · exact hfree

/-- A nonzero value at a free column lies right of the row's leading column. -/
theorem Free.head_le {k c owner L v : Nat} {dense rel : Array (Array Nat)} {e inv : Array Nat}
    {lead : Array Bool} {out : Array (Array (Nat × Nat))}
    (h : B.Free k c owner L dense rel e inv lead out) (hc : c < B.rows.size) (hk : k < B.columns)
    (hv : v < B.p ∧ (v : ZMod B.p) = (((dense[c]!)[k]! : Nat) : ZMod B.p) -
      ∑ a ∈ Finset.range c, ((rel[c]!)[a]! : ZMod B.p) * (e[a]! : ZMod B.p))
    (hv0 : v ≠ 0) : B.head c ≤ k := by
  by_contra hlt
  push Not at hlt
  have hd : (dense[c]!)[k]! = 0 := h.zero c hc k hk (Or.inr (Or.inr (Or.inr hlt)))
  have hs : ∑ a ∈ Finset.range c, ((rel[c]!)[a]! : ZMod B.p) * (e[a]! : ZMod B.p) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha := Finset.mem_range.mp ha
    by_cases hr : (rel[c]!)[a]! = 0
    · simp [hr]
    by_cases he : e[a]! = 0
    · simp [he]
    obtain ⟨-, -, h3, -⟩ := h.multiples c hc a (by omega) hr
    obtain ⟨-, h5⟩ := (h.recorded a ha).2 he
    omega
  rw [hd, hs, Nat.cast_zero, sub_zero] at hv
  have hp : B.p ∣ v := (ZMod.natCast_eq_zero_iff v B.p).mp hv.2
  exact hv0 (Nat.eq_zero_of_dvd_of_lt hp hv.1)

/-- The rows above `c` keep their identity when row `c` records `x` at column `k`. -/
theorem ident_above {k c b x : Nat} {dense rel dense' rel' : Array (Array Nat)} {e e' : Array Nat}
    {out out' : Array (Array (Nat × Nat))}
    (h : B.Ident dense rel out b ((∑ a ∈ Finset.range c, ((rel[b]!)[a]! : ZMod B.p) * (e[a]! : ZMod B.p)) •
      Finsupp.single k 1)) (hcb : c < b) (hd : dense'[b]! = dense[b]!) (hr : rel'[b]! = rel[b]!)
    (he : ∀ a < c, e'[a]! = e[a]!) (hx : e'[c]! = x)
    (ho : ∀ a, entriesVec B.p out'[a]!.toList =
      entriesVec B.p out[a]!.toList + if a = c then (x : ZMod B.p) • Finsupp.single k 1 else 0) :
    B.Ident dense' rel' out' b
      ((∑ a ∈ Finset.range (c + 1), ((rel'[b]!)[a]! : ZMod B.p) * (e'[a]! : ZMod B.p)) •
        Finsupp.single k 1) := by
  unfold Ident at h ⊢
  rw [hd, hr, ho b, ite_eq_right (by omega), add_zero, Finset.sum_range_succ, hx]
  have h1 : ∑ a ∈ Finset.range c, ((rel[b]!)[a]! : ZMod B.p) * (e'[a]! : ZMod B.p) =
      ∑ a ∈ Finset.range c, ((rel[b]!)[a]! : ZMod B.p) * (e[a]! : ZMod B.p) :=
    Finset.sum_congr rfl fun a ha => by rw [he a (Finset.mem_range.mp ha)]
  have h2 : ∑ a ∈ Finset.range b, ((rel[b]!)[a]! : ZMod B.p) • entriesVec B.p out'[a]!.toList =
      ∑ a ∈ Finset.range b, ((rel[b]!)[a]! : ZMod B.p) • entriesVec B.p out[a]!.toList +
        ((rel[b]!)[c]! : ZMod B.p) • ((x : ZMod B.p) • Finsupp.single k 1) := by
    rw [Finset.sum_congr rfl fun a _ => by rw [ho a, smul_add], Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single c (fun a _ ha => by rw [ite_eq_right ha, smul_zero])
      (fun hn => absurd (Finset.mem_range.mpr hcb) hn), ite_eq_left rfl]
  rw [h1, h2]
  convert h using 2
  simp only [add_smul, smul_smul]
  abel

/-- The rows below `c` are unaffected by row `c`. -/
theorem ident_below {b : Nat} {dense rel dense' rel' : Array (Array Nat)}
    {out out' : Array (Array (Nat × Nat))} {x : ℕ →₀ ZMod B.p}
    (h : B.Ident dense rel out b x) (hd : dense'[b]! = dense[b]!) (hr : rel'[b]! = rel[b]!)
    (ho : ∀ a ≤ b, entriesVec B.p out'[a]!.toList = entriesVec B.p out[a]!.toList) :
    B.Ident dense' rel' out' b x := by
  unfold Ident at h ⊢
  rw [hd, hr, ho b le_rfl,
    Finset.sum_congr rfl (fun a ha => by rw [ho a (le_of_lt (Finset.mem_range.mp ha))])]
  exact h

/-- Row `c` keeps its identity when its entries and multiples gain `v` at column `k`. -/
theorem ident_row {k c v : Nat} {dense rel rel' : Array (Array Nat)} {e : Array Nat}
    {out out' : Array (Array (Nat × Nat))} (hc : c < dense.size) (hk : k < dense[c]!.size)
    (h : B.Ident dense rel out c ((∑ a ∈ Finset.range c, ((rel[c]!)[a]! : ZMod B.p) * (e[a]! : ZMod B.p)) •
      Finsupp.single k 1))
    (hv : (v : ZMod B.p) = (((dense[c]!)[k]! : Nat) : ZMod B.p) -
      ∑ a ∈ Finset.range c, ((rel[c]!)[a]! : ZMod B.p) * (e[a]! : ZMod B.p))
    (hsum : entriesVec B.p out'[c]!.toList +
        ∑ a ∈ Finset.range c, ((rel'[c]!)[a]! : ZMod B.p) • entriesVec B.p out'[a]!.toList =
      entriesVec B.p out[c]!.toList +
        ∑ a ∈ Finset.range c, ((rel[c]!)[a]! : ZMod B.p) • entriesVec B.p out[a]!.toList +
        (v : ZMod B.p) • Finsupp.single k 1) :
    B.Ident (dense.modify c fun x => x.set! k 0) rel' out' c 0 := by
  have hfun : (fun x : Array Nat => x.set! k 0) = fun d => d.set! k ((fun _ => 0) d) := rfl
  unfold Ident at h ⊢
  rw [hfun, denseVec_update _ hc hk, sub_zero, add_assoc (_ + _), hsum]
  convert h using 2
  rw [show ∑ a ∈ Finset.range c, ((rel[c]!)[a]! : ZMod B.p) * (e[a]! : ZMod B.p) =
    (((dense[c]!)[k]! : Nat) : ZMod B.p) - v by rw [hv]; ring]
  simp only [Nat.cast_zero, zero_sub, Finsupp.single_neg, sub_smul, Finsupp.smul_single, smul_eq_mul,
    mul_one]
  abel

/-- Row `c` is processed at column `k`: the invariant passes to `c + 1` from the
facts about row `c` itself. -/
theorem free_next {k c owner L x owner' : Nat} {dense rel rel' : Array (Array Nat)}
    {e inv e' inv' : Array Nat} {lead lead' : Array Bool} {out out' : Array (Array (Nat × Nat))}
    (h : B.Free k c owner L dense rel e inv lead out) (hc : c < B.rows.size) (hk : k < B.columns)
    (hshape : B.Shape (dense.modify c fun x => x.set! k 0) rel' e' inv' lead' out')
    (hleads : B.Leads inv' lead' out')
    (hrel : ∀ b, b ≠ c → rel'[b]! = rel[b]!)
    (he : ∀ a < c, e'[a]! = e[a]!) (hx : e'[c]! = x)
    (hout : ∀ a, a ≠ c → out'[a]! = out[a]!)
    (hent : entriesVec B.p out'[c]!.toList =
      entriesVec B.p out[c]!.toList + (x : ZMod B.p) • Finsupp.single k 1)
    (hfirst : out[c]! ≠ #[] → out'[c]! ≠ #[] ∧ (out'[c]!)[0]! = (out[c]!)[0]!)
    (hrow : B.Ident (dense.modify c fun x => x.set! k 0) rel' out' c 0)
    (hentc : B.Entries c (k + 1) out'[c]!)
    (hmult : ∀ a < B.rows.size, (rel'[c]!)[a]! ≠ 0 →
      a < c ∧ out'[a]! ≠ #[] ∧ B.head c ≤ (out'[a]!)[0]!.1 ∧ (out'[a]!)[0]!.1 < k + 1)
    (hrec : x < B.p ∧ (x ≠ 0 → out'[c]! ≠ #[] ∧ (out'[c]!)[0]!.1 ≤ k))
    (howner : (owner' = B.rows.size ∧ ∀ a < c + 1, out'[a]! ≠ #[] → (out'[a]!)[0]!.1 ≠ k) ∨
      (owner' < c + 1 ∧ out'[owner']!.size = 1 ∧ (out'[owner']!)[0]!.1 = k)) :
    B.Free k (c + 1) owner' L (dense.modify c fun x => x.set! k 0) rel' e' inv' lead' out' := by
  have hfun : (fun x : Array Nat => x.set! k 0) = fun d => d.set! k ((fun _ => 0) d) := rfl
  have hc' : c < dense.size := by rw [h.shape.dense_size]; exact hc
  have hkd : k < dense[c]!.size := by rw [h.shape.row_size c hc]; exact hk
  have hd : ∀ b, b ≠ c → (dense.modify c fun x => x.set! k 0)[b]! = dense[b]! := fun b hb => by
    rw [hfun, row_update _ hc', ite_eq_right hb]
  have ho : ∀ a, entriesVec B.p out'[a]!.toList =
      entriesVec B.p out[a]!.toList + if a = c then (x : ZMod B.p) • Finsupp.single k 1 else 0 := by
    intro a
    by_cases ha : a = c
    · subst ha; rw [hent, ite_eq_left rfl]
    · rw [hout a ha, ite_eq_right ha, add_zero]
  refine ⟨hshape, hleads, fun b hb j hj hor => ?_, fun b hb => ?_, fun b hb => ?_,
    fun b hb a ha hne => ?_, fun a ha => ?_, howner, by omega⟩
  · rw [hfun, cell_update _ hc' hkd]
    split_ifs with hbj
    · rfl
    · refine h.zero b hb j hj ?_
      rcases hor with hor | ⟨rfl, hor⟩ | hor | hor
      · exact Or.inl hor
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hor with hor | rfl
        · exact Or.inr (Or.inl ⟨rfl, hor⟩)
        · exact absurd ⟨rfl, rfl⟩ hbj
      · exact Or.inr (Or.inr (Or.inl hor))
      · exact Or.inr (Or.inr (Or.inr hor))
  · rcases Nat.lt_trichotomy b c with hbc | rfl | hbc
    · have := h.ident b hb
      rw [ite_eq_right (by omega)] at this
      rw [ite_eq_right (by omega)]
      exact ident_below this (hd b (by omega)) (hrel b (by omega)) fun a ha => by
        rw [hout a (by omega)]
    · rw [ite_eq_right (by omega), zero_smul]
      exact hrow
    · have := h.ident b hb
      rw [ite_eq_left (by omega)] at this
      rw [ite_eq_left (by omega)]
      exact ident_above this hbc (hd b (by omega)) (hrel b (by omega)) he hx ho
  · by_cases hbc : b = c
    · subst hbc; rw [ite_eq_left (Nat.lt_succ_self b)]; exact hentc
    · rw [hout b hbc]
      have := h.entries b hb
      by_cases hlt : b < c
      · rw [ite_eq_left hlt] at this; rw [ite_eq_left (by omega)]; exact this
      · rw [ite_eq_right hlt] at this; rw [ite_eq_right (by omega)]; exact this
  · by_cases hbc : b = c
    · subst hbc
      rw [ite_eq_left (Nat.lt_succ_self b)]
      exact hmult a ha hne
    · rw [hrel b hbc] at hne
      obtain ⟨h1, h2, h3, h4⟩ := h.multiples b hb a ha hne
      have hfa : out'[a]! ≠ #[] ∧ (out'[a]!)[0]! = (out[a]!)[0]! := by
        by_cases hac : a = c
        · subst hac; exact hfirst h2
        · rw [hout a hac]; exact ⟨h2, rfl⟩
      rw [hfa.2]
      refine ⟨h1, hfa.1, h3, ?_⟩
      by_cases hlt : b < c
      · rw [ite_eq_left hlt] at h4; rw [ite_eq_left (by omega)]; exact h4
      · rw [ite_eq_right hlt] at h4; rw [ite_eq_right (by omega)]; exact h4
  · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
    · rw [he a ha, hout a (by omega)]; exact h.recorded a ha
    · rw [hx]; exact hrec

/-! The four outcomes of a row at a free column. -/

section Steps
variable {k c owner L v : Nat} {dense rel : Array (Array Nat)} {e inv : Array Nat}
  {lead : Array Bool} {out : Array (Array (Nat × Nat))}

theorem set_lt {α : Type} [Inhabited α] (xs : Array α) {i j : Nat} (h : i ≠ j) (x : α) :
    (xs.set! j x)[i]! = xs[i]! := by
  rw [get!_set!, ite_eq_right (fun h' => h h'.1)]

theorem set_self {α : Type} [Inhabited α] (xs : Array α) {j : Nat} (h : j < xs.size) (x : α) :
    (xs.set! j x)[j]! = x := by
  rw [get!_set!, ite_eq_left ⟨rfl, h⟩]

theorem modify_ne {α : Type} [Inhabited α] (xs : Array α) {i j : Nat} (h : i ≠ j) (f : α → α) :
    (xs.modify j f)[i]! = xs[i]! := by
  rw [get!_modify, ite_eq_right (fun h' => h h'.1)]

theorem modify_self {α : Type} [Inhabited α] (xs : Array α) {j : Nat} (h : j < xs.size) (f : α → α) :
    (xs.modify j f)[j]! = f xs[j]! := by
  rw [get!_modify, ite_eq_left ⟨rfl, h⟩]

theorem entries_ne_empty {out : Array (Nat × Nat)} (h : out ≠ #[]) : 0 < out.size := by
  rcases Nat.eq_zero_or_pos out.size with h0 | h0
  · exact absurd (Array.eq_empty_of_size_eq_zero h0) h
  · exact h0

theorem first_mem {out : Array (Nat × Nat)} (h : out ≠ #[]) : out[0]! ∈ out := by
  rw [getElem!_pos out 0 (entries_ne_empty h)]; exact Array.getElem_mem _

/-- A value of zero records nothing. -/
theorem free_zero (pre : B.Pre) (h : B.Free k c owner L dense rel e inv lead out) (hc : c < B.rows.size)
    (hk : k < B.columns)
    (hv : v < B.p ∧ (v : ZMod B.p) = (((dense[c]!)[k]! : Nat) : ZMod B.p) -
      ∑ a ∈ Finset.range c, ((rel[c]!)[a]! : ZMod B.p) * (e[a]! : ZMod B.p))
    (hv0 : v = 0) :
    B.Free k (c + 1) owner L (dense.modify c fun x => x.set! k 0) rel (e.set! c v) inv lead out := by
  subst hv0
  have hp := pre.prime.two_le
  have hs := h.shape.update (fun _ => 0) hc hk (by omega)
  have hec : c < e.size := by rw [h.shape.e_size]; exact hc
  have hentc := h.entries c hc
  rw [ite_eq_right (lt_irrefl c)] at hentc
  refine free_next (rel' := rel) (out' := out) h hc hk { hs with e_size := by simp [hs.e_size] } h.leads (fun _ _ => rfl)
    (fun a ha => set_lt e (by omega) _) (set_self e hec _) (fun _ _ => rfl) (by simp)
    (fun hne => ⟨hne, rfl⟩) ?_ (hentc.mono (by omega)) (fun a ha hne => ?_) ⟨by omega, fun h0 => absurd rfl h0⟩ ?_
  · refine ident_row (out := out) (rel := rel) (by rw [h.shape.dense_size]; exact hc) (by rw [h.shape.row_size c hc]; exact hk)
      ?_ hv.2 (by simp)
    have := h.ident c hc
    rwa [ite_eq_left le_rfl] at this
  · obtain ⟨h1, h2, h3, h4⟩ := h.multiples c hc a ha hne
    rw [ite_eq_right (lt_irrefl c)] at h4
    exact ⟨h1, h2, h3, by omega⟩
  · rcases h.owner with ⟨ho, hall⟩ | ⟨ho, hsz, hfst⟩
    · refine Or.inl ⟨ho, fun a ha hne => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
      · exact hall a ha hne
      · exact Nat.ne_of_lt (hentc.lt _ (first_mem hne))
    · exact Or.inr ⟨by omega, hsz, hfst⟩

/-- The facts every nonzero outcome at row `c` shares. -/
theorem push_facts (h : B.Free k c owner L dense rel e inv lead out) (hc : c < B.rows.size)
    (hk : k < B.columns)
    (hv : v < B.p ∧ (v : ZMod B.p) = (((dense[c]!)[k]! : Nat) : ZMod B.p) -
      ∑ a ∈ Finset.range c, ((rel[c]!)[a]! : ZMod B.p) * (e[a]! : ZMod B.p)) :
    entriesVec B.p (out.modify c fun x => x.push (k, v))[c]!.toList =
        entriesVec B.p out[c]!.toList + (v : ZMod B.p) • Finsupp.single k 1 ∧
      B.Ident (dense.modify c fun x => x.set! k 0) rel (out.modify c fun x => x.push (k, v)) c 0 ∧
      (∀ a < B.rows.size, (rel[c]!)[a]! ≠ 0 → a < c ∧ (out.modify c fun x => x.push (k, v))[a]! ≠ #[] ∧
        B.head c ≤ ((out.modify c fun x => x.push (k, v))[a]!)[0]!.1 ∧
        ((out.modify c fun x => x.push (k, v))[a]!)[0]!.1 < k + 1) := by
  have hoc : c < out.size := by rw [h.shape.out_size]; exact hc
  have hout : ∀ a : Nat, a ≠ c → (out.modify c fun x => x.push (k, v))[a]! = out[a]! :=
    fun a ha => modify_ne out ha _
  have hent : entriesVec B.p (out.modify c fun x => x.push (k, v))[c]!.toList =
      entriesVec B.p out[c]!.toList + (v : ZMod B.p) • Finsupp.single k 1 := by
    rw [ent_push hoc, ite_eq_left rfl, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨hent, ?_, fun a ha hne => ?_⟩
  · refine ident_row (out := out) (rel := rel) (by rw [h.shape.dense_size]; exact hc)
      (by rw [h.shape.row_size c hc]; exact hk) ?_ hv.2 ?_
    · have := h.ident c hc
      rwa [ite_eq_left le_rfl] at this
    · have hs : ∑ a ∈ Finset.range c, ((rel[c]!)[a]! : ZMod B.p) •
            entriesVec B.p (out.modify c fun x => x.push (k, v))[a]!.toList =
          ∑ a ∈ Finset.range c, ((rel[c]!)[a]! : ZMod B.p) • entriesVec B.p out[a]!.toList :=
        Finset.sum_congr rfl fun a ha => by rw [hout a (Finset.mem_range.mp ha).ne]
      rw [hs, hent]; abel
  · obtain ⟨h1, h2, h3, h4⟩ := h.multiples c hc a ha hne
    rw [ite_eq_right (lt_irrefl c)] at h4
    rw [hout a (by omega)]
    exact ⟨h1, h2, h3, by omega⟩

/-- A nonzero value in a row that already has its leading entry is a tail entry. -/
theorem free_push (pre : B.Pre) (h : B.Free k c owner L dense rel e inv lead out) (hc : c < B.rows.size)
    (hk : k < B.columns) (hfree : slotAt B.slot k = 0)
    (hv : v < B.p ∧ (v : ZMod B.p) = (((dense[c]!)[k]! : Nat) : ZMod B.p) -
      ∑ a ∈ Finset.range c, ((rel[c]!)[a]! : ZMod B.p) * (e[a]! : ZMod B.p))
    (hv0 : v ≠ 0) (hlead : lead[c]! = true) (ho : ¬owner < c) :
    B.Free k (c + 1) owner L (dense.modify c fun x => x.set! k 0) rel (e.set! c v) inv lead
      (out.modify c fun x => x.push (k, v)) := by
  have hp := pre.prime.two_le
  have hhead := h.head_le hc hk hv hv0
  have hec : c < e.size := by rw [h.shape.e_size]; exact hc
  have hoc : c < out.size := by rw [h.shape.out_size]; exact hc
  have hne : out[c]! ≠ #[] := (h.leads.marked c hc).mp hlead
  have hentc := h.entries c hc
  rw [ite_eq_right (lt_irrefl c)] at hentc
  have hout : ∀ a : Nat, a ≠ c → (out.modify c fun x => x.push (k, v))[a]! = out[a]! :=
    fun a ha => modify_ne out ha _
  have hself : (out.modify c fun x => x.push (k, v))[c]! = out[c]!.push (k, v) := modify_self out hoc _
  have hfst : ∀ a : Nat, out[a]! ≠ #[] → (out.modify c fun x => x.push (k, v))[a]! ≠ #[] ∧
      ((out.modify c fun x => x.push (k, v))[a]!)[0]! = (out[a]!)[0]! := by
    intro a ha
    by_cases hac : a = c
    · subst hac; rw [hself]; exact ⟨by simp, push_first ha _⟩
    · rw [hout a hac]; exact ⟨ha, rfl⟩
  have hback : ∀ a : Nat, (out.modify c fun x => x.push (k, v))[a]! ≠ #[] → out[a]! ≠ #[] := by
    intro a ha
    by_cases hac : a = c
    · subst hac; exact hne
    · rwa [hout a hac] at ha
  obtain ⟨hent, hrow, hmult⟩ := push_facts h hc hk hv
  have hs := h.shape.update (fun _ => 0) hc hk (by omega)
  refine free_next h hc hk { hs with e_size := by simp [hs.e_size], out_size := by simp [hs.out_size] }
    ⟨fun b hb => ?_, fun b hb hb' => ?_, fun a ha b hb hab ha' hb' => ?_⟩ (fun _ _ => rfl)
    (fun a ha => set_lt e (by omega) _) (set_self e hec _) hout hent (fun _ => hfst c hne) hrow
    (by rw [hself]; exact hentc.push hhead (Nat.pos_of_ne_zero hv0) hv.1 hfree) hmult
    ⟨hv.1, fun _ => ⟨(hfst c hne).1, by rw [(hfst c hne).2]; exact (hentc.lt _ (first_mem hne)).le⟩⟩ ?_
  · by_cases hbc : b = c
    · subst hbc; rw [hself]; simp [hlead]
    · rw [hout b hbc]; exact h.leads.marked b hb
  · rw [(hfst b (hback b hb')).2]; exact h.leads.inverse b hb (hback b hb')
  · rw [(hfst a (hback a ha')).2, (hfst b (hback b hb')).2]
    exact h.leads.distinct a ha b hb hab (hback a ha') (hback b hb')
  · rcases h.owner with ⟨ho', hall⟩ | ⟨ho', -⟩
    · refine Or.inl ⟨ho', fun a ha hne' => ?_⟩
      by_cases hac : a = c
      · subst hac; rw [(hfst a hne).2]; exact (hentc.lt _ (first_mem hne)).ne
      · rw [hout a hac] at hne' ⊢; exact hall a (by omega) hne'
    · exact absurd ho' ho

/-- A nonzero value in a row without a leading entry becomes its leading entry. -/
theorem free_lead (pre : B.Pre) (h : B.Free k c owner L dense rel e inv lead out) (hc : c < B.rows.size)
    (hk : k < B.columns) (hfree : slotAt B.slot k = 0)
    (hv : v < B.p ∧ (v : ZMod B.p) = (((dense[c]!)[k]! : Nat) : ZMod B.p) -
      ∑ a ∈ Finset.range c, ((rel[c]!)[a]! : ZMod B.p) * (e[a]! : ZMod B.p))
    (hv0 : v ≠ 0) (hlead : lead[c]! = false) (ho : ¬owner < c) :
    B.Free k (c + 1) c L (dense.modify c fun x => x.set! k 0) rel (e.set! c v)
      (inv.set! c (Native.Signature.inverse B.p v)) (lead.set! c true)
      (out.modify c fun x => x.push (k, v)) := by
  have hp := pre.prime.two_le
  have hhead := h.head_le hc hk hv hv0
  have hec : c < e.size := by rw [h.shape.e_size]; exact hc
  have hoc : c < out.size := by rw [h.shape.out_size]; exact hc
  have hic : c < inv.size := by rw [h.shape.inv_size]; exact hc
  have hlc : c < lead.size := by rw [h.shape.lead_size]; exact hc
  have hempty : out[c]! = #[] := by
    by_contra hne
    have := (h.leads.marked c hc).mpr hne
    rw [hlead] at this; exact Bool.false_ne_true this
  have hentc := h.entries c hc
  rw [ite_eq_right (lt_irrefl c)] at hentc
  have hout : ∀ a : Nat, a ≠ c → (out.modify c fun x => x.push (k, v))[a]! = out[a]! :=
    fun a ha => modify_ne out ha _
  have hself : (out.modify c fun x => x.push (k, v))[c]! = out[c]!.push (k, v) := modify_self out hoc _
  have hone : (out.modify c fun x => x.push (k, v))[c]! = #[(k, v)] := by rw [hself, hempty]; rfl
  have hall : ∀ b < B.rows.size, b ≠ c → out[b]! ≠ #[] → (out[b]!)[0]!.1 ≠ k := by
    intro b hb hbc hne
    rcases h.owner with ⟨-, hall⟩ | ⟨ho', -⟩
    · rcases Nat.lt_or_gt_of_ne hbc with hlt | hgt
      · exact hall b hlt hne
      · have := h.entries b hb
        rw [ite_eq_right (by omega)] at this
        exact (this.lt _ (first_mem hne)).ne
    · exact absurd ho' ho
  obtain ⟨hent, hrow, hmult⟩ := push_facts h hc hk hv
  have hs := h.shape.update (fun _ => 0) hc hk (by omega)
  refine free_next h hc hk ⟨hs.dense_size, hs.row_size, hs.rel_size, hs.rel_row, by simp [hs.e_size],
      by simp [hs.inv_size], by simp [hs.lead_size], by simp [hs.out_size], hs.cell⟩
    ⟨fun b hb => ?_, fun b hb hb' => ?_, fun a ha b hb hab ha' hb' => ?_⟩ (fun _ _ => rfl)
    (fun a ha => set_lt e (by omega) _) (set_self e hec _) hout hent (fun h' => absurd hempty h') hrow
    (by rw [hself]; exact hentc.push hhead (Nat.pos_of_ne_zero hv0) hv.1 hfree) hmult
    ⟨hv.1, fun _ => by rw [hone]; simp⟩ (Or.inr ⟨Nat.lt_succ_self c, by rw [hone]; rfl, by rw [hone]; rfl⟩)
  · by_cases hbc : b = c
    · subst hbc; rw [hone, set_self lead hlc]; simp
    · rw [hout b hbc, set_lt lead hbc]; exact h.leads.marked b hb
  · by_cases hbc : b = c
    · subst hbc; rw [hone, set_self inv hic]
      show Native.Signature.inverse B.p v * v % B.p = 1
      rw [Nat.mul_comm]; exact mul_inverse pre.prime pre.small (Nat.pos_of_ne_zero hv0) hv.1
    · rw [hout b hbc] at hb' ⊢; rw [set_lt inv hbc]; exact h.leads.inverse b hb hb'
  · by_cases hac : a = c
    · subst hac
      rw [hout b (Ne.symm hab)] at hb' ⊢
      rw [hone]; exact (hall b hb (Ne.symm hab) hb').symm
    · rw [hout a hac] at ha' ⊢
      by_cases hbc : b = c
      · subst hbc; rw [hone]; exact hall a ha hac ha'
      · rw [hout b hbc] at hb' ⊢; exact h.leads.distinct a ha b hb hab ha' hb'

theorem single_of_size {out : Array (Nat × Nat)} (h : out.size = 1) : out = #[out[0]!] := by
  apply Array.ext (by simp [h])
  intro i h1 h2
  have : i = 0 := by omega
  subst this
  simp [getElem!_pos out 0 (by omega)]

/-- A nonzero value at a column owned by an earlier row is cancelled against it. -/
theorem free_cancel (pre : B.Pre) (h : B.Free k c owner L dense rel e inv lead out) (hc : c < B.rows.size)
    (hk : k < B.columns)
    (hv : v < B.p ∧ (v : ZMod B.p) = (((dense[c]!)[k]! : Nat) : ZMod B.p) -
      ∑ a ∈ Finset.range c, ((rel[c]!)[a]! : ZMod B.p) * (e[a]! : ZMod B.p))
    (hv0 : v ≠ 0) (ho : owner < c) :
    B.Free k (c + 1) owner L (dense.modify c fun x => x.set! k 0)
      (rel.modify c fun x => x.set! owner (v * inv[owner]! % B.p)) (e.set! c 0) inv lead out := by
  have hp := pre.prime.two_le
  have hhead := h.head_le hc hk hv hv0
  have hec : c < e.size := by rw [h.shape.e_size]; exact hc
  have hrc : c < rel.size := by rw [h.shape.rel_size]; exact hc
  have hrow' : owner < rel[c]!.size := by rw [h.shape.rel_row c hc]; omega
  obtain ⟨hsz, hfst⟩ : out[owner]!.size = 1 ∧ (out[owner]!)[0]!.1 = k := by
    rcases h.owner with ⟨ho', -⟩ | ⟨-, hsz, hfst⟩
    · omega
    · exact ⟨hsz, hfst⟩
  have hne : out[owner]! ≠ #[] := fun h0 => by rw [h0] at hsz; simp at hsz
  have hentc := h.entries c hc
  rw [ite_eq_right (lt_irrefl c)] at hentc
  have hzero : (rel[c]!)[owner]! = 0 := by
    by_contra hr
    have := (h.multiples c hc owner (by omega) hr).2.2.2
    rw [ite_eq_right (lt_irrefl c), hfst] at this
    exact lt_irrefl k this
  set w := v * inv[owner]! % B.p with hw
  set rel' := rel.modify c fun x => x.set! owner w with hrel'
  have hcell : ∀ a : Nat, (rel'[c]!)[a]! = if a = owner then w else (rel[c]!)[a]! := by
    intro a
    rw [hrel', modify_self rel hrc, get!_set!]
    by_cases ha : a = owner
    · rw [ite_eq_left ⟨ha, hrow'⟩, ite_eq_left ha]
    · rw [ite_eq_right (fun h' => ha h'.1), ite_eq_right ha]
  have hcast : ∀ a : Nat, (((rel'[c]!)[a]! : Nat) : ZMod B.p) =
      ((rel[c]!)[a]! : ZMod B.p) + if a = owner then (w : ZMod B.p) else 0 := by
    intro a
    rw [hcell a]
    by_cases ha : a = owner
    · subst ha; rw [ite_eq_left rfl, ite_eq_left rfl, hzero]; simp
    · rw [ite_eq_right ha, ite_eq_right ha, add_zero]
  have hinv : ((inv[owner]! : Nat) : ZMod B.p) * (((out[owner]!)[0]!.2 : Nat) : ZMod B.p) = 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod B.p) (h.leads.inverse owner (by omega) hne)
    rwa [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at this
  have hwu : (w : ZMod B.p) • entriesVec B.p out[owner]!.toList = (v : ZMod B.p) • Finsupp.single k 1 := by
    rw [single_of_size hsz]
    simp only [entriesVec_singleton, hfst, Finsupp.smul_single, smul_eq_mul,
      mul_one]
    congr 1
    rw [hw, ZMod.natCast_mod, Nat.cast_mul, mul_assoc, hinv, mul_one]
  have hs := h.shape.update (fun _ => 0) hc hk (by omega)
  refine free_next h hc hk ⟨hs.dense_size, hs.row_size, by simp [hrel', hs.rel_size], fun b hb => ?_,
      by simp [hs.e_size], hs.inv_size, hs.lead_size, hs.out_size, hs.cell⟩ h.leads
    (fun b hb => modify_ne rel hb _) (fun a ha => set_lt e (by omega) _) (set_self e hec _)
    (fun _ _ => rfl) (by simp) (fun h' => ⟨h', rfl⟩) ?_ (hentc.mono (by omega)) (fun a ha hr => ?_)
    ⟨by omega, fun h0 => absurd rfl h0⟩ (Or.inr ⟨by omega, hsz, hfst⟩)
  · rw [hrel', get!_modify]
    split_ifs with hbc
    · rw [hbc.1]; simp [h.shape.rel_row c hc]
    · exact h.shape.rel_row b hb
  · refine ident_row (out := out) (rel := rel) (by rw [h.shape.dense_size]; exact hc)
      (by rw [h.shape.row_size c hc]; exact hk) ?_ hv.2 ?_
    · have := h.ident c hc
      rwa [ite_eq_left le_rfl] at this
    · simp only [hcast, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_range, ite_eq_left ho, hwu]
      abel
  · rw [hcell a] at hr
    by_cases hao : a = owner
    · subst hao
      rw [hfst]
      exact ⟨ho, hne, hhead, Nat.lt_succ_self k⟩
    · rw [ite_eq_right hao] at hr
      obtain ⟨h1, h2, h3, h4⟩ := h.multiples c hc a ha hr
      rw [ite_eq_right (lt_irrefl c)] at h4
      exact ⟨h1, h2, h3, by omega⟩

/-- After the last column, every remainder differs from its row by pivots and
earlier remainders. -/
theorem cols_result (h : B.Cols B.columns 0 L dense rel e inv lead out) : B.Result out := by
  refine ⟨h.shape.out_size, h.entries, h.leads.distinct, fun b hb => ?_⟩
  have hd : denseVec B.p dense[b]! = 0 := denseVec_eq_zero fun j hj => by
    rw [h.shape.row_size b hb] at hj
    rw [h.zero b hb j hj (Or.inl hj), Nat.cast_zero]
  have hi := h.ident b hb
  unfold Ident at hi
  rw [hd, zero_add, sub_zero] at hi
  have hsum : ∑ a ∈ Finset.range b, ((rel[b]!)[a]! : ZMod B.p) • entriesVec B.p out[a]!.toList ∈
      Submodule.span (ZMod B.p) (B.pivotSet ∪ B.earlier out b) :=
    Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inr ⟨a, Finset.mem_range.mp ha, rfl⟩))
  have hmono : B.span ≤ Submodule.span (ZMod B.p) (B.pivotSet ∪ B.earlier out b) :=
    Submodule.span_mono Set.subset_union_left
  have := Submodule.sub_mem _ (Submodule.neg_mem _ (hmono hi)) hsum
  convert this using 1
  abel

end Steps

end Band

end HexGroebnerTheory.Refines.Ordered
