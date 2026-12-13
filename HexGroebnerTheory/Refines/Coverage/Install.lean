/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.Pairs
public import HexGroebnerTheory.Refines.Coverage.Run
public import HexGroebnerTheory.Refines.Divides

@[expose] public section

/-! Pair installation preserves queue-level coverage.

`install_inv`: appending the leading monomial of basis entry `new` by
`PairQueue.install` extends the coverage invariant from `new` to `new + 1`
entries, keeping the levels of all earlier pairs, under either setting of
`gebauerMoller`.

* Buchberger route (`gebauerMoller = false`): every pair `(i, new)` is
  resolved by the product criterion or queued; the eligibility metadata is
  unchanged.
* Gebauer–Möller route (`install_gm`): with considered indices `act`, levels
  `lev(i, new)` are `0` for an LCM group representative, `1` for another
  considered index, and `2 + (new - i)` for an index retired earlier. A product
  pair is resolved; a minimal representative is queued; a representative
  dominated by a properly dividing considered LCM `lcm(a_q, b)` cites `act[q]`
  (smaller LCM on one side, smaller larger index on the other); another member
  of an equal-LCM group cites its representative (same LCM and larger index,
  smaller level; smaller larger index); a retired index cites its retirement
  witness `k`, whose leading monomial divides its own (smaller larger index;
  and `lcm(a_k, b) ∣ lcm(a_i, b)` with a smaller level, since `k > i`).
  Retiring `act[p]` when `b ∣ a_p` records `new` as its witness. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Coverage
open Hex.Groebner Hex.Groebner.PairQueue PairHeap Queue Install Hex.Groebner.Native.Install

/-! Exponent arrays as Mathlib exponent vectors. -/

/-- The Mathlib exponent vector of an exponent array, read at arity `n`. -/
def monoOfArray (n : ℕ) (x : Array Nat) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun c => x[c.1]!

@[simp] theorem monoOfArray_apply (n : ℕ) (x : Array Nat) (c : Fin n) : monoOfArray n x c = x[c.1]! := by
  simp [monoOfArray]

theorem monoOfArray_le {n : ℕ} {x y : Array Nat} (hx : x.size = n) :
    divides x y = true ↔ monoOfArray n x ≤ monoOfArray n y := by
  rw [divides_eq_true, Finsupp.le_def]
  constructor
  · intro h c; simpa using h c.1 (by omega)
  · intro h i hi; simpa using h ⟨i, by omega⟩

theorem monoOfArray_lcmVec (n : ℕ) (a b : Array Nat) : monoOfArray n (lcmVec n a b) = monoOfArray n a ⊔ monoOfArray n b := by
  ext c
  simp only [monoOfArray_apply, Finsupp.sup_apply]
  rw [getElem!_pos _ c.1 (by simp [lcmVec])]
  simp [lcmVec]

theorem monoOfArray_inj {n : ℕ} {x y : Array Nat} (hx : x.size = n) (hy : y.size = n)
    (h : monoOfArray n x = monoOfArray n y) : x = y := by
  apply Array.ext (by omega)
  intro i h1 h2
  have := congrArg (fun f : Fin n →₀ ℕ => f ⟨i, by omega⟩) h
  simp only [monoOfArray_apply] at this
  rwa [getElem!_pos x i h1, getElem!_pos y i h2] at this

theorem monoOfArray_row {T : MonomialTable} {n : ℕ} (hT : T.arity = n) (id : ℕ) :
    monoOfArray n (row T.exponents T.width.bytes T.arity id) = mono T n id := by
  ext c
  rw [monoOfArray_apply, mono_apply, getElem!_pos _ c.1 (by simp [row]; omega)]
  simp only [row, Array.getElem_map, Array.getElem_range, Native.Install.exponent]
  exact Mask.exponent_eq_read T id c

/-! The considered indices. -/

theorem considered_toList (Q : PairQueue) (new : ℕ) :
    (considered Q new).toList = Q.active.toList ++ List.range' Q.frontier (new - Q.frontier) := by
  simp [considered]

theorem mem_considered {Q : PairQueue} {new i : ℕ} :
    i ∈ (considered Q new).toList ↔ i ∈ Q.active ∨ (Q.frontier ≤ i ∧ i < new) := by
  rw [considered_toList, List.mem_append, List.mem_range'_1, Array.mem_toList_iff]
  constructor
  · rintro (h | h)
    · exact .inl h
    · exact .inr ⟨h.1, by omega⟩
  · rintro (h | h)
    · exact .inl h
    · exact .inr ⟨h.1, by omega⟩

theorem length_le_of_sorted {l : List ℕ} {f : ℕ} (hs : l.Pairwise (· < ·)) (hl : ∀ i ∈ l, i < f) :
    l.length ≤ f := by
  have hnd : l.Nodup := hs.imp (fun h => Nat.ne_of_lt h)
  rw [← List.toFinset_card_of_nodup hnd]
  calc l.toFinset.card ≤ (Finset.range f).card :=
        Finset.card_le_card fun i hi => Finset.mem_range.2 (hl i (List.mem_toFinset.1 hi))
    _ = f := Finset.card_range f

/-- Under the invariant, at most `new` indices are considered at installation of `new`. -/
theorem Inv.considered_size {σ : Type*} {m : MonomialOrder σ} {lm : ℕ → σ →₀ ℕ}
    {lev : ℕ → ℕ → ℕ} {Q : PairQueue} {new : ℕ} (h : Inv m lm lev new Q) :
    (considered Q new).size ≤ new := by
  have hsorted : (considered Q new).toList.Pairwise (· < ·) := by
    rw [considered_toList, List.pairwise_append]
    refine ⟨h.sorted, List.pairwise_lt_range', fun a ha b hb => ?_⟩
    have := h.below a (Array.mem_toList_iff.1 ha)
    have := (List.mem_range'_1.1 hb).1
    omega
  have hlt : ∀ i ∈ (considered Q new).toList, i < new := by
    intro i hi
    rcases mem_considered.1 hi with hi | hi
    · have := h.below i hi; have := h.frontier; omega
    · exact hi.2
  simpa using length_le_of_sorted hsorted hlt

/-- Representatives of LCM groups with equal LCM coincide. -/
theorem rep_congr (F : Input) (less : Array Nat → Array Nat → Bool) {j j' : ℕ}
    (hj : j < F.firsts.length) (hj' : j' < F.firsts.length)
    (h : F.lcm (F.rep less j) = F.lcm (F.rep less j')) : F.rep less j = F.rep less j' := by
  have hg := F.group_lt less hj
  have hg' := F.group_lt less hj'
  rw [(F.rep_spec less hj).2.1, (F.rep_spec less hj').2.1, ← F.vectors_get hg,
    ← F.vectors_get hg'] at h
  have hvs : F.vectors.size = F.firsts.length := by simp [Input.vectors]
  have : F.group less j = F.group less j' := by
    by_contra hne
    exact F.distinct.ne (by omega) (by omega) hne h
  simp only [Input.rep, this]

/-- Buchberger installation extends the coverage invariant with unchanged levels. -/
theorem install_inv_buchberger {n : ℕ} {m : MonomialOrder (Fin n)} {lm : ℕ → Fin n →₀ ℕ}
    {lev : ℕ → ℕ → ℕ} {context : Context} {limits : Limits} {Q Q' : PairQueue}
    {basis : Array BasisElement} {new : ℕ} {s s' : Workspace}
    (h : Inv m lm lev new Q) (hroute : limits.gebauerMoller = false ∨ new < Q.frontier)
    (hrun : (install context limits Q basis new).run.run s = (.ok Q', s')) :
    Inv m lm lev (new + 1) Q' := by
  have bi := install_buchberger hroute hrun
  obtain ⟨st, out, -, -, hsteps, hheap, hres⟩ := bi.run
  have hout : ∀ i < new, ∀ p, out i = some p → p.left = i ∧ p.right = new := by
    intro i hi p hp
    have := hsteps i hi
    rw [hp] at this
    obtain ⟨-, v, v', lcm, -, -, -, rfl⟩ := this
    exact ⟨rfl, rfl⟩
  have hmem : ∀ p ∈ toMultiset Q'.heap, p ∈ toMultiset Q.heap ∨
      ∃ i < new, out i = some p := by
    intro p hp
    rw [hheap] at hp
    rcases Multiset.mem_add.1 hp with hp | hp
    · exact .inl hp
    · obtain ⟨i, hi, hip⟩ := List.mem_filterMap.1 (Multiset.mem_coe.1 hp)
      exact .inr ⟨i, List.mem_range.1 hi, hip⟩
  have hkey : ∀ i < new, key i new = (i, new) := fun i hi => by
    simp [key, Nat.min_eq_left hi.le, Nat.max_eq_right hi.le]
  refine ⟨bi.wf h.wf, bi.ordered h.ordered, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases hmem p hp with hp | ⟨i, hi, hip⟩
    · have := h.heap p hp; omega
    · obtain ⟨hl, hr⟩ := hout i hi p hip; omega
  · intro k hk
    rcases (hres k).1 hk with hk | ⟨i, hi, -, rfl⟩
    · have := h.resolved k hk; omega
    · rw [hkey i hi]; exact ⟨hi, by omega⟩
  · rw [bi.frontier]; have := h.frontier; omega
  · rw [bi.active]; exact h.sorted
  · rw [bi.active, bi.frontier]; exact h.below
  · rw [bi.active, bi.frontier]; exact h.retire
  · intro i j hij hj
    by_cases hjn : j < new
    · exact (h.cover i j hij hjn).mono (by omega) (fun _ _ _ _ => rfl) (by omega) hjn
        (fun p hp => by rw [hheap]; exact Multiset.mem_add.2 (.inl hp))
        (fun k hk => (hres k).2 (.inl hk))
    · have hj' : j = new := by omega
      subst hj'
      cases ho : out i with
      | none => exact .inr (.inl ((hres _).2 (.inr ⟨i, hij, ho, (hkey i hij).symm⟩)))
      | some p =>
        obtain ⟨hl, hr⟩ := hout i hij p ho
        refine .inl ⟨p, ?_, hl, hr⟩
        rw [hheap]
        exact Multiset.mem_add.2 (.inr (Multiset.mem_coe.2
          (List.mem_filterMap.2 ⟨i, List.mem_range.2 hij, ho⟩)))

theorem map_range_getElem! (a : Array Nat) :
    (List.range a.size).map (fun p => a[p]!) = a.toList := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
  exact getElem!_pos _ _ (by simpa using h1)

open Classical in
/-- The level of a pair at installation of `new`: `0` for an LCM group
representative, `1` for another considered index, `2 + (new - i)` for an
index retired earlier; earlier pairs keep their level. -/
def level (lev : ℕ → ℕ → ℕ) (new : ℕ) (act : List ℕ) (rep : ℕ → Prop) (a b : ℕ) : ℕ :=
  if b = new then (if a ∈ act then (if rep a then 0 else 1) else 2 + (new - a)) else lev a b

/-- Gebauer–Möller installation extends the coverage invariant. -/
theorem install_inv_gm {n : ℕ} {m : MonomialOrder (Fin n)} {lm : ℕ → Fin n →₀ ℕ}
    {lev : ℕ → ℕ → ℕ} {context : Context} {limits : Limits} {Q Q' : PairQueue}
    {basis : Array BasisElement} {new : ℕ} {s s' : Workspace}
    (h : Inv m lm lev new Q) (hT : s.table.arity = n)
    (hlm : ∀ i ≤ new, mono s.table n (lead basis i) = lm i)
    (hgm : limits.gebauerMoller = true) (hsize : (considered Q new).size ≤ 2 ^ 32)
    (hrun : (install context limits Q basis new).run.run s = (.ok Q', s')) :
    ∃ lev', (∀ i j, j < new → lev' i j = lev i j) ∧ Inv m lm lev' (new + 1) Q' := by
  classical
  have hf : Q.frontier ≤ new := h.frontier
  have hsorted : (considered Q new).toList.Pairwise (· < ·) := by
    rw [considered_toList, List.pairwise_append]
    refine ⟨h.sorted, List.pairwise_lt_range', fun a ha b hb => ?_⟩
    have := h.below a (Array.mem_toList_iff.1 ha)
    have := (List.mem_range'_1.1 hb).1
    omega
  have hlt : ∀ i ∈ (considered Q new).toList, i < new := by
    intro i hi
    rcases mem_considered.1 hi with hi | hi
    · have := h.below i hi; omega
    · exact hi.2
  have hasz : (considered Q new).size ≤ new := by
    simpa using length_le_of_sorted hsorted hlt
  obtain ⟨gfr, gact, gres, gheap, gwf, gord, -, -⟩ := install_gm hgm hf hsize hrun
  -- abbreviations
  generalize hact : considered Q new = act at gact gres gheap hsorted hlt hasz
  have hmem : ∀ i, i ∈ act.toList ↔ i ∈ Q.active ∨ (Q.frontier ≤ i ∧ i < new) := by
    intro i; rw [← hact]; exact mem_considered
  generalize hF : input s.table basis Q new = F at gact gres gheap
  have hFsz : F.leads.size = act.size := by rw [← hF, ← hact]; simp [input]
  have hFl : ∀ p < act.size, F.leads[p]! = lead basis act[p]! := by
    intro p hp
    rw [← hF, ← hact]
    rw [← hact] at hp
    simp only [input]
    rw [getElem!_pos ((considered Q new).map (lead basis)) _ (by simpa using hp), Array.getElem_map,
      getElem!_pos (considered Q new) _ hp]
  have hFn : F.new = lead basis new := by rw [← hF]; rfl
  have hFar : F.arity = n := by rw [← hF]; exact hT
  have hrow : ∀ id, monoOfArray n (row F.arena F.width F.arity id) = mono s.table n id := by
    intro id; rw [← hF]; exact monoOfArray_row hT id
  have hget : ∀ p < act.size, act[p]! ∈ act.toList := by
    intro p hp; rw [getElem!_pos act _ hp]; exact Array.getElem_mem_toList hp
  have hlead : ∀ p < act.size, monoOfArray n (F.lead p) = lm act[p]! := by
    intro p hp
    rw [Input.lead, hrow, hFl p hp, hlm _ (hlt _ (hget p hp)).le]
  have hnew : monoOfArray n F.newLead = lm new := by rw [Input.newLead, hrow, hFn, hlm _ le_rfl]
  have hlcm : ∀ p < act.size, monoOfArray n (F.lcm p) = lm act[p]! ⊔ lm new := by
    intro p hp
    have : F.lcm p = lcmVec n (F.lead p) F.newLead := by rw [Input.lcm, hFar]
    rw [this, monoOfArray_lcmVec, hlead p hp, hnew]
  have hsl : ∀ p, (F.lead p).size = n := fun p => (F.size_lead p).trans hFar
  have hsc : ∀ p, (F.lcm p).size = n := fun p => (F.size_lcm p).trans hFar
  have hsn : F.newLead.size = n := F.size_newLead.trans hFar
  have hnd : act.toList.Nodup := hsorted.imp (fun h => Nat.ne_of_lt h)
  have hinj : ∀ p < act.size, ∀ q < act.size, act[p]! = act[q]! → p = q := by
    intro p hp q hq he
    rw [getElem!_pos act _ hp, getElem!_pos act _ hq] at he
    have := (List.Nodup.getElem_inj_iff hnd (i := p) (j := q) (hi := by simpa using hp)
      (hj := by simpa using hq)).1 (by simpa using he)
    exact this
  have hpos : ∀ i ∈ act.toList, ∃ p < act.size, act[p]! = i := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 hi
    exact ⟨p, by simpa using hp, by rw [getElem!_pos act _ (by simpa using hp)]; simp⟩
  have hrep : ∀ j < F.firsts.length, F.rep (orderLess context.order) j < act.size := by
    intro j hj; rw [← hFsz]; exact (F.rep_spec _ hj).1
  -- the levels
  let isRep : ℕ → Prop := fun i => ∃ j < F.firsts.length, act[F.rep (orderLess context.order) j]! = i
  let lev' := level lev new act.toList isRep
  have hold : ∀ a b, b ≠ new → lev' a b = lev a b := fun a b hb => by
    simp only [lev', level, hb, ↓reduceIte]
  have hμ : ∀ a b, a < new → b < new →
      lev' (min a b) (max a b) = lev (min a b) (max a b) :=
    fun a b ha hb => hold _ _ (by omega)
  have hlevNew : ∀ i < new, lev' (min i new) (max i new) = lev' i new := fun i hi => by
    rw [Nat.min_eq_left hi.le, Nat.max_eq_right hi.le]
  have hlevAct : ∀ i ∈ act.toList, lev' i new ≤ 1 := fun i hi => by
    simp only [lev', level, hi, ↓reduceIte]; split <;> omega
  have hlevOut : ∀ i ∉ act.toList, lev' i new = 2 + (new - i) := fun i hi => by
    simp only [lev', level, hi, ↓reduceIte]
  have hkey : ∀ i < new, key i new = (i, new) := fun i hi => by
    simp [key, Nat.min_eq_left hi.le, Nat.max_eq_right hi.le]
  obtain ⟨pushed, hheap, hpu, hcov⟩ := gheap
  have hold_heap : ∀ p ∈ toMultiset Q.heap, p ∈ toMultiset Q'.heap :=
    fun p hp => by rw [hheap]; exact Multiset.mem_add.2 (.inl hp)
  have hold_res : ∀ k ∈ Q.resolved, k ∈ Q'.resolved := fun k hk => (gres k).2 (.inl hk)
  -- the new active indices
  have hsub : List.Sublist (((List.range act.size).filter fun p => !F.divided p).map
      (fun p => act[p]!)) act.toList := by
    rw [← map_range_getElem! act]
    exact List.filter_sublist.map _
  refine ⟨lev', fun i j hj => hold i j (by omega), gwf h.wf, gord h.ordered, ?_, ?_,
    by rw [gfr], ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hheap] at hp
    rcases Multiset.mem_add.1 hp with hp | hp
    · have := h.heap p hp; omega
    · obtain ⟨j, hj, -, hl, hr, -⟩ := hpu p (Multiset.mem_coe.1 hp)
      have := hlt _ (hget _ (hrep j hj))
      omega
  · intro k hk
    rcases (gres k).1 hk with hk | ⟨p, hp, -, rfl⟩
    · have := h.resolved k hk; omega
    · have := hlt _ (hget p hp)
      rw [hkey _ this]; exact ⟨this, by omega⟩
  · rw [gact, List.pairwise_append]
    refine ⟨hsorted.sublist hsub, by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact hlt a (hsub.subset ha)
  · intro i hi
    rw [gfr]
    rw [← Array.mem_toList_iff, gact, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · have := hlt i (hsub.subset hi); omega
    · omega
  · intro i hi hna
    rw [gfr] at hi ⊢
    rw [← Array.mem_toList_iff, gact, List.mem_append, List.mem_singleton] at hna
    have hin : i ≠ new := fun he => hna (.inr he)
    by_cases ha : i ∈ act.toList
    · obtain ⟨p, hp, rfl⟩ := hpos i ha
      have hd : F.divided p = true := by
        by_contra hd
        exact hna (.inl (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨List.mem_range.2 hp,
          by simpa using hd⟩, rfl⟩))
      refine ⟨new, by omega, by omega, ?_⟩
      have := (F.divided_iff p).1 hd
      rw [monoOfArray_le hsn, hnew, hlead p hp] at this
      exact this
    · have hif : i < Q.frontier := by
        by_contra hc; exact ha ((hmem i).2 (.inr ⟨by omega, by omega⟩))
      have hia : i ∉ Q.active := fun hc => ha ((hmem i).2 (.inl hc))
      obtain ⟨k, hik, hk, hle⟩ := h.retire i hif hia
      exact ⟨k, hik, by omega, hle⟩
  · intro i j hij hj
    by_cases hjn : j < new
    · exact (h.cover i j hij hjn).mono (by omega) hμ (by omega) hjn hold_heap hold_res
    have hj' : j = new := by omega
    subst j
    by_cases ha : i ∈ act.toList
    · obtain ⟨p, hp, rfl⟩ := hpos i ha
      have hp' : p < F.leads.size := by rw [hFsz]; exact hp
      rcases F.cover (orderLess context.order) hp' with hP | ⟨jj, hjj, hr, -, hfl⟩ |
          ⟨jj, q, hjj, hr, -, -, hq, hne, hdiv⟩ | ⟨jj, hjj, hr, -, hl⟩
      · exact .inr (.inl ((gres _).2 (.inr ⟨p, hp, hP, (hkey _ hij).symm⟩)))
      · obtain ⟨x, hx, hl, hr'⟩ := hcov jj hjj hfl
        refine .inl ⟨x, ?_, by rw [hl, hr], hr'⟩
        rw [hheap]; exact Multiset.mem_add.2 (.inr (Multiset.mem_coe.2 hx))
      · -- dominated by a properly dividing LCM
        have hq' : q < act.size := by rw [← hFsz]; exact hq
        obtain ⟨hm1, hm2⟩ := F.middle hdiv
        rw [monoOfArray_le (hsl q), hlead q hq', hlcm p hp] at hm1
        have hlv : lcmVec F.arity (F.lead p) (F.lead q) = lcmVec n (F.lead p) (F.lead q) := by
          rw [hFar]
        rw [hlv, monoOfArray_le (n := n) (x := lcmVec n (F.lead p) (F.lead q)) (by simp [lcmVec]), monoOfArray_lcmVec, hlead p hp, hlead q hq', hlcm p hp] at hm2
        rw [monoOfArray_le (hsc q), hlcm q hq', hlcm p hp] at hdiv
        have hne' : lm act[q]! ⊔ lm new ≠ lm act[p]! ⊔ lm new := by
          rw [← hlcm q hq', ← hlcm p hp]
          exact fun he => hne (monoOfArray_inj (hsc q) (hsc p) he)
        have hkq := hlt _ (hget q hq')
        refine .inr (.inr ⟨act[q]!, by omega, hm1, measure_lt_max hm2 (by omega),
          measure_lt_lcm (lt_of_le_of_ne hdiv hne')⟩)
      · -- another member of an equal-LCM group
        set r := F.rep (orderLess context.order) jj
        have hrr := hrep jj hjj
        have hkr := hlt _ (hget r hrr)
        have hle : lm act[r]! ≤ lm act[p]! ⊔ lm new := by
          have := F.lead_dvd_lcm r
          rw [monoOfArray_le (hsl r), hlead r hrr, hl, hlcm p hp] at this
          exact this
        have hlcmeq : lm act[r]! ⊔ lm new = lm act[p]! ⊔ lm new := by
          rw [← hlcm r hrr, ← hlcm p hp, hl]
        have hrep0 : isRep act[r]! := ⟨jj, hjj, rfl⟩
        have hrep1 : ¬ isRep act[p]! := by
          rintro ⟨j', hj', he⟩
          have := hinj _ (hrep j' hj') p hp he
          have hc : F.lcm (F.rep (orderLess context.order) j') = F.lcm r := by rw [this, hl]
          exact hr ((rep_congr F _ hj' hjj hc).symm.trans this)
        have hl0 : lev' act[r]! new = 0 := by
          simp only [lev', level, hget r hrr, ↓reduceIte, hrep0]
        have hl1 : lev' act[p]! new = 1 := by
          simp only [lev', level, ha, ↓reduceIte, hrep1]
        refine .inr (.inr ⟨act[r]!, by omega, hle,
          measure_lt_max (sup_le le_sup_left hle) (by omega),
          measure_lt_lev hlcmeq.le (by omega) ?_⟩)
        rw [hlevNew _ hkr, hlevNew _ hij, hl0, hl1]; omega
    · -- an index retired earlier
      have hif : i < Q.frontier := by
        by_contra hc; exact ha ((hmem i).2 (.inr ⟨by omega, hij⟩))
      have hia : i ∉ Q.active := fun hc => ha ((hmem i).2 (.inl hc))
      obtain ⟨k, hik, hk, hle⟩ := h.retire i hif hia
      have hkn : k < new := by omega
      refine .inr (.inr ⟨k, by omega, hle.trans le_sup_left,
        measure_lt_max ((sup_le le_rfl hle).trans le_sup_left) (by omega),
        measure_lt_lev (sup_le_sup_right hle _) (by omega) ?_⟩)
      rw [hlevNew _ hkn, hlevNew _ hij, hlevOut i ha]
      by_cases hka : k ∈ act.toList
      · have := hlevAct k hka; omega
      · rw [hlevOut k hka]; omega

/-- **Installation preserves coverage.** Installing basis entry `new` from a
queue covering the first `new` entries yields a queue covering the first
`new + 1`, with the levels of all earlier pairs unchanged, under either setting
of `gebauerMoller`. The leading monomials `lm` are the exponent vectors of the
basis leading identifiers in the installation table. Under Gebauer–Möller the
considered indices (at most `new` of them, `Inv.considered_size`) must number at
most `2^32`, the range of the plan's packed positions. The order `m` is arbitrary: the measure only uses
monotonicity of the term order under divisibility. -/
theorem install_inv {n : ℕ} {m : MonomialOrder (Fin n)} {lm : ℕ → Fin n →₀ ℕ}
    {lev : ℕ → ℕ → ℕ} {context : Context} {limits : Limits} {Q Q' : PairQueue}
    {basis : Array BasisElement} {new : ℕ} {s s' : Workspace}
    (h : Inv m lm lev new Q) (hT : s.table.arity = n)
    (hlm : ∀ i ≤ new, mono s.table n (lead basis i) = lm i)
    (hsize : limits.gebauerMoller = true → (considered Q new).size ≤ 2 ^ 32)
    (hrun : (install context limits Q basis new).run.run s = (.ok Q', s')) :
    ∃ lev', (∀ i j, j < new → lev' i j = lev i j) ∧ Inv m lm lev' (new + 1) Q' := by
  cases hgm : limits.gebauerMoller
  · exact ⟨lev, fun _ _ _ => rfl, install_inv_buchberger h (.inl hgm) hrun⟩
  · exact install_inv_gm h hT hlm hgm (hsize hgm) hrun

end HexGroebnerTheory.Refines.Coverage

end

/-- info: 'HexGroebnerTheory.Refines.Coverage.install_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Coverage.install_inv
