/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Signature.Inv
import all HexGroebner.Signature.Basic
import all HexGroebner.Signature.Pairs
import all HexGroebner.Signature.F4

@[expose] public section

/-! Classification of the rows of a round (`PLAN-refines-signature.md` §2.4,
D3).

`Signature.F4.classify` reads the pivots of ordered elimination. Every
non-duplicate row without a pivot inserts its signature into the syzygy sets
(`Valid.addSyzygy`: an inserted genuine syzygy signature keeps `Valid`), and
every non-duplicate row whose pivot was decoded yields a new element with the
row's signature (`classify_spec`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Signature HexGroebnerTheory.Signature Solve Queue
open scoped Solve

variable {context : Context} {r : ℕ} {T : MonomialTable} {f : Fin r → Poly context}
  {lab : ℕ → Label (order context) f} {limits : Limits} {state state' : State} {s s' : Workspace}

/-- `State.addSyzygy` changes only the syzygy sets and keeps the arena and scratch. -/
theorem addSyzygy_frame' {index : ℕ} {q : ByteArray}
    (h : (state.addSyzygy context limits index q).run.run s = (.ok state', s')) :
    s'.table = s.table ∧ s'.support = s.support := by
  unfold Hex.Groebner.Signature.State.addSyzygy at h
  rcases hs : state.syzygies[index]? with _ | set
  · rw [hs] at h
    simp only [throw_ok] at h
  · rw [hs] at h
    simp only at h
    split at h
    · simp only [bind_ok, throw_ok, false_and, exists_false] at h
    · split at h
      · obtain ⟨_, s₁, hsp, h⟩ := bind_ok.1 h
        obtain ⟨-, rfl⟩ := spend_ok.1 hsp
        split at h
        · simp only [pure_ok] at h
          obtain ⟨-, rfl⟩ := h
          exact ⟨rfl, rfl⟩
        · obtain ⟨_, s₂, ha, h⟩ := bind_ok.1 h
          obtain ⟨_, s₃, hb, h⟩ := bind_ok.1 h
          rw [pure_ok] at h
          obtain ⟨-, rfl⟩ := h
          have ha' := Normalize.allocate_ok ha
          simp only [Hex.Groebner.Signature.State.bump, modify_ok] at hb
          subst hb
          exact ⟨ha'.1, ha'.2⟩
      · simp only [throw_ok] at h

/-- `Valid` with the syzygy sets replaced by sound ones of the same number. -/
theorem Valid.withSyzygies (hv : Valid context T f lab state) {sets : Array Syzygies}
    (hsize : sets.size = r)
    (hsets : ∀ j < r, sets[j]!.valid context.variables = true ∧
      ∀ e < sets[j]!.size, ∃ t : Term (order context) f, t.index.val = j ∧
        (∀ v : Fin context.variables, t.schreyer v = sets[j]!.member context.variables e v) ∧
        Syzygy (order context) f t) :
    Valid context T f lab { state with syzygies := sets } where
  aligned := ⟨hv.aligned.1, hv.aligned.2, hv.aligned.3, hv.aligned.4, hv.aligned.5,
    hv.aligned.6, hv.aligned.7⟩
  leading := hv.leading
  members := hv.members
  genLead := hv.genLead
  genNonzero := hv.genNonzero
  canonical := hv.canonical
  poly := hv.poly
  exact := hv.exact
  sig := hv.sig
  packed := hv.packed
  rank := hv.rank
  syzygySize := hsize
  syzygy := hsets
  pending := hv.pending
  interned := hv.interned
  terms := hv.terms

/-- `Valid` with the pending signatures replaced by aligned ones. -/
theorem Valid.withPending (hv : Valid context T f lab state)
    {pending : Std.TreeMap Nat Hex.Groebner.Signature.Pending}
    (hp : ∀ d, (pending.getD d {}).index.size % 4 = 0 ∧
      (pending.getD d {}).exps.size = 4 * context.variables * (pending.getD d {}).packed)
    (hi : ∀ d, ∀ a ∈ (pending.getD d {}).sigs, a.schreyer < T.count)
    (hb : ∀ d, (∀ k < (pending.getD d {}).packed, ∃ t : Term (order context) f,
        Native.read (pending.getD d {}).index 4 (4 * k) = t.index.val ∧
        ∀ v : Fin context.variables, vecAt context.variables (pending.getD d {}).exps k v =
          t.schreyer v) ∧
      ∀ a ∈ (pending.getD d {}).sigs, ∃ t : Term (order context) f, Represents T a t) :
    Valid context T f lab { state with pending } where
  aligned := ⟨hv.aligned.1, hv.aligned.2, hv.aligned.3, hv.aligned.4, hv.aligned.5,
    hv.aligned.6, hv.aligned.7⟩
  leading := hv.leading
  members := hv.members
  genLead := hv.genLead
  genNonzero := hv.genNonzero
  canonical := hv.canonical
  poly := hv.poly
  exact := hv.exact
  sig := hv.sig
  packed := hv.packed
  rank := hv.rank
  syzygySize := hv.syzygySize
  syzygy := hv.syzygy
  pending := hp
  interned := hi
  terms := hb

/-- **Inserting a syzygy signature.** Inserting the query of the Schreyer
monomial of a syzygy signature `t` into the set of its index keeps `Valid`. -/
theorem Valid.addSyzygy (hv : Valid context T f lab state) {q : ByteArray}
    {t : Term (order context) f} (hq : ∀ v : Fin context.variables, queryVec q 0 v = t.schreyer v)
    (hsyz : Syzygy (order context) f t)
    (h : (state.addSyzygy context limits t.index.val q).run.run s = (.ok state', s')) :
    Valid context T f lab state' ∧ state' = { state with syzygies := state'.syzygies } := by
  obtain ⟨-, set, set', inserted, work, hset, hval, hqs, hins, rfl⟩ := State.addSyzygy_spec h
  cases inserted
  · exact ⟨hv, rfl⟩
  · simp only [ite_true]
    refine ⟨hv.withSyzygies (by simp [hv.syzygySize]) fun j hj => ?_, by simp⟩
    have hjs : j < state.syzygies.size := hv.syzygySize ▸ hj
    have hts : t.index.val < state.syzygies.size := hv.syzygySize ▸ t.index.isLt
    by_cases hji : t.index.val = j
    · subst hji
      have hget : state.syzygies[t.index.val]! = set := by
        rw [getElem!_pos state.syzygies _ hts]
        rw [Array.getElem?_eq_getElem hts] at hset
        exact Option.some.inj hset
      rw [Array.getElem!_set!_self _ _ _ hts]
      obtain ⟨hv', -, -, hmem, -, -⟩ := Syzygies.insert_spec hval hins
      refine ⟨hv', fun e he => ?_⟩
      rcases hmem e he with ⟨e', he', heq⟩ | heq
      · obtain ⟨u, hu, hus, hsu⟩ := (hv.syzygy _ hj).2 e' (hget ▸ he')
        refine ⟨u, hu, fun v => ?_, hsu⟩
        rw [hus v, heq v v.isLt, hget]
      · exact ⟨t, rfl, fun v => by rw [heq v v.isLt, hq v], hsyz⟩
    · rw [Array.getElem!_set!_ne _ _ _ _ hji]
      exact hv.syzygy j hj

/-- Strictly increasing first components: an earlier position holds a smaller one. -/
private theorem sorted_lt {pivots : Array (ℕ × ℕ × Option Hex.Groebner.Polynomial)}
    (hsort : (pivots.toList.map (·.1)).Pairwise (· < ·)) {i j : ℕ} (hij : i < j)
    (hj : j < pivots.size) : pivots[i]!.1 < pivots[j]!.1 := by
  have := List.pairwise_iff_getElem.1 hsort i j (by simp; omega) (by simpa using hj) hij
  simpa [getElem!_pos pivots i (by omega), getElem!_pos pivots j hj] using this

/-- `classify` reads only the signatures and duplicate flags of the rows. -/
private theorem classify_labels (context : Context) (limits : Limits) (state : State) (rows : Array Row)
    (pivots : Array (Nat × Nat × Option Hex.Groebner.Polynomial)) :
    Signature.F4.classify context limits state (rows.map fun r => { r with polynomial := {} }) pivots =
      Signature.F4.classify context limits state rows pivots := by
  have h : ∀ k : Nat, (rows.map fun r => { r with polynomial := {} })[k]! =
      ({ (rows[k]! : Row) with polynomial := {} } : Row) := by
    intro k
    by_cases hk : k < rows.size
    · rw [getElem!_pos _ k (by simpa using hk), getElem!_pos rows k hk, Array.getElem_map]
    · rw [getElem!_neg _ k (by simpa using hk), getElem!_neg rows k hk]
      rfl
  unfold Signature.F4.classify
  simp only [Array.size_map, h]

/-- The labelled outcome of a non-duplicate row without a pivot: its stored
signature represents a syzygy signature. -/
private theorem classify_spec (hT : TableValid s.table context.variables)
    (hv : Valid context s.table f lab state) {rows : Array Row}
    {pivots : Array (Nat × Nat × Option Hex.Groebner.Polynomial)}
    {fresh : Array (Hex.Groebner.Polynomial × Sig)}
    (hsort : (pivots.toList.map (·.1)).Pairwise (· < ·))
    (hzero : ∀ k < rows.size, rows[k]!.duplicate = false → (∀ x ∈ pivots, x.1 ≠ k) →
      ∃ t : Term (order context) f, Represents s.table rows[k]!.sig t ∧ Syzygy (order context) f t)
    (h : (Signature.F4.classify context limits state rows pivots).run.run s =
      (.ok (fresh, state'), s')) :
    s'.table = s.table ∧ s'.support = s.support ∧ Valid context s.table f lab state' ∧
      state' = { state with syzygies := state'.syzygies } ∧
      (∀ x ∈ fresh, ∃ e ∈ pivots, e.1 < rows.size ∧ rows[e.1]!.duplicate = false ∧
        e.2.2 = some x.1 ∧ x.2 = rows[e.1]!.sig) ∧
      (∀ e ∈ pivots, e.1 < rows.size → rows[e.1]!.duplicate = false → ∀ p, e.2.2 = some p →
        (p, rows[e.1]!.sig) ∈ fresh) := by
  unfold Signature.F4.classify at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, bind_ok, pure_ok] at h
  obtain ⟨_, s₁, hsp, b, s₃, hloop, hres, rfl⟩ := h
  simp only [Prod.mk.injEq] at hres
  obtain ⟨rfl, rfl⟩ := hres
  obtain ⟨-, hs₁⟩ := spend_ok.1 hsp
  have hlt := fun {i j : ℕ} (hij : i < j) (hj : j < pivots.size) => sorted_lt hsort hij hj
  -- every pivot is the entry of some position
  have hpos : ∀ e ∈ pivots, ∃ i < pivots.size, pivots[i]! = e := fun e he => by
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 he
    exact ⟨i, hi, getElem!_pos pivots i hi⟩
  have inv := forIn_inv (fun pref b w =>
      w.table = s.table ∧ w.support = s.support ∧ Valid context s.table f lab b.1 ∧
      b.1 = { state with syzygies := b.1.syzygies } ∧
      (∀ x ∈ b.2.1, ∃ e ∈ pivots, e.1 < rows.size ∧ rows[e.1]!.duplicate = false ∧
        e.2.2 = some x.1 ∧ x.2 = rows[e.1]!.sig) ∧
      (∀ e ∈ pivots, e.1 < pref.length → rows[e.1]!.duplicate = false → ∀ p, e.2.2 = some p →
        (p, rows[e.1]!.sig) ∈ b.2.1) ∧
      b.2.2 ≤ pivots.size ∧ (∀ i < b.2.2, pivots[i]!.1 < pref.length) ∧
      (∀ i, b.2.2 ≤ i → i < pivots.size → pref.length ≤ pivots[i]!.1)) ?_ (init := (state, #[], 0))
    (hrun := hloop)
    (h0 := ⟨by rw [hs₁], by rw [hs₁], hv, rfl, by simp, fun e _ h => absurd h (by simp),
      Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ _ => Nat.zero_le _⟩)
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := inv
    simp only [List.length_range'] at h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  rintro pref x suff hxs ⟨st, fr, nx⟩ w res w' ⟨hw1, hw2, hw3, hw4, hw5, hw6, hn1, hn2, hn3⟩ hbody
  obtain ⟨rfl, hxlt⟩ := range_split hxs
  have hlen : (pref ++ [pref.length]).length = pref.length + 1 := by simp
  dsimp only at hbody hw3 hw4 hw5 hw6 hn1 hn2 hn3
  -- the cursor: whether row `pref.length` has the pivot at `nx`
  by_cases hhit : nx < pivots.size ∧ pivots[nx]!.1 = pref.length
  · have hhit' : (decide (nx < pivots.size) && pivots[nx]!.1 == pref.length) = true := by
      simp only [hhit.1, decide_true, Bool.true_and, beq_iff_eq]; exact hhit.2
    simp only [hhit', ↓reduceIte] at hbody
    -- the cursor advances past exactly the pivot of this row
    have hc1 : nx + 1 ≤ pivots.size := hhit.1
    have hc2 : ∀ i < nx + 1, pivots[i]!.1 < (pref ++ [pref.length]).length := fun i hi => by
      rw [hlen]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Nat.lt_succ_of_lt (hn2 i hi)
      · omega
    have hc3 : ∀ i, nx + 1 ≤ i → i < pivots.size → (pref ++ [pref.length]).length ≤ pivots[i]!.1 :=
      fun i hi hs => by rw [hlen]; have := hlt (show nx < i by omega) hs; omega
    -- a pivot of this row is the one at the cursor
    have huniq : ∀ e ∈ pivots, e.1 = pref.length → e = pivots[nx]! := fun e he he1 => by
      obtain ⟨i, hi, rfl⟩ := hpos e he
      rcases Nat.lt_trichotomy i nx with h | rfl | h
      · have := hn2 i h; omega
      · rfl
      · have := hlt h hi; omega
    have hnx : pivots[nx]! ∈ pivots := by
      rw [getElem!_pos pivots nx hhit.1]; exact Array.getElem_mem _
    split at hbody
    · rename_i hdup
      rw [pure_ok] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      refine ⟨hw1, hw2, hw3, hw4, hw5, fun e he hlt' hd p hp => ?_, hc1, hc2, hc3⟩
      rw [hlen] at hlt'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with hlt' | heq
      · exact hw6 e he hlt' hd p hp
      · rw [heq, hdup] at hd; exact absurd hd (by simp)
    rename_i hdup
    simp only [Bool.not_eq_true] at hdup
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
    split at hbody
    · rename_i p hp
      rw [pure_ok] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      refine ⟨hw1, hw2, hw3, hw4, fun y hy => ?_, fun e' he' hlt' hd p' hp' => ?_, hc1, hc2, hc3⟩
      · rcases Array.mem_push.mp hy with hy | rfl
        · exact hw5 y hy
        · exact ⟨pivots[nx]!, hnx, hhit.2 ▸ hxlt, hhit.2 ▸ hdup, hp, by rw [hhit.2]⟩
      · rw [hlen] at hlt'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with hlt' | heq
        · exact Array.mem_push_of_mem _ (hw6 e' he' hlt' hd p' hp')
        · rw [huniq e' he' heq] at hp'
          rw [hp] at hp'
          obtain rfl := Option.some.inj hp'
          rw [heq]; exact Array.mem_push_self
    · rename_i hp
      rw [pure_ok] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      refine ⟨hw1, hw2, hw3, hw4, hw5, fun e' he' hlt' hd p' hp' => ?_, hc1, hc2, hc3⟩
      rw [hlen] at hlt'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with hlt' | heq
      · exact hw6 e' he' hlt' hd p' hp'
      · rw [huniq e' he' heq] at hp'
        exact absurd hp' (hp p')
  · have hhit' : (decide (nx < pivots.size) && pivots[nx]!.1 == pref.length) = false := by
      by_cases h1 : nx < pivots.size
      · have h2 : ¬ pivots[nx]!.1 = pref.length := fun h2 => hhit ⟨h1, h2⟩
        simp only [h1, decide_true, Bool.true_and, beq_eq_false_iff_ne, ne_eq]; exact h2
      · simp [h1]
    simp only [hhit', Bool.false_eq_true, ↓reduceIte] at hbody
    -- no pivot belongs to this row, and the cursor stays
    have hc3 : ∀ i, nx ≤ i → i < pivots.size → (pref ++ [pref.length]).length ≤ pivots[i]!.1 :=
      fun i hi hs => by
        rw [hlen]
        rcases Nat.lt_or_ge nx i with h | h
        · have h0 := hn3 nx (Nat.le_refl _) (by omega)
          have := hlt h hs
          omega
        · obtain rfl : i = nx := by omega
          have h0 := hn3 i (Nat.le_refl _) hs
          have h2 : ¬ pivots[i]!.1 = pref.length := fun h2 => hhit ⟨hs, h2⟩
          omega
    have hc2 : ∀ i < nx, pivots[i]!.1 < (pref ++ [pref.length]).length :=
      fun i hi => by rw [hlen]; exact Nat.lt_succ_of_lt (hn2 i hi)
    have hno : ∀ e ∈ pivots, e.1 ≠ pref.length := fun e he heq => by
      obtain ⟨i, hi, rfl⟩ := hpos e he
      rcases Nat.lt_or_ge i nx with h | h
      · have := hn2 i h; omega
      · have := hc3 i h hi; rw [hlen] at this; omega
    split at hbody
    · rename_i hdup
      rw [pure_ok] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      refine ⟨hw1, hw2, hw3, hw4, hw5, fun e he hlt' hd p hp => ?_, hn1, hc2, hc3⟩
      rw [hlen] at hlt'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with hlt' | heq
      · exact hw6 e he hlt' hd p hp
      · exact absurd heq (hno e he)
    rename_i hdup
    simp only [Bool.not_eq_true] at hdup
    simp only [Bool.not_false, ↓reduceIte] at hbody
    obtain ⟨t, ht, hsyz⟩ := hzero pref.length hxlt hdup hno
    obtain ⟨_, w₁, hb, h⟩ := bind_ok.1 hbody
    simp only [Signature.F4.bump, modify_ok] at hb
    subst hb
    obtain ⟨_, w₂, hg, h⟩ := bind_ok.1 h
    obtain ⟨rfl, rfl⟩ := get_ok.1 hg
    obtain ⟨q, w₃, hq, h⟩ := bind_ok.1 h
    obtain ⟨rfl, hqo⟩ := query_spec hq
    obtain ⟨st', w₄, hadd, h⟩ := bind_ok.1 h
    rw [pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    have hidx : rows[pref.length]!.sig.index = t.index.val := ht.1.symm
    rw [hidx] at hadd
    have hqv : ∀ v : Fin context.variables, queryVec q 0 v = t.schreyer v := fun v => by
      rw [QueryOf.vec hqo (by rw [hw1, hT.arity]; exact v.isLt)]
      simp only [List.map, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [ht.2, hw1, ← mono_apply]
    obtain ⟨hv', hst'⟩ := hw3.addSyzygy hqv hsyz hadd
    obtain ⟨hf1, hf2⟩ := addSyzygy_frame' hadd
    refine ⟨hf1.trans hw1, hf2.trans hw2, hv', ?_, hw5, fun e he hlt' hd p hp => ?_, hn1, hc2, hc3⟩
    · rw [hst', hw4]
    · rw [hlen] at hlt'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with hlt' | heq
      · exact hw6 e he hlt' hd p hp
      · exact absurd heq (hno e he)

end HexGroebnerTheory.Refines.Signature
