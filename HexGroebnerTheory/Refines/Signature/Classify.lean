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

/-- `Valid` with the pending signatures replaced by aligned ones. -/
theorem Valid.withPending (hv : Valid context T f lab state)
    {pending : Std.TreeMap Nat Hex.Groebner.Signature.Pending}
    (hp : ∀ d, (pending.getD d {}).index.size % 4 = 0 ∧
      (pending.getD d {}).exps.size = 4 * context.variables * (pending.getD d {}).packed)
    (hi : ∀ d, ∀ a ∈ (pending.getD d {}).sigs, a.schreyer < T.count) :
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

/-- Writing the entries of `l`, keyed by distinct positions, into `a`: each
entry's position holds it, and every other position is unchanged. -/
private theorem foldl_set {β : Type} (l : List (ℕ × β)) (hl : (l.map (·.1)).Nodup) (a : Array (Option β)) :
    (∀ e ∈ l, e.1 < a.size → (l.foldl (fun a e => a.set! e.1 (some e.2)) a)[e.1]! = some e.2) ∧
      (∀ k, (∀ e ∈ l, e.1 ≠ k) → (l.foldl (fun a e => a.set! e.1 (some e.2)) a)[k]! = a[k]!) ∧
      (l.foldl (fun a e => a.set! e.1 (some e.2)) a).size = a.size := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hl
    obtain ⟨h1, h2, h3⟩ := ih hl.2 (a.set! x.1 (some x.2))
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨⟨fun hx => ?_, fun e he hlt => h1 e he (by simpa using hlt)⟩, fun k hk => ?_, by simpa using h3⟩
    · rw [h2 x.1 fun e he hex => hl.1 e he hex]
      exact Array.getElem!_set!_self _ _ _ hx
    · rw [h2 k hk.2, Array.getElem!_set!_ne _ _ _ _ hk.1]
    -- the size is preserved by `set!`

private theorem getElem!_replicate_none {β : Type} (n k : ℕ) :
    (Array.replicate n (none : Option β))[k]! = none := by
  rw [getElem!_def, Array.getElem?_replicate]; split <;> simp_all <;> rfl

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
  obtain ⟨_, s₁, hsp, at_, s₂, hat, b, s₃, hloop, hres, rfl⟩ := h
  simp only [Prod.mk.injEq] at hres
  obtain ⟨rfl, rfl⟩ := hres
  obtain ⟨-, hs₁⟩ := spend_ok.1 hsp
  simp only [Array.forIn_pure_yield_eq_foldl] at hat
  rw [pure_ok] at hat
  obtain ⟨rfl, rfl⟩ := hat
  have hnd : (pivots.toList.map (·.1)).Nodup := hsort.imp (fun h => Nat.ne_of_lt h)
  have hset := foldl_set (pivots.toList.map fun x => (x.1, x.2)) (by simpa [List.map_map]) (Array.replicate rows.size none)
  simp only [List.foldl_map, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Array.size_replicate] at hset
  generalize hA : pivots.toList.foldl _ _ = A at hset
  rw [Array.foldl_toList] at hA
  rw [hA] at hloop
  obtain ⟨hA1, hA2, hA3⟩ := hset
  have hsome : ∀ k v, A[k]! = some v → ∃ e ∈ pivots, e.1 = k ∧ e.2 = v := by
    intro k v hk
    by_contra hne
    have : A[k]! = (Array.replicate rows.size (none : Option (ℕ × Option Hex.Groebner.Polynomial)))[k]! :=
      hA2 k fun e he hek => hne ⟨e, Array.mem_toList_iff.mp he, hek, by
        have := hA1 e he (by
          by_contra hge
          rw [← hek, getElem!_neg A _ (by omega)] at hk
          exact absurd hk (by simp))
        rw [hek] at this; rw [this] at hk; exact Option.some.inj hk⟩
    rw [hk, getElem!_replicate_none] at this
    exact absurd this (by simp)
  have hat : ∀ e ∈ pivots, e.1 < rows.size → A[e.1]! = some e.2 :=
    fun e he hlt => hA1 e (Array.mem_toList_iff.mpr he) hlt
  have inv := forIn_inv (fun pref (b : State × Array (Hex.Groebner.Polynomial × Sig)) w =>
      w.table = s.table ∧ w.support = s.support ∧ Valid context s.table f lab b.1 ∧
      b.1 = { state with syzygies := b.1.syzygies } ∧
      (∀ x ∈ b.2, ∃ e ∈ pivots, e.1 < rows.size ∧ rows[e.1]!.duplicate = false ∧
        e.2.2 = some x.1 ∧ x.2 = rows[e.1]!.sig) ∧
      (∀ e ∈ pivots, e.1 < pref.length → rows[e.1]!.duplicate = false → ∀ p, e.2.2 = some p →
        (p, rows[e.1]!.sig) ∈ b.2)) ?_ (init := (state, #[])) (hrun := hloop)
    (h0 := ⟨by rw [hs₁], by rw [hs₁], hv, rfl, by simp, fun e _ h => absurd h (by simp)⟩)
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := inv
    simp only [List.length_range'] at h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  rintro pref x suff hxs ⟨st, fr⟩ w res w' ⟨hw1, hw2, hw3, hw4, hw5, hw6⟩ hbody
  obtain ⟨rfl, hxlt⟩ := range_split hxs
  have hlen : (pref ++ [pref.length]).length = pref.length + 1 := by simp
  dsimp only at hbody hw3 hw4 hw5 hw6
  split at hbody
  · rename_i hdup
    rw [pure_ok] at hbody
    obtain ⟨rfl, rfl⟩ := hbody
    refine ⟨hw1, hw2, hw3, hw4, hw5, fun e he hlt hd p hp => ?_⟩
    rw [hlen] at hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
    · exact hw6 e he hlt hd p hp
    · rw [heq, hdup] at hd; exact absurd hd (by simp)
  rename_i hdup
  simp only [Bool.not_eq_true] at hdup
  split at hbody
  · rename_i hnone
    have hno : ∀ e ∈ pivots, e.1 ≠ pref.length := fun e he heq => by
      have := hat e he (heq ▸ hxlt); rw [heq, hnone] at this; exact absurd this (by simp)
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
    refine ⟨hf1.trans hw1, hf2.trans hw2, hv', ?_, hw5, fun e he hlt hd p hp => ?_⟩
    · rw [hst', hw4]
    · rw [hlen] at hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
      · exact hw6 e he hlt hd p hp
      · exact absurd heq (hno e he)
  · rename_i fst p hp
    rw [pure_ok] at hbody
    obtain ⟨rfl, rfl⟩ := hbody
    obtain ⟨e, he, he1, he2⟩ := hsome _ _ hp
    refine ⟨hw1, hw2, hw3, hw4, fun y hy => ?_, fun e' he' hlt hd p' hp' => ?_⟩
    · rcases Array.mem_push.mp hy with hy | rfl
      · exact hw5 y hy
      · exact ⟨e, he, he1 ▸ hxlt, he1 ▸ hdup, by rw [he2], by rw [he1]⟩
    · rw [hlen] at hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
      · exact Array.mem_push_of_mem _ (hw6 e' he' hlt hd p' hp')
      · have h2 : e'.2 = (fst, some p) :=
          Option.some.inj ((hat e' he' (heq ▸ hxlt)).symm.trans (heq ▸ hp))
        have hpp : p' = p := by
          rw [h2] at hp'; exact (Option.some.inj hp').symm
        rw [heq, hpp]; exact Array.mem_push_self
  · rename_i fst hp
    rw [pure_ok] at hbody
    obtain ⟨rfl, rfl⟩ := hbody
    refine ⟨hw1, hw2, hw3, hw4, hw5, fun e' he' hlt hd p' hp' => ?_⟩
    rw [hlen] at hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
    · exact hw6 e' he' hlt hd p' hp'
    · have h2 : e'.2 = (fst, none) :=
        Option.some.inj ((hat e' he' (heq ▸ hxlt)).symm.trans (heq ▸ hp))
      rw [h2] at hp'; exact absurd hp' (by simp)

end HexGroebnerTheory.Refines.Signature
