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
import Std.Data.DTreeMap.Internal.WF.Lemmas

@[expose] public section

/-! Selection of pending signatures (`PLAN-refines-signature.md` §2.4, D1).

`Signature.F4.select` takes the least degree class of the pending signatures,
discards the copies the syzygy criterion rejects, and selects distinct
signatures; the rest of a capped class stays pending, interned. Only soundness
is needed (`select_spec`): every pending copy is still pending afterwards, or
its term is selected, or it is a syzygy signature, by soundness of a positive
syzygy test (`State.isSyzygy_sound`, `State.screen_sound`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Signature HexGroebnerTheory.Signature Solve
open scoped Solve
open Queue

variable {context : Context} {r : ℕ} {f : Fin r → Poly context}
  {lab : ℕ → Label (order context) f}


/-- The least entry of a tree map is an entry. -/
private theorem getD_minEntry {β : Type} {t : Std.TreeMap Nat β compare} {k : Nat} {v : β}
    (h : t.minEntry? = some (k, v)) (fallback : β) : t.getD k fallback = v := by
  have ho := t.inner.wf.ordered
  have hd := ho.distinctKeys
  change Std.DTreeMap.Internal.Impl.Const.minEntry? t.inner.inner = _ at h
  rw [Std.DTreeMap.Internal.Impl.Const.minEntry?_eq_minEntry?,
    Std.DTreeMap.Internal.Impl.minEntry?_eq_minEntry? ho] at h
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.1 h
  have hm := ((Std.Internal.List.minEntry?_eq_some_iff a hd).1 ha).1
  change Std.DTreeMap.Internal.Impl.Const.getD t.inner.inner k fallback = v
  rw [Std.DTreeMap.Internal.Impl.Const.getD_eq_getValueD ho, Std.Internal.List.getValueD_eq_getValue?]
  obtain ⟨a1, a2⟩ := a
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [(Std.Internal.List.mem_iff_getValue?_eq_some hd).1 hm]
  rfl

/-! # Frames of the steps of `select` -/

theorem Sig.beq_iff {a b : Sig} : (a == b) = true ↔ a = b := by
  cases a; cases b
  change (_ && _) = true ↔ _
  simp

private theorem bump_frame {g : SignatureStatistics → SignatureStatistics} {s s' : Workspace} {u : Unit}
    (h : (Hex.Groebner.Signature.F4.bump g).run.run s = (.ok u, s')) : s'.table = s.table ∧ s'.support = s.support := by
  unfold Hex.Groebner.Signature.F4.bump at h
  rw [modify_ok] at h
  subst h
  exact ⟨rfl, rfl⟩

theorem isSyzygy_frame {context : Context} {limits : Limits} {state : Signature.State}
    {index : Nat} {q : ByteArray} {s s' : Workspace} {b : Bool}
    (h : (state.isSyzygy context limits index q).run.run s = (.ok b, s')) : WorkOnly s s' := by
  unfold Signature.State.isSyzygy at h
  rcases hs : state.syzygies[index]? with _ | set
  · rw [hs] at h
    simp only [pure_ok] at h
    exact h.2 ▸ WorkOnly.refl s
  · rw [hs] at h
    simp only at h
    split at h
    · simp only [bind_ok, throw_ok, false_and, exists_false] at h
    · split at h
      · obtain ⟨_, _, hsp, hf⟩ := bind_ok.1 h
        rw [pure_ok] at hf
        obtain ⟨-, rfl⟩ := hf
        exact (spend_workOnly hsp).1
      · simp only [throw_ok] at h

theorem screen_frame {context : Context} {limits : Limits} {state : Signature.State}
    {pending : Signature.Pending} {found : ByteArray} {s s' : Workspace}
    (h : (state.screen context limits pending).run.run s = (.ok found, s')) : WorkOnly s s' := by
  unfold Signature.State.screen at h
  simp only at h
  split at h
  · obtain ⟨_, _, hsp, hf⟩ := bind_ok.1 h
    rw [pure_ok] at hf
    obtain ⟨-, rfl⟩ := hf
    exact (spend_workOnly hsp).1
  · simp only [throw_ok] at h

/-- `internAt` interns copy `k` of a packed batch. -/
theorem internAt_spec {limits : Limits} {n : Nat} {exps : ByteArray} {k id : Nat}
    {s s' : Workspace} (hT : TableValid s.table n)
    (h : (internAt limits n exps k).run.run s = (.ok id, s')) :
    TableValid s'.table n ∧ Extends s.table s'.table ∧ s'.support = s.support ∧
      id < s'.table.count ∧ ∀ v : Fin n, mono s'.table n id v = vecAt n exps k v := by
  rw [internAt, Computation.internPacked_eq] at h
  have hread : ∀ v < n, ((Array.range n).map fun v => Packed.read .u32 exps (k * n + v))[v]! =
      Packed.read .u32 exps (k * n + v) := fun v hv => by
    rw [getElem!_pos _ v (by simpa using hv)]; simp
  have hI := Table.run_intern hT limits ((Array.range n).map fun v => Packed.read .u32 exps (k * n + v))
  rw [h] at hI
  obtain ⟨hv, hx, hs, -, hid⟩ := hI
  obtain ⟨-, hlt, hvec, -⟩ := hid id rfl
  refine ⟨hv, hx, hs, hlt, fun v => ?_⟩
  rw [mono, HexMvPolyTheory.monoEquiv_apply, hvec]
  simp only [ofValues, Fin.getElem_fin, Hex.Vector.getElem_ofFn']
  rw [hread v v.isLt, MatrixBytes.packed_read]
  simp only [vecAt, Width.bytes]
  congr 1
  ring

/-! # The selection order -/

/-- The Schreyer key of a stored signature: its Schreyer monomial in the term
order, then its index. -/
private def key (context : Context) (T : MonomialTable) (a : Sig) : Lex ((order context).syn × ℕ) :=
  toLex ((order context).toSyn (mono T context.variables a.schreyer), a.index)

/-- `compareSig` compares the Schreyer keys. -/
private theorem compareSig_key {T : MonomialTable} (hT : Coherent T context.variables) (a b : Sig) :
    compareSig T context.order a b = compare (key context T a) (key context T b) := by
  apply ordering_eq
  · rw [compareSig, Ordering.then_eq_lt, tableCompare_eq hT, compare_lt_iff_lt, compare_eq_iff_eq,
      compare_lt_iff_lt, key, key, Prod.Lex.toLex_lt_toLex]
  · rw [compareSig, Ordering.then_eq_eq, tableCompare_eq hT, compare_eq_iff_eq, compare_eq_iff_eq,
      key, key, toLex_inj, Prod.mk.injEq]

private theorem le_key {T : MonomialTable} (hT : Coherent T context.variables) (a b : Sig) :
    (compareSig T context.order a b != .gt) = true ↔ key context T a ≤ key context T b := by
  rw [compareSig_key hT, bne_iff_ne, ne_eq, compare_gt_iff_gt, not_lt]

/-- Signatures with interned Schreyer monomials and equal keys are equal. -/
private theorem eq_of_key {T : MonomialTable} (hT : Coherent T context.variables) {a b : Sig}
    (ha : a.schreyer < T.count) (hb : b.schreyer < T.count)
    (h : key context T a = key context T b) : a = b := by
  simp only [key, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h1 := HexMvPolyTheory.monoEquiv.injective ((order context).toSyn.injective h1)
  have := hT.injective _ ha _ hb h1
  cases a; cases b
  simp_all

/-- `mergeSort` by `compareSig` sorts by the Schreyer keys. -/
private theorem pairwise_sort {T : MonomialTable} (hT : Coherent T context.variables) (l : List Sig) :
    (l.mergeSort fun a b => compareSig T context.order a b != .gt).Pairwise
      fun a b => key context T a ≤ key context T b := by
  have := List.pairwise_mergeSort (le := fun a b => compareSig T context.order a b != .gt)
    (fun a b c hab hbc => by
      rw [le_key hT] at hab hbc ⊢
      exact hab.trans hbc)
    (fun a b => by
      rw [Bool.or_eq_true, le_key hT, le_key hT]
      exact le_total _ _) l
  exact this.imp fun h => (le_key hT _ _).1 h

/-! # Prefix and rest -/

private theorem extract_get {α : Type} [Inhabited α] {A : Array α} {stop j : Nat}
    (hj : j < (A.extract 0 stop).size) : (A.extract 0 stop)[j]! = A[j]! ∧ j < A.size := by
  have hj' : j < A.size := by simp only [Array.size_extract] at hj; omega
  refine ⟨?_, hj'⟩
  rw [getElem!_pos _ j hj, getElem!_pos _ j hj', Array.getElem_extract]
  simp

private theorem mem_split {α : Type} [Inhabited α] {A : Array α} {a : α} (stop : Nat) (h : a ∈ A) :
    (∃ i < (A.extract 0 stop).size, (A.extract 0 stop)[i]! = a) ∨ a ∈ A.extract stop := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 h
  by_cases hs : i < stop
  · have hi' : i < (A.extract 0 stop).size := by simp only [Array.size_extract]; omega
    refine .inl ⟨i, hi', ?_⟩
    rw [(extract_get hi').1, getElem!_pos _ i hi]
  · refine .inr (Array.mem_iff_getElem.2 ⟨i - stop, by simp only [Array.size_extract]; omega, ?_⟩)
    rw [Array.getElem_extract]
    congr 1
    omega

/-- A positive syzygy test of a stored signature makes every term it
represents a syzygy signature. -/
theorem syzygy_of_query {T0 T : MonomialTable} {state : State} (hv : Valid context T0 f lab state)
    (hT : T.arity = context.variables) {a : Sig} {q : ByteArray} {set : Syzygies}
    (hq : QueryOf T #[a.schreyer] q) (hc : state.syzygies[a.index]? = some set)
    (hcov : set.Covers context.variables (queryVec q 0)) {u : Term (order context) f}
    (hr : Represents T a u) : Syzygy (order context) f u := by
  apply hv.syzygy_of_covers
  have hc' : state.syzygies[u.index.val]! = set := by rw [hr.1, getElem!_def, hc]
  rw [hc']
  refine hcov.congr fun v hv' => ?_
  simp only [hv', dite_true, hr.2, mono_apply, queryVec, Nat.zero_add]
  rw [hq.2 v (hT ▸ hv')]
  simp

/-- **Selection.** A successful `select` interns into a valid extension of the
arena, changes only the pending signatures, keeps their packed buffers
aligned and their interned copies valid, and returns distinct interned
signatures. Every term with a pending copy before still has one, is
represented by a selected signature, or is a syzygy signature. -/
private theorem select_spec {limits : Limits} {state state' : State} {selected : Array Sig}
    {whole : Bool} {s s' : Workspace}
    (hT : TableValid s.table context.variables) (hv : Valid context s.table f lab state)
    (h : (Signature.F4.select context limits state).run.run s = (.ok (selected, state', whole), s')) :
    TableValid s'.table context.variables ∧ Extends s.table s'.table ∧ s'.support = s.support ∧
      state' = { state with pending := state'.pending } ∧
      (∀ d, (state'.pending.getD d {}).index.size % 4 = 0 ∧
        (state'.pending.getD d {}).exps.size =
          4 * context.variables * (state'.pending.getD d {}).packed) ∧
      (∀ d, ∀ a ∈ (state'.pending.getD d {}).sigs, a.schreyer < s'.table.count) ∧
      (∀ d, (∀ k < (state'.pending.getD d {}).packed, ∃ t : Term (order context) f,
          Native.read (state'.pending.getD d {}).index 4 (4 * k) = t.index.val ∧
          ∀ v : Fin context.variables,
            vecAt context.variables (state'.pending.getD d {}).exps k v = t.schreyer v) ∧
        ∀ a ∈ (state'.pending.getD d {}).sigs, ∃ t : Term (order context) f,
          Represents s'.table a t) ∧
      (∀ a ∈ selected, a.schreyer < s'.table.count) ∧
      (∀ a ∈ selected, ∃ t : Term (order context) f, Represents s'.table a t) ∧
      selected.toList.Nodup ∧
      ∀ t : Term (order context) f, InPending context s.table f state.pending t →
        InPending context s'.table f state'.pending t ∨
          (∃ a ∈ selected, Represents s'.table a t) ∨ Syzygy (order context) f t := by
  have hp := hv.interned
  unfold Signature.F4.select at h
  rcases hmin : state.pending.minEntry? with _ | ⟨degree, batch⟩
  · rw [hmin] at h
    simp only [pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    exact ⟨hT, Extends.refl _, rfl, rfl, hv.pending, hp, hv.terms, by simp, by simp, by simp,
      fun t ht => .inl ht⟩
  rw [hmin] at h
  dsimp (config := { zeta := false }) only at h
  extract_lets arity copies cap screened wh sigs0 z0 prev0 syz0 sel0 jpCount jpFound jpTop
    at h
  rw [bind_ok] at h
  obtain ⟨_, s₁, hsp, h⟩ := h
  have hw1 := (spend_workOnly hsp).1
  obtain ⟨found, t₀, ht₀, hts₀, hscr, h⟩ : ∃ found t, t.table = s.table ∧ t.support = s.support ∧
      (screened = true → found.size = batch.packed ∧
        Screened context.variables state.syzygies batch.index batch.exps found) ∧
      (jpFound found).run.run t = (.ok (selected, state', whole), s') := by
    have top : ∀ u t, WorkOnly s t → (jpTop u).run.run t = (.ok (selected, state', whole), s') →
        ∃ found t, t.table = s.table ∧ t.support = s.support ∧
          (screened = true → found.size = batch.packed ∧
            Screened context.variables state.syzygies batch.index batch.exps found) ∧
          (jpFound found).run.run t = (.ok (selected, state', whole), s') := by
      intro u t ht h
      unfold jpTop at h
      split at h
      · rw [bind_ok] at h
        obtain ⟨found, t', hsc, h⟩ := h
        have hw := ht.trans (screen_frame hsc)
        exact ⟨found, t', hw.table, hw.support, fun _ => State.screen_sound hsc, h⟩
      · rename_i hs
        rw [bind_ok] at h
        obtain ⟨found, t', hpu, h⟩ := h
        rw [pure_ok] at hpu
        obtain ⟨rfl, rfl⟩ := hpu
        exact ⟨_, t, ht.table, ht.support, fun h' => absurd h' hs, h⟩
    split at h
    · rw [bind_ok] at h
      obtain ⟨u, t, hsp2, h⟩ := h
      exact top u t (hw1.trans (spend_workOnly hsp2).1) h
    · exact top () s₁ hw1 h
  unfold jpFound at h
  rw [bind_ok] at h
  obtain ⟨⟨sigs1, disc1, rep1⟩, t₁, hloop1, h⟩ := h
  extract_lets at h
  have hbatch : state.pending.getD degree {} = batch := getD_minEntry hmin _
  have hwp : wh = true → 0 < batch.packed → screened = true := by
    intro h1 h2
    simp only [wh, Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with h3 | h3
    · omega
    · exact h3
  -- Packed copies.
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at hloop1
  have I1 := forIn_inv (fun pref (b : Array Sig × ℕ × ℕ) t =>
      TableValid t.table context.variables ∧ Extends s.table t.table ∧ t.support = s.support ∧
      (∀ a ∈ b.1, a.schreyer < t.table.count) ∧
      (∀ k < pref.length, ∀ u : Term (order context) f,
        Native.read batch.index 4 (4 * k) = u.index.val →
        (∀ v : Fin context.variables, vecAt context.variables batch.exps k v = u.schreyer v) →
        Syzygy (order context) f u ∨ ∃ a ∈ b.1, Represents t.table a u) ∧
      ∀ a ∈ b.1, ∃ u : Term (order context) f, Represents t.table a u) ?_ ?_ hloop1
  rotate_left
  · rintro pref x suff hxs ⟨sg, d, rp⟩ t r' t' ⟨hTt, hxt, hst, hval, hcov, hidx⟩ hbody
    obtain ⟨rfl, hx⟩ := range_split hxs
    dsimp only at hbody
    split at hbody
    · rename_i h1
      simp only [pure_ok] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      refine ⟨hTt, hxt, hst, hval, fun k hk u hu1 hu2 => ?_, hidx⟩
      simp only [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact hcov k hk u hu1 hu2
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨hsz, hscreen⟩ := hscr (hwp h1.1 (by omega))
      obtain ⟨set, hset, hc⟩ := (hscreen _ (by omega)).1 h1.2
      left
      apply hv.syzygy_of_covers
      have hc' : state.syzygies[u.index.val]! = set := by rw [← hu1, getElem!_def, hset]
      rw [hc']
      refine hc.congr fun v hv' => ?_
      simp only [hv', dite_true]
      exact (hu2 ⟨v, hv'⟩).symm
    · split at hbody
      · rename_i h2
        simp only [pure_ok] at hbody
        obtain ⟨rfl, rfl⟩ := hbody
        refine ⟨hTt, hxt, hst, hval, fun k hk u hu1 hu2 => ?_, hidx⟩
        simp only [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact hcov k hk u hu1 hu2
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        obtain ⟨hsz, hscreen⟩ := hscr (hwp h2.1 (by omega))
        obtain ⟨j, hj, -, hj1, hj2⟩ := (hscreen _ (by omega)).2 h2.2
        exact hcov j hj u (by rw [hj1]; exact hu1) fun v => by rw [hj2 v v.isLt]; exact hu2 v
      · rw [bind_ok] at hbody
        obtain ⟨id, t'', hint, hbody⟩ := hbody
        simp only [pure_ok] at hbody
        obtain ⟨rfl, rfl⟩ := hbody
        obtain ⟨hT', hx', hs', hid, hm⟩ := internAt_spec (n := context.variables) hTt hint
        have hbd : ∃ u : Term (order context) f, Native.read batch.index 4 (4 * pref.length) =
            u.index.val ∧ ∀ v : Fin context.variables,
              vecAt context.variables batch.exps pref.length v = u.schreyer v := by
          have := (hv.terms degree).1 pref.length (by rw [hbatch]; exact hx)
          rw [hbatch] at this
          exact this
        refine ⟨hT', hxt.trans hx', hs'.trans hst, fun a ha => ?_, fun k hk u hu1 hu2 => ?_,
          fun a ha => ?_⟩
        rotate_right
        · rcases Array.mem_push.1 ha with ha | rfl
          · obtain ⟨u, hu⟩ := hidx a ha
            exact ⟨u, represents_extend hTt.arity hx' (hval a ha) hu⟩
          · obtain ⟨u, hu1, hu2⟩ := hbd
            refine ⟨u, ?_, ?_⟩
            · rw [MatrixBytes.packed_read, ← hu1]
              simp only [Width.bytes, Nat.mul_comm]
            · exact Finsupp.ext fun v => by rw [hm v, hu2 v]
        · rcases Array.mem_push.1 ha with ha | rfl
          · exact Nat.lt_of_lt_of_le (hval a ha) hx'.count
          · exact hid
        simp only [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · rcases hcov k hk u hu1 hu2 with h | ⟨a, ha, hr⟩
          · exact .inl h
          · exact .inr ⟨a, Array.mem_push.2 (.inl ha), represents_extend hTt.arity hx' (hval a ha) hr⟩
        · refine .inr ⟨_, Array.mem_push.2 (.inr rfl), ?_, ?_⟩
          · rw [MatrixBytes.packed_read, ← hu1]
            simp only [Width.bytes, Nat.mul_comm]
          · exact Finsupp.ext fun v => by rw [hm v, hu2 v]
  · exact ⟨ht₀ ▸ hT, ht₀ ▸ Extends.refl _, hts₀, by simp [sigs0], by simp, by simp [sigs0]⟩
  simp only [List.length_range'] at I1
  obtain ⟨hT₁, hx₁, hs₁, hval₁, hcov₁, hidx₁⟩ := I1
  -- Interned copies.
  rw [bind_ok] at h
  obtain ⟨⟨sigs2, disc2, prev2⟩, t₂, hloop2, h⟩ := h
  rw [← Array.forIn_toList] at hloop2
  let I2 : List Sig → Array Sig × ℕ × Option (Sig × Bool) → Workspace → Prop := fun pref b t =>
    TableValid t.table context.variables ∧ Extends t₁.table t.table ∧ t.support = s.support ∧
      (∀ a ∈ b.1, a.schreyer < t.table.count) ∧
      (∀ a ∈ b.1, ∃ u : Term (order context) f, Represents t.table a u) ∧
      (∀ a ∈ sigs1, a ∈ b.1) ∧
      (∀ a ∈ pref, a ∈ b.1 ∨ ∀ u : Term (order context) f, Represents s.table a u →
        Syzygy (order context) f u) ∧
      ∀ p, b.2.2 = some (p, true) → ∀ u : Term (order context) f, Represents s.table p u →
        Syzygy (order context) f u
  have I2r := forIn_inv I2 ?_ ?_ hloop2
  rotate_left
  · rintro pref x suff hxs ⟨sg, d, pv⟩ t r' t' ⟨hTt, hxt, hst, hval, hidx, hsub, hdone, hprev⟩
      hbody
    have hxmem : x ∈ batch.sigs := by rw [← Array.mem_toList_iff, hxs]; simp
    have hxv : x.schreyer < s.table.count := hp degree x (hbatch ▸ hxmem)
    have hxs' : Extends s.table t.table := hx₁.trans hxt
    have hxi : ∃ u : Term (order context) f, Represents t.table x u := by
      obtain ⟨u, hu⟩ := (hv.terms degree).2 x (hbatch ▸ hxmem)
      exact ⟨u, represents_extend hT.arity hxs' hxv hu⟩
    have push : ∀ (t' : Workspace) (pv' : Option (Sig × Bool)) (d' : ℕ), t'.table = t.table →
        t'.support = t.support → (∀ p, pv' = some (p, true) → ∀ u : Term (order context) f,
          Represents s.table p u → Syzygy (order context) f u) →
        I2 (pref ++ [x]) (sg.push x, d', pv') t' := by
      intro t' pv' d' htab hsup hpv
      refine ⟨htab ▸ hTt, htab ▸ hxt, hsup.trans hst, fun a ha => ?_,
        fun a ha => by
          rw [htab]
          rcases Array.mem_push.1 ha with ha | rfl
          · exact hidx a ha
          · exact hxi,
        fun a ha => Array.mem_push.2 (.inl (hsub a ha)), fun a ha => ?_, hpv⟩
      · rw [htab]
        rcases Array.mem_push.1 ha with ha | rfl
        · exact hval a ha
        · exact Nat.lt_of_lt_of_le hxv hxs'.count
      · rcases List.mem_append.1 ha with ha | ha
        · rcases hdone a ha with ha | ha
          · exact .inl (Array.mem_push.2 (.inl ha))
          · exact .inr ha
        · simp only [List.mem_singleton] at ha
          subst ha
          exact .inl (Array.mem_push.2 (.inr rfl))
    have disc : ∀ (t' : Workspace) (pv' : Option (Sig × Bool)) (d' : ℕ), t'.table = t.table →
        t'.support = t.support → (∀ p, pv' = some (p, true) → ∀ u : Term (order context) f,
          Represents s.table p u → Syzygy (order context) f u) →
        (∀ u : Term (order context) f, Represents s.table x u → Syzygy (order context) f u) →
        I2 (pref ++ [x]) (sg, d', pv') t' := by
      intro t' pv' d' htab hsup hpv hx
      refine ⟨htab ▸ hTt, htab ▸ hxt, hsup.trans hst, htab ▸ hval, htab ▸ hidx, hsub,
        fun a ha => ?_, hpv⟩
      rcases List.mem_append.1 ha with ha | ha
      · exact hdone a ha
      · simp only [List.mem_singleton] at ha
        subst ha
        exact .inr hx
    dsimp only at hbody
    split at hbody
    · rcases pv with _ | ⟨p, b⟩ <;> dsimp only at hbody <;> split at hbody
      all_goals try (
        rw [bind_ok] at hbody
        obtain ⟨w, t2, hget, hbody⟩ := hbody
        rw [get_ok] at hget
        obtain ⟨rfl, rfl⟩ := hget
        rw [bind_ok] at hbody
        obtain ⟨q, t3, hq, hbody⟩ := hbody
        obtain ⟨rfl, hq⟩ := query_spec hq
        rw [bind_ok] at hbody
        obtain ⟨b', t4, hsy, hbody⟩ := hbody
        have hw := isSyzygy_frame hsy
        split at hbody
        · rename_i hb
          subst hb
          simp only [pure_ok] at hbody
          obtain ⟨rfl, rfl⟩ := hbody
          obtain ⟨set, hset, hcov⟩ := State.isSyzygy_sound hsy
          have hx : ∀ u : Term (order context) f, Represents s.table x u →
              Syzygy (order context) f u := fun u hr =>
            syzygy_of_query hv hTt.arity hq hset hcov (represents_extend hT.arity hxs' hxv hr)
          refine disc _ _ _ hw.table hw.support (fun p hp' => ?_) hx
          simp only [Option.some.injEq, Prod.mk.injEq] at hp'
          obtain ⟨rfl, -⟩ := hp'
          exact hx
        · rename_i hb
          simp only [pure_ok] at hbody
          obtain ⟨rfl, rfl⟩ := hbody
          refine push _ _ _ hw.table hw.support fun p hp' => ?_
          simp only [Option.some.injEq, Prod.mk.injEq] at hp'
          exact absurd hp'.2 hb)
      · rename_i hn
        simp at hn
      · rename_i hn
        simp only [Option.any_some, Bool.not_eq_true', Bool.not_eq_false, Sig.beq_iff] at hn
        subst hn
        split at hbody
        · rename_i hb
          subst hb
          simp only [pure_ok] at hbody
          obtain ⟨rfl, rfl⟩ := hbody
          refine disc _ _ _ rfl rfl (fun p' hp' => ?_) (hprev p rfl)
          simp only [Option.some.injEq, Prod.mk.injEq] at hp'
          obtain ⟨rfl, -⟩ := hp'
          exact hprev _ rfl
        · rename_i hb
          simp only [pure_ok] at hbody
          obtain ⟨rfl, rfl⟩ := hbody
          refine push _ _ _ rfl rfl fun p' hp' => ?_
          simp only [Option.some.injEq, Prod.mk.injEq] at hp'
          exact absurd hp'.2 hb
    · simp only [pure_ok] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      exact push t pv d rfl rfl hprev
  · exact ⟨hT₁, Extends.refl _, hs₁, hval₁, hidx₁, fun a ha => ha, by simp, by simp [prev0]⟩
  obtain ⟨hT₂, hx₂, hs₂, hval₂, hidx₂, hsub₂, hdone₂, -⟩ := I2r
  extract_lets at h
  rw [bind_ok] at h
  obtain ⟨w, t₃, hget, h⟩ := h
  rw [get_ok] at hget
  obtain ⟨rfl, rfl⟩ := hget
  extract_lets table sorted stop jpFinal at h
  -- The cut of a capped class leaves the workspace unchanged.
  obtain ⟨cut, h⟩ : ∃ cut, (jpFinal () cut).run.run t₂ = (.ok (selected, state', whole), s') := by
    split at h
    · rw [bind_ok] at h
      obtain ⟨c, t₄, hloop3, h⟩ := h
      simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
        Nat.add_sub_cancel, Nat.div_one] at hloop3
      have h4 := forIn_inv (fun _ _ t => t = t₂) ?_ rfl hloop3
      · subst h4
        extract_lets at h
        exact ⟨_, h⟩
      · rintro pref x suff hxs b t r t' rfl hbody
        split at hbody
        · split at hbody <;>
          · simp only [pure_ok] at hbody
            obtain ⟨rfl, rfl⟩ := hbody
            exact rfl
        · simp only [pure_ok] at hbody
          obtain ⟨rfl, rfl⟩ := hbody
          exact rfl
    · exact ⟨_, h⟩
  have hc₂ := hT₂.coherent
  have hsortval : ∀ a ∈ sorted, a.schreyer < table.count := by
    intro a ha
    simp only [sorted, Native.Vectors.sortSigs, Native.Vectors.sortSigsPortable, List.mem_toArray,
      List.mem_mergeSort, Array.mem_toList_iff] at ha
    exact hval₂ a ha
  have hsortmem : ∀ a ∈ sigs2, a ∈ sorted := by
    intro a ha
    simp only [sorted, Native.Vectors.sortSigs, Native.Vectors.sortSigsPortable, List.mem_toArray,
      List.mem_mergeSort, Array.mem_toList_iff]
    exact ha
  have hsortle : ∀ i j (hi : i < sorted.size) (hj : j < sorted.size), i < j →
      key context table sorted[i] ≤ key context table sorted[j] := by
    have hpw := pairwise_sort hc₂ sigs2.toList
    rw [List.pairwise_iff_getElem] at hpw
    intro i j hi hj hij
    simp only [sorted, Native.Vectors.sortSigs, Native.Vectors.sortSigsPortable] at hi hj ⊢
    simpa using hpw i j (by simpa using hi) (by simpa using hj) hij
  unfold jpFinal at h
  extract_lets taken rest pending st at h
  rw [bind_ok] at h
  obtain ⟨_, t₅, hbump, h⟩ := h
  have hb5 := bump_frame hbump
  rw [bind_ok] at h
  obtain ⟨⟨sel, syz⟩, t₆, hloop4, h⟩ := h
  extract_lets at h
  rw [pure_ok] at h
  obtain ⟨h, h0⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h0 h1 h2 h3
  have htk : ∀ j < taken.size, taken[j]! = sorted[j]! ∧ j < sorted.size := fun j hj => extract_get hj
  have htv : ∀ j < taken.size, taken[j]!.schreyer < table.count := fun j hj => by
    obtain ⟨h1, h2⟩ := htk j hj
    rw [h1, getElem!_pos _ j h2]
    exact hsortval _ (Array.getElem_mem h2)
  have htle : ∀ i j, i < j → j < taken.size →
      key context table taken[i]! ≤ key context table taken[j]! := fun i j hij hj => by
    obtain ⟨h1, h2⟩ := htk j hj
    obtain ⟨h3, h4⟩ := htk i (by omega)
    rw [h1, h3, getElem!_pos _ j h2, getElem!_pos _ i h4]
    exact hsortle i j h4 h2 hij
  -- Distinct selected signatures.
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at hloop4
  let I4 : List ℕ → Array Sig × Bool → Workspace → Prop := fun pref b t =>
    t.table = table ∧ t.support = s.support ∧ (∀ a ∈ b.1, ∃ j < pref.length, taken[j]! = a) ∧
      b.1.toList.Nodup ∧
      (∀ j < pref.length, ∀ u : Term (order context) f, Represents table taken[j]! u →
        Syzygy (order context) f u ∨ ∃ a ∈ b.1, Represents table a u) ∧
      ∀ j, pref.length = j + 1 →
        (b.2 = true → ∀ u : Term (order context) f, Represents table taken[j]! u →
          Syzygy (order context) f u) ∧ (b.2 = false → taken[j]! ∈ b.1)
  have I4r := forIn_inv I4 ?_ ?_ hloop4
  rotate_left
  · rintro pref x suff hxs ⟨sel, syz⟩ t r t' ⟨htab, hsup, hmemb, hnd, hcov, hflag⟩ hbody
    obtain ⟨rfl, hx⟩ := range_split hxs
    have hlen : (pref ++ [pref.length]).length = pref.length + 1 := by simp
    dsimp only at hbody
    split at hbody
    · rename_i hc
      have hnew : taken[pref.length]! ∉ sel := by
        intro hin
        obtain ⟨j, hj, hjeq⟩ := hmemb _ hin
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        rcases hc with h0 | hne
        · omega
        have hne : ¬ taken[pref.length - 1]! = taken[pref.length]! := fun h' => by
          rw [h', show (taken[pref.length]! == taken[pref.length]!) = true from
            Sig.beq_iff.2 rfl] at hne
          exact absurd hne (by simp)
        apply hne
        apply eq_of_key hc₂ (htv _ (by omega)) (htv _ hx)
        apply le_antisymm (htle _ _ (by omega) hx)
        rw [← hjeq]
        rcases Nat.lt_or_ge j (pref.length - 1) with hj' | hj'
        · exact htle _ _ hj' (by omega)
        · rw [show j = pref.length - 1 by omega]
      have push : ∀ t' : Workspace, t'.table = table → t'.support = s.support →
          I4 (pref ++ [pref.length]) (sel.push taken[pref.length]!, false) t' := by
        intro t' ht' hs'
        refine ⟨ht', hs', fun a ha => ?_, ?_, fun j hj u hr => ?_, fun j hj => ?_⟩
        · rcases Array.mem_push.1 ha with ha | rfl
          · obtain ⟨j, hj, h'⟩ := hmemb a ha
            exact ⟨j, by rw [hlen]; omega, h'⟩
          · exact ⟨pref.length, by rw [hlen]; omega, rfl⟩
        · rw [Array.toList_push, List.nodup_append]
          refine ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb
          subst hb
          rintro rfl
          exact hnew (Array.mem_toList_iff.1 ha)
        · rw [hlen] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · rcases hcov j hj u hr with h' | ⟨a, ha, h'⟩
            · exact .inl h'
            · exact .inr ⟨a, Array.mem_push.2 (.inl ha), h'⟩
          · exact .inr ⟨_, Array.mem_push.2 (.inr rfl), hr⟩
        · rw [hlen] at hj
          obtain rfl : j = pref.length := by omega
          exact ⟨fun h' => absurd h' (by simp), fun _ => Array.mem_push.2 (.inr rfl)⟩
      have syzc : ∀ t' : Workspace, t'.table = table → t'.support = s.support →
          (∀ u : Term (order context) f, Represents table taken[pref.length]! u →
            Syzygy (order context) f u) →
          I4 (pref ++ [pref.length]) (sel, true) t' := by
        intro t' ht' hs' hsy
        refine ⟨ht', hs', fun a ha => ?_, hnd, fun j hj u hr => ?_, fun j hj => ?_⟩
        · obtain ⟨j, hj, h'⟩ := hmemb a ha
          exact ⟨j, by rw [hlen]; omega, h'⟩
        · rw [hlen] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hcov j hj u hr
          · exact .inl (hsy u hr)
        · rw [hlen] at hj
          obtain rfl : j = pref.length := by omega
          exact ⟨fun _ => hsy, fun h' => absurd h' (by simp)⟩
      split at hbody
      · rw [bind_ok] at hbody
        obtain ⟨w, t2, hget, hbody⟩ := hbody
        rw [get_ok] at hget
        obtain ⟨rfl, rfl⟩ := hget
        rw [bind_ok] at hbody
        obtain ⟨q, t3, hq, hbody⟩ := hbody
        obtain ⟨rfl, hq⟩ := query_spec hq
        rw [bind_ok] at hbody
        obtain ⟨b', t4, hsy, hbody⟩ := hbody
        have hw := isSyzygy_frame hsy
        split at hbody
        · rename_i hb
          simp only [pure_ok] at hbody
          obtain ⟨rfl, rfl⟩ := hbody
          simp only [Bool.not_eq_true'] at hb
          subst hb
          exact push _ (hw.table.trans htab) (hw.support.trans hsup)
        · rename_i hb
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hb
          subst hb
          unfold jpCount at hbody
          simp only [ite_true] at hbody
          rw [bind_ok] at hbody
          obtain ⟨_, t5, hb5', hbody⟩ := hbody
          simp only [pure_ok] at hbody
          obtain ⟨rfl, rfl⟩ := hbody
          obtain ⟨set, hset, hcov'⟩ := State.isSyzygy_sound hsy
          refine syzc _ ((bump_frame hb5').1.trans (hw.table.trans htab))
            ((bump_frame hb5').2.trans (hw.support.trans hsup)) fun u hr => ?_
          rw [htab] at hq
          exact syzygy_of_query hv hT₂.arity hq hset hcov' hr
      · split at hbody
        · simp only [pure_ok] at hbody
          obtain ⟨rfl, rfl⟩ := hbody
          exact push _ htab hsup
        · rename_i hb
          simp [syz0] at hb
    · rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.not_eq_false, not_or,
        Sig.beq_iff] at hc
      obtain ⟨h0, heq⟩ := hc
      obtain ⟨hf1, hf2⟩ := hflag (pref.length - 1) (by omega)
      have hrun : ∀ t' : Workspace, t'.table = table → t'.support = s.support →
          I4 (pref ++ [pref.length]) (sel, syz) t' := by
        intro t' ht' hs'
        refine ⟨ht', hs', fun a ha => ?_, hnd, fun j hj u hr => ?_, fun j hj => ?_⟩
        · obtain ⟨j, hj, h'⟩ := hmemb a ha
          exact ⟨j, by rw [hlen]; omega, h'⟩
        · rw [hlen] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hcov j hj u hr
          · rw [← heq] at hr
            cases syz
            · exact .inr ⟨_, hf2 rfl, hr⟩
            · exact .inl (hf1 rfl u hr)
        · rw [hlen] at hj
          obtain rfl : j = pref.length := by omega
          rw [← heq]
          exact ⟨hf1, hf2⟩
      unfold jpCount at hbody
      split at hbody <;>
      · rw [bind_ok] at hbody
        obtain ⟨_, t5, hb5', hbody⟩ := hbody
        simp only [pure_ok] at hbody
        obtain ⟨rfl, rfl⟩ := hbody
        exact hrun _ ((bump_frame hb5').1.trans htab) ((bump_frame hb5').2.trans hsup)
  · exact ⟨hb5.1, hb5.2.trans hs₂, by simp [sel0], by simp [sel0], by simp, by simp⟩
  obtain ⟨htab6, hsup6, hmemb6, hnd6, hcov6, -⟩ := I4r
  have hx₀ : Extends s.table table := hx₁.trans hx₂
  simp only [List.length_range'] at hmemb6 hcov6
  have hrestv : ∀ a ∈ rest, a.schreyer < table.count := fun a ha => by
    obtain ⟨k, hk, rfl⟩ := Array.mem_extract_iff_getElem.1 ha
    exact hsortval _ (Array.getElem_mem _)
  have hsortidx : ∀ a ∈ sorted, ∃ u : Term (order context) f, Represents table a u := by
    intro a ha
    simp only [sorted, Native.Vectors.sortSigs, Native.Vectors.sortSigsPortable, List.mem_toArray,
      List.mem_mergeSort, Array.mem_toList_iff] at ha
    exact hidx₂ a ha
  have hresti : ∀ a ∈ rest, ∃ u : Term (order context) f, Represents table a u := fun a ha => by
    obtain ⟨k, hk, rfl⟩ := Array.mem_extract_iff_getElem.1 ha
    exact hsortidx _ (Array.getElem_mem _)
  have hcase : ∀ d, pending.getD d {} = state.pending.getD d {} ∨ pending.getD d {} = {} ∨
      pending.getD d {} = { sigs := rest } := by
    intro d
    simp only [pending]
    split
    · rw [Std.TreeMap.getD_erase]
      split
      · exact .inr (.inl rfl)
      · exact .inl rfl
    · rw [Std.TreeMap.getD_insert]
      split
      · exact .inr (.inr rfl)
      · exact .inl rfl
  have hother : ∀ d, d ≠ degree → pending.getD d {} = state.pending.getD d {} := by
    intro d hd
    have hc : compare degree d ≠ .eq := by
      rw [ne_eq, compare_eq_iff_eq]
      exact fun h' => hd h'.symm
    simp only [pending]
    split
    · rw [Std.TreeMap.getD_erase, ite_eq_right hc]
    · rw [Std.TreeMap.getD_insert, ite_eq_right hc]
  have hdeg : rest.isEmpty = false → pending.getD degree {} = { sigs := rest } := by
    intro he
    simp only [pending, he, Bool.false_eq_true, ite_false]
    exact Std.TreeMap.getD_insert_self
  rw [htab6, hsup6]
  refine ⟨hT₂, hx₀, rfl, rfl, fun d => ?_, fun d a ha => ?_, fun d => ?_, fun a ha => ?_,
    fun a ha => ?_, hnd6, fun u hu => ?_⟩
  · show (pending.getD d {}).index.size % 4 = 0 ∧
      (pending.getD d {}).exps.size = 4 * context.variables * (pending.getD d {}).packed
    rcases hcase d with h' | h' | h' <;> rw [h']
    · exact hv.pending d
    · simp [Pending.packed]
    · simp [Pending.packed]
  · change a ∈ (pending.getD d {}).sigs at ha
    rcases hcase d with h' | h' | h' <;> rw [h'] at ha
    · exact Nat.lt_of_lt_of_le (hp d a ha) hx₀.count
    · simp at ha
    · exact hrestv a ha
  · show (∀ k < (pending.getD d {}).packed, ∃ t : Term (order context) f,
        Native.read (pending.getD d {}).index 4 (4 * k) = t.index.val ∧
        ∀ v : Fin context.variables,
          vecAt context.variables (pending.getD d {}).exps k v = t.schreyer v) ∧
      ∀ a ∈ (pending.getD d {}).sigs, ∃ t : Term (order context) f, Represents table a t
    rcases hcase d with h' | h' | h' <;> rw [h']
    · refine ⟨(hv.terms d).1, fun a ha => ?_⟩
      obtain ⟨u, hu⟩ := (hv.terms d).2 a ha
      exact ⟨u, represents_extend hT.arity hx₀ (hp d a ha) hu⟩
    · exact ⟨fun k hk => absurd hk (by simp [Pending.packed]), fun a ha => absurd ha (by simp)⟩
    · exact ⟨fun k hk => absurd hk (by simp [Pending.packed]), hresti⟩
  · obtain ⟨j, hj, rfl⟩ := hmemb6 a ha
    exact htv j hj
  · obtain ⟨j, hj, rfl⟩ := hmemb6 a ha
    obtain ⟨h1, h2⟩ := htk j hj
    rw [h1, getElem!_pos _ j h2]
    exact hsortidx _ (Array.getElem_mem h2)
  obtain ⟨d, hc⟩ := hu
  by_cases hd : d = degree
  · subst hd
    rw [hbatch] at hc
    have hh : Syzygy (order context) f u ∨ ∃ a ∈ sigs2, Represents table a u := by
      rcases hc with ⟨k, hk, h1, h2⟩ | ⟨a, ha, hlt, hr⟩
      · rcases hcov₁ k hk u h1 h2 with hs | ⟨a, ha, hr⟩
        · exact .inl hs
        · exact .inr ⟨a, hsub₂ a ha, represents_extend hT₁.arity hx₂ (hval₁ a ha) hr⟩
      · rcases hdone₂ a (Array.mem_toList_iff.2 ha) with ha' | hs
        · exact .inr ⟨a, ha', represents_extend hT.arity hx₀ hlt hr⟩
        · exact .inl (hs u hr)
    rcases hh with hs | ⟨a, ha, hr⟩
    · exact .inr (.inr hs)
    rcases mem_split cut (hsortmem a ha) with ⟨i, hi, hia⟩ | hrest
    · rcases hcov6 i hi u (hia ▸ hr) with hs | ⟨b, hb, hr'⟩
      · exact .inr (.inr hs)
      · exact .inr (.inl ⟨b, hb, hr'⟩)
    · refine .inl ⟨d, ?_⟩
      show Copy context table f (pending.getD d {}) u
      change a ∈ rest at hrest
      have he : rest.isEmpty = false := by
        rw [Bool.eq_false_iff]
        intro he
        rw [Array.isEmpty_iff] at he
        rw [he] at hrest
        simp at hrest
      rw [hdeg he]
      exact .inr ⟨a, hrest, hrestv a hrest, hr⟩
  · refine .inl ⟨d, ?_⟩
    show Copy context table f (pending.getD d {}) u
    rw [hother d hd]
    exact hc.extend hT.arity hx₀

end HexGroebnerTheory.Refines.Signature
