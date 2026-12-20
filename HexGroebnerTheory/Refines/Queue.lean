/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.Pairs
import all HexGroebner.Runtime
import all HexGroebner.Reducer
public import HexGroebnerTheory.Refines.Heap
public import HexGroebnerTheory.Refines.Basic
public import HexGroebnerTheory.Refines.Install.Bits

@[expose] public section

/-! Run semantics of the critical-pair queue operations.

Statements are about a successful run `x.run.run s = (.ok a, s')` of a
`Computation` from workspace `s` to `s'`.

* `resolve`, `push` and `pop` change only `statistics.work` in the workspace;
  `resolve` adds `key i j` to the resolved set, `push` adds a pair to the heap
  multiset and `pop` removes a key-least pair of an ordered heap.
* `chain` returns `.resolved` only with a divisor `k` (from the run of
  `ReducerIndex.divisors` in the same state) whose two connecting pairs are
  resolved, and `.proper` only under Gebauer–Möller with a divisor `k` passing
  the coordinate test `ChainProper`.
* `select` decomposes the heap multiset into the selected batch, the pruned
  pairs and the remaining heap. Pruned pairs are listed in execution order,
  each with its `chain` run as evidence, tested against the initial resolved set
  grown only by the earlier pruned pairs; the final resolved set is the initial
  one plus the keys of `.resolved` prunes.

Buchberger installation is in `HexGroebnerTheory.Refines.Buchberger`. -/

namespace HexGroebnerTheory.Refines
open Hex.Groebner Hex.Groebner.PairQueue

namespace Queue

theorem run_bind {α β : Type} (x : Computation α) (f : α → Computation β) (s : Workspace) :
    (x >>= f).run.run s = match x.run.run s with
      | (.ok a, s') => (f a).run.run s'
      | (.error e, s') => (.error e, s') := by
  simp only [ExceptT.run_bind, StateT.run_bind]
  rcases x.run.run s with ⟨_ | _, _⟩ <;> rfl

theorem bind_ok {α β : Type} {x : Computation α} {f : α → Computation β} {s s'' : Workspace}
    {b : β} :
    (x >>= f).run.run s = (.ok b, s'') ↔
      ∃ a s', x.run.run s = (.ok a, s') ∧ (f a).run.run s' = (.ok b, s'') := by
  rw [run_bind]
  rcases x.run.run s with ⟨_ | a, s'⟩
  · exact ⟨fun h => (nomatch h), fun ⟨_, _, h, _⟩ => (nomatch h)⟩
  · exact ⟨fun h => ⟨a, s', rfl, h⟩, fun ⟨_, _, h, h'⟩ => by cases h; exact h'⟩

@[simp] theorem pure_ok {α : Type} {a b : α} {s s' : Workspace} :
    (pure a : Computation α).run.run s = (.ok b, s') ↔ a = b ∧ s = s' := by
  change (Except.ok a, s) = _ ↔ _
  simp

@[simp] theorem get_ok {b : Workspace} {s s' : Workspace} :
    (get : Computation Workspace).run.run s = (.ok b, s') ↔ s = b ∧ s = s' := by
  change (Except.ok s, s) = _ ↔ _
  simp

@[simp] theorem set_ok {t s s' : Workspace} {u : PUnit} :
    (set t : Computation PUnit).run.run s = (.ok u, s') ↔ t = s' := by
  change (Except.ok PUnit.unit, t) = _ ↔ _
  simp

@[simp] theorem modify_ok {f : Workspace → Workspace} {s s' : Workspace} {u : PUnit} :
    (modify f : Computation PUnit).run.run s = (.ok u, s') ↔ f s = s' := by
  change (Except.ok PUnit.unit, f s) = _ ↔ _
  simp

@[simp] theorem throw_ok {α : Type} {e : ComputeError} {a : α} {s s' : Workspace} :
    (throw e : Computation α).run.run s = (.ok a, s') ↔ False := by
  change (Except.error e, s) = _ ↔ _
  simp

/-- `s'` differs from `s` at most in `statistics.work`. -/
def WorkOnly (s s' : Workspace) : Prop :=
  s' = { s with statistics := { s.statistics with work := s'.statistics.work } }

theorem WorkOnly.refl (s : Workspace) : WorkOnly s s := rfl

theorem WorkOnly.trans {s t u : Workspace} (h : WorkOnly s t) (h' : WorkOnly t u) :
    WorkOnly s u := by
  unfold WorkOnly at *
  rw [h']; rw [h]

theorem WorkOnly.table {s s' : Workspace} (h : WorkOnly s s') : s'.table = s.table := by
  rw [h]

theorem WorkOnly.support {s s' : Workspace} (h : WorkOnly s s') : s'.support = s.support := by
  rw [h]

theorem spend_ok {limits : Limits} {n : Nat} {s s' : Workspace} {u : Unit} :
    (Computation.spend limits n).run.run s = (.ok u, s') ↔
      s.statistics.work + n ≤ limits.work ∧
        s' = { s with statistics := { s.statistics with work := s.statistics.work + n } } := by
  unfold Computation.spend
  simp only [bind_ok, get_ok]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩
    split at h
    · exact nomatch h
    · simp only [set_ok] at h
      subst h
      exact ⟨by omega, rfl⟩
  · rintro ⟨hle, rfl⟩
    refine ⟨s, s, ⟨rfl, rfl⟩, ?_⟩
    split
    · omega
    · simp only [set_ok]

theorem spend_workOnly {limits : Limits} {n : Nat} {s s' : Workspace} {u : Unit}
    (h : (Computation.spend limits n).run.run s = (.ok u, s')) :
    WorkOnly s s' ∧ s.statistics.work ≤ s'.statistics.work := by
  obtain ⟨-, rfl⟩ := spend_ok.1 h
  exact ⟨rfl, Nat.le_add_right _ _⟩

/-- Invariant rule for a successful `for` loop over a list in `Computation`.
The invariant is indexed by the processed prefix; an early `done` must
establish it for the whole list. -/
theorem forIn_inv {α β : Type} {xs : List α} {f : α → β → Computation (ForInStep β)}
    (I : List α → β → Workspace → Prop)
    (step : ∀ pref x suff, xs = pref ++ x :: suff → ∀ b s r s', I pref b s →
      (f x b).run.run s = (.ok r, s') →
        match r with
        | .yield b' => I (pref ++ [x]) b' s'
        | .done b' => I xs b' s')
    {init : β} {s : Workspace} (h0 : I [] init s) {b : β} {s' : Workspace}
    (hrun : (forIn xs init f).run.run s = (.ok b, s')) : I xs b s' := by
  suffices ∀ pref suff, xs = pref ++ suff → ∀ init s, I pref init s →
      (forIn suff init f).run.run s = (.ok b, s') → I xs b s' from
    this [] xs rfl init s h0 hrun
  intro pref suff
  induction suff generalizing pref with
  | nil =>
    intro h init s hI hrun
    simp only [List.forIn_nil, pure_ok] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simpa [h] using hI
  | cons x suff ih =>
    intro h init s hI hrun
    simp only [List.forIn_cons, bind_ok] at hrun
    obtain ⟨r, t, hr, hrest⟩ := hrun
    have hs := step pref x suff h init s r t hI hr
    cases r with
    | done b' =>
      simp only [pure_ok] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      exact hs
    | yield b' => exact ih (pref ++ [x]) (by simp [h]) b' t hs hrest

/-- Invariant rule for a successful `foldlM` over a list in `Computation`,
indexed by the processed prefix. -/
theorem foldlM_inv {α β : Type} {xs : List α} {f : β → α → Computation β}
    (I : List α → β → Workspace → Prop)
    (step : ∀ pref x suff, xs = pref ++ x :: suff → ∀ b s b' s', I pref b s →
      (f b x).run.run s = (.ok b', s') → I (pref ++ [x]) b' s')
    {init : β} {s : Workspace} (h0 : I [] init s) {b : β} {s' : Workspace}
    (hrun : (xs.foldlM f init).run.run s = (.ok b, s')) : I xs b s' := by
  suffices ∀ pref suff, xs = pref ++ suff → ∀ init s, I pref init s →
      (suff.foldlM f init).run.run s = (.ok b, s') → I xs b s' from
    this [] xs rfl init s h0 hrun
  intro pref suff
  induction suff generalizing pref with
  | nil =>
    intro h init s hI hrun
    simp only [List.foldlM_nil, pure_ok] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simpa [h] using hI
  | cons x suff ih =>
    intro h init s hI hrun
    simp only [List.foldlM_cons, bind_ok] at hrun
    obtain ⟨r, t, hr, hrest⟩ := hrun
    exact ih (pref ++ [x]) (by simp [h]) r t (step pref x suff h init s r t hI hr) hrest

theorem key_comm (i j : Nat) : key i j = key j i := by
  simp only [key, Nat.min_comm, Nat.max_comm]

/-- Membership of a resolved key is decided by `contains`. -/
theorem contains_iff (t : PairSet) (k : Nat × Nat) : t.contains k = true ↔ k ∈ t := Iff.rfl

@[simp] theorem not_mem_empty (k : Nat × Nat) : k ∉ (∅ : PairSet) := by
  change ¬ PairSet.contains _ _ = true
  simp [PairSet.contains, Native.Install.bit, Native.Install.byte, EmptyCollection.emptyCollection]

/-- Insertion adds exactly one key. -/
theorem mem_insert_iff (t : PairSet) (a k : Nat × Nat) :
    k ∈ t.insert a ↔ k = a ∨ k ∈ t := by
  change PairSet.contains _ _ = true ↔ k = a ∨ PairSet.contains _ _ = true
  unfold PairSet.insert
  split
  · rename_i ha
    constructor
    · exact .inr
    · rintro (rfl | h)
      · exact ha
      · exact h
  · generalize hrows : (if a.2 < t.rows.size then t.rows
      else t.rows ++ Array.replicate (a.2 + 1 - t.rows.size) ByteArray.empty) = rows
    have hsz : a.2 < rows.size := by
      rw [← hrows]; split
      · assumption
      · simp; omega
    have hrow : ∀ j, rows.getD j .empty = t.rows.getD j .empty := by
      intro j
      rw [← hrows]
      split
      · rfl
      · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.getElem?_replicate]
        split
        · rfl
        · split <;> simp [Array.getElem?_eq_none (by omega : t.rows.size ≤ j)]
    unfold PairSet.contains
    simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
      Array.size_setIfInBounds]
    by_cases hk : a.2 = k.2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), ite_eq_left_of_eq_true _ _ (eq_true hsz), Option.getD_some]
      rw [Native.Install.bit_mark, ← hk]
      have := hrow a.2
      simp only [Array.getD_eq_getD_getElem?] at this
      rw [this]
      constructor
      · intro h
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        · left; simp at h; exact Prod.ext h hk.symm
        · exact .inr h
      · rintro (rfl | h)
        · simp
        · simp [h]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk), ite_eq_right_of_eq_false _ _ (eq_false hk)]
      have := hrow k.2
      simp only [Array.getD_eq_getD_getElem?] at this
      rw [this]
      constructor
      · exact .inr
      · rintro (rfl | h)
        · exact absurd rfl hk
        · exact h

/-- Inserting the set bits below `bound` of a row. -/
theorem mem_insertBits_iff (t : PairSet) (j : Nat) (row : ByteArray) (bound : Nat) (k : Nat × Nat) :
    k ∈ t.insertBits j row bound ↔ k ∈ t ∨ (k.2 = j ∧ k.1 < bound ∧ Native.Install.bit row k.1 = true) := by
  induction bound with
  | zero => simp [PairSet.insertBits]
  | succ b ih =>
    simp only [PairSet.insertBits]
    split
    · rename_i hb
      rw [mem_insert_iff, ih]
      constructor
      · rintro (rfl | h | ⟨h1, h2, h3⟩)
        · exact .inr ⟨rfl, by omega, hb⟩
        · exact .inl h
        · exact .inr ⟨h1, by omega, h3⟩
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact .inr (.inl h)
        · by_cases hk : k.1 = b
          · exact .inl (Prod.ext hk h1)
          · exact .inr (.inr ⟨h1, by omega, h3⟩)
    · rename_i hb
      rw [ih]
      constructor
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact .inl h
        · exact .inr ⟨h1, by omega, h3⟩
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact .inl h
        · have : k.1 ≠ b := fun he => by rw [he] at h3; simp [h3] at hb
          exact .inr ⟨h1, by omega, h3⟩

/-- Inserting a row adds exactly the keys `(i, j)` of its set bits `i`. -/
theorem mem_insertRow_iff (t : PairSet) (j : Nat) (row : ByteArray) (count : Nat) (k : Nat × Nat) :
    k ∈ t.insertRow j row count ↔ k ∈ t ∨ (k.2 = j ∧ Native.Install.bit row k.1 = true) := by
  unfold PairSet.insertRow
  split
  · rename_i hempty
    simp only [beq_iff_eq] at hempty
    generalize hrows : (if j < t.rows.size then t.rows
      else t.rows ++ Array.replicate (j + 1 - t.rows.size) ByteArray.empty) = rows
    have hsz : j < rows.size := by
      rw [← hrows]; split
      · assumption
      · simp; omega
    have hrow : ∀ j', rows.getD j' .empty = t.rows.getD j' .empty := by
      intro j'
      rw [← hrows]
      split
      · rfl
      · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.getElem?_replicate]
        split
        · rfl
        · split <;> simp [Array.getElem?_eq_none (by omega : t.rows.size ≤ j')]
    change PairSet.contains _ _ = true ↔ PairSet.contains _ _ = true ∨ _
    unfold PairSet.contains
    simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    by_cases hk : j = k.2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), ite_eq_left_of_eq_true _ _ (eq_true hsz), Option.getD_some]
      have hold : Native.Install.bit (t.rows[k.2]?.getD ByteArray.empty) k.1 = false := by
        apply Native.Install.bit_size
        have := hempty
        rw [hk] at this
        simp only [Array.getD_eq_getD_getElem?] at this
        omega
      rw [hold]
      constructor
      · intro h; exact .inr ⟨hk.symm, h⟩
      · rintro (h | ⟨-, h⟩)
        · simp at h
        · exact h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
      have := hrow k.2
      simp only [Array.getD_eq_getD_getElem?] at this
      rw [this]
      constructor
      · exact .inl
      · rintro (h | ⟨h1, -⟩)
        · exact h
        · exact absurd h1.symm hk
  · rw [mem_insertBits_iff]
    constructor
    · rintro (h | ⟨h1, -, h3⟩)
      · exact .inl h
      · exact .inr ⟨h1, h3⟩
    · rintro (h | ⟨h1, h3⟩)
      · exact .inl h
      · refine .inr ⟨h1, ?_, h3⟩
        by_contra hge
        rw [Native.Install.bit_size (by omega)] at h3
        simp at h3

/-- `resolve` inserts `key i j`, keeps the other queue fields and only charges
work. -/
theorem resolve_ok {limits : Limits} {queue queue' : PairQueue} {i j : Nat} {s s' : Workspace}
    (h : (resolve limits queue i j).run.run s = (.ok queue', s')) :
    queue' = { queue with resolved := queue.resolved.insert (key i j) } ∧
      WorkOnly s s' ∧ s.statistics.work ≤ s'.statistics.work := by
  unfold resolve at h
  simp only [bind_ok, pure_ok] at h
  obtain ⟨u, t, ht, rfl, rfl⟩ := h
  exact ⟨rfl, spend_workOnly ht⟩

/-- After `resolve`, `key i j` is resolved and every old key stays resolved. -/
theorem resolve_mem {limits : Limits} {queue queue' : PairQueue} {i j : Nat} {s s' : Workspace}
    (h : (resolve limits queue i j).run.run s = (.ok queue', s')) :
    key i j ∈ queue'.resolved ∧ ∀ k ∈ queue.resolved, k ∈ queue'.resolved := by
  obtain ⟨rfl, -⟩ := resolve_ok h
  exact ⟨(mem_insert_iff _ _ _).2 (.inl rfl), fun k hk => (mem_insert_iff _ _ _).2 (.inr hk)⟩

open PairHeap

/-- `push` melds a single-pair heap into the queue and only charges work. -/
theorem push_ok {limits : Limits} {queue queue' : PairQueue} {pair : QueuedPair}
    {s s' : Workspace} (h : (push limits queue pair).run.run s = (.ok queue', s')) :
    queue' = { queue with heap := queue.heap.meld (.node 1 1 pair .empty .empty) } ∧
      WorkOnly s s' ∧ s.statistics.work ≤ s'.statistics.work := by
  unfold push at h
  simp only [bind_ok, pure_ok] at h
  obtain ⟨u, t, ht, rfl, rfl⟩ := h
  exact ⟨rfl, spend_workOnly ht⟩

/-- `push` adds the pair to the heap multiset and preserves both heap invariants. -/
theorem push_heap {limits : Limits} {queue queue' : PairQueue} {pair : QueuedPair}
    {s s' : Workspace} (h : (push limits queue pair).run.run s = (.ok queue', s')) :
    toMultiset queue'.heap = pair ::ₘ toMultiset queue.heap ∧
      (Ordered queue.heap → Ordered queue'.heap) ∧ (WF queue.heap → WF queue'.heap) := by
  obtain ⟨rfl, -⟩ := push_ok h
  refine ⟨?_, fun o => o.meld (ordered_single pair), fun w => w.meld (wf_single pair)⟩
  simp [toMultiset_meld, ← Multiset.singleton_add, add_comm]

/-- `pop` on an empty heap returns `none` and changes nothing; on a nonempty heap
it returns the root, the remaining heap is the meld of its children, and only
work is charged. -/
theorem pop_ok {limits : Limits} {queue queue' : PairQueue} {o : Option QueuedPair}
    {s s' : Workspace} (h : (pop limits queue).run.run s = (.ok (o, queue'), s')) :
    (queue.heap = .empty ∧ o = none ∧ queue' = queue ∧ s' = s) ∨
      (∃ r count pair left right, queue.heap = .node r count pair left right ∧
        o = some pair ∧ queue' = { queue with heap := left.meld right } ∧
        WorkOnly s s' ∧ s.statistics.work ≤ s'.statistics.work) := by
  unfold pop at h
  split at h
  · rename_i hh
    simp only [pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact .inl ⟨hh, rfl, rfl, rfl⟩
  · rename_i r count pair left right hh
    simp only [bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨u, t, ht, ⟨rfl, rfl⟩, rfl⟩ := h
    exact .inr ⟨r, count, pair, left, right, hh, rfl, rfl, spend_workOnly ht⟩

/-- Semantics of `pop` on a well-formed ordered heap: with no pair left it
returns `none`; otherwise it returns a key-least pair `p` and the remaining
heap is the old multiset with `p` removed. The other queue fields are kept,
both invariants are preserved, and only work is charged. -/
theorem pop_heap {limits : Limits} {queue queue' : PairQueue} {o : Option QueuedPair}
    {s s' : Workspace} (h : (pop limits queue).run.run s = (.ok (o, queue'), s')) :
    queue'.resolved = queue.resolved ∧ queue'.active = queue.active ∧
      queue'.leads = queue.leads ∧ queue'.frontier = queue.frontier ∧
      WorkOnly s s' ∧ s.statistics.work ≤ s'.statistics.work ∧
      (Ordered queue.heap → Ordered queue'.heap) ∧ (WF queue.heap → WF queue'.heap) ∧
      (toMultiset queue.heap = 0 → o = none ∧ queue' = queue ∧ s' = s) ∧
      (toMultiset queue.heap ≠ 0 → ∃ p, o = some p ∧ queue.heap.first? = some p ∧
        toMultiset queue.heap = p ::ₘ toMultiset queue'.heap ∧
        (Ordered queue.heap → ∀ q ∈ toMultiset queue.heap, sortKey p ≤ sortKey q)) := by
  rcases pop_ok h with ⟨hh, rfl, rfl, rfl⟩ | ⟨r, count, pair, left, right, hh, rfl, rfl, hw, hle⟩
  · refine ⟨rfl, rfl, rfl, rfl, WorkOnly.refl _, le_rfl, id, id, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
    intro hne; simp [hh] at hne
  · refine ⟨rfl, rfl, rfl, rfl, hw, hle, fun o => ?_, fun w => ?_, ?_, ?_⟩
    · rw [hh] at o; exact o.2.1.meld o.2.2
    · rw [hh] at w; exact w.2.2.2.1.meld w.2.2.2.2
    · intro h0; simp [hh] at h0
    · intro _
      refine ⟨pair, rfl, by rw [hh]; rfl, by rw [hh, toMultiset_node, toMultiset_meld], ?_⟩
      intro o
      rw [hh] at o ⊢
      exact o.root

/-- `ReducerIndex.divisors` changes only the work counter. -/
theorem divisors_workOnly {context : Context} {limits : Limits} {index : ReducerIndex}
    {monomial : Nat} {ks : Array Nat} {s s' : Workspace}
    (h : (index.divisors context limits monomial).run.run s = (.ok ks, s')) : WorkOnly s s' := by
  simp only [ReducerIndex.divisors] at h
  obtain rfl := congrArg Prod.snd h
  rfl

/-- The leading monomial identifier of basis entry `i`, as the queue reads it. -/
def lead (basis : Array BasisElement) (i : Nat) : Nat := basis[i]!.polynomial.monomial 0

/-- The queued form of a critical pair: its indices, sugar and priority. -/
def queued (p : CriticalPair) : QueuedPair := ⟨p.left, p.right, p.sugar, p.priority⟩

/-- `combine` changes only the table and the work counter. -/
theorem combine_support {limits : Limits} {operation : MonomialTable.Operation}
    {a b lcm : Nat} {v v' : Workspace}
    (h : (Computation.combine limits operation a b).run.run v = (.ok lcm, v')) :
    v'.support = v.support := by
  simp only [Computation.combine, Computation.tableResult] at h
  obtain rfl := congrArg Prod.snd h
  simp only [ExceptT.run, ExceptT.mk, StateT.run]
  split <;> rfl

end Queue

namespace Coverage

/-- Tables related by a sequence of successful LCM interning steps. -/
inductive Combines (limits : Limits) : MonomialTable → MonomialTable → Prop
  | refl (T : MonomialTable) : Combines limits T T
  | step {T T' : MonomialTable} {v v' : Workspace} {a b l : Nat} : v.table = T →
      (Computation.combine limits .lcm a b).run.run v = (.ok l, v') →
      Combines limits v'.table T' → Combines limits T T'

theorem Combines.trans {limits : Limits} {T T' T'' : MonomialTable}
    (h : Combines limits T T') (h' : Combines limits T' T'') : Combines limits T T'' := by
  induction h with
  | refl => exact h'
  | step hv hc _ ih => exact .step hv hc (ih h')

theorem Combines.single {limits : Limits} {v v' : Workspace} {a b l : Nat}
    (hc : (Computation.combine limits .lcm a b).run.run v = (.ok l, v')) :
    Combines limits v.table v'.table :=
  .step rfl hc (.refl _)

end Coverage

namespace Queue
open PairHeap
open Coverage (Combines)

/-- Divisor `k` resolves `pair` by the chain criterion: it is neither endpoint and
both connecting pairs are resolved. -/
def ChainResolved (resolved : PairSet) (pair : CriticalPair) (k : Nat) :
    Prop :=
  k ≠ pair.left ∧ k ≠ pair.right ∧ key pair.left k ∈ resolved ∧ key k pair.right ∈ resolved

/-- Divisor `k` gives a proper-LCM chain for `pair` in table `table` with `n`
variables: it is neither endpoint and, for each endpoint, some coordinate of the
pair LCM exceeds both the endpoint's and `k`'s leading exponents. Together with
divisibility of the pair LCM by the leading monomial of `k` (from the reducer
index), both connecting LCMs strictly divide the pair LCM. -/
def ChainProper (n : Nat) (table : MonomialTable) (basis : Array BasisElement)
    (pair : CriticalPair) (k : Nat) : Prop :=
  k ≠ pair.left ∧ k ≠ pair.right ∧
    (∃ i < n, max (table.exponent (lead basis pair.left) i).toNat
      (table.exponent (lead basis k) i).toNat < (table.exponent pair.lcm i).toNat) ∧
    (∃ i < n, max (table.exponent (lead basis pair.right) i).toNat
      (table.exponent (lead basis k) i).toNat < (table.exponent pair.lcm i).toNat)

private theorem uint64_max_lt {a b c : UInt64} (h : max a b < c) :
    max a.toNat b.toNat < c.toNat := by
  rw [UInt64.lt_iff_toNat_lt] at h
  have e : (max a b).toNat = max a.toNat b.toNat := by
    change (if a ≤ b then b else a).toNat = _
    split <;> rename_i hab <;> simp only [UInt64.le_iff_toNat_le] at hab <;> omega
  rw [← e]; exact h

private theorem mem_of_split {α : Type} {xs pref suff : List α} {x : α}
    (h : xs = pref ++ x :: suff) : x ∈ xs := by
  simp [h]

/-- The proper-LCM test's flags are witnessed by coordinates below `n`. -/
theorem proper_spec (table : MonomialTable) (n lcm middle left right : Nat) :
    ((Native.Leads.proper table n lcm middle left right).1 = true → ∃ i < n,
      max (table.exponent left i).toNat (table.exponent middle i).toNat <
        (table.exponent lcm i).toNat) ∧
    ((Native.Leads.proper table n lcm middle left right).2 = true → ∃ i < n,
      max (table.exponent right i).toNat (table.exponent middle i).toNat <
        (table.exponent lcm i).toNat) := by
  show ((Native.Leads.properPortable table n lcm middle left right).1 = true → _) ∧
    ((Native.Leads.properPortable table n lcm middle left right).2 = true → _)
  unfold Native.Leads.properPortable
  suffices ∀ (L : List Nat) (b : Bool × Bool), (∀ i ∈ L, i < n) →
      (b.1 = true → ∃ i < n, max (table.exponent left i).toNat (table.exponent middle i).toNat <
        (table.exponent lcm i).toNat) →
      (b.2 = true → ∃ i < n, max (table.exponent right i).toNat (table.exponent middle i).toNat <
        (table.exponent lcm i).toNat) →
      ((L.foldl (fun b i =>
        (b.1 || max (table.exponent left i) (table.exponent middle i) < table.exponent lcm i,
          b.2 || max (table.exponent right i) (table.exponent middle i) < table.exponent lcm i)) b).1 =
          true → ∃ i < n, max (table.exponent left i).toNat (table.exponent middle i).toNat <
            (table.exponent lcm i).toNat) ∧
      ((L.foldl (fun b i =>
        (b.1 || max (table.exponent left i) (table.exponent middle i) < table.exponent lcm i,
          b.2 || max (table.exponent right i) (table.exponent middle i) < table.exponent lcm i)) b).2 =
          true → ∃ i < n, max (table.exponent right i).toNat (table.exponent middle i).toNat <
            (table.exponent lcm i).toNat) from
    this _ _ (fun i hi => List.mem_range.1 hi) (by simp) (by simp)
  intro L
  induction L with
  | nil => intro b _ h1 h2; exact ⟨h1, h2⟩
  | cons i L ih =>
    intro b hL h1 h2
    have hi := hL i List.mem_cons_self
    refine ih _ (fun j hj => hL j (List.mem_cons_of_mem _ hj)) ?_ ?_
    · intro h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact h1 h
      · exact ⟨i, hi, uint64_max_lt h⟩
    · intro h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact h2 h
      · exact ⟨i, hi, uint64_max_lt h⟩

/-- Evidence returned by a successful `chain`. It changes only the work
counter. If it returns `.resolved`, some identifier `k` returned by the run of
`ReducerIndex.divisors` on the pair LCM in the same state resolves the pair by
`ChainResolved`. If it returns `.proper`, Gebauer–Möller is enabled and some
returned `k` satisfies `ChainProper` over the state's table. -/
theorem chain_ok {context : Context} {limits : Limits} {queue : PairQueue}
    {index : ReducerIndex} {basis : Array BasisElement} {pair : CriticalPair}
    {r : PairCriterion} {s s' : Workspace}
    (h : (chain context limits queue index basis pair).run.run s = (.ok r, s')) :
    WorkOnly s s' ∧ ∃ ks s₁, (index.divisors context limits pair.lcm).run.run s = (.ok ks, s₁) ∧
      (r = .resolved → ∃ k ∈ ks, ChainResolved queue.resolved pair k) ∧
      (r = .proper → limits.gebauerMoller = true ∧
        ∃ k ∈ ks, ChainProper context.variables s.table basis pair k) := by
  unfold chain at h
  simp only [bind_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, ks, s₁, hks, h⟩ := h
  have hw₁ := divisors_workOnly hks
  obtain ⟨⟨o, u⟩, s₂, hloop, hfin⟩ := h
  rw [← Array.forIn_toList] at hloop
  have inv := forIn_inv (fun _ (b : Option PairCriterion × Unit) t => WorkOnly s₁ t ∧
      (b.1 = none ∨ (b.1 = some .resolved ∧ ∃ k ∈ ks, ChainResolved queue.resolved pair k) ∨
        (b.1 = some .proper ∧ limits.gebauerMoller = true ∧
          ∃ k ∈ ks, ChainProper context.variables s.table basis pair k))) ?_
    ⟨WorkOnly.refl _, .inl rfl⟩ hloop
  · obtain ⟨hw₂, hcases⟩ := inv
    refine ⟨hw₁.trans (hw₂.trans ?_), ks, s₁, hks, ?_, ?_⟩
    · split at hfin <;> (simp only [pure_ok] at hfin; rw [hfin.2]; exact WorkOnly.refl _)
    · intro hr
      rcases hcases with hn | ⟨_, hk⟩ | ⟨ho, -⟩
      · simp only at hn; rw [hn] at hfin; simp only [pure_ok] at hfin
        rw [← hfin.1] at hr; cases hr
      · exact hk
      · simp only at ho; rw [ho] at hfin; simp only [pure_ok] at hfin
        rw [← hfin.1] at hr; cases hr
    · intro hr
      rcases hcases with hn | ⟨ho, -⟩ | ⟨_, hk⟩
      · simp only at hn; rw [hn] at hfin; simp only [pure_ok] at hfin
        rw [← hfin.1] at hr; cases hr
      · simp only at ho; rw [ho] at hfin; simp only [pure_ok] at hfin
        rw [← hfin.1] at hr; cases hr
      · exact hk
  · rintro pref k suff hxs b t res t' ⟨hw, -⟩ hbody
    have hk : k ∈ ks := Array.mem_def.2 (mem_of_split hxs)
    split at hbody
    · simp only [pure_ok] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      exact ⟨hw, .inl rfl⟩
    · rename_i hends
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hends
      simp only [bind_ok] at hbody
      obtain ⟨_, t₁, hsp, hbody⟩ := hbody
      have hw' := hw.trans (spend_workOnly hsp).1
      split at hbody
      · rename_i hres
        simp only [pure_ok] at hbody
        obtain ⟨rfl, rfl⟩ := hbody
        simp only [Bool.and_eq_true, contains_iff] at hres
        exact ⟨hw', .inr (.inl ⟨rfl, k, hk, hends.1, hends.2, hres.1, hres.2⟩)⟩
      · split at hbody
        · simp only [pure_ok] at hbody
          obtain ⟨rfl, rfl⟩ := hbody
          exact ⟨hw', .inl rfl⟩
        · rename_i hgm
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hgm
          simp only [bind_ok] at hbody
          obtain ⟨_, t₂, hsp₂, hbody⟩ := hbody
          have hw'' := hw'.trans (spend_workOnly hsp₂).1
          obtain ⟨hl, hr⟩ := proper_spec s.table context.variables pair.lcm (lead basis k)
            (lead basis pair.left) (lead basis pair.right)
          split at hbody
          · rename_i hboth
            simp only [pure_ok] at hbody
            obtain ⟨rfl, rfl⟩ := hbody
            simp only [Bool.and_eq_true] at hboth
            exact ⟨hw'', .inr (.inr ⟨rfl, hgm, k, hk, hends.1, hends.2, hl hboth.1, hr hboth.2⟩)⟩
          · simp only [pure_ok] at hbody
            obtain ⟨rfl, rfl⟩ := hbody
            exact ⟨hw'', .inl rfl⟩

/-- The resolved set `r` consists of the keys of `base` and the keys of the
pairs in `pruned` whose chain was `.resolved`. -/
def Grows (base r : PairSet)
    (pruned : List (CriticalPair × PairCriterion)) : Prop :=
  ∀ k, k ∈ r ↔ k ∈ base ∨ ∃ x ∈ pruned, x.2 = .resolved ∧ k = key x.1.left x.1.right

/-- `pair` left the queue with its LCM interned by a `combine` from a table
reached from `T₀` by LCM interning, and was then tested by `chain` with result
`c` against a queue whose resolved set grows `base` by the earlier pruned pairs
`prior` (`Grows`); the later interning steps lead to `T₁`. -/
def Tested (context : Context) (limits : Limits) (index : ReducerIndex)
    (basis : Array BasisElement) (T₀ T₁ : MonomialTable) (base : PairSet)
    (prior : List (CriticalPair × PairCriterion)) (pair : CriticalPair) (c : PairCriterion) :
    Prop :=
  ∃ q v v' t', Combines limits T₀ v.table ∧
    (Computation.combine limits .lcm (lead basis pair.left) (lead basis pair.right)).run.run v =
      (.ok pair.lcm, v') ∧ Grows base q.resolved prior ∧
    (chain context limits q index basis pair).run.run v' = (.ok c, t') ∧ Combines limits v'.table T₁

theorem Tested.mono {context : Context} {limits : Limits} {index : ReducerIndex}
    {basis : Array BasisElement} {T₀ T₁ T₂ : MonomialTable} {base : PairSet}
    {prior : List (CriticalPair × PairCriterion)} {pair : CriticalPair} {c : PairCriterion}
    (h : Tested context limits index basis T₀ T₁ base prior pair c) (h' : Combines limits T₁ T₂) :
    Tested context limits index basis T₀ T₂ base prior pair c := by
  obtain ⟨q, v, v', t', h1, h2, h3, h4, h5⟩ := h
  exact ⟨q, v, v', t', h1, h2, h3, h4, h5.trans h'⟩

open Multiset in
/-- The contract of a successful `select` from `(queue, s)` to `(selected, queue', s')`.
`pruned` lists the pruned pairs in execution order with their `chain` results.
Each was tested against the initial resolved set grown by the earlier pruned
pairs only, so resolved chains cite keys resolved before them. -/
structure Selection (context : Context) (limits : Limits) (index : ReducerIndex)
    (basis : Array BasisElement) (queue : PairQueue) (s : Workspace)
    (selected : Array CriticalPair) (pruned : List (CriticalPair × PairCriterion))
    (queue' : PairQueue) (s' : Workspace) : Prop where
  wf : WF queue'.heap
  ordered : Ordered queue.heap → Ordered queue'.heap
  active : queue'.active = queue.active
  leads : queue'.leads = queue.leads
  frontier : queue'.frontier = queue.frontier
  /-- The table changes only by interning the LCMs of the popped pairs. -/
  table : Combines limits s.table s'.table
  support : s'.support = s.support
  /-- The old heap is the queued forms of the selected batch, of the pruned
  pairs and the new heap. -/
  split : toMultiset queue.heap = ((selected.toList.map queued : List QueuedPair) : Multiset QueuedPair) +
    ((pruned.map (queued ∘ Prod.fst) : List QueuedPair) : Multiset QueuedPair) + toMultiset queue'.heap
  /-- The `j`-th pruned pair had a `.resolved` or `.proper` chain, tested after
  the first `j` pruned pairs. -/
  tested : ∀ j (hj : j < pruned.length), pruned[j].2 ≠ .keep ∧
    Tested context limits index basis s.table s'.table queue.resolved (pruned.take j) pruned[j].1
      pruned[j].2
  /-- The new resolved set is the old one plus the keys of resolved prunes. -/
  resolved : Grows queue.resolved queue'.resolved pruned
  keep : ∀ p ∈ selected, ∃ j ≤ pruned.length,
    Tested context limits index basis s.table s'.table queue.resolved (pruned.take j) p .keep
  priority : ∀ p ∈ selected, ∀ q ∈ selected, p.priority = q.priority
  /-- Selection from a nonempty heap removes at least one pair. -/
  progress : toMultiset queue.heap ≠ 0 →
    card (toMultiset queue'.heap) < card (toMultiset queue.heap)

private theorem card_lt {old cur pruned : Multiset QueuedPair} {sel : Array CriticalPair}
    (hsplit : old = ((sel.toList.map queued : List QueuedPair) : Multiset QueuedPair) + pruned + cur)
    (h : 0 < sel.size ∨ pruned ≠ 0 ∨ cur = 0) (hne : old ≠ 0) :
    Multiset.card cur < Multiset.card old := by
  have hc := congrArg Multiset.card hsplit
  simp only [Multiset.card_add, Multiset.coe_card, List.length_map, Array.length_toList] at hc
  rcases h with h | h | h
  · omega
  · have : Multiset.card pruned ≠ 0 := by simpa using h
    omega
  · subst h
    have : Multiset.card old ≠ 0 := by simpa using hne
    simp only [Multiset.card_zero] at hc ⊢
    omega

private theorem split_push {old cur pruned : Multiset QueuedPair} {sel : Array CriticalPair}
    {p : CriticalPair} {next : Multiset QueuedPair}
    (hsplit : old = ((sel.toList.map queued : List QueuedPair) : Multiset QueuedPair) + pruned + cur)
    (hcur : cur = queued p ::ₘ next) :
    old = (((sel.push p).toList.map queued : List QueuedPair) : Multiset QueuedPair) + pruned + next := by
  rw [hsplit, hcur, Array.toList_push, List.map_append, ← Multiset.coe_add]
  simp only [List.map_cons, List.map_nil, ← Multiset.singleton_add, Multiset.coe_singleton]
  ac_rfl

private theorem split_prune {old cur : Multiset QueuedPair} {sel : Array CriticalPair}
    {ps : List (CriticalPair × PairCriterion)} {p : CriticalPair} {c : PairCriterion}
    {next : Multiset QueuedPair}
    (hsplit : old = ((sel.toList.map queued : List QueuedPair) : Multiset QueuedPair) +
      ((ps.map (queued ∘ Prod.fst) : List QueuedPair) : Multiset QueuedPair) + cur)
    (hcur : cur = queued p ::ₘ next) :
    old = ((sel.toList.map queued : List QueuedPair) : Multiset QueuedPair) +
      (((ps ++ [(p, c)]).map (queued ∘ Prod.fst) : List QueuedPair) : Multiset QueuedPair) + next := by
  rw [hsplit, hcur, List.map_append, ← Multiset.coe_add]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, ← Multiset.singleton_add,
    Multiset.coe_singleton]
  ac_rfl

private theorem indexed_push {α : Type} {P : List α → α → Prop} {ps : List α} {x : α}
    (h : ∀ j (hj : j < ps.length), P (ps.take j) ps[j]) (hx : P ps x) :
    ∀ j (hj : j < (ps ++ [x]).length), P ((ps ++ [x]).take j) (ps ++ [x])[j] := by
  intro j hj
  by_cases hl : j < ps.length
  · rw [List.getElem_append_left hl, List.take_append_of_le_length hl.le]
    exact h j hl
  · have hj' : j = ps.length := by simp at hj; omega
    subst hj'
    rw [List.getElem_append_right (Nat.le_refl _), List.take_append_of_le_length (Nat.le_refl _),
      List.take_length]
    simpa using hx

private theorem keep_push {α : Type} {Q : List α → Prop} {ps : List α} {x : α}
    (h : ∃ j ≤ ps.length, Q (ps.take j)) : ∃ j ≤ (ps ++ [x]).length, Q ((ps ++ [x]).take j) := by
  obtain ⟨j, hj, hq⟩ := h
  refine ⟨j, by simp; omega, ?_⟩
  rw [List.take_append_of_le_length hj]
  exact hq

/-- Semantics of `select` on a well-formed heap: some ordered list of pruned
pairs satisfies `Selection`. -/
theorem select_ok {context : Context} {limits : Limits} {queue queue' : PairQueue}
    {index : ReducerIndex} {basis : Array BasisElement} {selected : Array CriticalPair}
    {s s' : Workspace} {previous : Option Nat} (wf : WF queue.heap)
    (h : (select context limits queue index basis previous).run.run s = (.ok (selected, queue'), s')) :
    ∃ pruned, Selection context limits index basis queue s selected pruned queue' s' := by
  unfold select at h
  simp only [bind_ok] at h
  obtain ⟨⟨qu, sel, pr⟩, t, hloop, hfin⟩ := h
  simp only [pure_ok, Prod.mk.injEq] at hfin
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hfin
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at hloop
  have inv := forIn_inv (fun pref (b : PairQueue × Array CriticalPair × Option Nat) t =>
      WF b.1.heap ∧ (Ordered queue.heap → Ordered b.1.heap) ∧ b.1.active = queue.active ∧
      b.1.leads = queue.leads ∧ b.1.frontier = queue.frontier ∧ Combines limits s.table t.table ∧
      t.support = s.support ∧
      (∃ ps : List (CriticalPair × PairCriterion),
        toMultiset queue.heap = ((b.2.1.toList.map queued : List QueuedPair) : Multiset QueuedPair) +
          ((ps.map (queued ∘ Prod.fst) : List QueuedPair) : Multiset QueuedPair) + toMultiset b.1.heap ∧
        (∀ j (hj : j < ps.length), ps[j].2 ≠ .keep ∧
          Tested context limits index basis s.table t.table queue.resolved (ps.take j) ps[j].1 ps[j].2) ∧
        Grows queue.resolved b.1.resolved ps ∧
        (∀ p ∈ b.2.1, ∃ j ≤ ps.length,
          Tested context limits index basis s.table t.table queue.resolved (ps.take j) p .keep)) ∧
      (∀ d, b.2.2 = some d → 0 < b.2.1.size ∧ ∀ p ∈ b.2.1, p.priority = d) ∧
      (b.2.2 = none → b.2.1 = #[]) ∧
      (pref ≠ [] → toMultiset queue.heap ≠ 0 →
        Multiset.card (toMultiset b.1.heap) < Multiset.card (toMultiset queue.heap))) ?_
    ⟨wf, id, rfl, rfl, rfl, .refl _, rfl, ⟨[], by simp, by simp, by simp [Grows], by simp⟩, by simp,
      fun _ => rfl, by simp⟩ hloop
  · clear hloop
    obtain ⟨hwf, hord, hact, hlds, hfro, htab, hsup, ⟨ps, hsplit, hps, hgrow, hkeep⟩, hpri, hnone,
      hprog⟩ := inv
    dsimp only at *
    have hlen : queue.heap.size = Multiset.card (toMultiset queue.heap) := wf.size_eq
    refine ⟨ps, hwf, hord, hact, hlds, hfro, htab, hsup, hsplit, hps, hgrow, hkeep, ?_, ?_⟩
    · intro p hp q hq
      cases hpr : pr with
      | none => rw [hnone hpr] at hp; simp at hp
      | some d => rw [(hpri d hpr).2 p hp, (hpri d hpr).2 q hq]
    · intro hne
      apply hprog _ hne
      have : Multiset.card (toMultiset queue.heap) ≠ 0 := by simpa using hne
      cases hc : queue.heap.size with
      | zero => omega
      | succ n => simp
  · rintro pref x suff hxs ⟨qu, sel, pr⟩ t res t' ⟨hwf, hord, hact, hlds, hfro, htab, hsup,
      ⟨ps, hsplit, hps, hgrow, hkeep⟩, hpri, hnone, hprog⟩ hbody
    dsimp only at hbody
    split at hbody
    · rename_i hstop
      simp only [pure_ok] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      refine ⟨hwf, hord, hact, hlds, hfro, htab, hsup, ⟨ps, hsplit, hps, hgrow, hkeep⟩, hpri, hnone,
        fun _ hne => card_lt hsplit ?_ hne⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, PairHeap.isEmpty_iff] at hstop
      rcases hstop with h | h
      · exact .inr (.inr h)
      · exact .inl (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_trans (Nat.le_max_left _ _) h.1))
    · rename_i hgo
      simp only [Bool.or_eq_true, PairHeap.isEmpty_iff, not_or] at hgo
      rcases Option.eq_none_or_eq_some pr with rfl | ⟨d, rfl⟩
      on_goal 2 =>
        dsimp only at hbody
        split at hbody
        on_goal 1 =>
          simp only [pure_ok] at hbody
          obtain ⟨rfl, rfl⟩ := hbody
          refine ⟨hwf, hord, hact, hlds, hfro, htab, hsup, ⟨ps, hsplit, hps, hgrow, hkeep⟩, hpri,
            hnone, fun _ hne => card_lt hsplit (.inl (hpri d rfl).1) hne⟩
        rename_i hfirst
        have hsel : ∀ p, qu.heap.first? = some p → ∀ q ∈ sel, q.priority = p.priority := by
          intro p hp q hq
          rw [hp] at hfirst
          simp only [Option.any_some, bne_iff_ne, ne_eq, Decidable.not_not] at hfirst
          rw [(hpri d rfl).2 q hq, hfirst]
        clear hfirst
      on_goal 1 =>
        dsimp only at hbody
        have hsel : ∀ p, qu.heap.first? = some p → ∀ q ∈ sel, q.priority = p.priority := by
          intro p _ q hq
          have h0 : sel = #[] := hnone rfl
          rw [h0] at hq
          simp at hq
      all_goals
        simp only [bind_ok] at hbody
        obtain ⟨⟨o, next⟩, t₁, hpop, hbody⟩ := hbody
        obtain ⟨hres₁, hact₁, hlds₁, hfro₁, hw₁, -, hord₁, hwf₁, -, hne⟩ := pop_heap hpop
        obtain ⟨p, rfl, hfp, hmp, -⟩ := hne hgo.1
        dsimp only at hbody
        simp only [bind_ok] at hbody
        obtain ⟨lcm, t₁', hcomb, hbody⟩ := hbody
        obtain ⟨c, t₂, hchain, hbody⟩ := hbody
        have hw₂ := (chain_ok hchain).1
        have hct : Combines limits t.table t₂.table := by
          rw [hw₂.table, ← hw₁.table]; exact Combines.single hcomb
        have htab₂ : Combines limits s.table t₂.table := htab.trans hct
        have hsup₂ : t₂.support = s.support :=
          hw₂.support.trans ((combine_support hcomb).trans (hw₁.support.trans hsup))
        rw [← hres₁] at hgrow
        have htested : Tested context limits index basis s.table t₂.table queue.resolved ps
            ⟨p.left, p.right, lcm, p.sugar, p.priority⟩ c :=
          ⟨next, t₁, t₁', t₂, by rw [hw₁.table]; exact htab, hcomb, hgrow, hchain,
            by rw [hw₂.table]; exact .refl _⟩
        generalize hpair : (⟨p.left, p.right, lcm, p.sugar, p.priority⟩ : CriticalPair) = pair at hbody htested
        have hmp' : toMultiset qu.heap = queued pair ::ₘ toMultiset next.heap := by
          rw [← hpair]; exact hmp
        have hpp : pair.priority = p.priority := by rw [← hpair]
        have mono₂ : ∀ {T : MonomialTable}, Combines limits t₂.table T →
            (∀ j (hj : j < ps.length), ps[j].2 ≠ .keep ∧
              Tested context limits index basis s.table T queue.resolved (ps.take j) ps[j].1 ps[j].2) ∧
            (∀ q ∈ sel, ∃ j ≤ ps.length,
              Tested context limits index basis s.table T queue.resolved (ps.take j) q .keep) ∧
            Tested context limits index basis s.table T queue.resolved ps pair c := fun hT =>
          ⟨fun j hj => (hps j hj).imp_right fun h => Tested.mono h (hct.trans hT),
            fun q hq => (hkeep q hq).imp fun _ h => h.imp_right fun h => Tested.mono h (hct.trans hT),
            Tested.mono htested hT⟩
        cases c with
        | keep =>
          dsimp only at hbody
          simp only [pure_ok] at hbody
          obtain ⟨rfl, rfl⟩ := hbody
          obtain ⟨hps', hkeep', htested'⟩ := mono₂ (.refl _)
          have hsplit' := split_push hsplit hmp'
          refine ⟨hwf₁ hwf, fun o => hord₁ (hord o), hact₁.trans hact, hlds₁.trans hlds,
            hfro₁.trans hfro, htab₂,
            hsup₂, ⟨ps, hsplit', hps', hgrow, ?_⟩, ?_, by simp,
            fun _ hne => card_lt hsplit' (.inl (by simp)) hne⟩
          · intro q hq
            rcases Array.mem_push.1 hq with hq | rfl
            · exact hkeep' q hq
            · exact ⟨ps.length, le_rfl, by rw [List.take_length]; exact htested'⟩
          · intro d' hd'
            simp only [Option.some.injEq] at hd'
            subst hd'
            refine ⟨by simp, fun q hq => ?_⟩
            rcases Array.mem_push.1 hq with hq | rfl
            · exact hsel p hfp q hq
            · exact hpp
        | resolved =>
          dsimp only at hbody
          simp only [bind_ok] at hbody
          obtain ⟨q', t₃, hres, u, t₄, hmod, hbody⟩ := hbody
          simp only [pure_ok] at hbody
          obtain ⟨rfl, rfl⟩ := hbody
          simp only [modify_ok] at hmod
          subst hmod
          obtain ⟨rfl, hw₃, -⟩ := resolve_ok hres
          obtain ⟨hps', hkeep', htested'⟩ := mono₂ (T := t₃.table) (by rw [hw₃.table]; exact .refl _)
          have hsplit' := split_prune (c := .resolved) hsplit hmp'
          refine ⟨hwf₁ hwf, fun o => hord₁ (hord o), hact₁.trans hact, hlds₁.trans hlds,
            hfro₁.trans hfro,
            by rw [hw₃.table]; exact htab₂, hw₃.support.trans hsup₂,
            ⟨ps ++ [(pair, .resolved)], hsplit', ?_, ?_, fun q hq => keep_push (Q := fun pre =>
              Tested context limits index basis s.table t₃.table queue.resolved pre q .keep)
                (hkeep' q hq)⟩,
            hpri, hnone, fun _ hne => card_lt hsplit' (.inr (.inl (by simp))) hne⟩
          · exact indexed_push (P := fun (pre : List (CriticalPair × PairCriterion))
              (x : CriticalPair × PairCriterion) => x.2 ≠ PairCriterion.keep ∧
              Tested context limits index basis s.table t₃.table queue.resolved pre x.1 x.2) hps'
              ⟨fun h => PairCriterion.noConfusion h, htested'⟩
          · intro k
            simp only [mem_insert_iff, hgrow k, List.mem_append, List.mem_singleton]
            constructor
            · rintro (rfl | h | ⟨x, hx, hxr, rfl⟩)
              · exact .inr ⟨(pair, .resolved), .inr rfl, rfl, by rw [← hpair]⟩
              · exact .inl h
              · exact .inr ⟨x, .inl hx, hxr, rfl⟩
            · rintro (h | ⟨x, hx | rfl, hxr, rfl⟩)
              · exact .inr (.inl h)
              · exact .inr (.inr ⟨x, hx, hxr, rfl⟩)
              · exact .inl (by rw [← hpair])
        | proper =>
          dsimp only at hbody
          simp only [bind_ok] at hbody
          obtain ⟨u, t₄, hmod, hbody⟩ := hbody
          simp only [pure_ok] at hbody
          obtain ⟨rfl, rfl⟩ := hbody
          simp only [modify_ok] at hmod
          subst hmod
          obtain ⟨hps', hkeep', htested'⟩ := mono₂ (.refl _)
          have hsplit' := split_prune (c := .proper) hsplit hmp'
          refine ⟨hwf₁ hwf, fun o => hord₁ (hord o), hact₁.trans hact, hlds₁.trans hlds,
            hfro₁.trans hfro,
            htab₂, hsup₂, ⟨ps ++ [(pair, .proper)], hsplit', ?_, ?_, fun q hq => keep_push (Q := fun pre =>
              Tested context limits index basis s.table t₂.table queue.resolved pre q .keep)
                (hkeep' q hq)⟩,
            hpri, hnone, fun _ hne => card_lt hsplit' (.inr (.inl (by simp))) hne⟩
          · exact indexed_push (P := fun (pre : List (CriticalPair × PairCriterion))
              (x : CriticalPair × PairCriterion) => x.2 ≠ PairCriterion.keep ∧
              Tested context limits index basis s.table t₂.table queue.resolved pre x.1 x.2) hps'
              ⟨fun h => PairCriterion.noConfusion h, htested'⟩
          · intro k
            simp only [hgrow k, List.mem_append, List.mem_singleton]
            constructor
            · rintro (h | ⟨x, hx, hxr, rfl⟩)
              · exact .inl h
              · exact .inr ⟨x, .inl hx, hxr, rfl⟩
            · rintro (h | ⟨x, hx | rfl, hxr, rfl⟩)
              · exact .inl h
              · exact .inr ⟨x, hx, hxr, rfl⟩
              · cases hxr

end Queue
end HexGroebnerTheory.Refines

/-- info: 'HexGroebnerTheory.Refines.Queue.resolve_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Queue.resolve_mem
/-- info: 'HexGroebnerTheory.Refines.Queue.push_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Queue.push_heap
/-- info: 'HexGroebnerTheory.Refines.Queue.pop_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Queue.pop_heap
/-- info: 'HexGroebnerTheory.Refines.Queue.chain_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Queue.chain_ok
/-- info: 'HexGroebnerTheory.Refines.Queue.select_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Queue.select_ok
