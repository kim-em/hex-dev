/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Index
public import HexGroebnerTheory.Refines.Settle.Prims
public import HexGroebnerTheory.Refines.Queue
import all HexGroebner.Runtime
import all HexGroebner.Monomial
import all HexGroebner.Pairs

/-! Shared tools for the `Stable` lemmas of the pair queue, and the stability of
its operations.

* `Ran f P x a s'`: `(a, s')` is a successful run of `x` from a workspace
  satisfying `P`, under allowances with flags `f`; `Stable.ran` attaches it to
  any postcondition, so every merged run lemma (`Queue.select_ok`,
  `Coverage.install_gm`, …) applies to the result.
* `Stable.structural`: a computation that agrees with a stable one once the
  structural allowances (`batchSize`, `basis`) cover a requirement.
* `Stable.get_need`: a read of the counters whose continuation no longer
  depends on them once the allowances cover a requirement.
* `Stable.chargePairs`: the per-pair allowance check of Buchberger
  installation, rewritten to its increment; `Stable.untracked`: an update of
  statistics that `Fits` does not track.
* `table_of_values` and the `_work` lemmas: arena reads ignore the cumulative
  work copy that `values` projects out.
* `resolve_stable`, `push_stable`, `pop_stable`, `chain_stable`: the queue
  operations are stable (the first three with their exact results), and keep
  every property of the arena and the support scratch.
* `select_stable`: selection under `batchSize := queue.heap.size`, with the
  merged contract `Queue.Selection` through `Ran.selection`. -/

@[expose] public section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

variable {α β : Type} {f : Flags} {P : Workspace → Prop} {Q : α → Workspace → Prop}

/-- `(a, s')` is a successful run of `x` from a workspace satisfying `P`, under
allowances with flags `f`. -/
def Ran (f : Flags) (P : Workspace → Prop) (x : Limits → Computation α) (a : α) (s' : Workspace) :
    Prop :=
  ∃ s L, P s ∧ flags L = f ∧ (x L).run s = (.ok a, s')

/-- Attach the run itself to the postcondition. -/
theorem Stable.ran {x : Limits → Computation α} (h : Stable f P x Q) :
    Stable f P x (fun a s' => Q a s' ∧ Ran f P x a s') :=
  (h.and_run (R := fun s a s' => ∃ L, flags L = f ∧ (x L).run s = (.ok a, s'))
    fun L _ _ _ _ hL h => ⟨L, hL, h⟩).weaken (fun _ h => h)
    fun _ _ ⟨hq, s, hs, L, hL, h⟩ => ⟨hq, s, L, hs, hL, h⟩

/-- A computation agreeing with a stable one once the structural allowances
cover `q`. -/
theorem Stable.structural {x y : Limits → Computation α} (q : Need) (h : Stable f P y Q)
    (e : ∀ L, flags L = f → q.batchSize ≤ L.batchSize → q.basis ≤ L.basis → x L = y L) :
    Stable f P x Q :=
  Stable.guard (fun _ => q) h fun _ L _ hL hc => by rw [e L hL hc.batchSize hc.basis]

theorem scheduling_eq {L : Limits} (h : flags L = f) : L.scheduling = f.scheduling := by
  rw [← h]; rfl

theorem gebauerMoller_eq {L : Limits} (h : flags L = f) : L.gebauerMoller = f.gebauerMoller := by
  rw [← h]; rfl

theorem nativeMonomials_eq {L : Limits} (h : flags L = f) :
    L.nativeMonomials = f.nativeMonomials := by
  rw [← h]; rfl

theorem run_get_bind {g : Workspace → Computation α} (s : Workspace) :
    ((get : Computation Workspace) >>= g).run s = (g s).run s := rfl

/-- Equal values determine the arena up to its cumulative work copy. -/
theorem table_of_values {s s' : Workspace} (h : values s = values s') :
    s.table = { s'.table with work := s.table.work } := by
  have h' : ({ s.table with work := 0 } : MonomialTable) = { s'.table with work := 0 } :=
    congrArg Values.table h
  calc s.table = { ({ s.table with work := 0 } : MonomialTable) with work := s.table.work } := rfl
    _ = { ({ s'.table with work := 0 } : MonomialTable) with work := s.table.work } := by rw [h']
    _ = { s'.table with work := s.table.work } := rfl

theorem support_of_values {s s' : Workspace} (h : values s = values s') : s.support = s'.support :=
  congrArg Values.support h

@[simp] theorem exponent_work (T : MonomialTable) (w : Nat) :
    MonomialTable.exponent { T with work := w } = MonomialTable.exponent T := by
  funext id i; unfold MonomialTable.exponent; rfl

@[simp] theorem degree_work (T : MonomialTable) (w : Nat) :
    MonomialTable.degree { T with work := w } = MonomialTable.degree T := by
  funext id; unfold MonomialTable.degree; rfl

@[simp] theorem lcmDegree_work (T : MonomialTable) (w : Nat) :
    PairQueue.lcmDegree { T with work := w } = PairQueue.lcmDegree T := by
  funext a b; unfold PairQueue.lcmDegree MonomialTable.exponent; rfl

@[simp] theorem mask_work (T : MonomialTable) (w : Nat) :
    MonomialTable.mask { T with work := w } = MonomialTable.mask T := by
  funext id; unfold MonomialTable.mask; rfl

/-- An update of the statistics that leaves every counter `Fits` tracks. -/
theorem Stable.untracked {Q : Unit → Workspace → Prop} (g : Workspace → Workspace)
    (ht : ∀ s, (g s).table = s.table) (hs : ∀ s, (g s).support = s.support)
    (hw : ∀ s, (g s).statistics.work = s.statistics.work)
    (hb : ∀ s, (g s).statistics.allocatedBytes = s.statistics.allocatedBytes)
    (hp : ∀ s, (g s).statistics.pairs = s.statistics.pairs)
    (hr : ∀ s, (g s).statistics.rounds = s.statistics.rounds)
    (he : ∀ s, (g s).statistics.matrixEntries = s.statistics.matrixEntries)
    (hm : ∀ s, (g s).statistics.matrixRows = s.statistics.matrixRows)
    (hQ : ∀ s, P s → Q () (g s)) :
    Stable f P (fun _ => (_root_.modify g : Computation Unit)) Q :=
  Stable.modify g id (fun _ => {}) (fun s _ => by simp [values, ht, hs])
    (fun s _ => ⟨by simp [hw], by simp [packedUsage, hb, ht], by simp [hp], by simp [hr],
      by simp [he], by simp [hm]⟩) hQ

/-- The pair-allowance check of Buchberger installation: under a requirement of
one pair it is the increment of the pair counter. -/
theorem Stable.chargePairs {g : Limits → Workspace → Unit → Computation α} {K : Limits → Computation α}
    {P' : Workspace → Prop}
    (hP : ∀ s, P s → P' { s with statistics.pairs := s.statistics.pairs + 1 })
    (hK : Stable f P' K Q) :
    Stable f P (fun L => (MonadState.get : Computation Workspace) >>= fun state =>
      if state.statistics.pairs ≥ L.pairs then
        (MonadExcept.throw (ComputeError.exhausted .pairs) : Computation Unit) >>= g L state
      else (set { state with statistics.pairs := state.statistics.pairs + 1 } : Computation Unit) >>=
        fun _ => K L) Q := by
  refine Stable.guard (fun _ => { pairs := 1 })
    (y := fun L => (_root_.modify fun s => { s with statistics.pairs := s.statistics.pairs + 1 } :
      Computation Unit) >>= fun _ => K L) ?_ fun s L _ _ hc => ?_
  · refine Stable.bind (Q := fun _ s => P' s) ?_ fun _ => hK
    exact Stable.modify _ id (fun _ => { pairs := 1 }) (fun _ _ => rfl)
      (fun s _ => ⟨by simp, by simp [packedUsage], by simp, by simp, by simp, by simp⟩) hP
  · have hp := hc.pairs
    simp only at hp
    have hn : ¬ s.statistics.pairs ≥ L.pairs := by omega
    show ((if s.statistics.pairs ≥ L.pairs then _ else _) : Computation α).run s = _
    simp only [hn, ↓reduceIte]
    rfl

/-- A read of the counters whose continuation, once the allowances cover a
requirement computed from the values, no longer depends on them. -/
theorem Stable.get_need {g : Limits → Workspace → Computation α} {K : Limits → Computation α}
    (q : Values → Need) (hK : Stable f P K Q)
    (e : ∀ L s, P s → flags L = f → Fits L s (q (values s)) → g L s = K L) :
    Stable f P (fun L => (MonadState.get : Computation Workspace) >>= g L) Q :=
  Stable.guard q hK fun s L hs hL hc => by
    rw [show ((MonadState.get : Computation Workspace) >>= g L).run s = (g L s).run s from rfl,
      e L s hs hL hc]

/-- `combine` keeps the arena valid. -/
theorem combine_valid (n : Nat) (op : MonomialTable.Operation) (a b : Nat) :
    Stable f (fun s => TableValid s.table n) (fun L => Computation.combine L op a b)
      (fun _ s => TableValid s.table n) :=
  Stable.of_values fun v => (Stable.combine f n op a b v).weaken (fun _ h => ⟨h.2, h.1⟩)
    fun _ _ h => h.valid

section Queue
variable (R : MonomialTable → SupportWorkspace → Prop)

/-- `resolve` is stable: it inserts the key and keeps the arena and scratch. -/
theorem resolve_stable (queue : PairQueue) (i j : Nat) :
    Stable f (fun s => R s.table s.support) (fun L => queue.resolve L i j)
      (fun q s => q = { queue with resolved := queue.resolved.insert (PairQueue.key i j) } ∧
        R s.table s.support) := by
  unfold PairQueue.resolve
  exact Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h)
    fun _ => Stable.pure _ fun _ h => ⟨rfl, h⟩

/-- `push` is stable: it melds the pair into the heap and keeps the arena and
scratch. -/
theorem push_stable (queue : PairQueue) (pair : QueuedPair) :
    Stable f (fun s => R s.table s.support) (fun L => queue.push L pair)
      (fun q s => q = { queue with heap := queue.heap.meld (.node 1 1 pair .empty .empty) } ∧
        R s.table s.support) := by
  unfold PairQueue.push
  exact Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h)
    fun _ => Stable.pure _ fun _ h => ⟨rfl, h⟩

/-- The result of `pop`. -/
def popped (queue : PairQueue) : Option QueuedPair × PairQueue :=
  match queue.heap with
  | .empty => (none, queue)
  | .node _ _ pair left right => (some pair, { queue with heap := left.meld right })

/-- `pop` is stable, with result `popped`, and keeps the arena and scratch. -/
theorem pop_stable (queue : PairQueue) :
    Stable f (fun s => R s.table s.support) (fun L => queue.pop L)
      (fun r s => r = popped queue ∧ R s.table s.support) := by
  unfold PairQueue.pop popped
  split <;> rename_i hh
  · exact Stable.pure _ fun _ h => ⟨by rw [hh], h⟩
  · exact Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h)
      fun _ => Stable.pure _ fun _ h => ⟨by rw [hh], h⟩

/-- Combining keeps every property `R` of the arena and scratch that implies a
valid arena and survives valid extensions of the arena. -/
theorem combine_ext (n : Nat) (hR : ∀ {T U}, R T U → TableValid T n)
    (hext : ∀ {T T' U}, R T U → TableValid T' n → Extends T T' → R T' U)
    (op : MonomialTable.Operation) (a b : Nat) :
    Stable f (fun s => R s.table s.support) (fun L => Computation.combine L op a b)
      (fun _ s => R s.table s.support) := by
  refine Stable.of_values fun v => ?_
  by_cases h₀ : ∃ s₀ : Workspace, values s₀ = v ∧ R s₀.table s₀.support
  · obtain ⟨s₀, hv₀, hR₀⟩ := h₀
    subst hv₀
    refine (Stable.combine f n op a b (values s₀)).weaken (fun s h => ⟨h.2, hR h.1⟩) fun _ s h => ?_
    rw [h.support]
    exact hext hR₀ h.valid ⟨h.extends.arity, h.extends.count, h.extends.exponent⟩
  · exact Stable.of_false.weaken (fun s h => h₀ ⟨s, h.2, h.1⟩) fun _ _ h => h

/-- The chain criteria are stable: the divisor enumeration is
`divisors_stable`, the Gebauer–Möller branch reads only the flag, and the
coordinate test reads the arena values. The arena and scratch are kept. -/
theorem chain_stable (context : Context) (queue : PairQueue) (index : ReducerIndex)
    (basis : Array BasisElement) (pair : CriticalPair) :
    Stable f (fun s => R s.table s.support) (fun L => queue.chain context L index basis pair)
      (fun _ s => R s.table s.support) := by
  unfold PairQueue.chain
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
  · rw [table_of_values hv]
    simp only [exponent_work]
  dsimp only
  refine Stable.bind (Q := fun _ s => R s.table s.support)
    ((divisors_stable (P := fun s => R s.table s.support ∧ values s = values s₀) context index
      pair.lcm).weaken (fun _ h => h) fun _ s' ⟨s, ⟨hR, _⟩, he, _⟩ => by rw [he]; exact hR)
    fun ks => ?_
  refine Stable.bind (Q := fun _ s => R s.table s.support)
    (Stable.forIn_array (fun _ _ s => R s.table s.support) (fun _ s => R s.table s.support)
      (fun pre k suf _ st => ?_) fun _ _ h => h) fun st => ?_
  · refine Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => ?_
    refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h) fun _ => ?_
    refine Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => ?_
    refine Stable.ite_flags (!f.gebauerMoller) (fun L hL => by rw [gebauerMoller_eq hL])
      (fun _ => Stable.pure _ fun _ h => h) fun _ => ?_
    refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h) fun _ => ?_
    refine Stable.bind (Q := fun _ s => R s.table s.support)
      (Stable.forIn_range (Nat.zero_le _) (fun _ _ s => R s.table s.support)
        (fun _ s => R s.table s.support) (fun i _ _ acc => ?_) fun _ _ h => h) fun st => ?_
    · repeat (first
        | exact Stable.pure _ fun _ h => h
        | refine Stable.ite (fun _ => ?_) fun _ => ?_)
    · exact Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => Stable.pure _ fun _ h => h
  · split <;> exact Stable.pure _ fun _ h => h

private theorem select_frame (n : Nat) (hR : ∀ {T U}, R T U → TableValid T n)
    (hext : ∀ {T T' U}, R T U → TableValid T' n → Extends T T' → R T' U)
    (context : Context) (queue : PairQueue) (index : ReducerIndex)
    (basis : Array BasisElement) (previous : Option Nat) :
    Stable f (fun s => R s.table s.support) (fun L => queue.select context L index basis previous)
      (fun _ s => R s.table s.support) := by
  unfold PairQueue.select
  dsimp only
  refine Stable.bind (Q := fun _ s => R s.table s.support)
    ((Stable.forIn_range (Nat.zero_le _) (fun i (st : PairQueue × Array CriticalPair × Option Nat) s =>
      R s.table s.support ∧ st.2.1.size ≤ i)
      (fun _ s => R s.table s.support) (fun i _ hi st => ?_) fun _ _ h => h.1).weaken
        (fun _ h => ⟨h, Nat.le_refl _⟩) fun _ _ h => h) fun st => ?_
  · by_cases hsz : st.2.1.size ≤ i
    · obtain ⟨q₀, sel, pri⟩ := st
      simp only at hsz
      refine Stable.structural (y := ?y) { batchSize := queue.heap.size } ?hy ?he
      case he =>
        intro L _ hb _
        have hd : decide (sel.size ≥ max 1 L.batchSize) = false := by
          simp only at hb; simp only [decide_eq_false_iff_not]; omega
        simp only [hd, Bool.false_and, Bool.or_false]
        exact rfl
      refine Stable.ite (fun _ => Stable.pure _ fun _ h => h.1) fun _ => ?_
      cases pri <;> dsimp only
      on_goal 2 => refine Stable.ite (fun _ => Stable.pure _ fun _ h => h.1) fun _ => ?_
      all_goals
        refine Stable.bind (Q := fun _ s => R s.table s.support)
          ((pop_stable R q₀).weaken (fun _ h => h.1) fun _ _ h => h.2) fun r => ?_
        rcases r with ⟨_ | q, next⟩ <;> dsimp only
        · exact Stable.pure _ fun _ h => ⟨h, by dsimp only; omega⟩
        refine Stable.bind (Q := fun _ s => R s.table s.support)
          (combine_ext R n hR hext _ _ _) fun lcm => ?_
        refine Stable.bind (Q := fun _ s => R s.table s.support)
          (chain_stable R context next index basis ⟨q.left, q.right, lcm, q.sugar, q.priority⟩) fun c => ?_
        cases c <;> dsimp only
        · exact Stable.pure _ fun _ h => ⟨h, by simp; omega⟩
        · refine Stable.bind (Q := fun _ s => R s.table s.support)
            ((resolve_stable R next q.left q.right).weaken (fun _ h => h) fun _ _ h => h.2)
            fun _ => ?_
          refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.untracked _
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun _ => rfl) (fun _ => rfl) fun _ h => h) fun _ => ?_
          exact Stable.pure _ fun _ h => ⟨h, by dsimp only; omega⟩
        · refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.untracked _
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun _ => rfl) (fun _ => rfl) fun _ h => h) fun _ => ?_
          exact Stable.pure _ fun _ h => ⟨h, by dsimp only; omega⟩
    · exact Stable.of_false.weaken (fun _ h => hsz h.2) fun _ _ h => h
  · exact Stable.pure _ fun _ h => h

/-- **Selection is stable** once the batch allowance covers the heap
(`batchSize ≥ queue.heap.size`): it then equals the uncapped selection, which
still stops at a priority change. It keeps every property `R` of the arena and
the support scratch that implies a valid arena and survives valid extensions
(selection interns the LCMs of the popped pairs), and its run (`Ran`) from a workspace satisfying the
caller's precondition `P` gives the merged contracts (`Ran.selection`,
`Round.select_facts`, `Coverage.select_inv`). -/
theorem select_stable {P : Workspace → Prop} (n : Nat) (hR : ∀ {T U}, R T U → TableValid T n)
    (hext : ∀ {T T' U}, R T U → TableValid T' n → Extends T T' → R T' U)
    (context : Context) (queue : PairQueue)
    (index : ReducerIndex) (basis : Array BasisElement) (previous : Option Nat) :
    Stable f (fun s => P s ∧ R s.table s.support) (fun L => queue.select context L index basis previous)
      (fun r s => R s.table s.support ∧ Ran f (fun s => P s ∧ R s.table s.support)
        (fun L => queue.select context L index basis previous) r s) :=
  ((select_frame R n hR hext context queue index basis previous).weaken (fun _ h => h.2) fun _ _ h => h).ran

end Queue

/-- The merged contract `Queue.Selection` of a successful selection run. -/
theorem Ran.selection {P : Workspace → Prop} {context : Context} {queue queue' : PairQueue}
    {index : ReducerIndex} {basis : Array BasisElement} {selected : Array CriticalPair}
    {s' : Workspace} {previous : Option Nat} (wf : PairHeap.WF queue.heap)
    (h : Ran f P (fun L => queue.select context L index basis previous) (selected, queue') s') :
    ∃ s L pruned, P s ∧ flags L = f ∧
      Queue.Selection context L index basis queue s selected pruned queue' s' := by
  obtain ⟨s, L, hs, hL, h⟩ := h
  obtain ⟨pruned, hp⟩ := Queue.select_ok wf h
  exact ⟨s, L, pruned, hs, hL, hp⟩

end HexGroebnerTheory.Refines.Settle
