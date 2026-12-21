/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Assembly
public import HexGroebnerTheory.Refines.Settle.Queue
public import HexGroebnerTheory.Refines.Settle.Index
public import HexGroebnerTheory.Refines.Settle.Close
public import HexGroebnerTheory.Refines.Settle.Solve
public import HexGroebnerTheory.Refines.Round
import all HexGroebner.F4
import all HexGroebner.Pairs
import all HexGroebner.ExitSearch
import all HexGroebnerTheory.Refines.Settle.Queue.F4

@[expose] public section

/-! Stability of one F4 round.

`round_stable`: from a `.pairs` checkpoint satisfying the driver invariant,
`F4.step` is `Stable` for every flag class, and a successful step
re-establishes the driver invariant (`Round.step_pairs`). This is the `round`
field of `StepStable`. The step first runs the certified exit attempt
(`attempt_stable`): its verdict and its charge are functions of the values and
the flags, since the search runs on the values with allowances fixed by the
flags (`searchLimits_flags`), and it changes only the work counter.

The round is composed from the merged stable steps. Selection: the empty-heap
exit; the round counter check, rewritten under a requirement of one round to
its increment; the reducer index (`build_stable`); the pair selection
(`select_stable`, `batchSize ≥ heap size`); the batch statistic
(`Stable.untracked`); the empty-selection exit; the pair rows
(`prepare_stable`, whose pairs have nonzero members in range by the heap
bounds of `Round.Inv` and `Round.select_facts`); the target charge; symbolic preprocessing seeded
with the pair-row reducers and the reducer choices of the batch priority
(`Close.prepareWith_stable`, whose initial reducers are distinct by
`PairRows.Prepared.distinct`).
Elimination: `eliminate_stable`. Commit: the unit exit (`F4.unit_stable`,
under a requirement `basis ≥ 1`), the resolution loop (`resolve_stable`) and
installation (`F4.install_stable`, requirement `basis ≥ |basis|`).

No requirement is taken from a numeric limit beyond the thresholds of these
steps. The Gebauer–Möller size bound of the coverage proof (at most `2^32`
considered indices) needs no extra requirement: `Round.install_step` derives
it from the pairwise distinct leading identifiers of the basis
(`Round.Basis.size_le`) and the arena bound. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle.Phase
open Hex.Groebner

variable {f : Flags} {context : Context}

/-- Selection after the round counter. -/
private def selectRest (context : Context) (L : Limits) (cp : F4.Checkpoint) :
    Hex.Groebner.Computation (F4.Checkpoint ⊕ F4.Batch) := do
  let index ← ReducerIndex.build context L (← cp.queue.restrict context L cp.basis)
  let (pairs, queue) ← cp.queue.select context L index cp.basis (some cp.priority)
  modify fun s => { s with statistics.largestBatch := max s.statistics.largestBatch pairs.size }
  if pairs.isEmpty then return .inl { cp with queue }
  let priority := pairs[0]!.priority
  let same := cp.priority == priority
  let more := queue.heap.first?.any (·.priority == priority)
  let rows ← PairRows.prepare context L cp.basis pairs cp.cache
  Computation.spend L rows.targets.size
  let targets := rows.targets.map fun row => BasisElement.mk row.polynomial row.sugar
  let matrix ← SymbolicMatrix.prepareWith context L index cp.basis targets rows.cache rows.reducers
    (if same then cp.choices else {}) more
  return .inr ⟨pairs, { queue with density := some matrix.density }, matrix⟩

/-- What the rest of the round needs after selection. -/
private def Selected (context : Context) : F4.Checkpoint ⊕ F4.Batch → Workspace → Prop
  | .inl _, _ => True
  | .inr b, s => TableValid s.table context.variables ∧ Solve.Valid context s.table b.matrix

/-- The arena and scratch part of the round invariant together with the reducer
index, built over an arena that the current one extends. -/
private def Indexed (context : Context) (F : List (Solve.Poly context)) (cp : F4.Checkpoint)
    (index : ReducerIndex) (T : MonomialTable) (U : SupportWorkspace) : Prop :=
  Round.Inv context F { table := T, support := U } cp ∧
    ∃ T₀, Extends T₀ T ∧ Coherent T₀ context.variables ∧
      Index.Indexes index T₀ context.variables cp.basis ∧
      ∀ g ∈ cp.basis, Canonical context T₀ g.polynomial

private theorem Indexed.extend {F : List (Solve.Poly context)} {cp : F4.Checkpoint}
    {index : ReducerIndex} {T T' : MonomialTable} {U : SupportWorkspace}
    (h : Indexed context F cp index T U) (hT : TableValid T' context.variables) (hx : Extends T T') :
    Indexed context F cp index T' U := by
  obtain ⟨hI, T₀, hx₀, hrest⟩ := h
  exact ⟨hI.extend (s' := { table := T', support := U }) hT hx rfl, T₀, hx₀.trans hx, hrest⟩

private theorem pairsIn {F : List (Solve.Poly context)} {cp : F4.Checkpoint} {s : Workspace}
    {pairs : Array CriticalPair} (h : Round.Inv context F s cp)
    (hp : ∀ p ∈ pairs, p.left < p.right ∧ p.right < cp.basis.size) : PairsIn cp.basis pairs := by
  intro p hmem
  obtain ⟨hlr, hr⟩ := hp p hmem
  have hl : p.left < cp.basis.size := by omega
  refine ⟨hl, hr, ?_, ?_⟩
  · rw [getElem!_pos cp.basis p.left hl]
    exact Nat.pos_iff_ne_zero.mp (h.basis.nonzero _ (Array.getElem_mem hl))
  · rw [getElem!_pos cp.basis p.right hr]
    exact Nat.pos_iff_ne_zero.mp (h.basis.nonzero _ (Array.getElem_mem hr))

/-- The reducer index's basis is `Round.restricted`. -/
private theorem restrict_stable (F : List (Solve.Poly context)) (cp : F4.Checkpoint) :
    Stable f (fun s => Round.Inv context F s cp) (fun L => cp.queue.restrict context L cp.basis)
      (fun sub s => sub = Round.restricted context cp.queue cp.basis ∧ Round.Inv context F s cp) := by
  unfold PairQueue.restrict Round.restricted
  cases context.order
  case grlex | grevlex =>
    exact Stable.bind (Stable.spend (Q := fun _ s => Round.Inv context F s cp) _
      fun _ h => h.frame rfl rfl) fun _ => Stable.pure _ fun _ h => ⟨rfl, h⟩
  all_goals exact Stable.pure _ fun _ h => ⟨rfl, h⟩

/-- **Selection after the round counter is stable.** -/
private theorem selectRest_stable (F : List (Solve.Poly context)) (cp : F4.Checkpoint) :
    Stable f (fun s => Round.Inv context F s cp) (fun L => selectRest context L cp)
      (Selected context) := by
  unfold selectRest
  refine Stable.bind (Q := fun sub s => sub = Round.restricted context cp.queue cp.basis ∧
    Round.Inv context F s cp) (restrict_stable F cp) fun sub => ?_
  refine Stable.bind (Q := fun index s => Index.Indexes index s.table context.variables cp.basis ∧
      Indexed context F cp index s.table s.support)
    ((build_stable (P := fun s => sub = Round.restricted context cp.queue cp.basis ∧
      Round.Inv context F s cp)
      context sub).weaken (fun _ h => h) fun index s' ⟨s, ⟨hsub, hs⟩, hidx, hch⟩ => ?_) fun index => ?_
  · subst hsub
    rw [hch.table, hch.support]
    have hI := hs.frame (s' := { table := s.table, support := s.support }) rfl rfl
    exact ⟨hidx.restrict hs.restricts, hI, s.table, Extends.refl _, hs.table.coherent,
      hidx.restrict hs.restricts, hs.basis.canonical⟩
  refine Stable.bind (Q := fun r s => Indexed context F cp index s.table s.support ∧
      ∀ p ∈ r.1, p.left < p.right ∧ p.right < cp.basis.size)
    ((select_stable (P := fun s => Index.Indexes index s.table context.variables cp.basis)
      (Indexed context F cp index) context.variables (fun h => h.1.table) (fun h hT hx => h.extend hT hx)
      context cp.queue index cp.basis (some cp.priority)).weaken (fun _ h => h)
      fun r s' ⟨hR, s, L, ⟨hidx, hs⟩, _, hrun⟩ => ?_)
    fun r => ?_
  · refine ⟨hR, fun p hp => ?_⟩
    obtain ⟨pairs, Q'⟩ := r
    obtain ⟨h1, h2, -⟩ := (Round.select_facts (hs.1.frame (s' := s) rfl rfl) rfl hidx hrun).2.2.1 p hp
    exact ⟨h1, h2⟩
  obtain ⟨pairs, Q'⟩ := r
  dsimp only
  refine Stable.bind (Q := fun _ s => Indexed context F cp index s.table s.support ∧
      ∀ p ∈ pairs, p.left < p.right ∧ p.right < cp.basis.size)
    (Stable.untracked _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ h => h) fun _ => ?_
  refine Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial) fun _ => ?_
  by_cases hpi : PairsIn cp.basis pairs
  swap
  · exact Stable.of_false.weaken (fun s h => hpi (pairsIn (h.1.1.frame rfl rfl) h.2))
      fun _ _ h => h
  let P₁ : Workspace → Prop := fun s => Round.Inv context F s cp ∧
    ∃ T₀, Extends T₀ s.table ∧ Coherent T₀ context.variables ∧
      Index.Indexes index T₀ context.variables cp.basis ∧
      ∀ g ∈ cp.basis, Canonical context T₀ g.polynomial
  refine Stable.bind (Q := fun rows s' => ∃ s, P₁ s ∧
      Refines.PairRows.Prepared context s s' cp.basis pairs rows)
    ((prepare_stable (P := P₁) context cp.basis pairs
      cp.cache hpi).weaken
      (fun s h => ⟨⟨h.1.1.frame rfl rfl, h.1.2⟩, h.1.1.table, h.1.1.cache, h.1.1.basis.canonical⟩)
      fun _ _ ⟨_, s, ⟨hs, _⟩, hp⟩ => ⟨s, hs, hp⟩) fun rows => ?_
  refine Stable.bind (Q := fun _ s' => ∃ s, P₁ s ∧
      Refines.PairRows.Prepared context s s' cp.basis pairs rows)
    (Stable.spend _ fun _ ⟨s, hs, hp⟩ => ⟨s, hs, { hp with }⟩) fun _ => ?_
  refine Stable.bind (Q := fun M s => TableValid s.table context.variables ∧
      Solve.Valid context s.table M)
    ((Close.prepareWith_stable _ fun s' ⟨s, ⟨hI, T₀, hx₀, hco, hidx, hcan⟩, hR⟩ => ?_).weaken (fun _ h => h)
      fun _ _ ⟨_, _, hM⟩ => ⟨hM.table, hM.valid⟩) fun M => Stable.pure _ fun _ h => h
  have hA := hI.table.arity
  have hBc : ∀ g ∈ cp.basis, Canonical context s'.table g.polynomial :=
    fun g hg => (hI.basis.canonical g hg).extend hA hR.extend
  exact { table := hR.table
          support := by rw [hR.support]; exact hI.support
          cached := hR.cache
          base := ⟨T₀, hco, hx₀.trans hR.extend, hidx, hcan⟩
          multiples := hR.reducer
          target := fun t ht => by
            obtain ⟨r, hr, rfl⟩ := Array.mem_map.mp ht
            exact (hR.target r hr).canonical hBc
          distinct := hR.distinct }

/-- **Selection is stable.** The round counter check is its increment under a
requirement of one round. -/
private theorem selection_stable (F : List (Solve.Poly context)) (cp : F4.Checkpoint) :
    Stable f (fun s => Round.Inv context F s cp) (fun L => F4.select context L cp)
      (Selected context) := by
  unfold F4.select
  refine Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial) fun _ => ?_
  refine Stable.guard (fun _ => { rounds := 1 })
    (y := fun L => (_root_.modify fun s : Workspace =>
      { s with statistics.rounds := s.statistics.rounds + 1 } : Hex.Groebner.Computation Unit) >>=
        fun _ => selectRest context L cp) ?_ fun s L _ _ hc => ?_
  · refine Stable.bind (Q := fun _ s => Round.Inv context F s cp)
      (Stable.modify _ id (fun _ => { rounds := 1 }) (fun _ _ => rfl)
        (fun s _ => ⟨by simp, by simp [packedUsage], by simp, by simp, by simp, by simp⟩)
        fun _ h => h.frame rfl rfl) fun _ => selectRest_stable F cp
  · have hr := hc.rounds
    simp only at hr
    have hn : ¬ s.statistics.rounds ≥ L.rounds := by omega
    show ((MonadState.get : Hex.Groebner.Computation Workspace) >>= _).run s = _
    rw [run_get_bind]
    simp only [hn, ↓reduceIte]
    rfl

/-- **Commit is stable** over a valid arena. -/
private theorem commit_stable (cp : F4.Checkpoint) (Q : PairQueue) (pairs : Array CriticalPair)
    (cache : ReducerCache) (choices : Std.HashMap Nat Nat) (new : Array BasisElement) :
    Stable f (fun s => TableValid s.table context.variables)
      (fun L => F4.commit context L cp Q pairs cache choices new) (fun _ _ => True) := by
  unfold F4.commit
  refine Stable.bind (Q := fun _ s => TableValid s.table context.variables)
    ((F4.unit_stable (P := fun _ => True) (fun T _ => TableValid T context.variables) new).weaken
      (fun _ h => ⟨trivial, h⟩) fun _ _ h => h.1) fun r => ?_
  cases r with
  | some g =>
    refine Stable.guard (fun _ => { basis := 1 })
      (y := fun _ => Pure.pure { basis := #[g], phase := F4.Phase.complete })
      (Stable.pure _ fun _ _ => trivial) fun s L _ _ hc => ?_
    have hb := hc.basis
    simp only at hb
    have : (L.basis == 0) = false := by
      rw [beq_eq_false_iff_ne]; omega
    simp only [this, Bool.false_eq_true, ↓reduceIte]
  | none =>
    dsimp only
    refine Stable.bind (Q := fun _ s => TableValid s.table context.variables)
      (Stable.forIn_array (fun _ _ s => TableValid s.table context.variables)
        (fun _ s => TableValid s.table context.variables) (fun _ pair _ _ q => ?_)
        fun _ _ h => h) fun q => ?_
    · exact Stable.bind (Q := fun _ s => TableValid s.table context.variables)
        ((resolve_stable (fun T _ => TableValid T context.variables) q _ _).weaken (fun _ h => h)
          fun _ _ h => h.2) fun _ => Stable.pure _ fun _ h => h
    · exact Stable.bind (Q := fun _ _ => True)
        ((F4.install_stable (P := fun _ => True) context context.variables (cp.basis ++ new) q
          cp.basis.size).weaken (fun _ h => ⟨trivial, h⟩) fun _ _ _ => trivial)
        fun _ => Stable.pure _ fun _ _ => trivial

/-- The allowances of the exit search depend only on the flags. -/
theorem searchLimits_flags {L L' : Limits} (h : flags L = flags L') :
    Exit.searchLimits L = Exit.searchLimits L' := by
  cases L; cases L'
  simp only [flags, Flags.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rfl

/-- **The certified exit attempt is stable**: it charges and returns a function
of the values and the flags, and changes only the work counter. -/
theorem attempt_stable {P : Workspace → Prop}
    (hP : ∀ s w, P s → P { s with statistics.work := w }) (raw : Array RawPolynomial)
    (basis : Array BasisElement) (cache : ReducerCache) (pending : ℕ) :
    Stable f P (fun L => Exit.attempt context L raw basis cache pending) (fun _ s => P s) := by
  let L₀ : Limits := ample f { table := { arity := 0 } } {}
  have ho : ∀ L, flags L = f → Exit.outcome context L raw basis cache pending =
      Exit.outcome context L₀ raw basis cache pending := by
    intro L hL
    unfold Exit.outcome
    rw [searchLimits_flags (hL.trans (flags_ample _ _ _).symm)]
  unfold Exit.attempt
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) (fun s₀ _ => ?_)
  · have ht : { s.table with work := 0 } = { s'.table with work := 0 } := congrArg Values.table hv
    have hs : s.support = s'.support := congrArg Values.support hv
    rw [ht, hs]
  · let o := Exit.outcome context L₀ raw basis cache pending
      { table := { s₀.table with work := 0 }, support := s₀.support }
    refine Stable.congr (y := fun L => Computation.spend L o.2 >>= fun _ => pure o.1) ?_
      fun L hL => by rw [ho L hL]
    exact Stable.bind (Stable.spend (Q := fun _ s => P s) _ fun s h => hP s _ h.1)
      fun _ => Stable.pure _ fun _ h => h

/-- **The round is stable** from the round invariant: selection, elimination,
the certified exit attempt before a large installation, and the commit. -/
private theorem round_body_stable (F : List (Solve.Poly context)) (raw : Array RawPolynomial)
    (cp : F4.Checkpoint) :
    Stable f (fun s => Round.Inv context F s cp) (fun L => F4.round context L raw cp)
      (fun _ _ => True) := by
  unfold F4.round
  refine Stable.bind (selection_stable F cp) fun r => ?_
  cases r with
  | inl cp' => exact Stable.pure _ fun _ _ => trivial
  | inr b =>
    dsimp only
    refine Stable.bind (Q := fun _ s => TableValid s.table context.variables)
      ((eliminate_stable context f b.matrix (P := fun s => TableValid s.table context.variables)
        fun s s' ht _ h => ht ▸ h).weaken (fun _ h => h) fun _ _ h => h.1) fun new => ?_
    refine Stable.ite_flags (f.certifiedExit &&
        decide (new.size * (b.queue.active.size + new.size) ≥ F4.exitPairs))
      (fun L hL => by rw [← hL]; rfl) (fun _ => ?_)
      fun _ => commit_stable _ b.queue b.pairs b.matrix.cache b.matrix.choices new
    refine Stable.bind (attempt_stable (fun _ _ h => h) _ _ _ _) fun ok => ?_
    cases ok with
    | true => exact Stable.pure _ fun _ _ => trivial
    | false => exact commit_stable _ b.queue b.pairs b.matrix.cache b.matrix.choices new

/-- The pure-power test of the finiteness marks ignores the cumulative work
counter. -/
private theorem purePower_work (T : MonomialTable) :
    Exit.purePower { T with work := 0 } = Exit.purePower T := by
  have go : ∀ id i d n, Exit.purePower.go { T with work := 0 } id i d n =
      Exit.purePower.go T id i d n := by
    intro id i d n
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [Exit.purePower.go, ih]; rfl
  funext id
  unfold Exit.purePower
  simp only [go]
  rfl

/-- **The `.pairs` body is stable** from the round invariant: the certified
exit attempt, then a round. -/
private theorem pairs_stable (F : List (Solve.Poly context)) (raw : Array RawPolynomial)
    (cp : F4.Checkpoint) :
    Stable f (fun s => Round.Inv context F s cp) (fun L => F4.pairs context L raw cp)
      (fun _ _ => True) := by
  unfold F4.pairs
  refine Stable.ite_flags (f.certifiedExit && !cp.queue.heap.isEmpty && cp.exit != cp.basis.size)
    (fun L hL => by rw [← hL]; rfl) (fun _ => ?_) fun _ => round_body_stable F raw cp
  have hm : ∀ T : MonomialTable, Exit.mark context.variables T cp.basis cp.scanned cp.pure =
      Exit.mark context.variables { T with work := 0 } cp.basis cp.scanned cp.pure := by
    intro T; unfold Exit.mark; rw [purePower_work]
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) (fun s₀ _ => ?_)
  · have ht : { s.table with work := 0 } = { s'.table with work := 0 } := congrArg Values.table hv
    simp only []
    rw [hm s.table, hm s'.table, ht]
  · simp only []
    generalize Exit.mark context.variables s₀.table cp.basis cp.scanned cp.pure = marks
    have next := (round_body_stable (f := f) F raw
      { cp with exit := cp.basis.size, pure := marks, scanned := cp.basis.size }).weaken
      (P' := fun s => Round.Inv context F s cp ∧ values s = values s₀) (fun _ h => { h.1 with })
      fun _ _ h => h
    refine Stable.ite_flags (marks.all id) (fun _ _ => rfl) (fun _ => ?_) fun _ => next
    refine Stable.bind (attempt_stable (fun s _ h => ⟨h.1.frame rfl rfl, h.2⟩) _ _ _ _) fun b => ?_
    cases b with
    | true => exact Stable.pure _ fun _ _ => trivial
    | false => exact next

/-- **One F4 round is stable** (the `round` field of `StepStable`). From a
`.pairs` checkpoint satisfying the driver invariant, `F4.step` is stable for
every flag class, and a successful step re-establishes the driver invariant. -/
theorem round_stable (generators : Array RawPolynomial) (f : Flags) (cp : F4.Checkpoint)
    (hp : cp.phase = .pairs) :
    Stable f (Inv context generators cp) (fun L => F4.step context L generators cp)
      (fun cp' s' => Inv context generators cp' s') := by
  have base : Stable f (Inv context generators cp) (fun L => F4.step context L generators cp)
      (fun _ _ => True) := by
    refine Stable.congr
      (y := fun L => Computation.spend L 1 >>= fun _ => F4.pairs context L generators cp)
      ?_ fun L _ => by unfold F4.step; rw [hp]
    refine Stable.bind (Q := fun _ s =>
        Round.Inv context (generators.toList.map (denoteRaw context)) s cp)
      (Stable.spend _ fun s h => (Driver.Inv.to_at hp h).frame rfl rfl)
      fun _ => pairs_stable _ generators cp
  refine (Stable.and_post base fun s L cp' s' hs _ hrun => ?_).weaken (fun _ h => h)
    fun _ _ h => h.2
  rcases Round.step_pairs hp (Driver.Inv.to_at hp hs) hrun with ⟨hp', hI⟩ | ⟨hp', hR⟩ | ⟨hp', hU⟩
  · exact Driver.Inv.of_at hp' hI
  · exact Driver.Inv.of_at hp' hR
  · exact Driver.Inv.of_at hp' ⟨_, hU.interreduced⟩

end HexGroebnerTheory.Refines.Settle.Phase

/--
info: 'HexGroebnerTheory.Refines.Settle.Phase.round_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.Phase.round_stable
