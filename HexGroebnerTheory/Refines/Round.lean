/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Round.Input
public import HexGroebnerTheory.Refines.Round.Append
public import HexGroebnerTheory.Refines.Preprocess
public import HexGroebnerTheory.Refines.Exit
import all HexGroebner.F4
import all HexGroebnerTheory.Refines.Round.Basic
import all HexGroebnerTheory.Refines.Round.Commit
import all HexGroebnerTheory.Refines.Round.Input

@[expose] public section

noncomputable section

namespace HexGroebnerTheory.Refines.Round
open Hex.Groebner Hex.Groebner.PairQueue Solve Queue
open scoped Solve

variable {context : Context} {F : List (Poly context)}

theorem heap_bounds {s : Workspace} {cp : F4.Checkpoint} (h : Inv context F s cp) :
    ∀ p ∈ PairHeap.toMultiset cp.queue.heap, p.left < p.right ∧ p.right < cp.basis.size ∧
      LcmAt context s.table s.table cp.basis p := by
  obtain ⟨lev, hq⟩ := h.queue
  intro p hp
  exact ⟨(hq.heap p hp).1, (hq.heap p hp).2, h.lcm p hp⟩

/-- Cached leads over a basis are cached leads over every extension of it. -/
theorem leads_append {B N : Array BasisElement} {Q : PairQueue}
    (h : Q.leads = Q.active.map (Index.lead B)) (hb : ∀ i ∈ Q.active, i < B.size) :
    Q.leads = Q.active.map (Index.lead (B ++ N)) := by
  rw [h, Array.map_inj_left]
  intro i hi
  have := hb i hi
  simp only [Index.lead]
  rw [getElem!_pos B i this, getElem!_pos (B ++ N) i (by simp; omega), Array.getElem_append_left]

/-- The queue facts after a successful selection from a checkpoint satisfying
the driver invariant. -/
theorem select_facts {limits : Limits} {s s₂ s₃ : Workspace} {cp : F4.Checkpoint}
    {index : ReducerIndex} {pairs : Array CriticalPair} {Q' : PairQueue} {previous : Option Nat}
    (h : Inv context F s cp) (ht : s₂.table = s.table)
    (hidx : Index.Indexes index s.table context.variables cp.basis)
    (hrun : (Hex.Groebner.PairQueue.select context limits cp.queue index cp.basis previous).run s₂ =
      (.ok (pairs, Q'), s₃)) :
    s₃.table = s.table ∧ s₃.support = s₂.support ∧
      (∀ p ∈ PairHeap.toMultiset Q'.heap, p ∈ PairHeap.toMultiset cp.queue.heap) ∧
      (∀ p ∈ pairs, p ∈ PairHeap.toMultiset cp.queue.heap) ∧
      (∀ k ∈ Q'.resolved, Resolved context s.table cp.basis k ∧ k.1 < k.2 ∧ k.2 < cp.basis.size) ∧
      Q'.leads = Q'.active.map (Index.lead cp.basis) ∧ (∀ i ∈ Q'.active, i < cp.basis.size) ∧
      ∀ Q'' : PairQueue, Q''.heap = Q'.heap → Q''.active = Q'.active → Q''.frontier = Q'.frontier →
        (∀ k, k ∈ Q''.resolved ↔ k ∈ Q'.resolved ∨ ∃ p ∈ pairs, k = key p.left p.right) →
        ∃ lev, Coverage.Inv (order context) (lm context s.table cp.basis) lev cp.basis.size Q'' := by
  have hA := h.table.arity
  obtain ⟨lev, hq⟩ := h.queue
  obtain ⟨pruned, sel⟩ := select_ok hq.wf hrun
  have hidx0 := hidx
  obtain ⟨pre, parent, hs, -⟩ := hidx
  have hL : Index.Leads s.table cp.basis := fun r hr => lead_lt h.basis hr.1
  have hcr := chain_resolved (s := s₂) (ht ▸ h.table) (ht ▸ h.basis) (ht ▸ hidx0)
    (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := heap_bounds h p hp
      exact ⟨by omega, h2, ht ▸ h3⟩) (fun k hk => ht ▸ h.resolved k hk) sel
  refine ⟨sel.table.trans ht, sel.support, fun p hp => ?_, fun p hp => ?_,
    fun k hk => ⟨ht ▸ hcr k hk, ?_⟩, by rw [sel.leads, sel.active]; exact h.leads,
    fun i hi => by
      rw [sel.active] at hi
      have := hq.below i hi; have := hq.frontier; omega,
    fun Q'' hh ha hf hr => ⟨lev, Coverage.select_inv rfl hq hrun (fun i hi => by rw [ht]; rfl)
      (fun p hp => by rw [ht]; exact (h.lcm p hp).2) (fun l t ks t' htt hd k hk => ?_) hh ha hf hr⟩⟩
  · rw [sel.split]; exact Multiset.mem_add.2 (.inr hp)
  · rw [sel.split]
    exact Multiset.mem_add.2 (.inl (Multiset.mem_add.2 (.inl (by simpa using hp))))
  · rcases (sel.resolved k).1 hk with hk | ⟨x, hx, -, rfl⟩
    · exact hq.resolved k hk
    · have hxh : x.1 ∈ PairHeap.toMultiset cp.queue.heap := by
        rw [sel.split]
        exact Multiset.mem_add.2 (.inl (Multiset.mem_add.2 (.inr (by
          simpa using List.mem_map_of_mem (f := Prod.fst) hx))))
      obtain ⟨h1, h2⟩ := hq.heap _ hxh
      simp only [key, Nat.min_eq_left h1.le, Nat.max_eq_right h1.le]
      exact ⟨h1, h2⟩
  · have hE := Index.divisors_answer hs rfl h.table.coherent (htt.trans ht ▸ Extends.refl _) hL hd
    rw [htt, ht] at hE
    obtain ⟨⟨hkB, -⟩, hkd⟩ := hE.1 k hk
    exact ⟨hkB, by rw [ht]; exact hkd⟩

private theorem round_spec {limits : Limits} {s s' : Workspace} {cp cp' : F4.Checkpoint}
    (hphase : cp.phase = .pairs) (h : Inv context F s cp)
    (hrun : (F4.round context limits cp).run s = (.ok cp', s')) :
    (cp'.phase = .pairs ∧ Inv context F s' cp') ∨
      (cp'.phase = .interreduce ∧ Ready context F s' cp'.basis cp'.cache) ∨
      (cp'.phase = .complete ∧ Unit context F s' cp'.basis) := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp' s' =>
    (cp'.phase = .pairs ∧ Inv context F s' cp') ∨
      (cp'.phase = .interreduce ∧ Ready context F s' cp'.basis cp'.cache) ∨
      (cp'.phase = .complete ∧ Unit context F s' cp'.basis)) ?_ hrun
  have hA := h.table.arity
  have hB := h.basis
  unfold F4.round F4.select
  rw [holds_bind, Solve.holds_ite]
  split
  · rename_i hempty
    right; left
    exact ⟨rfl, h.ready ((HexGroebnerTheory.Refines.PairHeap.isEmpty_iff _).1 hempty)⟩
  rw [Solve.holds_get_bind]
  simp only []
  rw [Solve.holds_ite]
  split
  · rw [holds_bind, Solve.holds_throw]; trivial
  rw [holds_bind, Solve.holds_set]
  refine holds_bind_ok fun sub s₁ hr => ?_
  obtain ⟨hch₁, hsub⟩ := restrict_run hr
  obtain rfl := hsub sub rfl
  refine holds_bind_ok fun index s₂ hb => ?_
  have hch := hch₁.trans (Index.build_charges hb)
  have hidx : Index.Indexes index s.table context.variables cp.basis := by
    have := Index.build_indexes hb
    rw [hch₁.table] at this
    exact this.restrict h.restricts
  refine holds_bind_ok fun x s₃ hsel => ?_
  obtain ⟨pairs, Q'⟩ := x
  obtain ⟨ht₃, hs₃, hsub, hpairs, hres, hlds, hbelow, hcov⟩ := select_facts h hch.table hidx hsel
  simp only []
  rw [holds_bind]
  refine holds_modify (fun _ => ⟨rfl, rfl⟩) fun s₄ hf₄ => ?_
  have ht₄ : s₄.table = s.table := hf₄.1.trans ht₃
  have hs₄ : s₄.support = s.support := hf₄.2.trans (hs₃.trans hch.support)
  rw [Solve.holds_ite]
  split
  · rename_i hpe
    simp only [holds_pure]
    left
    refine ⟨hphase, ?_⟩
    obtain ⟨lev, hq⟩ := hcov Q' rfl rfl rfl fun k => by
      have : pairs = #[] := by simpa using hpe
      simp [this]
    refine ⟨ht₄ ▸ h.table, hs₄ ▸ h.support, ht₄ ▸ h.cache, ht₄ ▸ hB, fun p hp => ht₄ ▸ h.lcm p (hsub p hp),
      ht₄ ▸ h.ideal, fun k hk => ht₄ ▸ (hres k hk).1, ⟨lev, ht₄ ▸ hq⟩, hlds⟩
  rename_i hpe
  refine holds_bind_ok fun rows s₅ hrows => ?_
  have hR := PairRows.prepare_spec (ht₄ ▸ h.table) (ht₄ ▸ h.cache) (ht₄ ▸ hB.canonical) hrows
  refine holds_spend_bind _ _ _ _ (fun s₆ hf₆ => ?_) (fun _ _ => trivial)
  refine holds_bind_ok fun M s₇ hpw => ?_
  have hx₅ : Extends s.table s₅.table := ht₄ ▸ hR.extend
  have hBc5 : ∀ g ∈ cp.basis, Canonical context s₅.table g.polynomial :=
    fun g hg => (hB.canonical g hg).extend hA hx₅
  have hM := Preprocess.prepareWith_spec (hf₆.1 ▸ hR.table) (by rw [hf₆.2, hR.support, hs₄]; exact h.support)
    (hf₆.1 ▸ hR.cache) h.table.coherent (hf₆.1 ▸ hx₅) hidx hB.canonical
    (fun r hr => hf₆.1 ▸ hR.reducer r hr) (fun t ht => by
      obtain ⟨r, hr, rfl⟩ := Array.mem_map.mp ht
      exact hf₆.1 ▸ (hR.target r hr).canonical hBc5) hpw
  rw [holds_pure]
  simp only []
  refine holds_bind_ok fun N s₈ hel => ?_
  obtain ⟨hf₈, hE⟩ := eliminate_spec hM.valid hel
  generalize hc : (F4.commit context limits cp { Q' with density := some M.density } pairs M.cache M.choices
    N).run s₈ = r
  rcases r with ⟨_ | cp'', s₉⟩
  · trivial
  have hx7 : Extends s.table s₇.table := hx₅.trans (hf₆.1 ▸ hM.extend)
  have hA7 := hM.table.arity
  have hB7 := hB.extend hA hx7
  have hBatch : Batch context F s₈ cp { Q' with density := some M.density } pairs M.cache N := by
    refine Batch.frame ?_ hf₈.1 hf₈.2
    refine ⟨hM.table, hM.support, hM.cache, hB7.append (hE.basis hA7) (fresh hM hE hB7), ?_, fun g hg => ?_,
      fun p hp => ?_, fun k hk => ?_, fun p hp => ?_, fun Q'' hh ha hf hr => ?_,
      leads_append hlds hbelow⟩
    · rw [denotes_extend hA hx7 hB.canonical]; exact h.ideal
    · refine Preprocess.span_ideal hR hM (hf₆.1 ▸ Extends.refl _) (hE.mem _ ?_)
      exact List.mem_map_of_mem (f := fun x : BasisElement => denotePoly context s₇.table x.polynomial)
        (Array.mem_toList_iff.mpr hg)
    · obtain ⟨hlr, hr, hL⟩ := heap_bounds h p (hsub p hp)
      have hl : p.left < cp.basis.size := by omega
      refine ⟨Nat.lt_of_lt_of_le hL.1 hx7.count, ?_⟩
      rw [lm_append hl, lm_append hr, lm_extend hB hA hx7 hl, lm_extend hB hA hx7 hr,
        Normalize.mono_extend context hA hx7 hL.1]
      exact hL.2
    · obtain ⟨hk, h1, h2⟩ := hres k hk
      exact (Resolved.extend hA hx7 hB.canonical (by omega) h2 hk).append (by omega) h2
    · obtain ⟨hlr, hr, hL⟩ := heap_bounds h p (hpairs p hp)
      have hl : p.left < cp.basis.size := by omega
      refine ⟨hlr, ?_⟩
      have hlcm : mono s₄.table context.variables p.lcm =
          (order context).degree (denotePoly context s₄.table cp.basis[p.left]!.polynomial) ⊔
            (order context).degree (denotePoly context s₄.table cp.basis[p.right]!.polynomial) := by
        rw [ht₄]
        change _ = (order context).degree (den context s.table cp.basis p.left) ⊔
          (order context).degree (den context s.table cp.basis p.right)
        rw [hB.degree hA hl, hB.degree hA hr]
        exact hL.2
      have hsp := Preprocess.spoly_mem hR hM (hf₆.1 ▸ Extends.refl _) (ht₄ ▸ hA) (ht₄ ▸ hB.canonical) hp
        (ht₄ ▸ hL.1) hlcm
      rw [ht₄] at hsp
      have hrep := hE.repBelow (G := denotes context s₇.table cp.basis) hM.multiples hsp
        (d := lcmSyn (order context) (den context s.table cp.basis p.left) (den context s.table cp.basis p.right))
        (fun hne => (order context).degree_sPolynomial_lt_sup_degree hne)
      unfold Resolved
      simp only []
      rw [den_append hl, den_append hr, den_extend hA hx7 hB.canonical hl, den_extend hA hx7 hB.canonical hr,
        denotes_append]
      exact hrep
    · obtain ⟨lev, hq⟩ := hcov Q'' hh ha hf hr
      exact ⟨lev, hq.congr fun i hi => by rw [lm_append hi, lm_extend hB hA hx7 hi]⟩
  rcases commit_spec hBatch hc with hc' | hc'
  · exact .inl hc'
  · exact .inr (.inr hc')

/-- The driver invariant reads only the arena and the support scratch. -/
theorem Inv.frame {s s' : Workspace} {cp : F4.Checkpoint} (h : Inv context F s cp)
    (ht : s'.table = s.table) (hs : s'.support = s.support) : Inv context F s' cp := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨ht ▸ h1, hs ▸ h2, ht ▸ h3, ht ▸ h4, ht ▸ h5, ht ▸ h6, ht ▸ h7, ht ▸ h8, h9⟩

/-- **`F4.step` at the `.input` checkpoint.** From valid generators over a
valid arena and scratch, a successful step has an empty cache and either
establishes the driver invariant at a `.pairs` checkpoint or exits with a unit. -/
theorem step_input {limits : Limits} {raw : Array RawPolynomial} {cp cp' : F4.Checkpoint}
    {s s' : Workspace} (hphase : cp.phase = .input) (hraw : ∀ r ∈ raw, RawValid context r)
    (hT : TableValid s.table context.variables) (hS : Support.SupportValid s.support)
    (h : (F4.step context limits raw cp).run s = (.ok cp', s')) :
    cp'.cache = .empty ∧
      ((cp'.phase = .pairs ∧ Inv context (raw.toList.map (denoteRaw context)) s' cp') ∨
        (cp'.phase = .complete ∧ Unit context (raw.toList.map (denoteRaw context)) s' cp'.basis)) := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp' s' => cp'.cache = .empty ∧
      ((cp'.phase = .pairs ∧ Inv context (raw.toList.map (denoteRaw context)) s' cp') ∨
        (cp'.phase = .complete ∧ Unit context (raw.toList.map (denoteRaw context)) s' cp'.basis))) ?_ h
  unfold F4.step
  refine holds_spend_bind _ _ _ _ (fun s1 h1 => ?_) (fun _ _ => trivial)
  rw [hphase]
  exact Final.holds_of_ok fun cp' s' hrun =>
    input_spec hraw (h1.1 ▸ hT) (h1.2 ▸ hS) hrun

/-- **The certified exit.** An accepted exit witness turns the driver invariant
into the hypotheses of final interreduction. -/
theorem Inv.certify {raw : Array RawPolynomial} {s : Workspace} {cp : F4.Checkpoint}
    (h : Inv context (raw.toList.map (denoteRaw context)) s cp) {w : Exit.Witness}
    (hw : Exit.check context s.table (cp.basis.map (·.polynomial.monomial 0)) raw w = true) :
    Ready context (raw.toList.map (denoteRaw context)) s cp.basis cp.cache where
  table := h.table
  support := h.support
  cache := h.cache
  elements g hg := ⟨h.basis.canonical g hg, h.basis.nonzero g hg⟩
  groebner := by
    refine Exit.groebner_of_check h.table.arity h.basis (fun x hx => ?_) hw
    rw [← h.ideal]
    exact Ideal.subset_span hx

/-- **The `.pairs` body** `F4.pairs`: the certified exit attempt, then a round.
A successful run from the driver invariant preserves it, or reaches
`.interreduce` with the hypotheses of final interreduction, or exits with a
unit. -/
theorem pairs_spec {limits : Limits} {raw : Array RawPolynomial} {cp cp' : F4.Checkpoint}
    {s s' : Workspace} (hphase : cp.phase = .pairs)
    (hinv : Inv context (raw.toList.map (denoteRaw context)) s cp)
    (h : (F4.pairs context limits raw cp).run s = (.ok cp', s')) :
    let F := raw.toList.map (denoteRaw context)
    (cp'.phase = .pairs ∧ Inv context F s' cp') ∨
      (cp'.phase = .interreduce ∧ Ready context F s' cp'.basis cp'.cache) ∨
      (cp'.phase = .complete ∧ Unit context F s' cp'.basis) := by
  intro F
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp' s' =>
    (cp'.phase = .pairs ∧ Inv context F s' cp') ∨
      (cp'.phase = .interreduce ∧ Ready context F s' cp'.basis cp'.cache) ∨
      (cp'.phase = .complete ∧ Unit context F s' cp'.basis)) ?_ h
  unfold F4.pairs
  rw [Solve.holds_ite]
  split
  · rw [holds_bind]
    refine holds_mono Exit.attempt_spec (fun b s₁ hb => ?_) (fun _ _ _ => trivial)
    obtain ⟨hf, hb⟩ := hb
    cases b with
    | true =>
      obtain ⟨w, hw⟩ := hb rfl
      exact .inr (.inl ⟨rfl, (hinv.frame hf.1 hf.2).certify (hf.1 ▸ hw)⟩)
    | false =>
      exact Final.holds_of_ok fun cp' s' hrun =>
        round_spec (cp := { cp with exit := cp.basis.size }) hphase { hinv.frame hf.1 hf.2 with } hrun
  · exact Final.holds_of_ok fun cp' s' hrun => round_spec hphase hinv hrun

/-- A run of `F4.pairs` that stays in `.pairs` is a round of the checkpoint,
up to its last-attempt marker, from a workspace with the same arena and
support scratch. -/
private theorem pairs_round {limits : Limits} {raw : Array RawPolynomial} {cp cp' : F4.Checkpoint}
    {s s' : Workspace} (h : (F4.pairs context limits raw cp).run s = (.ok cp', s'))
    (hp : cp'.phase = .pairs) :
    ∃ s₁ e, Frame s s₁ ∧ (F4.round context limits { cp with exit := e }).run s₁ = (.ok cp', s') := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp' s' => cp'.phase = .pairs →
    ∃ s₁ e, Frame s s₁ ∧ (F4.round context limits { cp with exit := e }).run s₁ = (.ok cp', s'))
    ?_ h hp
  unfold F4.pairs
  rw [Solve.holds_ite]
  split
  · rw [holds_bind]
    refine holds_mono Exit.attempt_spec (fun b s₁ hb => ?_) (fun _ _ _ => trivial)
    cases b with
    | true => intro h; cases h
    | false => exact Final.holds_of_ok fun cp' s' hrun _ => ⟨s₁, _, hb.1, hrun⟩
  · exact Final.holds_of_ok fun cp' s' hrun _ => ⟨s, cp.exit, Frame.refl s, hrun⟩

/-- **`F4.step` at a `.pairs` checkpoint.** A successful step from the driver
invariant preserves it, or reaches `.interreduce` with the hypotheses of final
interreduction, or exits with a unit. -/
theorem step_pairs {limits : Limits} {raw : Array RawPolynomial} {cp cp' : F4.Checkpoint}
    {s s' : Workspace} (hphase : cp.phase = .pairs)
    (hinv : Inv context (raw.toList.map (denoteRaw context)) s cp)
    (h : (F4.step context limits raw cp).run s = (.ok cp', s')) :
    let F := raw.toList.map (denoteRaw context)
    (cp'.phase = .pairs ∧ Inv context F s' cp') ∨
      (cp'.phase = .interreduce ∧ Ready context F s' cp'.basis cp'.cache) ∨
      (cp'.phase = .complete ∧ Unit context F s' cp'.basis) := by
  intro F
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp' s' =>
    (cp'.phase = .pairs ∧ Inv context F s' cp') ∨
      (cp'.phase = .interreduce ∧ Ready context F s' cp'.basis cp'.cache) ∨
      (cp'.phase = .complete ∧ Unit context F s' cp'.basis)) ?_ h
  unfold F4.step
  refine holds_spend_bind _ _ _ _ (fun s1 h1 => ?_) (fun _ _ => trivial)
  rw [hphase]
  exact Final.holds_of_ok fun cp' s' hrun =>
    pairs_spec hphase (hinv.frame h1.1 h1.2) hrun

end HexGroebnerTheory.Refines.Round
/--
info: '_private.HexGroebnerTheory.Refines.Round.0.HexGroebnerTheory.Refines.Round.round_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Round.round_spec
/-- info: 'HexGroebnerTheory.Refines.Round.select_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Round.select_facts
/-- info: 'HexGroebnerTheory.Refines.Round.step_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Round.step_input
/-- info: 'HexGroebnerTheory.Refines.Round.step_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Round.step_pairs
/-- info: 'HexGroebnerTheory.Refines.Round.pairs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Round.pairs_spec
