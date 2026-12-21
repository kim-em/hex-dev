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
    Coverage.Combines limits s.table s₃.table ∧ s₃.support = s₂.support ∧
      (∀ p ∈ pairs, p.left < p.right ∧ p.right < cp.basis.size ∧
        LcmAt context s.table s₃.table cp.basis p) ∧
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
  have hc : ∀ {T}, Coverage.Combines limits s₂.table T → Coverage.Combines limits s.table T :=
    fun hc => by rw [ht] at hc; exact hc
  have hcr := chain_resolved (s := s₂) (ht ▸ h.table) (ht ▸ h.basis) (ht ▸ hidx0)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := hq.heap p hp
      exact ⟨by omega, h2⟩) (fun k hk => ht ▸ h.resolved k hk) sel
  refine ⟨hc sel.table, sel.support, fun p hp => ?_,
    fun k hk => ⟨ht ▸ hcr k hk, ?_⟩, by rw [sel.leads, sel.active]; exact h.leads,
    fun i hi => by
      rw [sel.active] at hi
      have := hq.below i hi; have := hq.frontier; omega,
    fun Q'' hh ha hf hr => ⟨lev, Coverage.select_inv rfl hq hrun
      (fun T hT i hi => lm_extend h.basis hA (Combines.valid (hc hT) h.table).2 hi)
      (fun p T v v' hl hr hv hcomb hT => by
        obtain ⟨hvv, hxv⟩ := Combines.valid (hc hv) h.table
        exact (lcm_of_combine h.basis h.table hl hr hvv hxv hcomb hT).2)
      (fun l t ks t' htt hd k hk => ?_) hh ha hf hr⟩⟩
  · have hph : queued p ∈ PairHeap.toMultiset cp.queue.heap := by
      rw [sel.split]
      exact Multiset.mem_add.2 (.inl (Multiset.mem_add.2 (.inl (Multiset.mem_coe.2
        (List.mem_map_of_mem (f := queued) (Array.mem_toList_iff.2 hp))))))
    obtain ⟨h1, h2⟩ : p.left < p.right ∧ p.right < cp.basis.size := hq.heap _ hph
    obtain ⟨-, -, q, v, v', t', hv, hcomb, -, -, hrest⟩ := sel.keep p hp
    obtain ⟨hvv, hxv⟩ := Combines.valid (hc hv) h.table
    exact ⟨h1, h2, lcm_of_combine h.basis h.table (by omega) h2 hvv hxv hcomb hrest⟩
  · rcases (sel.resolved k).1 hk with hk | ⟨x, hx, -, rfl⟩
    · exact hq.resolved k hk
    · have hxh : queued x.1 ∈ PairHeap.toMultiset cp.queue.heap := by
        rw [sel.split]
        exact Multiset.mem_add.2 (.inl (Multiset.mem_add.2 (.inr (Multiset.mem_coe.2
          (List.mem_map_of_mem (f := queued ∘ Prod.fst) hx)))))
      obtain ⟨h1, h2⟩ : x.1.left < x.1.right ∧ x.1.right < cp.basis.size := hq.heap _ hxh
      simp only [key, Nat.min_eq_left h1.le, Nat.max_eq_right h1.le]
      exact ⟨h1, h2⟩
  · have hxt := (Combines.valid (hc htt) h.table).2
    have hE := Index.divisors_answer hs rfl h.table.coherent hxt hL hd
    obtain ⟨⟨hkB, -⟩, hkd⟩ := hE.1 k hk
    rw [Normalize.mono_extend context hA hxt (lead_lt h.basis hkB)] at hkd
    exact ⟨hkB, hkd⟩

/-- `F4.commit` replaces the checkpoint's reducer cache, so it ignores it. -/
private theorem commit_cache (limits : Limits) (cp : F4.Checkpoint) (c : ReducerCache) Q pairs cache choices
    new : F4.commit context limits { cp with cache := c } Q pairs cache choices new =
      F4.commit context limits cp Q pairs cache choices new := by
  unfold F4.commit; rfl

/-- **The early exit.** An accepted exit witness for `B ++ N` after a round that
established `Batch` gives the hypotheses of final interreduction. -/
private theorem Batch.certify {raw : Array RawPolynomial} {s : Workspace} {cp : F4.Checkpoint}
    {Q : PairQueue} {pairs : Array CriticalPair} {cache : ReducerCache} {N : Array BasisElement}
    (h : Batch context (raw.toList.map (denoteRaw context)) s cp Q pairs cache N) {w : Exit.Witness}
    (hw : Exit.check context s.table ((cp.basis ++ N).map (·.polynomial.monomial 0)) raw w = true) :
    Ready context (raw.toList.map (denoteRaw context)) s (cp.basis ++ N) cache where
  table := h.table
  support := h.support
  cache := h.cache
  elements g hg := ⟨h.basis.canonical g hg, h.basis.nonzero g hg⟩
  groebner := by
    refine Exit.groebner_of_check h.table.arity h.basis (fun x hx => ?_) hw
    rw [← h.ideal]
    rw [Set.mem_setOf_eq, denotes_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact Ideal.subset_span hx
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact h.mem g (Array.mem_toList_iff.mp hg)

/-- **A round.** A successful `F4.round` from the driver invariant preserves
it, or reaches `.interreduce` with the hypotheses of final interreduction when
`F` denotes the generators `raw` (the certified exit before a large
installation needs them), or exits with a unit. -/
private theorem round_spec {limits : Limits} {raw : Array RawPolynomial} {s s' : Workspace}
    {cp cp' : F4.Checkpoint} (hphase : cp.phase = .pairs) (h : Inv context F s cp)
    (hrun : (F4.round context limits raw cp).run s = (.ok cp', s')) :
    (cp'.phase = .pairs ∧ Inv context F s' cp') ∨
      (cp'.phase = .interreduce ∧
        (F = raw.toList.map (denoteRaw context) → Ready context F s' cp'.basis cp'.cache)) ∨
      (cp'.phase = .complete ∧ Unit context F s' cp'.basis) := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp' s' =>
    (cp'.phase = .pairs ∧ Inv context F s' cp') ∨
      (cp'.phase = .interreduce ∧
        (F = raw.toList.map (denoteRaw context) → Ready context F s' cp'.basis cp'.cache)) ∨
      (cp'.phase = .complete ∧ Unit context F s' cp'.basis)) ?_ hrun
  have hA := h.table.arity
  have hB := h.basis
  unfold F4.round F4.select
  rw [holds_bind, Solve.holds_ite]
  split
  · rename_i hempty
    right; left
    exact ⟨rfl, fun _ => h.ready ((HexGroebnerTheory.Refines.PairHeap.isEmpty_iff _).1 hempty)⟩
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
  obtain ⟨hc₃, hs₃, hpairs, hres, hlds, hbelow, hcov⟩ := select_facts h hch.table hidx hsel
  obtain ⟨hT₃, hx₃⟩ := Combines.valid hc₃ h.table
  simp only []
  rw [holds_bind]
  refine holds_modify (fun _ => ⟨rfl, rfl⟩) fun s₄ hf₄ => ?_
  have hT₄ : TableValid s₄.table context.variables := hf₄.1 ▸ hT₃
  have hx₄ : Extends s.table s₄.table := hf₄.1 ▸ hx₃
  have hB₄ := hB.extend hA hx₄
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
    refine ⟨hT₄, hs₄ ▸ h.support, h.cache.extend hA hx₄, hB₄,
      by rw [denotes_extend hA hx₄ hB.canonical]; exact h.ideal,
      fun k hk => ?_, ⟨lev, hq.congr fun i hi => lm_extend hB hA hx₄ hi⟩, hlds⟩
    obtain ⟨hk, h1, h2⟩ := hres k hk
    exact Resolved.extend hA hx₄ hB.canonical (h1.trans h2) h2 hk
  rename_i hpe
  refine holds_bind_ok fun rows s₅ hrows => ?_
  have hR := PairRows.prepare_spec hT₄ (h.cache.extend hA hx₄) hB₄.canonical hrows
  refine holds_spend_bind _ _ _ _ (fun s₆ hf₆ => ?_) (fun _ _ => trivial)
  refine holds_bind_ok fun M s₇ hpw => ?_
  have hx₅ : Extends s.table s₅.table := hx₄.trans hR.extend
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
  have hx7 : Extends s.table s₇.table := hx₅.trans (hf₆.1 ▸ hM.extend)
  have hA7 := hM.table.arity
  have hB7 := hB.extend hA hx7
  have hBatch : Batch context F s₈ cp { Q' with density := some M.density } pairs M.cache N := by
    refine Batch.frame ?_ hf₈.1 hf₈.2
    refine ⟨hM.table, hM.support, hM.cache, hB7.append (hE.basis hA7) (fresh hM hE hB7), ?_, fun g hg => ?_,
      fun k hk => ?_, fun p hp => ?_, fun Q'' hh ha hf hr => ?_,
      leads_append hlds hbelow⟩
    · rw [denotes_extend hA hx7 hB.canonical]; exact h.ideal
    · refine Preprocess.span_ideal hR hM (hf₆.1 ▸ Extends.refl _) (hE.mem _ ?_)
      exact List.mem_map_of_mem (f := fun x : BasisElement => denotePoly context s₇.table x.polynomial)
        (Array.mem_toList_iff.mpr hg)
    · obtain ⟨hk, h1, h2⟩ := hres k hk
      exact (Resolved.extend hA hx7 hB.canonical (by omega) h2 hk).append (by omega) h2
    · obtain ⟨hlr, hr, hL⟩ := hpairs p hp
      have hl : p.left < cp.basis.size := by omega
      refine ⟨hlr, ?_⟩
      have hB₃ := hB.extend hA hx₃
      have hlcm : mono s₄.table context.variables p.lcm =
          (order context).degree (denotePoly context s₄.table cp.basis[p.left]!.polynomial) ⊔
            (order context).degree (denotePoly context s₄.table cp.basis[p.right]!.polynomial) := by
        rw [hf₄.1]
        change _ = (order context).degree (den context s₃.table cp.basis p.left) ⊔
          (order context).degree (den context s₃.table cp.basis p.right)
        rw [hB₃.degree hT₃.arity hl, hB₃.degree hT₃.arity hr, lm_extend hB hA hx₃ hl,
          lm_extend hB hA hx₃ hr]
        exact hL.2
      have hsp := Preprocess.spoly_mem hR hM (hf₆.1 ▸ Extends.refl _) hT₄.arity hB₄.canonical hp
        (hf₄.1 ▸ hL.1) hlcm
      have e : ∀ i < cp.basis.size,
          denotePoly context s₄.table cp.basis[i]!.polynomial = den context s.table cp.basis i :=
        fun i hi => den_extend hA hx₄ hB.canonical hi
      rw [e _ hl, e _ hr] at hsp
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
  have hcommit : ∀ s₉, Frame s₈ s₉ → Holds ((F4.commit context limits { cp with cache := .empty }
      { Q' with density := some M.density } pairs M.cache M.choices N).run s₉) (fun cp' s' =>
      (cp'.phase = .pairs ∧ Inv context F s' cp') ∨
        (cp'.phase = .interreduce ∧
          (F = raw.toList.map (denoteRaw context) → Ready context F s' cp'.basis cp'.cache)) ∨
        (cp'.phase = .complete ∧ Unit context F s' cp'.basis)) (fun _ _ => True) := by
    intro s₉ hf₉
    rw [commit_cache]
    generalize hc : (F4.commit context limits cp { Q' with density := some M.density } pairs M.cache M.choices
      N).run s₉ = r
    rcases r with ⟨_ | cp'', s₁₀⟩
    · trivial
    rcases commit_spec (hBatch.frame hf₉.1 hf₉.2) hc with hc' | hc'
    · exact .inl hc'
    · exact .inr (.inr hc')
  rw [Solve.holds_ite]
  split
  · rw [holds_bind]
    refine holds_mono Exit.attempt_spec (fun b s₉ hb => ?_) (fun _ _ _ => trivial)
    obtain ⟨hf₉, hb⟩ := hb
    cases b with
    | true =>
      obtain ⟨w, hw⟩ := hb rfl
      refine .inr (.inl ⟨rfl, fun hF => ?_⟩)
      subst hF
      exact (hBatch.frame hf₉.1 hf₉.2).certify (hf₉.1 ▸ hw)
    | false => exact hcommit s₉ hf₉
  · exact hcommit s₈ (Frame.refl _)

/-- The driver invariant reads only the arena and the support scratch. -/
theorem Inv.frame {s s' : Workspace} {cp : F4.Checkpoint} (h : Inv context F s cp)
    (ht : s'.table = s.table) (hs : s'.support = s.support) : Inv context F s' cp := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨ht ▸ h1, hs ▸ h2, ht ▸ h3, ht ▸ h4, ht ▸ h5, ht ▸ h6, ht ▸ h7, h8⟩

/-- The driver invariant survives a valid extension of the arena. -/
theorem Inv.extend {s s' : Workspace} {cp : F4.Checkpoint} (h : Inv context F s cp)
    (hT : TableValid s'.table context.variables) (hx : Extends s.table s'.table)
    (hs : s'.support = s.support) : Inv context F s' cp := by
  have hA := h.table.arity
  have hB := h.basis
  obtain ⟨lev, hq⟩ := h.queue
  refine ⟨hT, hs ▸ h.support, h.cache.extend hA hx, hB.extend hA hx,
    by rw [denotes_extend hA hx hB.canonical]; exact h.ideal, fun k hk => ?_,
    ⟨lev, hq.congr fun i hi => lm_extend hB hA hx hi⟩, h.leads⟩
  obtain ⟨h1, h2⟩ := hq.resolved k hk
  exact Resolved.extend hA hx hB.canonical (h1.trans h2) h2 (h.resolved k hk)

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
  · rw [Solve.holds_get_bind]
    simp only []
    have skip : ∀ {p : Array Bool} {s₁ : Workspace}, Frame s s₁ → Holds ((F4.round context limits raw
        { cp with exit := cp.basis.size, pure := p, scanned := cp.basis.size }).run s₁) (fun cp' s' =>
        (cp'.phase = .pairs ∧ Inv context F s' cp') ∨
          (cp'.phase = .interreduce ∧ Ready context F s' cp'.basis cp'.cache) ∨
          (cp'.phase = .complete ∧ Unit context F s' cp'.basis)) (fun _ _ => True) := by
      intro p s₁ hf
      have hI : Inv context F s₁ { cp with exit := cp.basis.size, pure := p, scanned := cp.basis.size } :=
        { hinv.frame hf.1 hf.2 with }
      exact Final.holds_of_ok fun cp' s' hrun =>
        (round_spec (cp := { cp with exit := cp.basis.size, pure := p, scanned := cp.basis.size })
          hphase hI hrun).imp_right (Or.imp_left fun h => ⟨h.1, h.2 rfl⟩)
    rw [Solve.holds_ite]
    split
    · rw [holds_bind]
      refine holds_mono Exit.attempt_spec (fun b s₁ hb => ?_) (fun _ _ _ => trivial)
      obtain ⟨hf, hb⟩ := hb
      cases b with
      | true =>
        obtain ⟨w, hw⟩ := hb rfl
        exact .inr (.inl ⟨rfl, (hinv.frame hf.1 hf.2).certify (hf.1 ▸ hw)⟩)
      | false => exact skip hf
    · exact skip (Frame.refl s)
  · exact Final.holds_of_ok fun cp' s' hrun =>
      (round_spec hphase hinv hrun).imp_right (Or.imp_left fun h => ⟨h.1, h.2 rfl⟩)

/-- A run of `F4.pairs` that stays in `.pairs` is a round of the checkpoint,
up to its last-attempt marker, from a workspace with the same arena and
support scratch. -/
private theorem pairs_round {limits : Limits} {raw : Array RawPolynomial} {cp cp' : F4.Checkpoint}
    {s s' : Workspace} (h : (F4.pairs context limits raw cp).run s = (.ok cp', s'))
    (hp : cp'.phase = .pairs) :
    ∃ s₁ e p n, Frame s s₁ ∧
      (F4.round context limits raw { cp with exit := e, pure := p, scanned := n }).run s₁ = (.ok cp', s') := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp' s' => cp'.phase = .pairs →
    ∃ s₁ e p n, Frame s s₁ ∧
      (F4.round context limits raw { cp with exit := e, pure := p, scanned := n }).run s₁ = (.ok cp', s'))
    ?_ h hp
  unfold F4.pairs
  rw [Solve.holds_ite]
  split
  · rw [Solve.holds_get_bind]
    simp only []
    rw [Solve.holds_ite]
    split
    · rw [holds_bind]
      refine holds_mono Exit.attempt_spec (fun b s₁ hb => ?_) (fun _ _ _ => trivial)
      cases b with
      | true => intro h; cases h
      | false => exact Final.holds_of_ok fun cp' s' hrun _ => ⟨s₁, _, _, _, hb.1, hrun⟩
    · exact Final.holds_of_ok fun cp' s' hrun _ => ⟨s, _, _, _, Frame.refl s, hrun⟩
  · exact Final.holds_of_ok fun cp' s' hrun _ => ⟨s, cp.exit, cp.pure, cp.scanned, Frame.refl s, hrun⟩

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
