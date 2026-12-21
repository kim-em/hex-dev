/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Progress.Commit
public import HexGroebnerTheory.Refines.Settle.Progress.Phase
public import HexGroebnerTheory.Refines.Settle.Measure
public import HexGroebnerTheory.Refines.Settle.Growth
public import HexGroebnerTheory.Refines.Round
public import HexGroebnerTheory.Refines.Driver.Trace
import all HexGroebner.F4
import all HexGroebnerTheory.Refines.Round
import all HexGroebnerTheory.Refines.Round.Basic
import all HexGroebnerTheory.Refines.Round.Commit
import all HexGroebnerTheory.Refines.Settle.Progress.Commit

@[expose] public section

/-! Round progress of the F4 driver.

`state` abstracts a workspace and checkpoint as a `Settle.Round`: the leading
monomials of the basis, read in the arena, and the number of queued pairs.
`step_next`: a successful `F4.step` from a `.pairs` checkpoint satisfying the
driver invariant that stays in `.pairs` keeps the invariant and makes progress
in `Round.Next`, the well-founded relation of `Round.next_wf`.

* With no selected pair, or with selected pairs whose elimination returns no
  new row, the basis is unchanged and the heap strictly shrinks
  (`Growth.select_size`; `F4.commit` only resolves the selected pairs and
  installs no index).
* With new rows, the basis is extended by them, and by symbolic preprocessing
  closure no old leading monomial divides the leading monomial of any new row
  (`Progress.fresh`). The heap may grow.

In both cases the old leading monomials are a prefix of the new ones
(`Round.Next.prefix`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle

namespace Round

variable {σ : Type*}

/-- **Leading monomials only grow.** The leading monomials before a round are a
prefix of those after it. -/
theorem Next.prefix {t s : Round σ} (h : Next t s) : s.leads <+: t.leads := by
  rcases h with ⟨new, h, -⟩ | ⟨h, -⟩
  · exact ⟨new, h.symm⟩
  · rw [h]

end Round

namespace Progress
open Hex.Groebner Hex.Groebner.PairQueue Solve Queue
open scoped Solve

variable {context : Context} {F : List (Poly context)}

/-- The leading monomials of a basis, read in the arena `T`. -/
def leads (context : Context) (T : MonomialTable) (B : Array BasisElement) :
    List (Fin context.variables →₀ ℕ) :=
  B.toList.map fun g => mono T context.variables (g.polynomial.monomial 0)

/-- The round state of a workspace and checkpoint: the leading monomials of the
basis and the number of queued pairs. -/
def state (context : Context) (x : Workspace × F4.Checkpoint) : Round (Fin context.variables) :=
  ⟨leads context x.1.table x.2.basis, x.2.queue.heap.size⟩

theorem leads_append (T : MonomialTable) (B N : Array BasisElement) :
    leads context T (B ++ N) = leads context T B ++ leads context T N := by
  simp [leads]

theorem leads_extend {T T' : MonomialTable} {B : Array BasisElement} (hB : Refines.Round.Basis context T B)
    (hA : T.arity = context.variables) (hx : Extends T T') : leads context T' B = leads context T B := by
  unfold leads
  refine List.map_congr_left fun g hg => ?_
  have hg := Array.mem_toList_iff.mp hg
  exact Normalize.mono_extend context hA hx ((hB.canonical g hg).ids 0 (hB.nonzero g hg))

/-- The round measure after a successful `F4.round` that stays in `.pairs`. -/
private theorem round_next {limits : Limits} {raw : Array RawPolynomial} {s s' : Workspace}
    {cp cp' : F4.Checkpoint}
    (h : Refines.Round.Inv context F s cp)
    (hrun : (F4.round context limits raw cp).run s = (.ok cp', s')) (hphase : cp'.phase = .pairs) :
    Round.Next (state context (s', cp')) (state context (s, cp)) := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp' s' => cp'.phase = .pairs →
    Round.Next (state context (s', cp')) (state context (s, cp))) ?_ hrun hphase
  have hA := h.table.arity
  have hB := h.basis
  obtain ⟨lev₀, hq₀⟩ := h.queue
  unfold F4.round F4.select
  rw [holds_bind, Solve.holds_ite]
  split
  · intro hp; cases hp
  rename_i hne
  rw [Solve.holds_get_bind]
  simp only []
  rw [Solve.holds_ite]
  split
  · rw [holds_bind, Solve.holds_throw]; trivial
  rw [holds_bind, Solve.holds_set]
  refine Refines.Round.holds_bind_ok fun sub s₁ hr => ?_
  obtain ⟨hch₁, hsub⟩ := Refines.Round.restrict_run hr
  obtain rfl := hsub sub rfl
  refine Refines.Round.holds_bind_ok fun index s₂ hb => ?_
  have hch := hch₁.trans (Index.build_charges hb)
  have hidx : Index.Indexes index s.table context.variables cp.basis := by
    have := Index.build_indexes hb
    rw [hch₁.table] at this
    exact this.restrict h.restricts
  refine Refines.Round.holds_bind_ok fun x s₃ hsel => ?_
  obtain ⟨pairs, Q'⟩ := x
  have hlt : Q'.heap.size < cp.queue.heap.size :=
    Growth.select_size hq₀.wf (by simpa using hne) hsel
  obtain ⟨hc₃, hs₃, hpairs, hres, hlds, hbelow, hcov⟩ :=
    Refines.Round.select_facts h hch.table hidx hsel
  obtain ⟨hT₃, hx₃⟩ := Refines.Round.Combines.valid hc₃ h.table
  simp only []
  rw [holds_bind]
  refine Refines.Round.holds_modify (fun _ => ⟨rfl, rfl⟩) fun s₄ hf₄ => ?_
  have hT₄ : TableValid s₄.table context.variables := hf₄.1 ▸ hT₃
  have hx₄ : Extends s.table s₄.table := hf₄.1 ▸ hx₃
  have hB₄ := hB.extend hA hx₄
  have hs₄ : s₄.support = s.support := hf₄.2.trans (hs₃.trans hch.support)
  rw [Solve.holds_ite]
  split
  · simp only [holds_pure]
    intro _
    exact .inr ⟨by simp only [state, leads_extend hB hA hx₄], hlt⟩
  rename_i hpe
  refine Refines.Round.holds_bind_ok fun rows s₅ hrows => ?_
  have hR := PairRows.prepare_spec hT₄ (h.cache.extend hA hx₄) hB₄.canonical hrows
  refine holds_spend_bind _ _ _ _ (fun s₆ hf₆ => ?_) (fun _ _ => trivial)
  refine Refines.Round.holds_bind_ok fun M s₇ hpw => ?_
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
  refine Refines.Round.holds_bind_ok fun N s₈ hel => ?_
  obtain ⟨hf₈, hE⟩ := eliminate_spec hM.valid hel
  -- The exit attempt before a large installation leaves `.pairs` or frames the commit.
  suffices key : ∀ s₈', Frame s₈ s₈' → Holds ((F4.commit context limits { cp with cache := .empty }
      { Q' with density := some M.density } pairs M.cache M.choices N).run s₈')
      (fun cp' s' => cp'.phase = .pairs → Round.Next (state context (s', cp')) (state context (s, cp)))
      (fun _ _ => True) by
    rw [Solve.holds_ite]
    split
    · rw [holds_bind]
      refine holds_mono Refines.Exit.attempt_spec (fun b s₉ hb => ?_) (fun _ _ _ => trivial)
      cases b with
      | true => intro hp; cases hp
      | false => exact key s₉ hb.1
    · exact key s₈ (Frame.refl _)
  intro s₈' hf'
  replace hf₈ := And.intro (hf'.1.trans hf₈.1) (hf'.2.trans hf₈.2)
  rw [Refines.Round.commit_cache]
  generalize hc : (F4.commit context limits cp { Q' with density := some M.density } pairs M.cache M.choices
    N).run s₈' = r
  rcases r with ⟨_ | cp'', s₉⟩
  · trivial
  have hx7 : Extends s.table s₇.table := hx₅.trans (hf₆.1 ▸ hM.extend)
  have hA7 := hM.table.arity
  have hB7 := hB.extend hA hx7
  have hBN7 := hB7.append (hE.basis hA7) (Refines.Round.fresh hM hE hB7)
  have hBatch : Refines.Round.Batch context F s₈' cp { Q' with density := some M.density } pairs M.cache N := by
    refine Refines.Round.Batch.frame ?_ hf₈.1 hf₈.2
    refine ⟨hM.table, hM.support, hM.cache, hBN7, ?_, fun g hg => ?_,
      fun k hk => ?_, fun p hp => ?_, fun Q'' hh ha hf hr => ?_,
      Refines.Round.leads_append hlds hbelow⟩
    · rw [Refines.Round.denotes_extend hA hx7 hB.canonical]; exact h.ideal
    · refine Preprocess.span_ideal hR hM (hf₆.1 ▸ Extends.refl _) (hE.mem _ ?_)
      exact List.mem_map_of_mem (f := fun x : BasisElement => denotePoly context s₇.table x.polynomial)
        (Array.mem_toList_iff.mpr hg)
    · obtain ⟨hk, h1, h2⟩ := hres k hk
      exact (Refines.Round.Resolved.extend hA hx7 hB.canonical (by omega) h2 hk).append (by omega) h2
    · obtain ⟨hlr, hr, hL⟩ := hpairs p hp
      have hl : p.left < cp.basis.size := by omega
      refine ⟨hlr, ?_⟩
      have hB₃ := hB.extend hA hx₃
      have hlcm : mono s₄.table context.variables p.lcm =
          (order context).degree (denotePoly context s₄.table cp.basis[p.left]!.polynomial) ⊔
            (order context).degree (denotePoly context s₄.table cp.basis[p.right]!.polynomial) := by
        rw [hf₄.1]
        change _ = (order context).degree (Refines.Round.den context s₃.table cp.basis p.left) ⊔
          (order context).degree (Refines.Round.den context s₃.table cp.basis p.right)
        rw [hB₃.degree hT₃.arity hl, hB₃.degree hT₃.arity hr, Refines.Round.lm_extend hB hA hx₃ hl,
          Refines.Round.lm_extend hB hA hx₃ hr]
        exact hL.2
      have hsp := Preprocess.spoly_mem hR hM (hf₆.1 ▸ Extends.refl _) hT₄.arity hB₄.canonical hp
        (hf₄.1 ▸ hL.1) hlcm
      have e : ∀ i < cp.basis.size,
          denotePoly context s₄.table cp.basis[i]!.polynomial = Refines.Round.den context s.table cp.basis i :=
        fun i hi => Refines.Round.den_extend hA hx₄ hB.canonical hi
      rw [e _ hl, e _ hr] at hsp
      have hrep := hE.repBelow (G := denotes context s₇.table cp.basis) hM.multiples hsp
        (d := lcmSyn (order context) (Refines.Round.den context s.table cp.basis p.left)
          (Refines.Round.den context s.table cp.basis p.right))
        (fun hne => (order context).degree_sPolynomial_lt_sup_degree hne)
      unfold Refines.Round.Resolved
      simp only []
      rw [Refines.Round.den_append hl, Refines.Round.den_append hr,
        Refines.Round.den_extend hA hx7 hB.canonical hl, Refines.Round.den_extend hA hx7 hB.canonical hr,
        Refines.Round.denotes_append]
      exact hrep
    · obtain ⟨lev, hq⟩ := hcov Q'' hh ha hf hr
      exact ⟨lev, hq.congr fun i hi => by
        rw [Refines.Round.lm_append hi, Refines.Round.lm_extend hB hA hx7 hi]⟩
  intro hp
  obtain ⟨hbasis, hx₉, hnil⟩ := Progress.commit_shape hBatch hc hp
  have hx79 : Extends s₇.table s₉.table := hf₈.1 ▸ hx₉
  have hleads : leads context s₉.table cp''.basis =
      leads context s.table cp.basis ++ leads context s₇.table N := by
    rw [hbasis, leads_extend hBN7 hA7 hx79, leads_append, leads_extend hB hA hx7]
  by_cases hN : N = #[]
  · refine .inr ⟨?_, ?_⟩
    · simp only [state, hleads, hN]; simp [leads]
    · show cp''.queue.heap.size < cp.queue.heap.size
      rw [hnil hN]; exact hlt
  · obtain ⟨g, hg⟩ : ∃ g, g ∈ N := by
      rcases N with ⟨_ | ⟨g, _⟩⟩
      · exact absurd rfl hN
      · exact ⟨g, by simp⟩
    refine .inl ⟨leads context s₇.table N, hleads, mono s₇.table context.variables (g.polynomial.monomial 0),
      List.mem_map.mpr ⟨g, Array.mem_toList_iff.mpr hg, rfl⟩, fun b hb => ?_⟩
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    have hb' := Array.mem_toList_iff.mp hb'
    rw [← Normalize.mono_extend context hA hx7 ((hB.canonical b' hb').ids 0 (hB.nonzero b' hb'))]
    exact Progress.fresh hM hE hB7 b' hb' g hg

/-- **Round progress.** A successful `F4.step` from a `.pairs` checkpoint
satisfying the driver invariant that stays in `.pairs` keeps the invariant and
makes progress in `Round.Next`: either the basis gains leading monomials, one
of which no old leading monomial divides, or the leading monomials are kept
and the heap strictly shrinks. -/
theorem step_next {limits : Limits} {raw : Array RawPolynomial} {a b : Workspace × F4.Checkpoint}
    (ha : Refines.Round.Inv context F a.1 a.2) (hpa : a.2.phase = .pairs)
    (h : Driver.Step context limits raw a b) (hpb : b.2.phase = .pairs) :
    Refines.Round.Inv context F b.1 b.2 ∧ Round.Next (state context b) (state context a) := by
  obtain ⟨s, cp⟩ := a
  obtain ⟨s', cp'⟩ := b
  dsimp only at ha hpa hpb ⊢
  unfold Driver.Step at h
  dsimp only at h
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp' s' => cp'.phase = .pairs →
      Refines.Round.Inv context F s' cp' ∧ Round.Next (state context (s', cp')) (state context (s, cp)))
    ?_ h hpb
  unfold F4.step
  refine holds_spend_bind _ _ _ _ (fun s₁ h₁ => ?_) (fun _ _ => trivial)
  rw [hpa]
  refine Final.holds_of_ok fun cp' s' hrun hp => ?_
  obtain ⟨s₂, e, p, n, hf, hrun⟩ := Refines.Round.pairs_round hrun hp
  have ha' : Refines.Round.Inv context F s₂ { cp with exit := e, pure := p, scanned := n } :=
    { ha.frame (hf.1.trans h₁.1) (hf.2.trans h₁.2) with }
  refine ⟨?_, ?_⟩
  · rcases Refines.Round.round_spec (cp := { cp with exit := e, pure := p, scanned := n }) hpa ha' hrun with
      ⟨-, hI⟩ | ⟨hp', -⟩ | ⟨hp', -⟩
    · exact hI
    · rw [hp] at hp'; cases hp'
    · rw [hp] at hp'; cases hp'
  · have := round_next ha' hrun hp
    simpa only [state, hf.1, h₁.1] using this

end Progress

end HexGroebnerTheory.Refines.Settle

/--
info: 'HexGroebnerTheory.Refines.Settle.Progress.step_next' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.Progress.step_next
/--
info: 'HexGroebnerTheory.Refines.Settle.Round.Next.prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.Round.Next.prefix
