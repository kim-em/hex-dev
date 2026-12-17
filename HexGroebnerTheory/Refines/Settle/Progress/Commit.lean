/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Round.Commit
import all HexGroebner.F4
import all HexGroebnerTheory.Refines.Round.Basic
import all HexGroebnerTheory.Refines.Round.Install

@[expose] public section

/-! The shape of a committed F4 round, for the termination measure.

`commit_shape`: a successful `F4.commit` that stays in `.pairs` appends the new
rows `N` to the basis, extends the arena, and, when `N` is empty, leaves the heap
of the selection unchanged (the selected pairs are only resolved, and no index
is installed). `fresh`: after closed symbolic preprocessing, no basis leading
monomial divides the leading monomial of a new row. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle.Progress
open Hex.Groebner Hex.Groebner.PairQueue Solve Queue Refines.Round
open scoped Solve

variable {context : Context} {F : List (Poly context)}

/-- Installing from the end of the basis installs nothing. -/
private theorem install_none {limits : Limits} {B : Array BasisElement} {q q' : PairQueue} {w w' : Workspace}
    (h : (F4.install context limits B q B.size).run w = (.ok q', w')) : q' = q := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun q' _ => q' = q) ?_ h
  unfold F4.install
  rw [Solve.holds_ite]
  split
  · rw [holds_bind, Solve.holds_throw]; trivial
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_self, Nat.zero_add,
    Nat.zero_div, List.range'_zero, List.forIn_nil]
  rfl

/-- **Commit shape.** After a round that established `Batch`, a successful
`F4.commit` that stays in `.pairs` appends `N` to the basis and extends the
arena; with no new rows it keeps the heap of the selection. -/
private theorem commit_shape {limits : Limits} {s s' : Workspace} {cp cp' : F4.Checkpoint}
    {Q : PairQueue} {pairs : Array CriticalPair} {cache : ReducerCache} {N : Array BasisElement}
    {choices : Std.HashMap Nat Nat}
    (h : Batch context F s cp Q pairs cache N)
    (hrun : (F4.commit context limits cp Q pairs cache choices N).run s = (.ok cp', s'))
    (hphase : cp'.phase = .pairs) :
    cp'.basis = cp.basis ++ N ∧ Extends s.table s'.table ∧ (N = #[] → cp'.queue.heap = Q.heap) := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp' s' => cp'.phase = .pairs →
    cp'.basis = cp.basis ++ N ∧ Extends s.table s'.table ∧ (N = #[] → cp'.queue.heap = Q.heap))
    ?_ hrun hphase
  have hBN := h.basis
  unfold F4.commit
  simp only []
  rw [holds_bind]
  refine holds_mono (unit_spec (limits := limits) (basis := N) (s := s)) ?_ (fun _ _ _ => trivial)
  rintro r s₁ ⟨hf₁, -⟩
  cases r with
  | some g =>
    simp only []
    split
    · rw [holds_bind, Solve.holds_throw]; trivial
    · intro hp; cases hp
  | none =>
    simp only []
    rw [holds_bind, ← Array.forIn_toList]
    refine holds_mono (Q := fun q w => Frame s w ∧ q.heap = Q.heap ∧ q.active = Q.active ∧ q.leads = Q.leads ∧
        q.frontier = Q.frontier ∧ ∀ k, k ∈ q.resolved ↔ k ∈ Q.resolved ∨ ∃ p ∈ pairs, k = key p.left p.right)
      (holds_forIn' _ _ _ (fun xs q w => ∃ done, done ++ xs = pairs.toList ∧ Frame s w ∧ q.heap = Q.heap ∧
        q.active = Q.active ∧ q.leads = Q.leads ∧ q.frontier = Q.frontier ∧
        ∀ k, k ∈ q.resolved ↔ k ∈ Q.resolved ∨ ∃ p ∈ done, k = key p.left p.right) _ (fun _ _ => True)
        ?_ ?_ s₁ ⟨[], rfl, hf₁, rfl, rfl, rfl, rfl, fun k => by simp⟩) ?_ (fun _ _ _ => trivial)
    · rintro pair xs q w ⟨done, hd, hfw, hh, ha, hl, hfr, hres⟩
      rw [holds_bind]
      rcases hq : (resolve limits q pair.left pair.right).run w with ⟨_ | q', w'⟩
      · trivial
      obtain ⟨rfl, hwo, -⟩ := resolve_ok hq
      refine ⟨done ++ [pair], by simpa using hd, ?_, hh, ha, hl, hfr, fun k => ?_⟩
      · rw [hwo]; exact hfw
      · rw [Queue.mem_insert_iff, hres]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (rfl | h | ⟨p, hp, rfl⟩)
          · exact .inr ⟨pair, .inr rfl, rfl⟩
          · exact .inl h
          · exact .inr ⟨p, .inl hp, rfl⟩
        · rintro (h | ⟨p, hp | rfl, rfl⟩)
          · exact .inr (.inl h)
          · exact .inr (.inr ⟨p, hp, rfl⟩)
          · exact .inl rfl
    · rintro q w ⟨done, hd, hfw, hh, ha, hl, hfr, hres⟩
      simp only [List.append_nil] at hd
      subst hd
      exact ⟨hfw, hh, ha, hl, hfr, fun k => by rw [hres]; simp⟩
    rintro q₁ w₂ ⟨hf₂, hh, ha, hl, hfr, hres⟩
    rw [holds_bind]
    rcases hi : (F4.install context limits (cp.basis ++ N) q₁ cp.basis.size).run w₂ with ⟨_ | q₂, w₃⟩
    · trivial
    have hT₂ : w₂.table = s.table := hf₂.1
    obtain ⟨lev, hcov⟩ := h.queue q₁ hh ha hfr hres
    have hc := install_spec (s := w₂) h.table hBN (by simp) ⟨hT₂ ▸ h.table, hT₂ ▸ Extends.refl _, rfl,
      ⟨lev, hcov⟩, fun p hp => hT₂ ▸ h.lcm p (hh ▸ hp), fun k hk => ?_,
      by rw [hl, ha]; exact h.leads⟩ hi
    · intro _
      refine ⟨rfl, hc.extend, fun hN => ?_⟩
      subst hN
      rw [Array.append_empty] at hi
      exact (install_none hi).symm ▸ hh
    · rcases (hres k).1 hk with hk | ⟨p, hp, rfl⟩
      · exact h.resolved k hk
      · obtain ⟨hlt, hr⟩ := h.selected p hp
        rw [show key p.left p.right = (p.left, p.right) by
          simp [key, Nat.min_eq_left hlt.le, Nat.max_eq_right hlt.le]]
        exact hr

/-- **Fresh leading monomials.** After closed symbolic preprocessing over a
basis, no basis leading monomial divides the leading monomial of a new row of
the elimination. -/
theorem fresh {s₀ s : Workspace} {B targets N : Array BasisElement} {initial : Array SymbolicReducer}
    {M : SymbolicMatrix} (hP : Preprocess.Prepared context s₀ s B targets initial M)
    (hE : Eliminated context s.table M N) (hB : Basis context s.table B) :
    ∀ b ∈ B, ∀ g ∈ N, ¬ mono s.table context.variables (b.polynomial.monomial 0) ≤
      mono s.table context.variables (g.polynomial.monomial 0) := by
  intro b hb g hg hle
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hb
  have hA := hP.table.arity
  have h0 := hE.nonzero _ hg
  obtain ⟨c, hc, hcol⟩ := Array.mem_iff_getElem.mp (hE.columns _ hg 0 h0)
  have hcol' : M.columns[c]! = g.polynomial.monomial 0 := by rw [getElem!_pos _ c hc, hcol]
  have hlead : Index.lead B i = B[i].polynomial.monomial 0 := by
    unfold Index.lead; rw [getElem!_pos B i hi]
  obtain ⟨r, hr, hrl⟩ := hP.closed c hc i ⟨hi, by
    have := hB.nonzero _ (Array.getElem_mem hi); rw [getElem!_pos B i hi]; omega⟩
    (by rw [hcol', hlead]; exact hle)
  have hz := hE.reduced _ hg r hr
  obtain ⟨hrc, hr0⟩ := hP.valid.reducer r hr
  rw [hrc.degree hA hr0, show r.polynomial.monomial 0 = Preprocess.lead r from rfl, hrl, hcol',
    ← (hE.canonical _ hg).degree hA h0] at hz
  have h1 := hE.monic _ hg
  rw [MonomialOrder.leadingCoeff, hz] at h1
  exact zero_ne_one h1

end HexGroebnerTheory.Refines.Settle.Progress

/--
info: '_private.HexGroebnerTheory.Refines.Settle.Progress.Commit.0.HexGroebnerTheory.Refines.Settle.Progress.commit_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.Progress.commit_shape
/--
info: 'HexGroebnerTheory.Refines.Settle.Progress.fresh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.Progress.fresh
