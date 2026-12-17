/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Round.Install
import all HexGroebner.F4
import all HexGroebnerTheory.Refines.Round.Basic
import all HexGroebnerTheory.Refines.Round.Install
import all HexGroebner.Pairs

@[expose] public section

/-! Committing an F4 round.

`commit_spec`: `F4.commit` appends the new rows `N` to the basis `B`. If a new
row is a unit it returns the unit exit (`Unit`). Otherwise it resolves the
selected pairs and installs every new index, and the driver invariant holds
for `B ++ N` (`Inv`), provided the round established `Batch`: valid arena,
scratch and cache; `B ++ N` canonical, nonzero, monic with distinct leading
identifiers; `N` inside the ideal of `B`; the heap LCM identifiers, the old
resolved pairs and the selected pairs with standard representations over
`B ++ N`; and coverage of the first `|B|` entries once the selected pairs are
resolved (`Coverage.select_inv`). The unit check scans only `N`: an old unit
would need no special handling, since the invariant does not exclude one. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Round
open Hex.Groebner Hex.Groebner.PairQueue Solve Queue
open scoped Solve

variable {context : Context}

theorem denotes_append (T : MonomialTable) (B N : Array BasisElement) :
    denotes context T (B ++ N) = denotes context T B ++ denotes context T N := by
  simp [denotes]

theorem Resolved.extend {T T' : MonomialTable} {B : Array BasisElement} {k : ℕ × ℕ}
    (hT : T.arity = context.variables) (hx : Extends T T') (hB : ∀ g ∈ B, Canonical context T g.polynomial)
    (h1 : k.1 < B.size) (h2 : k.2 < B.size) (h : Resolved context T B k) : Resolved context T' B k := by
  unfold Resolved
  rw [den_extend hT hx hB h1, den_extend hT hx hB h2, denotes_extend hT hx hB]
  exact h

/-- The facts a round establishes before `F4.commit`, over the workspace `s`, for
the old checkpoint `cp`, the queue `Q` after selection, the selected pairs, the
cache and the new rows `N`. Leading monomials are read in `cp.basis ++ N`. -/
structure Batch (context : Context) (F : List (Poly context)) (s : Workspace) (cp : F4.Checkpoint)
    (Q : PairQueue) (pairs : Array CriticalPair) (cache : ReducerCache) (N : Array BasisElement) :
    Prop where
  table : TableValid s.table context.variables
  support : Support.SupportValid s.support
  cache : Cache.Valid s.table context.variables cache
  basis : Basis context s.table (cp.basis ++ N)
  ideal : Ideal.span {x | x ∈ denotes context s.table cp.basis} = Ideal.span {f | f ∈ F}
  mem : ∀ g ∈ N, denotePoly context s.table g.polynomial ∈
    Ideal.span {x | x ∈ denotes context s.table cp.basis}
  lcm : ∀ p ∈ PairHeap.toMultiset Q.heap, LcmAt context s.table s.table (cp.basis ++ N) p
  resolved : ∀ k ∈ Q.resolved, Resolved context s.table (cp.basis ++ N) k
  selected : ∀ p ∈ pairs, p.left < p.right ∧ Resolved context s.table (cp.basis ++ N) (p.left, p.right)
  queue : ∀ Q'' : PairQueue, Q''.heap = Q.heap → Q''.active = Q.active → Q''.frontier = Q.frontier →
    (∀ k, k ∈ Q''.resolved ↔ k ∈ Q.resolved ∨ ∃ p ∈ pairs, k = key p.left p.right) →
    ∃ lev, Coverage.Inv (order context) (lm context s.table (cp.basis ++ N)) lev cp.basis.size Q''
  /-- The cached leads are the leading monomials of the active indices. -/
  leads : Q.leads = Q.active.map (Index.lead (cp.basis ++ N))

variable {F : List (Poly context)}

theorem Batch.frame {F : List (Poly context)} {s s' : Workspace} {cp : F4.Checkpoint} {Q : PairQueue}
    {pairs : Array CriticalPair} {cache : ReducerCache} {N : Array BasisElement}
    (h : Batch context F s cp Q pairs cache N) (ht : s'.table = s.table) (hs : s'.support = s.support) :
    Batch context F s' cp Q pairs cache N := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨ht ▸ h1, hs ▸ h2, ht ▸ h3, ht ▸ h4, ht ▸ h5, ht ▸ h6, ht ▸ h7, ht ▸ h8, ht ▸ h9, ht ▸ h10,
    h11⟩

private theorem key_lt' {i j : ℕ} (h : i < j) : key i j = (i, j) := by
  simp [key, Nat.min_eq_left h.le, Nat.max_eq_right h.le]

/-- **Commit.** After a round that established `Batch`, a successful `F4.commit`
returns the unit exit or a `.pairs` checkpoint satisfying the driver invariant. -/
private theorem commit_spec {limits : Limits} {s s' : Workspace} {cp cp' : F4.Checkpoint}
    {Q : PairQueue} {pairs : Array CriticalPair} {cache : ReducerCache} {N : Array BasisElement}
    {choices : Std.HashMap Nat Nat}
    (h : Batch context F s cp Q pairs cache N)
    (hrun : (F4.commit context limits cp Q pairs cache choices N).run s = (.ok cp', s')) :
    (cp'.phase = .pairs ∧ Inv context F s' cp') ∨ (cp'.phase = .complete ∧ Unit context F s' cp'.basis) := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp' s' =>
    (cp'.phase = .pairs ∧ Inv context F s' cp') ∨ (cp'.phase = .complete ∧ Unit context F s' cp'.basis))
    ?_ hrun
  have hA := h.table.arity
  have hBN := h.basis
  have hsz : (cp.basis ++ N).size = cp.basis.size + N.size := Array.size_append
  unfold F4.commit
  simp only []
  rw [holds_bind]
  refine holds_mono (unit_spec (limits := limits) (basis := N) (s := s)) ?_ (fun _ _ _ => trivial)
  rintro r s₁ ⟨hf₁, hr⟩
  cases r with
  | some g =>
    obtain ⟨hgN, hg0, hdeg⟩ := hr g rfl
    simp only []
    split
    · rw [holds_bind, Solve.holds_throw]; trivial
    · right
      have hgB : g ∈ cp.basis ++ N := Array.mem_append_right _ hgN
      have hc := hBN.canonical g hgB
      have h1 := one_of_unit h.table.coherent hc hg0 (hBN.monic g hgB) hdeg
      refine ⟨rfl, g, rfl, hf₁.1 ▸ h.table, hf₁.2 ▸ h.support, hf₁.1 ▸ hc, hg0, hf₁.1 ▸ h1, ?_⟩
      rw [← h.ideal, ← h1]
      exact h.mem g hgN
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
    have hc := install_spec (s := w₂) h.table hBN (by omega) ⟨hT₂ ▸ h.table, hT₂ ▸ Extends.refl _, rfl,
      ⟨lev, hcov⟩, fun p hp => hT₂ ▸ h.lcm p (hh ▸ hp), fun k hk => ?_,
      by rw [hl, ha]; exact h.leads⟩ hi
    · left
      refine ⟨rfl, ?_⟩
      obtain ⟨lev', hcov'⟩ := hc.queue
      have hx := hc.extend
      have hlm : ∀ i < (cp.basis ++ N).size, lm context w₃.table (cp.basis ++ N) i =
          lm context s.table (cp.basis ++ N) i := fun i hi => lm_extend hBN hA hx hi
      refine ⟨hc.table, hc.support ▸ hf₂.2 ▸ h.support, h.cache.extend hA hx, hBN.extend hA hx,
        fun p hp => ?_, ?_, fun k hk => ?_, ⟨lev', hcov'.congr hlm⟩, hc.leads⟩
      · obtain ⟨hl, hr⟩ := hcov'.heap p hp
        obtain ⟨h1, h2⟩ := hc.lcm p hp
        exact ⟨h1, by rw [hlm _ (by omega), hlm _ hr]; exact h2⟩
      · simp only []
        rw [denotes_extend hA hx hBN.canonical, denotes_append, ← h.ideal]
        apply le_antisymm
        · rw [Ideal.span_le]
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact Ideal.subset_span hx
          · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
            exact h.mem g (Array.mem_toList_iff.mp hg)
        · exact Ideal.span_mono fun x hx => List.mem_append_left _ hx
      · obtain ⟨h1, h2⟩ := hcov'.resolved k hk
        change k.2 < (cp.basis ++ N).size at h2
        exact Resolved.extend hA hx hBN.canonical (Nat.lt_trans h1 h2) h2 (hc.resolved k hk)
    · rcases (hres k).1 hk with hk | ⟨p, hp, rfl⟩
      · exact h.resolved k hk
      · obtain ⟨hlt, hr⟩ := h.selected p hp
        rw [key_lt' hlt]; exact hr

end HexGroebnerTheory.Refines.Round
/--
info: '_private.HexGroebnerTheory.Refines.Round.Commit.0.HexGroebnerTheory.Refines.Round.commit_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Round.commit_spec
