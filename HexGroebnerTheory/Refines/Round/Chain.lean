/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Round.Commit
import all HexGroebner.Pairs

@[expose] public section

/-! Pairs resolved by Buchberger's chain criterion during selection.

`chain_resolved`: after a successful `PairQueue.select`, every resolved pair of
the new queue has a standard representation strictly below its LCM. A pair
pruned by a resolved chain cites a middle member `k`, returned by divisor
enumeration on the pair LCM, whose two connecting pairs were resolved before the
test (initially, or by an earlier prune); `RepBelow.chain` combines their
representations. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Round
open Hex.Groebner Hex.Groebner.PairQueue Solve Queue
open scoped Solve

variable {context : Context}

/-- The S-polynomial of basis entries `i` and `j` has a standard representation
over the basis strictly below its LCM. -/
def Rep (context : Context) (T : MonomialTable) (B : Array BasisElement) (i j : ℕ) : Prop :=
  RepBelow (order context) {x | x ∈ denotes context T B}
    (lcmSyn (order context) (den context T B i) (den context T B j))
    ((order context).sPolynomial (den context T B i) (den context T B j))

theorem rep_of_key {T : MonomialTable} {B : Array BasisElement} {i j : ℕ}
    (h : Resolved context T B (key i j)) : Rep context T B i j := by
  unfold key Resolved at h
  rcases le_total i j with hij | hij
  · rw [Nat.min_eq_left hij, Nat.max_eq_right hij] at h; exact h
  · rw [Nat.min_eq_right hij, Nat.max_eq_left hij] at h; exact h.symm

theorem resolved_key {T : MonomialTable} {B : Array BasisElement} {i j : ℕ}
    (h : Rep context T B i j) : Resolved context T B (key i j) := by
  unfold key Resolved
  rcases le_total i j with hij | hij
  · rw [Nat.min_eq_left hij, Nat.max_eq_right hij]; exact h
  · rw [Nat.min_eq_right hij, Nat.max_eq_left hij]; exact h.symm

/-- **Resolved chains.** After a successful selection, every resolved pair of the
new queue has a standard representation strictly below its LCM, given that the
old resolved pairs do, that heap endpoints lie in the basis, and that the
reducer index indexes the basis over the arena. -/
theorem chain_resolved {limits : Limits} {s s' : Workspace} {B : Array BasisElement}
    {Q Q' : PairQueue} {index : ReducerIndex} {selected : Array CriticalPair}
    {pruned : List (CriticalPair × PairCriterion)}
    (hT : TableValid s.table context.variables) (hB : Basis context s.table B)
    (hidx : Index.Indexes index s.table context.variables B)
    (hheap : ∀ p ∈ PairHeap.toMultiset Q.heap, p.left < B.size ∧ p.right < B.size)
    (hres : ∀ k ∈ Q.resolved, Resolved context s.table B k)
    (sel : Selection context limits index B Q s selected pruned Q' s') :
    ∀ k ∈ Q'.resolved, Resolved context s.table B k := by
  have hA := hT.arity
  obtain ⟨pre, parent, hs, -⟩ := hidx
  have hL : Index.Leads s.table B := fun r hr => lead_lt hB hr.1
  have hpr : ∀ x ∈ pruned, queued x.1 ∈ PairHeap.toMultiset Q.heap := by
    intro x hx
    rw [sel.split]
    exact Multiset.mem_add.2 (.inl (Multiset.mem_add.2 (.inr (Multiset.mem_coe.2
      (List.mem_map_of_mem (f := queued ∘ Prod.fst) hx)))))
  have P : ∀ j (hj : j < pruned.length), pruned[j].2 = .resolved →
      Rep context s.table B pruned[j].1.left pruned[j].1.right := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj hr
      obtain ⟨-, q, v, v', t', hv, hcomb, hgrow, hchain, -⟩ := sel.tested j hj
      rw [hr] at hchain
      obtain ⟨-, ks, s₁, hd, hres', -⟩ := chain_ok hchain
      obtain ⟨k, hk, -, -, h1, h2⟩ := hres' rfl
      obtain ⟨hvv, hxv⟩ := Combines.valid hv hT
      have hxv' : Extends s.table v'.table :=
        (Combines.valid (hv.trans (Coverage.Combines.single hcomb)) hT).2
      have hE := Index.divisors_answer hs rfl hT.coherent hxv' hL hd
      obtain ⟨⟨hkB, -⟩, hkd⟩ := hE.1 k hk
      obtain ⟨hl, hr'⟩ : pruned[j].1.left < B.size ∧ pruned[j].1.right < B.size :=
        hheap _ (hpr _ (List.getElem_mem hj))
      have hlcm := (lcm_of_combine hB hT hl hr' hvv hxv hcomb (.refl _)).2
      rw [hlcm, Normalize.mono_extend context hA hxv' (lead_lt hB hkB)] at hkd
      have memb : ∀ a b, key a b ∈ q.resolved → Rep context s.table B a b := by
        intro a b hab
        rcases (hgrow _).1 hab with h | ⟨x, hx, hx2, hxk⟩
        · exact rep_of_key (hres _ h)
        · obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.1 hx
          simp only [List.length_take] at hj'
          have hj'' : j' < j := by omega
          have e : (pruned.take j)[j'] = pruned[j'] := List.getElem_take
          rw [e] at hx2 hxk
          exact rep_of_key (hxk ▸ resolved_key (ih j' hj'' (by omega) hx2))
      refine RepBelow.chain (order context) (hB.ne_zero hA hkB) ?_ (memb _ _ h1) (memb _ _ h2)
      rw [hB.degree hA hkB, hB.degree hA hl, hB.degree hA hr']
      exact hkd
  intro k hk
  rcases (sel.resolved k).1 hk with h | ⟨x, hx, hx2, rfl⟩
  · exact hres k h
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    exact resolved_key (P j hj hx2)

end HexGroebnerTheory.Refines.Round

end

/-- info: 'HexGroebnerTheory.Refines.Round.chain_resolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Round.chain_resolved
