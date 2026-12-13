/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.Pairs
public import HexGroebnerTheory.Refines.Coverage.Basic

@[expose] public section

/-! Pair selection preserves queue-level coverage.

`select_inv`: after a successful `PairQueue.select`, once the selected pairs
are resolved (as `F4.commit` does), the coverage invariant holds again with the
same levels. A pair pruned by a resolved chain is resolved; a pair pruned by a
proper-LCM chain cites the divisor `k`, both of whose connecting LCMs properly
divide the pair LCM; every other popped pair is selected. The round's
obligation for the selected pairs is then a strict representation (`RepBelow`)
over the new basis. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Coverage
open Hex.Groebner Hex.Groebner.PairQueue PairHeap Queue

variable {n : ℕ} {m : MonomialOrder (Fin n)} {lm : ℕ → Fin n →₀ ℕ} {lev : ℕ → ℕ → ℕ}

/-- A coordinate where the pair LCM exceeds both exponents of a connecting
pair makes the connecting LCM a proper divisor. -/
private theorem lt_of_coord {a b L : Fin n →₀ ℕ} (hle : a ⊔ b ≤ L)
    (hc : ∃ c : Fin n, max (a c) (b c) < L c) : a ⊔ b < L := by
  refine lt_of_le_of_ne hle fun he => ?_
  obtain ⟨c, hlt⟩ := hc
  have := congrArg (fun f : Fin n →₀ ℕ => f c) he
  simp only [Finsupp.sup_apply] at this
  omega

private theorem coord {T : MonomialTable} {x y z : ℕ}
    (h : ∃ i < n, max (T.exponent x i).toNat (T.exponent y i).toNat < (T.exponent z i).toNat) :
    ∃ c : Fin n, max (mono T n x c) (mono T n y c) < mono T n z c := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨⟨i, hi⟩, by simpa only [mono_apply] using h⟩

private theorem key_eq {i j : ℕ} (h : i < j) : key i j = (i, j) := by
  simp [key, Nat.min_eq_left h.le, Nat.max_eq_right h.le]

/-- **Selection preserves coverage.** After a successful `select` from `Q`,
the queue `Q''` that keeps the remaining heap and additionally resolves every
selected pair satisfies the invariant with the same levels.

Hypotheses: leading monomials `lm` are the exponent vectors of the basis
leading identifiers in the selection table; each heap pair's LCM identifier
denotes the LCM of its endpoints' leading monomials; and divisor enumeration
from that table returns basis positions whose leading monomials divide the
query. -/
theorem select_inv {context : Context} {limits : Limits} {Q Q' Q'' : PairQueue}
    {index : ReducerIndex} {basis : Array BasisElement} {selected : Array CriticalPair}
    {s s' : Workspace} {size : ℕ} {previous : Option Nat} (hn : context.variables = n)
    (h : Inv m lm lev size Q)
    (hrun : (select context limits Q index basis previous).run.run s = (.ok (selected, Q'), s'))
    (hlm : ∀ i < size, mono s.table n (lead basis i) = lm i)
    (hlcm : ∀ p ∈ toMultiset Q.heap, mono s.table n p.lcm = lm p.left ⊔ lm p.right)
    (hdiv : ∀ l (t : Workspace) ks t', t.table = s.table →
      (index.divisors context limits l).run.run t = (.ok ks, t') →
      ∀ k ∈ ks, k < size ∧ lm k ≤ mono s.table n l)
    (hheap : Q''.heap = Q'.heap) (hactive : Q''.active = Q'.active)
    (hfrontier : Q''.frontier = Q'.frontier)
    (hres : ∀ k, k ∈ Q''.resolved ↔ k ∈ Q'.resolved ∨ ∃ p ∈ selected, k = key p.left p.right) :
    Inv m lm lev size Q'' := by
  subst hn
  obtain ⟨pruned, sel⟩ := select_ok h.wf hrun
  have hmem : ∀ p ∈ toMultiset Q.heap, p ∈ selected ∨
      (∃ j, ∃ hj : j < pruned.length, pruned[j].1 = p) ∨ p ∈ toMultiset Q'.heap := by
    intro p hp
    rw [sel.split] at hp
    rcases Multiset.mem_add.1 hp with hp | hp
    · rcases Multiset.mem_add.1 hp with hp | hp
      · exact .inl (by simpa using hp)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hp)
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
        exact .inr (.inl ⟨j, hj, rfl⟩)
    · exact .inr (.inr hp)
  have hsub : ∀ p ∈ toMultiset Q'.heap, p ∈ toMultiset Q.heap := by
    intro p hp
    rw [sel.split]
    exact Multiset.mem_add.2 (.inr hp)
  have hsel : ∀ p ∈ selected, p ∈ toMultiset Q.heap := by
    intro p hp
    rw [sel.split]
    exact Multiset.mem_add.2 (.inl (Multiset.mem_add.2 (.inl (by simpa using hp))))
  have hpr : ∀ x ∈ pruned, x.1 ∈ toMultiset Q.heap := by
    intro x hx
    rw [sel.split]
    exact Multiset.mem_add.2 (.inl (Multiset.mem_add.2 (.inr (by
      simpa using List.mem_map_of_mem (f := Prod.fst) hx))))
  have hold : ∀ k ∈ Q.resolved, k ∈ Q''.resolved :=
    fun k hk => (hres k).2 (.inl ((sel.resolved k).2 (.inl hk)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hheap]; exact sel.wf
  · rw [hheap]; exact sel.ordered h.ordered
  · intro p hp
    rw [hheap] at hp
    exact h.heap p (hsub p hp)
  · intro k hk
    rcases (hres k).1 hk with hk | ⟨p, hp, rfl⟩
    · rcases (sel.resolved k).1 hk with hk | ⟨x, hx, -, rfl⟩
      · exact h.resolved k hk
      · obtain ⟨hl, hr⟩ := h.heap _ (hpr x hx)
        rw [key_eq hl]; exact ⟨hl, hr⟩
    · obtain ⟨hl, hr⟩ := h.heap p (hsel p hp)
      rw [key_eq hl]; exact ⟨hl, hr⟩
  · rw [hfrontier, sel.frontier]; exact h.frontier
  · rw [hactive, sel.active]; exact h.sorted
  · rw [hactive, sel.active, hfrontier, sel.frontier]; exact h.below
  · rw [hactive, sel.active, hfrontier, sel.frontier]; exact h.retire
  · intro i j hij hj
    rcases h.cover i j hij hj with ⟨p, hp, rfl, rfl⟩ | hc | hc
    · rcases hmem p hp with hp' | ⟨x, hx, rfl⟩ | hp'
      · exact .inr (.inl ((hres _).2 (.inr ⟨p, hp', (key_eq hij).symm⟩)))
      · obtain ⟨hne, hT⟩ := sel.tested x hx
        have hkey := key_eq hij
        generalize hc : pruned[x].2 = c at hne hT
        cases c with
        | keep => exact absurd rfl hne
        | resolved =>
          refine .inr (.inl ((hres _).2 (.inl ((sel.resolved _).2 (.inr ⟨pruned[x],
            List.getElem_mem _, hc, hkey.symm⟩)))))
        | proper =>
          obtain ⟨q, t, t', ht, -, hchain⟩ := hT
          obtain ⟨-, ks, s₁, hd, -, hprop⟩ := chain_ok hchain
          obtain ⟨-, k, hk, -, -, hleft, hright⟩ := hprop rfl
          obtain ⟨hks, hkd⟩ := hdiv _ t ks s₁ ht hd k hk
          have hL := hlcm _ hp
          have hli := hlm pruned[x].1.left (by have := h.heap _ hp; omega)
          have hlj := hlm pruned[x].1.right hj
          rw [ht] at hleft hright
          have cl := coord hleft
          have cr := coord hright
          rw [hli, hL, hlm k hks] at cl
          rw [hlj, hL, hlm k hks] at cr
          rw [hL] at hkd
          have h1 : lm pruned[x].1.left ⊔ lm k < lm pruned[x].1.left ⊔ lm pruned[x].1.right :=
            lt_of_coord (sup_le le_sup_left hkd) cl
          have h2 : lm k ⊔ lm pruned[x].1.right < lm pruned[x].1.left ⊔ lm pruned[x].1.right := by
            rw [sup_comm]
            exact lt_of_coord (sup_le le_sup_right hkd) cr
          exact .inr (.inr ⟨k, hks, hkd, measure_lt_lcm h1, measure_lt_lcm h2⟩)
      · exact .inl ⟨p, by rw [hheap]; exact hp', rfl, rfl⟩
    · exact .inr (.inl (hold _ hc))
    · exact .inr (.inr hc)

end HexGroebnerTheory.Refines.Coverage

end

/-- info: 'HexGroebnerTheory.Refines.Coverage.select_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Coverage.select_inv
