/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Index.Basic
public import HexGroebnerTheory.Refines.Index
import all HexGroebnerTheory.Refines.Settle.Index.Basic
import all HexGroebner.Runtime
import all HexGroebner.Reducer
import all HexGroebner.Monomial

/-! Stability of `ReducerIndex.divisors`.

Divisor enumeration visits at most `|nodes|` trie nodes, each charging one
unit plus its edge count, so `|nodes| · (edgeCount + 1)` remaining work
covers it: it then returns a fixed array and charges a fixed amount
(`divisors_stable`). The postcondition carries the merged correctness
`Index.divisors_answer`. -/

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation Index

variable {f : Flags} {P : Workspace → Prop}

private theorem collect_work (vars : Nat) (index : ReducerIndex) (t : MonomialTable) (w : Nat) (monomial M : Nat) :
    ∀ fuel pending result work, ReducerIndex.collect vars index { t with work := w } monomial M fuel pending result work =
      ReducerIndex.collect vars index t monomial M fuel pending result work := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro pending result work
    rw [ReducerIndex.collect, ReducerIndex.collect]
    simp only [ih]
    rfl

private theorem collect_shift (vars : Nat) (index : ReducerIndex) (t : MonomialTable) (monomial : Nat) :
    ∀ fuel pending result w M, w + fuel * (edgeCount index + 1) ≤ M →
      let C := ReducerIndex.collect vars index t monomial (fuel * (edgeCount index + 1)) fuel pending result 0
      ReducerIndex.collect vars index t monomial M fuel pending result w = (C.1, w + C.2) ∧
        (∃ r, C.1 = .ok r) ∧ C.2 ≤ fuel * (edgeCount index + 1) := by
  intro fuel
  induction fuel with
  | zero => intro _ result _ _ _; exact ⟨rfl, ⟨result, rfl⟩, by simp [ReducerIndex.collect]⟩
  | succ fuel ih =>
    intro pending result w M hM
    have hE := edges_le_edgeCount index pending.back!
    rw [Nat.succ_mul] at hM ⊢
    simp only
    by_cases hp : pending.isEmpty
    · rw [ReducerIndex.collect, ReducerIndex.collect]; simp [hp]
    rw [ReducerIndex.collect, ReducerIndex.collect]
    simp only [hp, Bool.false_eq_true, ite_false, show ¬ w + 1 > M by omega,
      show ¬ 0 + 1 > fuel * (edgeCount index + 1) + (edgeCount index + 1) by omega]
    split
    · obtain ⟨h1, h2, h3⟩ := ih _ _ (w + 1) M (by omega)
      obtain ⟨h1', -, h3'⟩ := ih _ _ (0 + 1) (fuel * (edgeCount index + 1) + (edgeCount index + 1)) (by omega)
      rw [h1, h1']
      refine ⟨by simp only [Prod.mk.injEq, true_and]; omega, h2, by simp only; omega⟩
    · simp only [show ¬ w + 1 + index.nodes[pending.back!]!.edges.size / 8 > M by omega,
        show ¬ 0 + 1 + index.nodes[pending.back!]!.edges.size / 8 >
          fuel * (edgeCount index + 1) + (edgeCount index + 1) by omega, ite_false]
      obtain ⟨h1, h2, h3⟩ := ih _ _ (w + 1 + index.nodes[pending.back!]!.edges.size / 8) M (by omega)
      obtain ⟨h1', -, h3'⟩ := ih _ _ (0 + 1 + index.nodes[pending.back!]!.edges.size / 8)
        (fuel * (edgeCount index + 1) + (edgeCount index + 1)) (by omega)
      rw [h1, h1']
      refine ⟨by simp only [Prod.mk.injEq, true_and]; omega, h2, by simp only; omega⟩

private theorem enumerate (context : Context) (index : ReducerIndex) (monomial : Nat) :
    Stable f P (fun L => ReducerIndex.divisors context L index monomial) (fun _ _ => True) := by
  intro v
  have hB := collect_shift context.variables index v.table monomial index.nodes.size #[0] #[] 0
    (index.nodes.size * (edgeCount index + 1)) (by omega)
  obtain ⟨r, hr⟩ := hB.2.1
  refine ⟨{ work := index.nodes.size * (edgeCount index + 1) }, .ok (r, v), fun s hv _ L _ hc => ?_⟩
  subst hv
  have hw := hc.work
  simp only at hw
  obtain ⟨h1, -, h3⟩ := collect_shift context.variables index { s.table with work := 0 } monomial
    index.nodes.size #[0] #[] s.statistics.work L.work hw
  have hrun : (ReducerIndex.divisors context L index monomial).run s =
      ((ReducerIndex.collect context.variables index s.table monomial L.work
          index.nodes.size #[0] #[] s.statistics.work).1,
        { s with statistics.work := (ReducerIndex.collect context.variables index s.table monomial
          L.work index.nodes.size #[0] #[] s.statistics.work).2 }) := rfl
  rw [hrun, ← collect_work _ _ s.table 0, h1]
  simp only [values] at hr h3 ⊢
  refine ⟨by rw [hr], rfl, ⟨by simp; omega, by simp [packedUsage], by simp, by simp, by simp, by simp⟩, trivial⟩

@[expose] public section

/-- `divisors` is stable. It changes only the work counter, and on an index of
a basis over a table extended by the workspace table it enumerates the dividing
basis elements up to equal leading monomials (`Index.divisors_answer`). -/
theorem divisors_stable (context : Context) (index : ReducerIndex) (monomial : Nat) :
    Stable f P (fun L => ReducerIndex.divisors context L index monomial) (fun ks s' => ∃ s, P s ∧
      s' = { s with statistics.work := s'.statistics.work } ∧
      ∀ {basis : Array BasisElement} {T : MonomialTable} {n : Nat} {pre : Nat → Nat → Nat}
        {parent : Nat → Nat}, (Graph.ofNodes index.nodes).Spec T n basis pre parent →
        context.variables = n → Coherent T n → Extends T s.table → Leads T basis →
        (Index.Charges s s' ∧ s'.statistics.allocatedBytes = s.statistics.allocatedBytes) ∧
          Enumerates s.table n basis monomial ks) :=
  ((enumerate (P := P) context index monomial).and_run (R := fun s ks s' =>
      s' = { s with statistics.work := s'.statistics.work } ∧
      ∀ {basis : Array BasisElement} {T : MonomialTable} {n : Nat} {pre : Nat → Nat → Nat}
        {parent : Nat → Nat}, (Graph.ofNodes index.nodes).Spec T n basis pre parent →
        context.variables = n → Coherent T n → Extends T s.table → Leads T basis →
        (Index.Charges s s' ∧ s'.statistics.allocatedBytes = s.statistics.allocatedBytes) ∧
          Enumerates s.table n basis monomial ks)
    fun L s _ _ _ _ h => ⟨by
        have hrun : (ReducerIndex.divisors context L index monomial).run s =
            ((ReducerIndex.collect context.variables index s.table monomial L.work
                index.nodes.size #[0] #[] s.statistics.work).1,
              { s with statistics.work := (ReducerIndex.collect context.variables index s.table
                monomial L.work index.nodes.size #[0] #[] s.statistics.work).2 }) := rfl
        rw [hrun] at h
        obtain ⟨-, rfl⟩ := Prod.mk.inj h
        rfl, fun {_ _ _ _ _} hs hn hT hext hL => ⟨divisors_charges hs hn hT hext hL h,
      divisors_answer hs hn hT hext hL h⟩⟩).weaken (fun _ h => h) fun _ _ h => h.2

end

end HexGroebnerTheory.Refines.Settle

/--
info: 'HexGroebnerTheory.Refines.Settle.divisors_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.divisors_stable
