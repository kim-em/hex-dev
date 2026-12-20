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

/-! Stability of `Computation.minimal`.

`minimal` keeps its work locally and exhausts only when the remaining work
does not cover its scan: with `|basis| + |basis|² · (variables + 1)` remaining work, it
returns a fixed subsequence and charges a fixed amount, whatever the counters
and allowances (`minimal_stable`). The postcondition carries the merged
correctness `Index.minimal_spec`. -/

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation Index Scan
open Hex.Groebner.Native.Leads (redundantPortable)

variable {f : Flags} {P : Workspace → Prop}

private theorem divides_work (t : MonomialTable) (w : Nat) :
    MonomialTable.divides { t with work := w } = MonomialTable.divides t := by
  funext a b; unfold MonomialTable.divides; rfl

private theorem redundant_work (t : MonomialTable) (w : Nat) (leads : Array Nat) (i charge M : Nat) :
    ∀ n j, leads.size - j = n → ∀ work,
      redundantPortable { t with work := w } leads i charge M j work = redundantPortable t leads i charge M j work := by
  intro n
  induction n with
  | zero =>
    intro j hj work
    rw [redundantPortable, redundantPortable]
    simp [show ¬ j < leads.size by omega]
  | succ n ih =>
    intro j hj work
    rw [redundantPortable, redundantPortable]
    simp only [divides_work, ih (j + 1) (by omega)]

private theorem redundant_shift (t : MonomialTable) (leads : Array Nat) (i charge : Nat) :
    ∀ n j, leads.size - j = n → ∀ w M, w + n * charge ≤ M →
      let C := redundantPortable t leads i charge (n * charge) j 0
      redundantPortable t leads i charge M j w = (C.1, w + C.2) ∧ C.1.isSome ∧ C.2 ≤ n * charge := by
  intro n
  induction n with
  | zero =>
    intro j hj w M _
    simp only
    rw [redundantPortable, redundantPortable]
    simp [show ¬ j < leads.size by omega]
  | succ n ih =>
    intro j hj w M hM
    simp only
    rw [Nat.succ_mul] at hM ⊢
    rw [redundantPortable, redundantPortable]
    simp only [show j < leads.size by omega, ite_true, show ¬ w + charge > M by omega,
      show ¬ 0 + charge > n * charge + charge by omega, ite_false]
    split
    · simp
    · obtain ⟨h1, h2, h3⟩ := ih (j + 1) (by omega) (w + charge) M (by omega)
      obtain ⟨h1', -, h3'⟩ := ih (j + 1) (by omega) (0 + charge) (n * charge + charge) (by omega)
      rw [h1, h1']
      exact ⟨by simp only [Prod.mk.injEq, true_and]; omega, h2, by simp only; omega⟩

private theorem retain_table (t : MonomialTable) (w : Nat) (leads : Array Nat) (charge M : Nat) :
    ∀ order kept keep work, retain { t with work := w } leads charge M order kept keep work =
      retain t leads charge M order kept keep work := by
  intro order
  induction order with
  | nil => intros; rfl
  | cons p order ih =>
    intro kept keep work
    simp only [retain, Native.Leads.redundant, redundant_work t w _ _ _ _ _ 0 rfl, ih]

/-- `retain` keeps its work locally: with `order.length · (kept.size +
order.length) · charge` remaining work it never exhausts, and its outcome and
charge do not depend on the counter or the allowance. -/
private theorem retain_shift (t : MonomialTable) (leads : Array Nat) (charge : Nat) :
    ∀ (order : List Nat) (kept : Array Nat) (keep : Array Bool) (w M : Nat),
      w + order.length * ((kept.size + order.length) * charge) ≤ M →
      let C := retain t leads charge (order.length * ((kept.size + order.length) * charge))
        order kept keep 0
      retain t leads charge M order kept keep w = (C.1, w + C.2) ∧ C.1.isSome ∧
        C.2 ≤ order.length * ((kept.size + order.length) * charge) := by
  intro order
  induction order with
  | nil => intro kept keep w M _; simp [retain]
  | cons p order ih =>
    intro kept keep w M hM
    simp only [List.length_cons] at hM ⊢
    have hX : (kept.size + 1) * charge ≤ (kept.size + (order.length + 1)) * charge :=
      Nat.mul_le_mul_right _ (by omega)
    have hX' : (order.length + 1) * ((kept.size + (order.length + 1)) * charge) =
        order.length * ((kept.size + (order.length + 1)) * charge) +
          (kept.size + (order.length + 1)) * charge := Nat.succ_mul _ _
    have hB : (kept.push leads[p]!).size * charge ≤
        (order.length + 1) * ((kept.size + (order.length + 1)) * charge) := by
      simp only [Array.size_push]; omega
    obtain ⟨r1, r2, r3⟩ := redundant_shift t (kept.push leads[p]!) ((kept.push leads[p]!).size - 1)
      charge (kept.push leads[p]!).size 0 (by simp) w M (by omega)
    obtain ⟨s1, -, -⟩ := redundant_shift t (kept.push leads[p]!) ((kept.push leads[p]!).size - 1)
      charge (kept.push leads[p]!).size 0 (by simp) 0 ((order.length + 1) * ((kept.size + (order.length + 1)) * charge)) (by omega)
    simp only [retain, Native.Leads.redundant]
    rw [r1, s1]
    rcases hR : redundantPortable t (kept.push leads[p]!) ((kept.push leads[p]!).size - 1) charge
        ((kept.push leads[p]!).size * charge) 0 0 with ⟨_ | found, k⟩
    · rw [hR] at r2; cases r2
    · rw [hR] at r3
      simp only [Array.size_push] at r3
      cases found
      · have bound : k + order.length * (((kept.push leads[p]!).size + order.length) * charge) ≤
            (order.length + 1) * ((kept.size + (order.length + 1)) * charge) := by
          simp only [Array.size_push]
          rw [show kept.size + 1 + order.length = kept.size + (order.length + 1) by omega]
          omega
        obtain ⟨i1, i2, i3⟩ := ih (kept.push leads[p]!) (keep.set! p true) (w + k) M (by omega)
        obtain ⟨j1, -, -⟩ := ih (kept.push leads[p]!) (keep.set! p true) (0 + k)
          ((order.length + 1) * ((kept.size + (order.length + 1)) * charge)) (by omega)
        simp only
        rw [i1, j1]
        exact ⟨by simp only [Prod.mk.injEq, true_and]; omega, i2, by omega⟩
      · have bound : k + order.length * (((kept.push leads[p]!).pop.size + order.length) * charge) ≤
            (order.length + 1) * ((kept.size + (order.length + 1)) * charge) := by
          simp only [Array.size_pop, Array.size_push, Nat.add_sub_cancel]
          have : order.length * ((kept.size + order.length) * charge) ≤
              order.length * ((kept.size + (order.length + 1)) * charge) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
          omega
        obtain ⟨i1, i2, i3⟩ := ih (kept.push leads[p]!).pop keep (w + k) M (by omega)
        obtain ⟨j1, -, -⟩ := ih (kept.push leads[p]!).pop keep (0 + k)
          ((order.length + 1) * ((kept.size + (order.length + 1)) * charge)) (by omega)
        simp only
        rw [i1, j1]
        exact ⟨by simp only [Prod.mk.injEq, true_and]; omega, i2, by omega⟩

private theorem minimal_run {α : Type} [Inhabited α] (context : Context) (L : Limits) (basis : Array α)
    (polynomial : α → Polynomial) (s : Workspace) :
    (minimal context L basis polynomial).run s =
      if (L.work - s.statistics.work) / (context.variables + 1) < basis.size then
        (.error (.exhausted .work), { s with statistics.work := s.statistics.work +
          (L.work - s.statistics.work) / (context.variables + 1) * (context.variables + 1) })
      else
        let leads := basis.map fun g => (polynomial g).monomial 0
        match retain s.table leads (context.variables + 1) L.work (degreeOrder s.table leads) #[]
            (Array.replicate basis.size false) (s.statistics.work + basis.size) with
        | (none, work) => (.error (.exhausted .work), { s with statistics.work := work })
        | (some keep, work) =>
          (.ok ((Array.range basis.size).filterMap fun i => if keep[i]! then some basis[i]! else none),
            { s with statistics.work := work }) := by
  rfl

private theorem scan {α : Type} [Inhabited α] (context : Context) (basis : Array α)
    (polynomial : α → Polynomial) :
    Stable f P (fun L => minimal context L basis polynomial) (fun _ _ => True) := by
  intro v
  have hl : (degreeOrder v.table (basis.map fun g => (polynomial g).monomial 0)).length = basis.size := by
    simp [degreeOrder, List.length_mergeSort]
  have hshift := retain_shift v.table (basis.map fun g => (polynomial g).monomial 0) (context.variables + 1)
    (degreeOrder v.table (basis.map fun g => (polynomial g).monomial 0)) #[]
    (Array.replicate basis.size false)
  simp only [hl, List.size_toArray, List.length_nil, Nat.zero_add] at hshift
  obtain ⟨-, hsome, -⟩ := hshift 0 (basis.size * (basis.size * (context.variables + 1))) (by omega)
  rcases hC : retain v.table (basis.map fun g => (polynomial g).monomial 0) (context.variables + 1)
      (basis.size * (basis.size * (context.variables + 1)))
      (degreeOrder v.table (basis.map fun g => (polynomial g).monomial 0)) #[]
      (Array.replicate basis.size false) 0 with ⟨_ | keep, K⟩
  · rw [hC] at hsome; cases hsome
  refine ⟨{ work := basis.size + basis.size * (basis.size * (context.variables + 1)) },
    .ok ((Array.range basis.size).filterMap fun i => if keep[i]! then some basis[i]! else none, v),
    fun s hv _ L _ hc => ?_⟩
  subst hv
  have hw := hc.work
  simp only at hw
  have haff : ¬ (L.work - s.statistics.work) / (context.variables + 1) < basis.size := by
    rw [Nat.not_lt, Nat.le_div_iff_mul_le (by omega)]
    rcases Nat.eq_zero_or_pos basis.size with h0 | h0
    · rw [h0]; omega
    · have : basis.size * (context.variables + 1) ≤ basis.size * (basis.size * (context.variables + 1)) :=
        Nat.le_mul_of_pos_left _ h0
      omega
  obtain ⟨h1, -, h3⟩ := hshift (s.statistics.work + basis.size) L.work (by omega)
  rw [hC] at h1 h3
  simp only at h1 h3
  have h1' : retain s.table (basis.map fun g => (polynomial g).monomial 0) (context.variables + 1) L.work
      (degreeOrder s.table (basis.map fun g => (polynomial g).monomial 0)) #[]
      (Array.replicate basis.size false) (s.statistics.work + basis.size) =
        (some keep, s.statistics.work + basis.size + K) := by
    rw [← retain_table s.table 0]; exact h1
  rw [minimal_run]
  simp only [haff, ite_false]
  rw [h1']
  refine ⟨rfl, rfl, ⟨show s.statistics.work + basis.size + K ≤
      s.statistics.work + (basis.size + basis.size * (basis.size * (context.variables + 1))) by omega,
    by simp [packedUsage], by simp, by simp, by simp, by simp⟩, trivial⟩

@[expose] public section

/-- `minimal` is stable. It changes only the work counter; over a coherent
table with valid leading identifiers it returns a subsequence of the basis
whose leading monomials divide every basis leading monomial and are pairwise
incomparable (`Index.minimal_spec`). -/
theorem minimal_stable (context : Context) (basis : Array BasisElement) :
    Stable f P (fun L => minimal context L basis (·.polynomial)) (fun out s' => ∃ s, P s ∧
      Index.Charges s s' ∧
      (Coherent s.table context.variables → (∀ r < basis.size, lead basis r < s.table.count) →
        out.toList.Sublist basis.toList ∧
        (∀ g ∈ basis, ∃ m ∈ out, mono s.table context.variables (m.polynomial.monomial 0) ≤
          mono s.table context.variables (g.polynomial.monomial 0)) ∧
        out.toList.Pairwise (fun a b =>
          ¬ mono s.table context.variables (a.polynomial.monomial 0) ≤
              mono s.table context.variables (b.polynomial.monomial 0) ∧
          ¬ mono s.table context.variables (b.polynomial.monomial 0) ≤
              mono s.table context.variables (a.polynomial.monomial 0)))) :=
  ((scan (P := P) context basis (·.polynomial)).and_run
    (R := fun s out s' => Index.Charges s s' ∧ (Coherent s.table context.variables → _))
    fun L s _ s' _ _ h => ⟨by have := minimal_charges context L basis (·.polynomial) s; rwa [h] at this,
      fun hT hl => minimal_spec context L basis s s' _ hT hl h⟩).weaken (fun _ h => h) fun _ _ h => h.2

end

end HexGroebnerTheory.Refines.Settle

/--
info: 'HexGroebnerTheory.Refines.Settle.minimal_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.minimal_stable
