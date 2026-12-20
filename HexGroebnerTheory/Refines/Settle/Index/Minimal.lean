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
does not cover its scan: with `|basis|² · (variables + 1)` remaining work, it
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

/-- The loop body of `Computation.minimal`. -/
private def scanBody {α : Type} [Inhabited α] (table : MonomialTable) (leads : Array Nat) (basis : Array α)
    (charge M : Nat) (i : Nat) (st : Option (Except ComputeError (Array α) × Nat) × Nat × Array α) :
    Id (ForInStep (Option (Except ComputeError (Array α) × Nat) × Nat × Array α)) :=
  match redundantPortable table leads i charge M 0 st.2.1 with
  | (none, charged) => pure (.done (some (.error (.exhausted .work), charged), st.2.1, st.2.2))
  | (some found, charged) =>
    if (!found) = true then pure (.yield (none, charged, st.2.2.push basis[i]!))
    else pure (.yield (none, charged, st.2.2))

private theorem minimal_run {α : Type} [Inhabited α] (context : Context) (L : Limits) (basis : Array α)
    (polynomial : α → Polynomial) (s : Workspace) :
    (minimal context L basis polynomial).run s =
      if (L.work - s.statistics.work) / (context.variables + 1) < basis.size then
        (.error (.exhausted .work), { s with statistics.work := s.statistics.work +
          (L.work - s.statistics.work) / (context.variables + 1) * (context.variables + 1) })
      else
        let r := (do
          let st ← forIn [:basis.size] (none, s.statistics.work, #[])
            (scanBody s.table (basis.map fun g => (polynomial g).monomial 0) basis
              (context.variables + 1) L.work)
          match st.1 with
          | some r => pure r
          | none => pure (.ok st.2.2, st.2.1) : Id _).run
        (r.1, { s with statistics.work := r.2 }) := by
  unfold minimal
  simp only [ExceptT.run, ExceptT.mk]
  split
  · rfl
  · simp only [Id.run]
    congr 3
    all_goals first
      | (funext st; rcases st with ⟨_ | r, w, m⟩ <;> rfl)
      | (congr 1; apply bind_congr; intro st; rcases st with ⟨_ | r, w, m⟩ <;> rfl)

private theorem scanBody_work {α : Type} [Inhabited α] (t : MonomialTable) (w : Nat) (leads : Array Nat)
    (basis : Array α) (charge M : Nat) :
    scanBody { t with work := w } leads basis charge M = scanBody t leads basis charge M := by
  funext i st
  simp only [scanBody, redundant_work t w leads i charge M _ 0 rfl]

/-- Shift of an exit value `(result, work)`. -/
private def shiftWork {β : Type} (w : Nat) (r : β × Nat) : β × Nat := (r.1, w + r.2)

private theorem shiftWork_add {β : Type} (a b : Nat) (r : β × Nat) :
    shiftWork a (shiftWork b r) = shiftWork (a + b) r := by
  simp [shiftWork, Nat.add_assoc]

private theorem scanBody_shift {α : Type} [Inhabited α] (t : MonomialTable) (leads : Array Nat) (basis : Array α)
    (charge M : Nat) (x : Nat) (st : Array α) (w : Nat) (hw : w + leads.size * charge ≤ M) :
    scanBody t leads basis charge M x (none, w, st) =
      shiftStep shiftWork w (scanBody t leads basis charge (leads.size * charge) x (none, 0, st)) := by
  obtain ⟨h1, h2, -⟩ := redundant_shift t leads x charge leads.size 0 (by simp) w M (by omega)
  simp only [scanBody]
  rw [h1]
  rcases hC : redundantPortable t leads x charge (leads.size * charge) 0 0 with ⟨_ | found, k⟩
  · rw [hC] at h2; cases h2
  · simp only
    split <;> rfl

private theorem scanBody_yield {α : Type} [Inhabited α] (t : MonomialTable) (leads : Array Nat) (basis : Array α)
    (charge : Nat) (x : Nat) (st : Array α) (r : Option (Except ComputeError (Array α) × Nat) × Nat × Array α)
    (h : scanBody t leads basis charge (leads.size * charge) x (none, 0, st) = .yield r) :
    r.1 = none ∧ r.2.1 ≤ leads.size * charge := by
  obtain ⟨-, h2, h3⟩ := redundant_shift t leads x charge leads.size 0 (by simp) 0 (leads.size * charge) (by omega)
  simp only [scanBody] at h
  rcases hC : redundantPortable t leads x charge (leads.size * charge) 0 0 with ⟨_ | found, k⟩
  · rw [hC] at h2; cases h2
  · rw [hC] at h h3
    simp only at h h3
    split at h <;> cases h <;> exact ⟨rfl, h3⟩

private theorem scanBody_done {α : Type} [Inhabited α] (t : MonomialTable) (leads : Array Nat) (basis : Array α)
    (charge : Nat) (x : Nat) (st : Array α) (r : Option (Except ComputeError (Array α) × Nat) × Nat × Array α)
    (h : scanBody t leads basis charge (leads.size * charge) x (none, 0, st) = .done r) : False := by
  obtain ⟨-, h2, -⟩ := redundant_shift t leads x charge leads.size 0 (by simp) 0 (leads.size * charge) (by omega)
  simp only [scanBody] at h
  rcases hC : redundantPortable t leads x charge (leads.size * charge) 0 0 with ⟨_ | found, k⟩
  · rw [hC] at h2; cases h2
  · rw [hC] at h
    simp only at h
    split at h <;> cases h

private theorem scan {α : Type} [Inhabited α] (context : Context) (basis : Array α)
    (polynomial : α → Polynomial) :
    Stable f P (fun L => minimal context L basis polynomial) (fun _ _ => True) := by
  intro v
  have hl : (basis.map fun g => (polynomial g).monomial 0).size = basis.size := by simp
  have hK := fromZero_bound shiftWork (scanBody v.table (basis.map fun g => (polynomial g).monomial 0) basis
      (context.variables + 1) ((basis.map fun g => (polynomial g).monomial 0).size * (context.variables + 1)))
    ((basis.map fun g => (polynomial g).monomial 0).size * (context.variables + 1)) (fun _ _ => False)
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) (fun x st r h => (scanBody_done _ _ _ _ x st r h).elim)
    (fun x st r h => scanBody_yield _ _ _ _ x st r h) (List.range' 0 basis.size) #[]
  simp only [or_false] at hK
  rcases hK' : fromZero shiftWork (scanBody v.table (basis.map fun g => (polynomial g).monomial 0) basis
      (context.variables + 1) ((basis.map fun g => (polynomial g).monomial 0).size * (context.variables + 1)))
      (List.range' 0 basis.size) #[] with ⟨o, K, mins⟩
  rw [hK'] at hK
  simp only [List.length_range'] at hK
  obtain ⟨rfl, hKw⟩ := hK
  refine ⟨{ work := basis.size * (basis.size * (context.variables + 1)) }, .ok (mins, v),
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
  rw [minimal_run]
  simp only [haff, ite_false, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  simp only [values] at hK'
  rw [← scanBody_work s.table 0, forIn_shift shiftWork shiftWork_add _ _ _ L.work
    (fun x st w hw' => scanBody_shift _ _ _ _ _ x st w hw') (fun x st r h => scanBody_yield _ _ _ _ x st r h)
    (List.range' 0 basis.size) #[] s.statistics.work (by simp only [List.length_range', hl]; omega), hK']
  simp only [shiftState, Option.map_none]
  rw [hl] at hKw
  refine ⟨rfl, rfl, ⟨show s.statistics.work + K ≤ _ by simp only; omega, by simp [packedUsage], by simp, by simp, by simp, by simp⟩, trivial⟩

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
