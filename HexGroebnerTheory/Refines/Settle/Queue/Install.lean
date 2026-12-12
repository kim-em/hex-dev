/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Queue.Basic
import all HexGroebner.Runtime
import all HexGroebner.Monomial
import all HexGroebner.Pairs

/-! Stability of critical-pair installation.

`buchberger_stable`: Buchberger installation charges one pair per earlier
index, so a pair requirement of `new` pins the pair checks. `install_stable`:
Gebauer–Möller installation reads the remaining pair and work allowances twice,
to truncate its plan (`fit`) and to choose the bulk scan charge
(`chargeScan`); a requirement of `n` pairs and `n * unit + n` work after the
eligibility-gap charge, for the `n` considered indices, pins both, so the plan
is the plan of all considered leading monomials. Every other branch reads only
the arena values and the flags. Both keep the arena valid. -/

@[expose] public section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

variable {f : Flags}

private theorem coprime_work (T : MonomialTable) (w : Nat) :
    PairQueue.coprime { T with work := w } = PairQueue.coprime T := by
  funext a b; unfold PairQueue.coprime; simp only [mask_work, exponent_work]

private theorem buchberger_stable (context : Context) (n : Nat) (queue : PairQueue)
    (basis : Array BasisElement) (new : Nat) :
    Stable f (fun s => TableValid s.table n)
      (fun L => PairQueue.installBuchberger context L queue basis new)
      (fun _ s => TableValid s.table n) := by
  refine Stable.congr (y := ?y) ?hy ?he
  case he =>
    intro L hL
    unfold PairQueue.installBuchberger
    simp only [scheduling_eq hL]
    exact rfl
  refine Stable.bind (Q := fun _ s => TableValid s.table n)
    ((Stable.forIn_range (Nat.zero_le _) (fun _ _ s => TableValid s.table n)
      (fun _ s => TableValid s.table n) (fun i _ _ acc => ?_) fun _ _ h => h).weaken
        (fun _ h => h) fun _ _ h => h) fun _ => Stable.pure _ fun _ h => h
  refine Stable.chargePairs (P' := fun s => TableValid s.table n) (fun _ h => h) ?_
  refine Stable.bind (Q := fun _ s => TableValid s.table n) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
  · rw [table_of_values hv]
    simp only [coprime_work]
  refine Stable.ite (fun _ => ?_) fun _ => ?_
  · refine Stable.bind (Q := fun _ s => TableValid s.table n)
      ((resolve_stable (fun T _ => TableValid T n) acc i new).weaken (fun _ h => h.1)
        fun _ _ h => h.2) fun _ => ?_
    refine Stable.bind (Q := fun _ s => TableValid s.table n) (Stable.untracked _
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) fun _ h => h) fun _ => Stable.pure _ fun _ h => h
  · refine Stable.bind (Q := fun _ s => TableValid s.table n)
      ((combine_valid n _ _ _).weaken (fun _ h => h.1) fun _ _ h => h) fun lcm => ?_
    refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₁ _ => ?_
    · rw [table_of_values hv]
      simp only [degree_work]
    refine Stable.bind (Q := fun _ s => TableValid s.table n)
      ((push_stable (fun T _ => TableValid T n) acc _).weaken (fun _ h => h.1)
        fun _ _ h => h.2) fun _ => Stable.pure _ fun _ h => h

/-- The scan charge of Gebauer–Möller installation takes its bulk branch under
a requirement of `n` pairs and `n * unit + n` work. -/
private theorem chargeScan_stable (R : MonomialTable → SupportWorkspace → Prop)
    (plan : Native.Install.Plan) (n unit : Nat) :
    Stable f (fun s => R s.table s.support) (fun L => PairQueue.chargeScan L plan n unit)
      (fun _ s => R s.table s.support) := by
  intro v
  refine ⟨{ pairs := n, work := n * unit + n }, .ok ((), v), fun s hv hs L _ hc => ?_⟩
  have hp := hc.pairs
  have hw := hc.work
  simp only at hp hw
  have hr : (if plan.retire < n then plan.retire else 0) ≤ n := by split <;> omega
  have hcond : (decide (s.statistics.pairs + n ≤ L.pairs) &&
      decide (s.statistics.work + n * unit + (if plan.retire < n then plan.retire else 0) ≤ L.work))
      = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hrun : (PairQueue.chargeScan L plan n unit).run s =
      (.ok (), { s with statistics.pairs := s.statistics.pairs + n
                        statistics.work := s.statistics.work + n * unit +
                          (if plan.retire < n then plan.retire else 0)
                        statistics.gmPairs := s.statistics.gmPairs + plan.duplicates }) := by
    unfold PairQueue.chargeScan
    rw [run_get_bind]
    simp only [hcond, ↓reduceIte]
    rfl
  rw [hrun]
  refine ⟨rfl, hv, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hs⟩ <;> simp only [packedUsage] <;> omega

private theorem install_frame (context : Context) (n : Nat) (queue : PairQueue)
    (basis : Array BasisElement) (new : Nat) :
    Stable f (fun s => TableValid s.table n) (fun L => queue.install context L basis new)
      (fun _ s => TableValid s.table n) := by
  refine Stable.congr (y := ?y) ?hy ?he
  case he =>
    intro L hL
    unfold PairQueue.install
    simp only [gebauerMoller_eq hL, nativeMonomials_eq hL, scheduling_eq hL]
    exact rfl
  refine Stable.ite (fun _ => buchberger_stable context n queue basis new) fun _ => ?_
  refine Stable.ite (fun _ => buchberger_stable context n queue basis new) fun hf => ?_
  refine Stable.bind (Q := fun _ s => TableValid s.table n) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  refine Stable.bind (Q := fun _ s => TableValid s.table n)
    (Stable.forIn_range (Nat.le_of_not_lt hf) (fun _ _ s => TableValid s.table n)
      (fun _ s => TableValid s.table n) (fun _ _ _ _ => Stable.pure _ fun _ h => h)
      fun _ _ h => h) fun act => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
  · rw [table_of_values hv]
    simp only [degree_work]
  refine Stable.get_need (K := ?K)
    (fun _ => { pairs := act.size, work := act.size * (2 * (context.variables + 1)) }) ?hK ?he2
  case he2 =>
    intro L s _ _ hc
    have hp := hc.pairs
    have hw := hc.work
    simp only at hp hw
    have hfit : ¬ min (L.pairs - s.statistics.pairs)
        ((L.work - s.statistics.work) / (2 * (context.variables + 1))) < act.size := by
      have : act.size ≤ (L.work - s.statistics.work) / (2 * (context.variables + 1)) :=
        (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      omega
    simp only [hfit, ↓reduceIte]
    exact rfl
  refine Stable.ite (fun _ => Stable.throw_bind (e := .representation .index) trivial) fun _ => ?_
  refine Stable.bind (Q := fun _ s => TableValid s.table n)
    ((chargeScan_stable (fun T _ => TableValid T n) _ _ _).weaken (fun _ h => h.1) fun _ _ h => h)
    fun _ => ?_
  refine Stable.bind (Q := fun _ s => TableValid s.table n)
    (Stable.forIn_range (Nat.zero_le _) (fun _ _ s => TableValid s.table n)
      (fun _ s => TableValid s.table n) (fun k _ _ acc => ?_) fun _ _ h => h) fun q₁ => ?_
  · refine Stable.bind (Q := fun _ s => TableValid s.table n)
      ((resolve_stable (fun T _ => TableValid T n) acc _ new).weaken (fun _ h => h)
        fun _ _ h => h.2) fun _ => ?_
    refine Stable.bind (Q := fun _ s => TableValid s.table n) (Stable.untracked _
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) fun _ h => h) fun _ => Stable.pure _ fun _ h => h
  refine Stable.bind (Q := fun _ s => TableValid s.table n) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  refine Stable.bind (Q := fun _ s => TableValid s.table n)
    (Stable.forIn_range (Nat.zero_le _) (fun _ _ s => TableValid s.table n)
      (fun _ s => TableValid s.table n) (fun g _ _ acc => ?_) fun _ _ h => h) fun q₂ => ?_
  · 
    refine Stable.bind (Q := fun _ s => TableValid s.table n) (Stable.spendEach _ _ fun _ h => h)
      fun _ => ?_
    refine Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => ?_
    refine Stable.ite (fun _ => ?_) fun _ => ?_
    · refine Stable.bind (Q := fun _ s => TableValid s.table n) (Stable.untracked _
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) fun _ h => h) fun _ => Stable.pure _ fun _ h => h
    refine Stable.bind (Q := fun _ s => TableValid s.table n) (combine_valid n _ _ _) fun lcm => ?_
    refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₁ _ => ?_
    · rw [table_of_values hv]
      simp only [degree_work]
    refine Stable.bind (Q := fun _ s => TableValid s.table n)
      ((push_stable (fun T _ => TableValid T n) acc _).weaken (fun _ h => h.1)
        fun _ _ h => h.2) fun _ => Stable.pure _ fun _ h => h
  refine Stable.ite (fun _ => ?_) fun _ => ?_
  · refine Stable.bind (Q := fun _ s => TableValid s.table n)
      (Stable.forIn_range (Nat.zero_le _) (fun _ _ s => TableValid s.table n)
        (fun _ s => TableValid s.table n) (fun _ _ _ _ => ?_) fun _ _ h => h) fun _ => ?_
    · exact Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => Stable.pure _ fun _ h => h
    · exact Stable.bind (Q := fun _ s => TableValid s.table n) (Stable.spend _ fun _ h => h)
        fun _ => Stable.pure _ fun _ h => h
  · exact Stable.bind (Q := fun _ s => TableValid s.table n) (Stable.spend _ fun _ h => h)
      fun _ => Stable.pure _ fun _ h => h

/-- **Pair installation is stable**, under either setting of
`gebauerMoller`. The requirement includes one pair per earlier index on the
Buchberger route; on the Gebauer–Möller route, `n` pairs and `n * unit + n` work
after the eligibility-gap charge, for the `n` considered indices and
`unit = 2 * (variables + 1)`, so the plan covers every considered index and the
scan charge takes its bulk branch. Installation keeps the arena valid; its run
(`Ran`) from a workspace satisfying the caller's precondition `P` gives the
merged contracts (`Queue.install_buchberger`, `Coverage.install_gm`,
`Coverage.install_inv`). -/
theorem install_stable {P : Workspace → Prop} (context : Context) (n : Nat) (queue : PairQueue)
    (basis : Array BasisElement) (new : Nat) :
    Stable f (fun s => P s ∧ TableValid s.table n) (fun L => queue.install context L basis new)
      (fun q s => TableValid s.table n ∧ Ran f (fun s => P s ∧ TableValid s.table n)
        (fun L => queue.install context L basis new) q s) :=
  ((install_frame context n queue basis new).weaken (fun _ h => h.2) fun _ _ h => h).ran

end HexGroebnerTheory.Refines.Settle
