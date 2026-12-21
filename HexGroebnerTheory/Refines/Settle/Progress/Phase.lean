/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Round.Append
public import HexGroebnerTheory.Refines.Driver.Trace
import all HexGroebner.F4

@[expose] public section

/-! Phase transitions of the F4 driver.

The phases are ranked `.input < .pairs < .interreduce < .complete`
(`Progress.rank`). `step_rank`: every successful `F4.step` either stays in
`.pairs`, or is the identity on a `.complete` checkpoint, or strictly raises the
rank. This holds for every checkpoint, with no invariant. Since `resumeWith`
decodes a `.complete` checkpoint instead of stepping it, a run takes at most
three steps that are not rounds staying in `.pairs`: the `.input` step, the
exit from `.pairs` (to `.interreduce` on an empty heap or a certified exit, or
to `.complete` on a unit) and final interreduction. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle.Progress
open Hex.Groebner Solve
open scoped Solve

variable {context : Context}

/-- The rank of a driver phase, in the order the driver visits them. -/
def rank : F4.Phase → ℕ
  | .input => 0
  | .pairs => 1
  | .interreduce => 2
  | .complete => 3

private theorem start_phase {limits : Limits} {basis : Array BasisElement} {s : Workspace} :
    Holds ((F4.start context limits basis).run s) (fun cp _ => cp.phase = .pairs ∨ cp.phase = .complete)
      (fun _ _ => True) := by
  unfold F4.start
  refine Refines.Round.holds_bind_ok fun r s' _ => ?_
  cases r with
  | some g =>
    simp only []
    split
    · rw [holds_bind, Solve.holds_throw]; trivial
    · exact .inr rfl
  | none =>
    simp only []
    exact Refines.Round.holds_bind_ok fun _ _ _ => .inl rfl

private theorem commit_phase {limits : Limits} {cp : F4.Checkpoint} {Q : PairQueue}
    {pairs : Array CriticalPair} {cache : ReducerCache} {N : Array BasisElement}
    {choices : Std.HashMap Nat Nat} {s : Workspace} :
    Holds ((F4.commit context limits cp Q pairs cache choices N).run s)
      (fun cp _ => cp.phase = .pairs ∨ cp.phase = .complete) (fun _ _ => True) := by
  unfold F4.commit
  refine Refines.Round.holds_bind_ok fun r s' _ => ?_
  cases r with
  | some g =>
    simp only []
    split
    · rw [holds_bind, Solve.holds_throw]; trivial
    · exact .inr rfl
  | none =>
    simp only []
    exact Refines.Round.holds_bind_ok fun _ _ _ => Refines.Round.holds_bind_ok fun _ _ _ => .inl rfl

private theorem round_phase {limits : Limits} {raw : Array RawPolynomial} {cp : F4.Checkpoint}
    {s : Workspace} (hphase : cp.phase = .pairs) :
    Holds ((F4.round context limits raw cp).run s)
      (fun cp _ => cp.phase = .pairs ∨ cp.phase = .interreduce ∨ cp.phase = .complete) (fun _ _ => True) := by
  unfold F4.round F4.select
  rw [holds_bind, Solve.holds_ite]
  split
  · exact .inr (.inl rfl)
  rw [Solve.holds_get_bind]
  simp only []
  rw [Solve.holds_ite]
  split
  · rw [holds_bind, Solve.holds_throw]; trivial
  rw [holds_bind, Solve.holds_set]
  refine Refines.Round.holds_bind_ok fun _ _ _ => Refines.Round.holds_bind_ok fun _ _ _ =>
    Refines.Round.holds_bind_ok fun x _ _ => ?_
  obtain ⟨pairs, Q'⟩ := x
  simp only []
  rw [holds_bind]
  refine Refines.Round.holds_modify (fun _ => ⟨rfl, rfl⟩) fun _ _ => ?_
  rw [Solve.holds_ite]
  split
  · exact .inl hphase
  refine Refines.Round.holds_bind_ok fun _ _ _ => ?_
  refine holds_spend_bind _ _ _ _ (fun _ _ => ?_) (fun _ _ => trivial)
  refine Refines.Round.holds_bind_ok fun _ _ _ => ?_
  rw [holds_pure]
  simp only []
  have hcommit : ∀ {Q pairs cache choices N} {s : Workspace},
      Holds ((F4.commit context limits { cp with cache := .empty } Q pairs cache choices N).run s)
        (fun cp _ => cp.phase = .pairs ∨ cp.phase = .interreduce ∨ cp.phase = .complete)
        (fun _ _ => True) := fun {_ _ _ _ _ _} =>
    holds_mono commit_phase (fun _ _ h => h.elim .inl (.inr ∘ .inr)) (fun _ _ _ => trivial)
  refine Refines.Round.holds_bind_ok fun _ _ _ => ?_
  rw [Solve.holds_ite]
  split
  · refine Refines.Round.holds_bind_ok fun b _ _ => ?_
    cases b with
    | true => exact .inr (.inl rfl)
    | false => exact hcommit
  · exact hcommit

private theorem pairs_phase {limits : Limits} {raw : Array RawPolynomial} {cp : F4.Checkpoint}
    {s : Workspace} (hphase : cp.phase = .pairs) :
    Holds ((F4.pairs context limits raw cp).run s)
      (fun cp _ => cp.phase = .pairs ∨ cp.phase = .interreduce ∨ cp.phase = .complete) (fun _ _ => True) := by
  unfold F4.pairs
  rw [Solve.holds_ite]
  split
  · rw [Solve.holds_get_bind]
    simp only []
    rw [Solve.holds_ite]
    split
    · refine Refines.Round.holds_bind_ok fun b _ _ => ?_
      cases b with
      | true => exact .inr (.inl rfl)
      | false => exact round_phase hphase
    · exact round_phase hphase
  · exact round_phase hphase

/-- **Phase transitions.** A successful `F4.step` stays in `.pairs`, or is the
identity on a `.complete` checkpoint, or strictly raises the phase rank. -/
theorem step_rank {limits : Limits} {raw : Array RawPolynomial} {a b : Workspace × F4.Checkpoint}
    (h : Driver.Step context limits raw a b) :
    (a.2.phase = .pairs ∧ b.2.phase = .pairs) ∨ (a.2.phase = .complete ∧ b.2 = a.2) ∨
      rank a.2.phase < rank b.2.phase := by
  obtain ⟨s, cp⟩ := a
  obtain ⟨s', cp'⟩ := b
  unfold Driver.Step at h
  dsimp only at h ⊢
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp' _ => (cp.phase = .pairs ∧ cp'.phase = .pairs) ∨
    (cp.phase = .complete ∧ cp' = cp) ∨ rank cp.phase < rank cp'.phase) ?_ h
  unfold F4.step
  refine holds_spend_bind _ _ _ _ (fun s₁ _ => ?_) (fun _ _ => trivial)
  cases hp : cp.phase with
  | input =>
    simp only []
    unfold F4.inputBasis
    refine Refines.Round.holds_bind_ok fun _ _ _ => holds_mono start_phase (fun c _ hc => ?_)
      (fun _ _ _ => trivial)
    right; right
    rcases hc with hc | hc <;> rw [hc] <;> decide
  | pairs =>
    simp only []
    refine holds_mono (pairs_phase hp) (fun c _ hc => ?_) (fun _ _ _ => trivial)
    rcases hc with hc | hc | hc
    · exact .inl ⟨by trivial, hc⟩
    · right; right; rw [hc]; decide
    · right; right; rw [hc]; decide
  | interreduce =>
    simp only []
    refine Refines.Round.holds_bind_ok fun _ _ _ => ?_
    rw [holds_pure]
    right; right
    show (2 : ℕ) < 3
    decide
  | complete =>
    rw [holds_pure]
    exact .inr (.inl ⟨rfl, rfl⟩)

end HexGroebnerTheory.Refines.Settle.Progress

/--
info: 'HexGroebnerTheory.Refines.Settle.Progress.step_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.Progress.step_rank
