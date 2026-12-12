/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Termination

@[expose] public section

/-! The termination measure of F4 rounds.

A round state is abstracted as the list of basis leading monomials and the
number of queued critical pairs. A round either appends leading monomials, at
least one of them outside the monomial ideal of the existing ones, or keeps the
leading monomials and strictly shrinks the queue. `Round.next_wf`: this relation
is well-founded (Dickson's lemma, `grows_wf`, lexicographically followed by `<`
on `ℕ`), so there is no infinite sequence of rounds (`Round.not_chain`).

`Next` describes rounds that stay in the `.pairs` phase. The two other exits of
an F4 round, an empty heap (to `.interreduce`) and a unit row (to `.complete`),
leave the round loop and are counted separately. -/

namespace HexGroebnerTheory.Refines.Settle

variable {σ : Type*}

/-- The values of an F4 round state that its termination measure reads: the
basis leading monomials and the number of queued pairs. -/
structure Round (σ : Type*) where
  leads : List (σ →₀ ℕ)
  heap : ℕ

namespace Round

/-- One F4 round from `s` to `t`: either the basis gains leading monomials, one
of which no existing leading monomial divides, or the leading monomials are
kept and the queue strictly shrinks. -/
def Next (t s : Round σ) : Prop :=
  (∃ new, t.leads = s.leads ++ new ∧ ∃ a ∈ new, ∀ b ∈ s.leads, ¬ b ≤ a) ∨
    (t.leads = s.leads ∧ t.heap < s.heap)

/-- The measure of a round state: its set of leading monomials and its heap
size, ordered lexicographically by `Grows` and then `<`. -/
def key (s : Round σ) : Set (σ →₀ ℕ) × ℕ := ({a | a ∈ s.leads}, s.heap)

/-- **Round termination.** F4 rounds are well-founded. -/
theorem next_wf [Finite σ] : WellFounded (Next (σ := σ)) := by
  refine Subrelation.wf (r := InvImage (Prod.Lex Grows (· < ·)) key) ?_
    (InvImage.wf key (WellFounded.prod_lex grows_wf wellFounded_lt))
  intro t s h
  rcases h with ⟨new, ht, a, ha, hnew⟩ | ⟨ht, hlt⟩
  · refine Prod.Lex.left _ _ ⟨fun x (hx : x ∈ s.leads) => ?_, a, ?_, hnew⟩
    · show x ∈ t.leads
      rw [ht]; exact List.mem_append_left _ hx
    · show a ∈ t.leads
      rw [ht]; exact List.mem_append_right _ ha
  · show Prod.Lex _ _ (key t) (key s)
    rw [key, key, ht]
    exact Prod.Lex.right _ hlt

/-- There is no infinite sequence of F4 rounds. -/
theorem not_chain [Finite σ] (f : ℕ → Round σ) : ¬ ∀ k, Next (f (k + 1)) (f k) := by
  intro h
  have := (wellFounded_iff_isEmpty_descending_chain.mp (next_wf (σ := σ))).false
  exact this ⟨f, h⟩

end Round

end HexGroebnerTheory.Refines.Settle
