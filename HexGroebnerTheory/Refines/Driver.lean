/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Round
public import HexGroebnerTheory.Refines.Driver.Trace
import all HexGroebner.F4
import all HexGroebnerTheory.Refines.Final
import all HexGroebnerTheory.Refines.Round
import all HexGroebnerTheory.Refines.Round.Input
import all HexGroebnerTheory.Refines.Driver.Trace

@[expose] public section

/-! Executable soundness of `computeCore` on the plain F4 route.

The driver invariant is indexed by the checkpoint phase: a valid arena and
support scratch at `.input`, the round invariant `Round.Inv` at `.pairs`, the
hypotheses `Round.Ready` of final interreduction at `.interreduce`, and the
postcondition `Final.Interreduced` at `.complete`. Every successful `F4.step`
preserves it (`step_inv`): input normalization by `Round.input_spec`, the
certified exit and a round by `Round.pairs_spec`, interreduction by
`Final.step_interreduce`, the unit exits by `Round.Unit.interreduced`, and the
`.complete` step only charges work. Along the trace of a candidate (`Driver.trace`) the invariant reaches the
final `.complete` checkpoint, whose decoding is the candidate
(`Final.decodeBasis_spec`), a reduced Gröbner basis of the input ideal in
strictly decreasing order (`Final.candidate_of_basis`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Driver
open Hex.Groebner Solve
open scoped Solve

/-- The driver invariant at phase `p` over a workspace and checkpoint, for the
denoted input generators `F`. -/
def At (context : Context) (F : List (Poly context)) : F4.Phase → Workspace → F4.Checkpoint → Prop
  | .input, s, _ => TableValid s.table context.variables ∧ Support.SupportValid s.support
  | .pairs, s, cp => Round.Inv context F s cp
  | .interreduce, s, cp => Round.Ready context F s cp.basis cp.cache
  | .complete, s, cp => ∃ T, Final.Interreduced context T s (Ideal.span {f | f ∈ F}) cp.basis

/-- The phase-indexed driver invariant. -/
def Inv (context : Context) (F : List (Poly context)) (x : Workspace × F4.Checkpoint) : Prop :=
  At context F x.2.phase x.1 x.2

variable {context : Context} {F : List (Poly context)}

/-- The invariant from its phase case. -/
theorem Inv.of_at {s : Workspace} {cp : F4.Checkpoint} {p : F4.Phase} (hp : cp.phase = p)
    (h : At context F p s cp) : Inv context F (s, cp) := by
  unfold Inv; rw [hp]; exact h

/-- The phase case of the invariant. -/
theorem Inv.to_at {s : Workspace} {cp : F4.Checkpoint} {p : F4.Phase} (hp : cp.phase = p)
    (h : Inv context F (s, cp)) : At context F p s cp := by
  unfold Inv at h; rw [hp] at h; exact h

/-- The invariant depends on the workspace only through its arena and scratch. -/
theorem Inv.frame {s s' : Workspace} {cp : F4.Checkpoint} (h : Inv context F (s, cp))
    (hf : Frame s s') : Inv context F (s', cp) := by
  obtain ⟨t, st, su⟩ := s
  obtain ⟨t', st', su'⟩ := s'
  obtain ⟨ht, hs⟩ := hf
  dsimp only at ht hs
  subst ht hs
  unfold Inv at h ⊢
  generalize cp.phase = p at h ⊢
  cases p <;> simp only [At] at h ⊢
  · exact h
  · exact { h with }
  · exact { h with }
  · obtain ⟨T, h⟩ := h; exact ⟨T, { h with }⟩

/-- A successful `F4.step` after `spend` runs the phase body. -/
private theorem step_body {limits : Limits} {raw : Array RawPolynomial} {cp cp' : F4.Checkpoint}
    {s s' : Workspace} {Q : F4.Checkpoint → Workspace → Prop}
    (body : ∀ s₁, Frame s s₁ → Holds ((match cp.phase with
      | .input => F4.inputBasis context limits raw
      | .pairs => F4.pairs context limits raw cp
      | .interreduce => do
        let basis ← F4.interreduce context limits cp.basis cp.cache.trim
        return { cp with basis, phase := .complete, cache := .empty }
      | .complete => return cp : Hex.Groebner.Computation F4.Checkpoint).run s₁) Q (fun _ _ => True))
    (h : (F4.step context limits raw cp).run s = (.ok cp', s')) : Q cp' s' := by
  refine Holds.ok (E := fun _ _ => True) ?_ h
  unfold F4.step
  exact holds_spend_bind _ _ _ _ body (fun _ _ => trivial)

/-- **Preservation.** Every successful step preserves the driver invariant. -/
private theorem step_inv {limits : Limits} {generators : Array RawPolynomial}
    (hraw : ∀ r ∈ generators, RawValid context r) {a b : Workspace × F4.Checkpoint}
    (ha : Inv context (generators.toList.map (denoteRaw context)) a)
    (h : Step context limits generators a b) :
    Inv context (generators.toList.map (denoteRaw context)) b := by
  obtain ⟨s, cp⟩ := a
  obtain ⟨s', cp'⟩ := b
  unfold Step at h
  dsimp only at h
  cases hp : cp.phase with
  | input =>
    obtain ⟨hT, hS⟩ := Inv.to_at hp ha
    refine step_body (Q := fun cp' s' => Inv context _ (s', cp')) (fun s₁ h₁ => ?_) h
    rw [hp]
    refine Final.holds_of_ok (fun cp' s' hrun => ?_)
    rcases (Round.input_spec hraw (h₁.1 ▸ hT) (h₁.2 ▸ hS) hrun).2 with ⟨hp', hI⟩ | ⟨hp', hU⟩
    · exact Inv.of_at hp' hI
    · exact Inv.of_at hp' ⟨_, hU.interreduced⟩
  | pairs =>
    have hI := Inv.to_at hp ha
    refine step_body (Q := fun cp' s' => Inv context _ (s', cp')) (fun s₁ h₁ => ?_) h
    rw [hp]
    refine Final.holds_of_ok (fun cp' s' hrun => ?_)
    have hI₁ := Inv.to_at hp ((Inv.of_at hp hI).frame h₁)
    rcases Round.pairs_spec hp hI₁ hrun with ⟨hp', hI'⟩ | ⟨hp', hR⟩ | ⟨hp', hU⟩
    · exact Inv.of_at hp' hI'
    · exact Inv.of_at hp' hR
    · exact Inv.of_at hp' ⟨_, hU.interreduced⟩
  | interreduce =>
    have hR := Inv.to_at hp ha
    obtain ⟨e, hI⟩ := Final.step_interreduce hp hR.table hR.support hR.cache hR.elements
      hR.groebner h
    exact Inv.of_at (congrArg F4.Checkpoint.phase e) ⟨_, hI⟩
  | complete =>
    refine step_body (Q := fun cp' s' => Inv context _ (s', cp')) (fun s₁ h₁ => ?_) h
    rw [hp]
    exact ha.frame h₁

/-- **Executable soundness.** Every successful executable candidate on the plain
F4 route denotes a reduced Gröbner basis of the input ideal, in strictly
decreasing leading-monomial order: the body of `CandidateSpec`. -/
theorem candidate_spec (context : Context) (limits : Limits)
    (generators : Array RawPolynomial) (randomState : UInt64)
    (valid : ∀ r ∈ generators, RawValid context r) (route : limits.route = .f4)
    {c : Candidate} {statistics : Statistics}
    (h : computeCore context limits generators randomState = .candidate c statistics) :
    letI : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
    let m := toMonomialOrder (context.order.cmp context.variables)
    let G := {g | g ∈ c.polynomials.toList.map (denoteRaw context)}
    IsGroebnerBasis m G (Ideal.span {f | f ∈ generators.toList.map (denoteRaw context)}) ∧
      IsReduced m G ∧
      ∀ i j : Fin c.polynomials.size, i < j →
        m.toSyn (m.degree (denoteRaw context c.polynomials[j])) <
          m.toSyn (m.degree (denoteRaw context c.polynomials[i])) := by
  obtain ⟨s, cp, ht, hp, s', hd⟩ := trace route h
  have start : Inv context (generators.toList.map (denoteRaw context)) (start context, {}) :=
    Inv.of_at rfl (Round.initial_valid _)
  have hI := Inv.to_at hp (Step.invariant _ (fun _ _ ha hs => step_inv valid ha hs) start ht)
  obtain ⟨_, hI⟩ := hI
  have hden : c.polynomials.toList.map (denoteRaw context) = denotes context s.table cp.basis := by
    rw [(Final.decodeBasis_spec hd).1, List.map_map]; rfl
  exact Final.candidate_of_basis hden hI.groebner hI.reduced hI.sorted

/--
info: 'HexGroebnerTheory.Refines.Driver.candidate_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms candidate_spec

end HexGroebnerTheory.Refines.Driver
