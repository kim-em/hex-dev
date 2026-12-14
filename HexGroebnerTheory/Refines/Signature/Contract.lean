/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Signature.Input
public import HexGroebnerTheory.Refines.Signature.Round
import all HexGroebner.Signature.F4

@[expose] public section

/-! The labelled-phase contract (`PLAN-refines-signature.md` §2.5).

The labelled invariant `Inv` satisfies `Driver.Contract`: input normalization
ending at `.rounds` establishes it (`input_inv`), and every labelled round from
it reaches an exit (`round_exit`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Signature HexGroebnerTheory.Signature Solve Queue

variable {context : Context}

/-- The labelled invariant reads the arena and the support scratch only. -/
theorem Inv.frame {F : List (Poly context)} {s s' : Workspace} {cp : Signature.Checkpoint}
    (h : Inv context F s cp) (ht : s'.table = s.table) (hs : s'.support = s.support) :
    Inv context F s' cp := by
  obtain ⟨h₁, h₂, h₃, ⟨a, b, c, d⟩, h₅⟩ := h
  exact ⟨ht ▸ h₁, hs ▸ h₂, ht ▸ h₃, ⟨ht ▸ a, hs ▸ b, ht ▸ c, ht ▸ d⟩, ht ▸ h₅⟩

/-- An exit does not read the batch size. -/
private theorem exit_batch {F : List (Poly context)} {s : Workspace} {cp : Signature.Checkpoint} {b : Nat}
    (h : Driver.Exit context F (Inv context F) s cp) :
    Driver.Exit context F (Inv context F) s { cp with batchSize := b } := by
  unfold Driver.Exit at h ⊢
  dsimp only
  cases hph : cp.phase <;> simp only [hph] at h ⊢
  all_goals first | exact h | exact ⟨h.1, h.2, h.3, h.4, h.5⟩

/-- **The labelled-phase contract** of the signature routes. -/
theorem contract {generators : Array RawPolynomial} (valid : ∀ r ∈ generators, RawValid context r) :
    Driver.Contract context generators (Inv context (generators.toList.map (denoteRaw context))) where
  valid _ _ h := ⟨h.table, h.support⟩
  input _ _ _ _ _ _ hp hT hS h hr := input_inv valid hp hT hS h hr
  round limits s s' cp cp' _ hp hI h := by
    have h' : (Signature.F4.step context limits generators cp).run.run s = (.ok cp', s') := h
    unfold Signature.F4.step at h'
    obtain ⟨_, s₁, hsp, h'⟩ := bind_ok.1 h'
    rw [hp] at h'
    obtain ⟨cp₁, s₂, hr, h'⟩ := bind_ok.1 h'
    obtain ⟨rfl, rfl⟩ := pure_ok.1 h'
    have hs₁ := (spend_ok.1 hsp).2
    exact exit_batch (round_exit (hI.frame (by rw [hs₁]) (by rw [hs₁])) hp hr)

end HexGroebnerTheory.Refines.Signature

/--
info: 'HexGroebnerTheory.Refines.Signature.contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.contract
