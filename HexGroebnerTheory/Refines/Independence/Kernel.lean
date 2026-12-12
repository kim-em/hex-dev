/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Independence.Basic
public import HexGroebner.NativeScan
public import HexGroebner.NativeGather

@[expose] public section

/-! The native scan and gather kernels use their allowances only to stop.

`scan_same`: two calls of the portable scan transition that differ only in
their work and trace allowances return the same result, unless one of them
reports work (status 2) or trace (status 3) exhaustion. `gather_same`: two
calls of the portable gather that differ only in their entry, byte and work
allowances return the same result, unless one of them reports exhaustion
(status 2, 3 or 4). -/

namespace HexGroebnerTheory.Refines.Independence

open Hex.Groebner

/-- Compare two kernel loop bodies that differ only in their allowances:
shared tests are split once, allowance tests in all four combinations, and a
leaf either agrees or is an exhausted return. -/
macro "step_rel" : tactic => `(tactic| repeat' (first
  | (with_reducible refine StepRel.ite_same ?_ ?_) <;> intro _
  | (with_reducible refine StepRel.ite ?_ ?_ ?_ ?_) <;> intro _ _
  | (with_reducible generalize Native.Scan.rowSize _ _ = o; cases o <;> dsimp only)
  | with_reducible exact StepRel.refl _
  | (with_reducible refine StepRel.left _ _ ?_); exact ⟨_, rfl, by simp⟩
  | (with_reducible refine StepRel.right _ ?_); exact ⟨_, rfl, by simp⟩))

/-- Two scan transitions with different allowances agree unless one is exhausted. -/
theorem scan_same (modulus : UInt64) (slots : ByteArray) (pivots : Array Native.Scan.Pivot)
    (initial : Native.Scan.State) (quantum work₁ work₂ trace₁ trace₂ : Nat) (provenance : Bool)
    (h₁ : ¬((Native.Scan.portable modulus slots pivots initial quantum work₁ trace₁ provenance).status = 2 ∨
      (Native.Scan.portable modulus slots pivots initial quantum work₁ trace₁ provenance).status = 3))
    (h₂ : ¬((Native.Scan.portable modulus slots pivots initial quantum work₂ trace₂ provenance).status = 2 ∨
      (Native.Scan.portable modulus slots pivots initial quantum work₂ trace₂ provenance).status = 3)) :
    Native.Scan.portable modulus slots pivots initial quantum work₁ trace₁ provenance =
      Native.Scan.portable modulus slots pivots initial quantum work₂ trace₂ provenance := by
  revert h₁ h₂
  unfold Native.Scan.portable Native.Scan.portableWith
  dsimp only [Id.run]
  intro h₁ h₂
  refine Loop.eq_of_sim_ite (fun b => ∃ r, b.1 = some r ∧ (r.status = 2 ∨ r.status = 3))
    (fun r : Native.Scan.Result => r.status = 2 ∨ r.status = 3) _ _ _ _ _ _ _ ?_ ?_ h₁ h₂
  · clear h₁ h₂
    intro a b
    step_rel
  · rintro ⟨o, s⟩ ⟨r, e, hr⟩
    simp only at e
    subst e
    exact hr

/-- Two gathers with different allowances agree unless one is exhausted. -/
theorem gather_same (modulus : UInt64) (initial : Native.Gather.State) (stop quantum : Nat)
    (entries₁ entries₂ bytes₁ bytes₂ work₁ work₂ : Nat) (factor : UInt64)
    (h₁ : ¬((Native.Gather.portable modulus initial stop quantum entries₁ bytes₁ work₁ factor).status = 2 ∨
      (Native.Gather.portable modulus initial stop quantum entries₁ bytes₁ work₁ factor).status = 3 ∨
      (Native.Gather.portable modulus initial stop quantum entries₁ bytes₁ work₁ factor).status = 4))
    (h₂ : ¬((Native.Gather.portable modulus initial stop quantum entries₂ bytes₂ work₂ factor).status = 2 ∨
      (Native.Gather.portable modulus initial stop quantum entries₂ bytes₂ work₂ factor).status = 3 ∨
      (Native.Gather.portable modulus initial stop quantum entries₂ bytes₂ work₂ factor).status = 4)) :
    Native.Gather.portable modulus initial stop quantum entries₁ bytes₁ work₁ factor =
      Native.Gather.portable modulus initial stop quantum entries₂ bytes₂ work₂ factor := by
  revert h₁ h₂
  unfold Native.Gather.portable
  dsimp only [Id.run]
  intro h₁ h₂
  refine Loop.eq_of_sim_ite
    (fun b => ∃ r, b.1 = some r ∧ (r.status = 2 ∨ r.status = 3 ∨ r.status = 4))
    (fun r : Native.Gather.Result => r.status = 2 ∨ r.status = 3 ∨ r.status = 4)
    _ _ _ _ _ _ _ ?_ ?_ h₁ h₂
  · clear h₁ h₂
    intro a b
    step_rel
  · rintro ⟨o, s⟩ ⟨r, e, hr⟩
    simp only at e
    subst e
    exact hr

end HexGroebnerTheory.Refines.Independence
