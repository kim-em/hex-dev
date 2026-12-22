/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Statement
public import HexGroebnerTheory.Refines.Settle.Phase.LabelRound

@[expose] public section

/-! Executable termination on every route except `.signature`.

`computeWith_settles`: with every allowance large enough, the executable
settles on plain F4 and on `.auto`. Plain F4 and its restart are stable on
every flag class (`Settle.Phase`); on `.auto` over a supported context the
labelled phase is stable for the labelled invariant with the handover policy
(`Settle.Phase.labelled_stable`); `Settle.eventually_settled_of` assembles
them. The `.signature` route is excluded: without the handover policy a
labelled phase past `Signature.F4.roundCap` rounds fails with
`ComputeError.route`, which is not a hard cap. -/

noncomputable section

namespace HexGroebnerTheory.Refines
open Hex.Groebner

/-- **Executable termination off `.signature`**: with every allowance large
enough, the executable settles on every route other than `.signature`. -/
theorem computeWith_settles (context : Context) (generators : Array RawPolynomial)
    (randomState : UInt64) (valid : ∀ r ∈ generators, RawValid context r) :
    ∃ L₀ : Limits, ∀ limits, Dominates L₀ limits →
      limits.route ≠ .signature → Settled (computeWith context limits generators randomState) := by
  have valid' := UnitSaturation.apply_valid context valid
  obtain ⟨L₀, h⟩ := Settle.eventually_settled_of (context := context)
    (generators := UnitSaturation.apply context generators) valid'
    (I := fun s c => Signature.Inv context
      ((UnitSaturation.apply context generators).toList.map (denoteRaw context)) s c ∧
        c.policy = true)
    (fun _ _ h => ⟨h.1.table, h.1.support⟩) (· ≠ .signature) (by simp)
    (fun f _ => ⟨Settle.Phase.input_stable _ valid',
      Settle.Phase.round_stable _ f,
      Settle.Phase.interreduce_stable _ f,
      fun e he => (Settle.Phase.restart_stable e he).weaken (fun _ h => h) fun _ _ _ => trivial⟩)
    (fun _ _ _ hsup => Settle.Phase.labelled_stable valid' hsup) randomState
  refine ⟨L₀, fun limits hd hr => ?_⟩
  have hs := h limits ⟨hd.work, hd.packedBytes, hd.monomials, hd.pairs, hd.rounds,
    hd.matrixEntries, hd.matrixRows, hd.basis, hd.arity, hd.batchSize, hd.threads⟩ hr
  rw [computeWith_eq_computeCore]
  revert hs
  cases computeCore context limits (UnitSaturation.apply context generators) randomState with
  | representation e _ => cases e <;> simp [Settle.Settled, Settle.Cap, Settled, HardCap]
  | _ => simp [Settle.Settled, Settled]

end HexGroebnerTheory.Refines

/--
info: 'HexGroebnerTheory.Refines.computeWith_settles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.computeWith_settles
