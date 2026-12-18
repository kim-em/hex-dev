/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.SignFacts
public meta import HexRealClosureTheory.NativeFactory

/-!
# Kernel-checked native record conformance checks

These checks run `KernelReplay.checkedRecordProof`, `FiniteData.NativeFactory.readScalar` and
`KernelReplay.assemble` on readers that mention local declarations or universe parameters.

- **Oracle:** none (each check runs the kernel-checking metaprogram under test)
- **Mode:** always
- **Covered operations:**
  - `KernelReplay.checkedRecordProof`
  - `FiniteData.NativeFactory.readScalar`
  - `KernelReplay.assemble`
- **Covered properties:**
  - a reader whose reduction no longer mentions a local is accepted
  - a sign fact whose proof is a local hypothesis is accepted at its own request
  - a scalar binding and a Boolean program that mention a universe parameter are checked over it
- **Covered edge cases:**
  - a rejecting reader is an error
  - a fact for a different claimed sign is an error
-/

namespace Hex.RealClosure.Algebraic.KernelReplay.Tests
open Lean Meta Elab Term FiniteData

-- `(fun _ : Nat => some 0) x` reduces to `some 0`, whose proof does not mention `x`.
run_meta withLocalDeclD `x (mkConst ``Nat) fun x => do
  let reader := mkApp (.lam `_ (mkConst ``Nat) (← mkAppM ``Option.some #[mkNatLit 0]) .default) x
  let (record, _) ← checkedRecordProof reader
  unless ← isDefEq record (mkNatLit 0) do throwError "unexpected record {record}"

-- A reader that reduces to `none` is rejected.
run_meta do
  let rejected ← try
      let _ ← checkedRecordProof (← mkAppOptM ``Option.none #[mkConst ``Nat])
      pure false
    catch _ => pure true
  unless rejected do throwError "a rejecting reader was accepted"

-- An open sign fact over a local context, polynomial, sign and hypothesis.
run_elab do
  let reader ← elabTermAndSynthesize (← `(fun
      (c : Context Rat Unit (fun _ => 0) ()) (p : DensePoly Rat) (s : Int)
      (h : c.signPoly p = s) => (some ⟨p, s, h⟩ : Option (SignFact c)))) none
  lambdaTelescope (← instantiateMVars reader) fun locals reader => do
    let owner : NativeOwner :=
      ⟨locals[0]!, default, default, default, default, fun _ _ _ => pure default⟩
    let polynomial := locals[1]!
    let fact ← NativeFactory.readScalar ⟨#[]⟩ owner polynomial locals[2]! reader
    unless ← isDefEq (← inferType fact) (← mkAppM ``SignFact #[locals[0]!]) do
      throwError "unexpected fact {fact}"
    let rejected ← try
        let _ ← NativeFactory.readScalar ⟨#[]⟩ owner polynomial (toExpr (1 : Int)) reader
        pure false
      catch _ => pure true
    unless rejected do throwError "a fact for another claimed sign was accepted"
    -- The same request through `(fun _ : Type u => p) α`: the closed binding mentions `u`.
    let sort := mkSort (.succ (.param `u))
    withLocalDeclD `α sort fun α => do
      let wrapped := mkApp (.lam `_ sort polynomial .default) α
      let fact ← NativeFactory.readScalar ⟨#[]⟩ owner wrapped locals[2]! reader
      unless ← isDefEq (← inferType fact) (← mkAppM ``SignFact #[locals[0]!]) do
        throwError "unexpected fact {fact}"

-- A closed Boolean program that mentions a universe parameter checks over that parameter.
run_meta do
  let program := mkApp (.lam `_ (mkSort (.param `u)) (mkConst ``Bool.true) .default)
    (mkConst ``PUnit [.param `u])
  let config : Simp.Config :=
    { beta := false, eta := false, proj := false, zeta := false, dsimp := false }
  let context ← Simp.mkContext config (simpTheorems := #[])
    (congrTheorems := ← getSimpCongrTheorems)
  let (.checked true .., _) ← KernelReplay.assemble program context |
    throwError "a program over a universe parameter did not check"

end Hex.RealClosure.Algebraic.KernelReplay.Tests
