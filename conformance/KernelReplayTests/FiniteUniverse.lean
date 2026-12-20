/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealClosureTheory.FiniteSupport

public section

/-!
# Finite support over a local universe

A complete finite premise over a local `α : Type u` closes to a theorem quantified over `α`. The
final ordinary-kernel check of `FiniteData.collectSupport` must declare the universe parameter `u`
of that closed statement and proof.
-/

namespace Hex.RealClosure.Algebraic.KernelReplay.FiniteUniverse
public meta section
open Lean Meta Elab Command FiniteData

private def check : MetaM Unit := do
  withLocalDeclD `α (mkSort (.succ (.param `u))) fun α => do
    let (statement, proof) ← withLocalDeclD `x α fun x => do
      return (← mkForallFVars #[x] (← mkEq x x), ← mkLambdaFVars #[x] (← mkEqRefl x))
    let supply : Supplier := fun type => do
      return if ← isDefEq type statement then some proof else none
    let support ← collectSupport 0 #[] (fun _ => pure statement) supply (fun _ _ => pure none)
    match support.result with
    | .complete closed _ => logInfo m!"closed finite premise: {closed}"
    | .unresolved _ => throwError "finite premise over a local universe was unresolved"

elab "#finite_universe" : command => liftTermElabM check
end

/-- info: closed finite premise: ∀ (α : Type u) (x : α), x = x -/
#guard_msgs in
#finite_universe

end Hex.RealClosure.Algebraic.KernelReplay.FiniteUniverse
