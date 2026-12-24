/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealClosureTheory
meta import HexRealClosureTheory

/-! `KernelReplay.assemble` on representative closed Boolean claims: a true claim, whose
returned proof is added as an ordinary theorem; a false claim, which is proved to equal
`false`; and a term blocked by an opaque constant that is not missing evidence, which is
rejected. The supplied-fact boundaries and interleaved collection are exercised by
`conformance/KernelReplay/ProofProbe.lean`.

`KernelReplay.FiniteData.reconstruct` is checked only on its rejection of an unsaturated
discovery, against a saturated control on the same inputs that passes that check and fails
at the next one. Its accepted path has no caller in the repository and is not exercised. -/

namespace HexRealClosureTheory.ProofProbe

open Lean Meta Elab Hex.RealClosure.Algebraic

/-- A Boolean that does not unfold, so a claim about it has no proof and no missing fact. -/
opaque stuck : Bool

/-- Elaborate a closed Boolean claim and run `assemble` on it with an empty simp set. -/
meta def run (stx : Term) : TermElabM (KernelReplay.Outcome × Expr) := do
  let expression ← instantiateMVars (← Term.elabTermEnsuringType stx (mkConst ``Bool))
  let context ← Simp.mkContext
  let (outcome, _) ← KernelReplay.assemble expression context
  return (outcome, expression)

/-- info: checked true, axioms [] -/
#guard_msgs in
run_elab do
  let (outcome, expression) ← run (← `(decide ((2 : Nat) + 2 = 4)))
  match outcome with
  | .checked value proof axioms =>
    let type ← mkEq expression (toExpr value)
    addDecl <| .thmDecl
      { name := `HexRealClosureTheory.ProofProbe.fourChecked
        levelParams := []
        type := type
        value := proof }
    logInfo m!"checked {value}, axioms {axioms}"
  | .missing redex => throwError "unexpected missing boundary {redex}"

/-- The proof returned by `assemble` is an ordinary theorem. -/
example : decide ((2 : Nat) + 2 = 4) = true := fourChecked

/-- info: checked false, axioms [] -/
#guard_msgs in
run_elab do
  let (outcome, _) ← run (← `(decide ((2 : Nat) + 2 = 5)))
  match outcome with
  | .checked value _ axioms => logInfo m!"checked {value}, axioms {axioms}"
  | .missing redex => throwError "unexpected missing boundary {redex}"

/-- error: unproved result without a demanded missing-fact boundary: stuck -/
#guard_msgs (error, drop info) in
run_elab do
  discard <| run (← `(stuck))

/-- A discovery with no levels, requests, leaves or known lookups. -/
meta def emptyDiscovery (saturated : Bool) : KernelReplay.FiniteData.Discovery :=
  { levels := #[], requests := #[], leaves := #[], saturated, known := #[] }

/-- Run `reconstruct` on placeholder inputs whose extra coefficients are not a list. -/
meta def reconstructWith (saturated : Bool) : MetaM Unit := do
  let placeholder := mkConst ``True
  discard <| KernelReplay.FiniteData.reconstruct placeholder placeholder placeholder
    (emptyDiscovery saturated) placeholder (fun _ => pure none)

/-- error: unsaturated finite dependencies -/
#guard_msgs (error, drop info) in
run_elab reconstructWith false

/-- error: expected a base coefficient list -/
#guard_msgs (error, drop info) in
run_elab reconstructWith true

end HexRealClosureTheory.ProofProbe
