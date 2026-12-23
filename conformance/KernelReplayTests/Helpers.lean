/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexRealClosureTheory.KernelReplay
import HexRealClosureTheory.PackingConformance

/-!
# Direct checks of the public `KernelReplay` helpers

`kernelWhnf`, `isConstructorForm`, `levelParamsOf`, `acceptKernel`, `kernelMissing?` and
`missingBoundary` are called by library code and by other fixtures, which check the outcome of
the replay rather than each helper's own result; the dedicated `acceptKernel` regression in
`ProofProbe` is its kernel timeout. Each helper is checked here on a typical input, an edge input and an
input it must not accept; for `acceptKernel`, its accepted, declaration-type-mismatch and
other-error results.
The missing-evidence inputs are the `PackingConformance` sums over the root `1` of `X² - 1`:
with no supplied sign fact the packed sum stops at `Element.missing`, and with the fact it
reduces.
-/

namespace Hex.RealClosure.Algebraic.KernelReplay.HelpersTests

/-- A natural number with no definitional unfolding. -/
opaque stuckNat : Nat

open Lean Meta Elab Term

/-- info: [Nat.succ 4, 3, stuckNat] -/
#guard_msgs in
run_elab do
  let sum ← elabTerm (← `((fun n : Nat => n.succ) 4)) none
  let length ← elabTerm (← `(([1, 2, 3] : List Nat).length)) none
  let results ← [sum, length, mkConst ``stuckNat].mapM fun e => KernelReplay.kernelWhnf e
  logInfo m!"{results}"

/-- info: [true, true, true, false, false, false] -/
#guard_msgs in
run_elab do
  let forms := [mkRawNatLit 3, mkApp (mkConst ``Nat.succ) (mkNatLit 0),
    mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat), mkConst ``stuckNat, mkNatLit 3,
    ← elabTerm (← `((2 : Nat) + 3)) none]
  logInfo m!"{← forms.mapM fun e => KernelReplay.isConstructorForm e}"

/-- info: [[], [u], [u, v]] -/
#guard_msgs in
run_elab do
  let u := Level.param `u
  let v := Level.param `v
  logInfo m!"{[KernelReplay.levelParamsOf (mkConst ``True) (mkConst ``True.intro),
    KernelReplay.levelParamsOf (mkSort u) (mkSort u),
    KernelReplay.levelParamsOf (mkSort u) (mkApp (mkSort v) (mkSort u))]}"

/-- info: [true, false, error] -/
#guard_msgs in
run_elab do
  let options := (← getOptions).setBool `debug.skipKernelTC false
  let env := (← getEnv).toKernelEnv
  let add (type value : Expr) :=
    env.addDecl options (.thmDecl { name := `__helpersTest, levelParams := [], type, value })
  let accepted ← KernelReplay.acceptKernel (add (mkConst ``True) (mkConst ``True.intro))
  let mismatched ← KernelReplay.acceptKernel (add (mkConst ``False) (mkConst ``True.intro))
  let failed ← try
      discard <| KernelReplay.acceptKernel (add (mkConst ``True) (mkConst `__helpersMissing))
      pure "accepted"
    catch _ => pure "error"
  logInfo m!"[{accepted}, {mismatched}, {failed}]"

open PackingConformance CoefficientSignsConformance in
/-- The sum `2X + 0` packed with and without its supplied sign fact, and an unrelated
opaque term. -/
private def missingInputs : TermElabM (List Expr) := do
  let missing ← elabTerm
    (← `(((Element.cachedAdd reduction reduction_eq ([] : List (SignFact context))).add
      small 0).sign)) none
  let supplied ← elabTerm
    (← `(((Element.cachedAdd reduction reduction_eq facts).add small 0).sign)) none
  let opaqueSum ← elabTerm (← `(stuckNat + 1)) none
  [missing, supplied, opaqueSum].mapM instantiateMVars

open PackingConformance CoefficientSignsConformance in
/-- The boundary the unsupplied sum stops at: `Element.missing` of the polynomial
`small.polynomial + (0 : Element context).polynomial` over `context`. -/
private def expectedBoundary : TermElabM Expr := do
  instantiateMVars (← elabTerm
    (← `(Element.missing (context := context)
      (small.polynomial + (0 : Element context).polynomial))) none)

/-- Whether a located boundary is the expected `Element.missing` application, with its
context and polynomial arguments, or `none` when none is expected. -/
private def describe (expected : Expr) (found : Option Expr) : TermElabM String := do
  match found with
  | some e => return if ← isDefEq e expected then "expected" else s!"other {e}"
  | none => return "none"

/-- info: [expected, none, none] -/
#guard_msgs in
run_elab do
  let expected ← expectedBoundary
  let found ← (← missingInputs).mapM fun e => KernelReplay.kernelMissing? e
  logInfo m!"{← found.mapM (describe expected)}"

/-- info: [expected, none, none] -/
#guard_msgs in
run_elab do
  let expected ← expectedBoundary
  let found ← (← missingInputs).mapM fun e => KernelReplay.missingBoundary e
  logInfo m!"{← found.mapM (describe expected)}"

end Hex.RealClosure.Algebraic.KernelReplay.HelpersTests
