/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexReflectTheory

/-! `HexReflectTheory.closedNormNum` on representative closed numeral conditions: each
returned proof is checked against its goal by the kernel, and a condition with a source
value variable is left to the caller. -/

open Lean Meta Elab Term

/-- Elaborate `goal`, run `closedNormNum` on the body under its binders, and require a
proof exactly when `proves` holds. A returned proof must have the goal's type, and the
kernel checks it as a theorem. -/
meta def probe (goal : Term) (proves : Bool) : TermElabM Unit := do
  let e ← elabTerm goal none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  lambdaTelescope e fun xs body => do
    match ← HexReflectTheory.closedNormNum body with
    | none => if proves then throwError "no proof of {body}"
    | some proof =>
      unless proves do throwError "unexpected proof of {body}"
      unless ← isDefEq (← inferType proof) body do throwError "proof has the wrong type"
      let name ← mkFreshUserName `closedNormNumProbe
      let type ← mkForallFVars xs body
      let value ← mkLambdaFVars xs proof
      addDecl (.thmDecl { name, levelParams := [], type, value })

-- A closed numeral condition over `ℚ`, decided by `norm_num`.
run_elab probe (← `((7 : ℚ) / 2 * 4 - 3 ^ 4 ≠ 25 / 3)) true

-- `1 ≠ 0` over a field given only by its instance: the `NeZero` route.
run_elab probe (← `(fun (F : Type) [Field F] => (1 : F) ≠ 0)) true

-- A source value variable keeps the condition open: no proof.
run_elab probe (← `(fun (x : ℚ) => x * x + 1 ≠ 0)) false
