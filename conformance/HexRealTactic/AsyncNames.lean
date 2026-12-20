/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRCF.SourceIdentityCases
public import KernelReplay.FiniteTower
public import HexRealCoefficients

public section

/-! # Auxiliary declarations in asynchronously elaborated theorems

Native sign-fact production retains intermediate terms as auxiliary declarations. These
theorems run it inside a theorem's proof, which Lean elaborates in a separate task where
a new declaration must be named under the theorem (`mkAuxDeclName`). The check after
them confirms that each retaining site added its declaration under the theorem that
reached it: `sourceEquation` and `sourceMargin` both reach the owner, source and record
sites, and `generator` reaches the record site. -/

namespace Hex.RealTactic.AsyncNames
open Hex Hex.RealClosure Hex.RCF.RealCoefficients Hex.RCF.SelectedRootTests
open Hex.RCF.SourceIdentityCases Hex.RealClosure.Algebraic.KernelReplay.FiniteTower

set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

theorem sourceEquation : Nonempty (Algebraic.SignFact Data.native) := by
  exact ⟨source_fact% (embed (ZPoly.toRatPoly SquareTwo.polynomial))⟩

theorem sourceMargin : Nonempty (Algebraic.SignFact Data.native) := by
  exact ⟨source_fact% (embed (SourceIdentity.margin SquareTwo.square))⟩

theorem generator : Nonempty (Algebraic.SignFact first) := by
  exact ⟨rational_fact% first, variablePoly⟩

run_meta do
  let env := (← Lean.getEnv).setExporting false
  let sites := ["__nativeOwner", "sourceData", "__nativeRecord"]
  let expected := [(`sourceEquation, sites), (`sourceMargin, sites), (`generator, ["__nativeRecord"])]
  for (theorem_, wanted) in expected do
    let full := `Hex.RealTactic.AsyncNames ++ theorem_
    -- `env.constants` waits for the kernel-checked environment, proofs included.
    let found := env.constants.fold (init := #[]) fun acc n _ =>
      match Lean.privateToUserName n.eraseMacroScopes with
      | .str parent last =>
        if (env.getModuleIdxFor? n).isNone && parent == full then
          let generated (s : String) : Bool := last == s ||
            ((last.dropPrefix? (s ++ "_")).map fun rest =>
              !rest.isEmpty && rest.all fun c => c.isDigit || c == '_').getD false
          match sites.find? generated with
          | some s => if acc.contains s then acc else acc.push s
          | none => acc
        else acc
      | _ => acc
    for site in wanted do
      unless found.contains site do
        throwError "{theorem_} did not retain a `{site}` declaration under its name: {found}"

/-! `rcf` kernel-checks the guards of a rational divisor (`Hex.Reflect.kernelCheck`) as
an auxiliary declaration named under the theorem; `HexRCF.AlgebraicDivision` has the same
route with divisor 2 (`single_rational_divisor`). The kernel checks that declaration on
an environment with the prefix restriction lifted (`Environment.unlockAsync`), so this
theorem covers the route but would not detect a name outside the theorem. -/

theorem rationalDivisor : ∀ x : ℝ, x / 3 + Real.sqrt 2 > x / 3 := by rcf

end Hex.RealTactic.AsyncNames
