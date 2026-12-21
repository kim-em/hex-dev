/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import HexRealCoefficients.Tactic
open Hex Lean Meta Elab Command Term Qq

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

namespace Hex.RCF.RealCoefficients.MaximalCoefficientsTests

/-- Check the whole ordered source inventory and its original-goal equivalence.
These are pending schemas; retained zero divisors do not become valid inputs. -/
private meta def check (target : Expr) (coefficients divisors : Array Expr)
    (registered : Array Expr := #[]) (split := false) : MetaM Unit := do
  let .ok source ← Reify.prepare target {} registered split
    | throwError "maximal closed coefficient source was not recognized"
  unless source.coefficients.size == coefficients.size &&
      source.divisors.size == divisors.size do
    throwError "maximal coefficient or original divisor inventory changed"
  for (actual, expected) in source.coefficients.zip coefficients do
    unless ← isDefEq actual expected do
      throwError "coefficient is not the entire original closed expression"
  for (actual, expected) in source.divisors.zip divisors do
    unless ← isDefEq actual expected do
      throwError "original divisor order or identity changed"
  let expected ← mkAppM ``Iff
    #[← mkAppM ``RealFormula.Prenex.toProp #[source.formula,source.valuation],target]
  let proof ← Hex.RCF.checkProof `maximalCoefficientSource expected source.proof
  let axioms ← collectAxioms proof.getAppFn.constName! (onUnresolved := .interactive)
  unless axioms.all (#[``propext,``Classical.choice,``Quot.sound].contains ·) do
    throwError "maximal source equivalence has an unexpected axiom"

elab "#maximal_coefficient_sources" : command => liftTermElabM do
  check q(∀ x : ℝ, x^2 + (Real.sqrt 2 + Real.sqrt 3) > 0)
    #[q(Real.sqrt 2 + Real.sqrt 3)] #[]
  check q(∀ x : ℝ, (Real.sqrt 2 + Real.sqrt 3) * x +
      (Real.sqrt 2 + Real.sqrt 3) > 0)
    #[q(Real.sqrt 2 + Real.sqrt 3)] #[]
  check q(∀ x : ℝ, (Real.sqrt 2 + Real.sqrt 3) * x + Real.sqrt 2 > 0)
    #[q(Real.sqrt 2 + Real.sqrt 3),q(Real.sqrt 2)] #[]
  check q(∀ x : ℝ, x^2 + 2 * Real.sqrt 2 > 0)
    #[q((2 : ℝ) * Real.sqrt 2)] #[]
  let wrapped : Q(ℝ) := .mdata {} q(Real.sqrt 2)
  let product : Q(ℝ) := q((2 : ℝ) * $wrapped)
  check q(∀ x : ℝ, x^2 + $product > 0) #[product] #[]
  for (name, target) in #[
      (`metadataBare, q(∀ x : ℝ, x^2 + $wrapped > 0)),
      (`metadataDedup, q(∀ x : ℝ, x^2 + $wrapped + Real.sqrt 2 > 0))] do
    let .ok source ← Reify.prepare target | throwError "metadata source rejected"
    unless source.coefficients == #[q(Real.sqrt 2)] do
      throwError "metadata did not canonicalize and deduplicate the bare coordinate"
    unless ← Tactic.handlesCoefficient source.coefficients[0]! do
      throwError "metadata changed the direct algebraic handler"
    let proof ← Hex.RCF.proveGoal target
    let checked ← Hex.RCF.checkProof name target proof
    addDecl (.thmDecl {
      name := `Hex.RCF.RealCoefficients.MaximalCoefficientsTests ++ name,
      levelParams := [], type := target, value := checked })
  let mut rational : Q(ℝ) := q((1 : ℝ))
  for _ in [:64] do rational := q($rational + 1)
  check q(∀ x : ℝ, x^2 + $rational + Real.sqrt 2 > 0)
    #[q(Real.sqrt 2)] #[]
  check q(∀ x : ℝ, x^2 + (-Real.sqrt 2) > 0)
    #[q(-Real.sqrt 2)] #[]
  check q(∀ x : ℝ, x^2 + (Real.sqrt 2 + Real.sqrt 3)^2 > 0)
    #[q((Real.sqrt 2 + Real.sqrt 3)^2)] #[]
  check q(∀ x : ℝ, x / (Real.sqrt 2 + Real.sqrt 3) > 0)
    #[q((Real.sqrt 2 + Real.sqrt 3)⁻¹)] #[q(Real.sqrt 2 + Real.sqrt 3)]
  check q(∀ x : ℝ, x + (Real.sqrt 2 + 1) / (Real.sqrt 2 - 1) > 0)
    #[q((Real.sqrt 2 + 1) / (Real.sqrt 2 - 1))] #[q(Real.sqrt 2 - 1)]
  -- Closed and variable-bearing divisions use the same depth-first preorder.
  check q(∀ x : ℝ, x / (1 / (Real.sqrt 2 - 1)) > 0)
    #[q((1 / (Real.sqrt 2 - 1))⁻¹)]
    #[q(1 / (Real.sqrt 2 - 1)),q(Real.sqrt 2 - 1)]
  check q(∀ x : ℝ, x + 2 / (1 / (Real.sqrt 2 - 1)) > 0)
    #[q((2 : ℝ) / (1 / (Real.sqrt 2 - 1)))]
    #[q(1 / (Real.sqrt 2 - 1)),q(Real.sqrt 2 - 1)]
  check q(∀ x : ℝ, x + (1 / (Real.sqrt 2 - 1))⁻¹ > 0)
    #[q((1 / (Real.sqrt 2 - 1))⁻¹)]
    #[q(1 / (Real.sqrt 2 - 1)),q(Real.sqrt 2 - 1)]
  check q(∀ x : ℝ, x^2 + 0 * (1 / (Real.sqrt 2 - Real.sqrt 2)) = x^2)
    #[q((0 : ℝ) * (1 / (Real.sqrt 2 - Real.sqrt 2)))]
    #[q(Real.sqrt 2 - Real.sqrt 2)]
  check q(∀ x : ℝ, x^2 > Real.pi - 4)
    #[q(Real.pi - 4)] #[]
  check q(∀ x : ℝ, x + (Real.sin 2 + 1) > 0)
    #[q(Real.sin 2 + 1)] #[] #[q(Real.sin 2)]
  -- With `split`, a registered-subject occurrence reachable through ring
  -- operations from two or more maximal subterms is shared, and those subterms
  -- split down to it. Without `split`, the maximal subterms are kept.
  check q(∀ x : ℝ, x^2 - 2 * Real.pi * x + Real.pi ^ 2 ≥ 0)
    #[q(2 * Real.pi),q(Real.pi ^ 2)] #[] #[q(Real.pi)]
  check q(∀ x : ℝ, x^2 - 2 * Real.pi * x + Real.pi ^ 2 ≥ 0)
    #[q(Real.pi)] #[] #[q(Real.pi)] true
  check q(∀ x : ℝ, x^2 + (Real.pi + Real.sqrt 2) * x + Real.pi > 0)
    #[q(Real.pi),q(Real.sqrt 2)] #[] #[q(Real.pi)] true
  -- An occurrence under a root is not reachable through ring operations, so
  -- it does not make `π` shared.
  check q(∀ x : ℝ, x^2 + 2 * Real.pi * x + Real.sqrt Real.pi > 0)
    #[q(2 * Real.pi),q(Real.sqrt Real.pi)] #[] #[q(Real.pi)] true
  -- An unshared subject keeps its whole maximal subterm.
  check q(∀ x : ℝ, x^2 + (Real.pi + Real.sqrt 2) > 0)
    #[q(Real.pi + Real.sqrt 2)] #[] #[q(Real.pi)] true
  -- A registered subject is matched whole and keeps its own provider, so a
  -- registered `π ^ 2`, like a registered power beyond the exponent guard,
  -- stops reachability: `π` is then not shared.
  check q(∀ x : ℝ, x^2 - 2 * Real.pi * x + Real.pi ^ 2 ≥ 0)
    #[q(2 * Real.pi),q(Real.pi ^ 2)] #[] #[q(Real.pi),q(Real.pi ^ 2)] true
  logInfo "maximal closed arithmetic, ordered shared subjects, original guards and kernel equivalences checked"
  addDecl (.thmDecl {
    name := `Hex.RCF.RealCoefficients.MaximalCoefficientsTests.complete
    levelParams := [], type := Lean.mkConst ``True, value := Lean.mkConst ``True.intro })

#maximal_coefficient_sources

end Hex.RCF.RealCoefficients.MaximalCoefficientsTests
