/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexRealFormulaTheory.Reify.Arithmetic
import Mathlib.Lean.Elab.Tactic.Meta
import Lean.Elab.Command

/-!
Kernel-checked rational arithmetic views of the shared reifier.

Oracle: none; each expected denominator is the product rule's value, derived by hand.
Mode: always (`core` profile).

Covered operations: `Reify.arithmetic` on literals, sums, differences, products,
literal powers and division by rational constants.

Covered properties: every accepted view has the stated positive denominator `d`, and
its proof has type `source * d = numerator` and passes `check`.

Covered edge cases: an integer literal, a negative divisor, division by a fraction,
a power of a sum of fractions, a product of affine factors with fractional
coefficients, a variable divided by a negative fraction, and the rejected symbolic
and zero divisors, including a nonzero divisor with an inner division by zero.
-/

open Lean Meta Qq Hex.RealFormula Hex.RealFormula.Reify

private meta def checkView (coords : Array Expr) (e : Expr) (den : Nat) : MetaM Unit := do
  let result ← ((arithmetic coords e).run { config := {}, budget := .ofBudget Hex.Reflect.Budget.default }).run
  let .ok (a, _) := result | throwError "arithmetic view unexpectedly declined: {e}"
  unless a.denominator == den do
    throwError "denominator {a.denominator}, expected {den}"
  let e : Q(ℝ) := e
  let d : Q(ℝ) := realNat den
  let p : Q(ℝ) := a.numerator
  unless ← isDefEq (← inferType a.proof) q($e * $d = $p) do
    throwError "incorrect arithmetic proof statement"
  check a.proof

run_meta do
  checkView #[] q((3 : ℝ)) 1
  checkView #[] q((3 : ℝ) / -2) 2
  checkView #[] q((1 : ℝ) / (3 / 2)) 3
  checkView #[] q(((1 : ℝ) / 2 + 1 / 3) ^ 4) (6 ^ 4)
  withLocalDeclD `x q(ℝ) fun x => do
    let x : Q(ℝ) := x
    -- The difference is cleared by `lcm 2 4 = 4`, not by `2 * 4`.
    checkView #[x] q(($x / 2 - 3 / 4) * ($x + 1)) 4
    checkView #[x] q($x / (-2 / 3)) 2
    let .error (.unsupported _ _) ←
      ((arithmetic #[x] q(1 / $x)).run { config := {}, budget := .ofBudget Hex.Reflect.Budget.default }).run
      | throwError "symbolic divisor was accepted"
    pure ()

run_meta do
  let .error (.unsupported _ _) ←
    ((arithmetic #[] q((1 : ℝ) / 0)).run { config := {}, budget := .ofBudget Hex.Reflect.Budget.default }).run
    | throwError "zero divisor was accepted"
  -- A nonzero divisor that divides by zero inside is declined, although
  -- `norm_num` evaluates `1 / (2 - 2)` to zero and the whole divisor to one.
  withLocalDeclD `x q(ℝ) fun x => do
    let x : Q(ℝ) := x
    let .error (.unsupported _ _) ←
      ((arithmetic #[x] q($x / (1 + 1 / (2 - 2)))).run
        { config := {}, budget := .ofBudget Hex.Reflect.Budget.default }).run
      | throwError "a divisor with an inner zero division was accepted"
  pure ()
