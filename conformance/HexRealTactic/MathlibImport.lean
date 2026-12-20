/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Mathlib
import HexRealCoefficients

/-! Checks that all of Mathlib can be imported alongside `HexRealCoefficients`, which brings
in the `rcf` front end and its closed coefficients, as a user's file does. This file is not a `module`, so it loads
every transitive import, private ones included: a Tau Ceti or Hex declaration that duplicates
a Mathlib one fails here. -/

namespace Hex.RealTactic.MathlibImport

-- The umbrella registers the handlers and constants of `HexRealCoefficients.Basic` with
-- `HexRealCoefficients.Pi`; `conformance/HexRealTactic/Pi.lean` makes the same checks there.
run_meta do
  let handlers ← Hex.RCF.handlerNames
  unless handlers == #[``Hex.RCF.RealCoefficients.CommonTactic.dispatch,
      ``Hex.RCF.RealCoefficients.Tactic.single, ``Hex.RCF.RealCoefficients.Tactic.supplied] do
    throwError "unexpected rcf handlers under HexRealCoefficients: {handlers}"
  let constants ← Hex.RCF.RealCoefficients.Registration.names
  unless constants == #[``Hex.RCF.RealCoefficients.pi] do
    throwError "unexpected rcf constants under HexRealCoefficients: {constants}"

@[expose] def expBounds (_ : Rat) : Hex.OrderedFn.Oracle.Bounds :=
  ⟨mkRat 5 2, mkRat 11 4, by norm_num⟩

@[rcf_constant, expose] def expRegistration : Hex.RCF.RealCoefficients.Registration (Real.exp 1) where
  version := 1
  approximation := expBounds
  containment δ _ := by
    norm_num [Hex.OrderedFn.Oracle.Contains, expBounds]
    constructor
    · linarith [Real.exp_one_gt_d9]
    · linarith [Real.exp_one_lt_d9]

run_meta do
  let constants ← Hex.RCF.RealCoefficients.Registration.names
  unless constants == #[``Hex.RCF.RealCoefficients.pi, ``expRegistration] do
    throwError "unexpected rcf constants after registering `Real.exp 1`: {constants}"

example : ∀ x : ℝ, x ^ 2 + Real.exp 1 > 2 := by rcf

example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf
example : √2 < (1.4143 : ℝ) := by rcf
example : (3.14 : ℝ) < Real.pi := by rcf

-- One norm reached by two instance paths is one purified variable, as with one path.
example {R : Type} [NormedRing R] (t : R) (h1 : @Norm.norm R NormedRing.toNorm t < 1)
    (h2 : 2 < @Norm.norm R SeminormedRing.toNorm t) : False := by rcf
example {R : Type} [NormedRing R] (t : R) (h1 : @Norm.norm R NormedRing.toNorm t < 1)
    (h2 : 2 < @Norm.norm R NormedRing.toNorm t) : False := by rcf
example {R : Type} [NormedRing R] (t : R) (h1 : √(@Norm.norm R NormedRing.toNorm t) < 1)
    (h2 : 2 < √(@Norm.norm R SeminormedRing.toNorm t)) : False := by rcf

/-- An opaque term that ignores its second argument. -/
abbrev first (x _ : ℝ) : ℝ := x

-- The target's term mentions a local declared after the hypothesis with the equal term.
example (x : ℝ) (h : first x 0 < 1) (y : ℝ) : first x y < 1 := by rcf
-- An equal term nested in the argument of another.
example (x : ℝ) (h1 : first x (first x 0) < 1) (h2 : 2 < first x 0) : False := by rcf
-- A representative containing its own alias is shown whole, not in terms of its own variable.
/-- info: ρ₁ := first x (first x 0) -/
#guard_msgs in
set_option linter.unusedTactic false in
example (x : ℝ) (h : first x 0 < 1) : first x (first x 0) < 1 := by
  run_tac do
    let saved ← Lean.saveState
    let shown ← match ← Hex.RealTactic.Purify.purify (← Lean.Elab.Tactic.getMainGoal) none with
      | some r => pure (r.entries.map (·.shown))
      | none => throwError "not purified"
    Lean.Elab.Tactic.SavedState.restore saved
    for t in shown do Lean.logInfo t
  rcf

/-- The real number one, read as an opaque exponent. -/
abbrev oneExp : ℝ := 1

-- An alias with an exact constraint keeps it: `x ^ (1 : ℝ)` is read exactly as `x ^ 1`.
example (x : ℝ) : x ^ oneExp = x ∨ x ^ (1 : ℝ) = x := by rcf

end Hex.RealTactic.MathlibImport
