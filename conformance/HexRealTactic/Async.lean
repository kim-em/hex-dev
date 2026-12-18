/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients

open Lean Meta

/-! # `rcf` in asynchronously elaborated theorems

One representative goal per method, at the default `Elab.async` and `maxHeartbeats`.
These must stay `theorem`s, not `example`s: Lean elaborates a theorem's proof in a
separate task, and in that task a tactic may only add declarations named under the
theorem (`mkAuxDeclName`). An `example` is elaborated in the command itself, where any
name is accepted, so a tactic that names an auxiliary declaration otherwise fails only
in a theorem. -/

namespace Hex.RealTactic.Async

set_option rcf.times false

public theorem univariate : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf (method := .rcf)

public theorem psatz (a b c d x u v : ℝ) (ab : a ≤ b) (cd : c ≤ d) (xac : x ≤ a * c)
    (xad : x ≤ a * d) (xbc : x ≤ b * c) (xbd : x ≤ b * d) (au : a ≤ u) (ub : u ≤ b)
    (cv : c ≤ v) (vd : v ≤ d) : x ≤ u * v := by
  rcf (method := .psatz)

public theorem virtualSubst : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by
  rcf (method := .virtualSubst)

public theorem nra : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf (method := .nra)

public theorem cad : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by rcf (method := .cad)

public theorem sqrtTwo : ∀ x : ℝ, x ^ 2 + Real.sqrt 2 > 0 := by rcf

public theorem pi : ∀ x : ℝ, x ^ 2 > Real.pi - 4 := by rcf

/-- Exact linear atoms beside `π`: `PolynomialLiteral.checkLinear` freezes the split
certificate as an auxiliary definition and replays it in the kernel. -/
public theorem linearAtoms : ∀ x : ℝ, x ^ 2 - Real.pi > 0 ∨ x < 2 ∨ x = 1 / 7 ∨ x = 2 / 7 ∨
    x = 3 / 7 ∨ x = 4 / 7 ∨ x = 5 / 7 ∨ x = 6 / 7 ∨ x = 7 / 7 ∨ x = 8 / 7 := by
  rcf

-- `linearAtoms` took the split route: the closure of its proof over auxiliary
-- declarations named under it reaches the frozen certificate.
run_meta do
  let env := (← Lean.getEnv).setExporting false
  let under (n : Lean.Name) := (n.toString.splitOn "Async.linearAtoms").length > 1
  let mut todo := [`Hex.RealTactic.Async.linearAtoms]
  let mut seen : Lean.NameSet := {}
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some value := (env.find? n).bind (·.value? (allowOpaque := true)) | continue
    todo := value.getUsedConstants.toList.filter under ++ todo
  unless seen.toList.any (fun n => (n.toString.splitOn "LinearData").length > 1) do
    throwError "linearAtoms did not use PolynomialLiteral.checkLinear: {seen.toList}"

/-! The same split without `x < 2` is false at `0`: `checkLinear` replays the false
verdict, which is final. -/
/--
error: rcf: the goal is false, so no further method was tried.
  univariate  real-coefficient statement is false
-/
#guard_msgs in
private theorem falseLinear : ∀ x : ℝ, x ^ 2 - Real.pi > 0 ∨ x = 1 / 7 ∨ x = 2 / 7 ∨
    x = 3 / 7 ∨ x = 4 / 7 ∨ x = 5 / 7 ∨ x = 6 / 7 ∨ x = 7 / 7 ∨ x = 8 / 7 := by
  rcf

/-! Cells over the whole product: the remainder chain of its radical grows past the work
limit within a few divisions, and the guard ends the attempt by name. The goal is false
at `0`. -/

/--
error: rcf: no method proved the goal.
  univariate     remainder-chain work 15893401500 of one pseudo-division exceeds the limit 10000000000
  psatz          not applicable: the goal is not polynomial: it contains Real.pi
  virtual_subst  not applicable: the goal is not polynomial: it contains Real.pi
  nra            not applicable: the goal is not polynomial: it contains Real.pi
  cad            not applicable: the goal is not polynomial: it contains Real.pi
After purification (ρ₁ := Real.pi (opaque terms generalized)):
  virtual_subst  the formula it read from the purified goal is false, which does not decide the goal
  nra            the formula it read from the purified goal is false, which does not decide the goal
  cad            the formula it read from the purified goal is false, which does not decide the goal
Try: state what the proof needs about the purified terms as hypotheses, with `have`, and run `rcf` again without hints: the methods then use them, purified with the goal.
-/
#guard_msgs in
private theorem chainWork : ∀ x : ℝ, x ^ 2 - Real.pi > 0 ∨ x ^ 3 = 1 / 7 ∨ x ^ 3 = 2 / 7 ∨
    x ^ 3 = 3 / 7 ∨ x ^ 3 = 4 / 7 ∨ x ^ 3 = 5 / 7 ∨ x ^ 3 = 6 / 7 ∨ x ^ 3 = 8 / 7 ∨
    x ^ 3 = 9 / 7 := by
  rcf

/-! Heartbeats stop a pseudo-division between two coefficient products. The quotient of
`x` by `b`, with `b` a sum of 1000 monomials in one coefficient variable, forms `b ^ 2`
twice, a division the work estimate accepts; under 1000 heartbeats it stops with the
heartbeat error named after the division's poll, and under the default limit it
completes. -/

meta def wideDivision : DensePoly (Hex.RCF.RealCoefficients.PolynomialBounds.Poly 1) ×
    DensePoly (Hex.RCF.RealCoefficients.PolynomialBounds.Poly 1) :=
  let b := MvPoly.ofTerms ((List.range 1000).map fun k => (#v[k], (1 : Rat)))
  (DensePoly.ofCoeffs #[0, 1], DensePoly.ofCoeffs #[b])

/--
info: accepted: true
---
info: (deterministic) timeout at `«rcf pseudo-division»`, maximum number of heartbeats (1000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
run_meta do
  let (prev, cur) := wideDivision
  logInfo m!"accepted: {decide (Hex.RCF.RealCoefficients.PolynomialBuild.chainWork prev cur ≤
    Hex.RCF.RealCoefficients.Finite.maxChainWork)}"
  let init ← IO.getNumHeartbeats
  tryCatchRuntimeEx (do
    let _ ← withTheReader Core.Context
        (fun c => { c with maxHeartbeats := 1000 * 1000, initHeartbeats := init }) <|
      DensePoly.positivePseudoDivM Hex.RCF.RealCoefficients.Finite.chainTick (fun _ => 1)
        prev cur
    logInfo "completed") fun e => do logInfo e.toMessageData

/-- info: completed with a multiplier of 1999 terms -/
#guard_msgs in
run_meta do
  let (prev, cur) := wideDivision
  let r ← DensePoly.positivePseudoDivM Hex.RCF.RealCoefficients.Finite.chainTick (fun _ => 1)
    prev cur
  logInfo m!"completed with a multiplier of {r.multiplier.termsList.length} terms"

/-! Under a small heartbeat limit the linear-atom goal fails with the heartbeat error,
not a decline: no stage of the construction or of the disjunction fallback's direct
containment gets a fresh allowance. -/

/--
error: (deterministic) timeout at `isDefEq`, maximum number of heartbeats (1000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 1000 in
private theorem exhausted : ∀ x : ℝ, x ^ 2 - Real.pi > 0 ∨ x < 2 ∨ x = 1 / 7 ∨ x = 2 / 7 ∨
    x = 3 / 7 ∨ x = 4 / 7 ∨ x = 5 / 7 ∨ x = 6 / 7 ∨ x = 7 / 7 ∨ x = 8 / 7 := by
  rcf (method := .rcf)

end Hex.RealTactic.Async
