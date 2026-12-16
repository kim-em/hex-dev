/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
public import HexRealCoefficients.Basic
public meta import HexRealCoefficients.CommonTactic
public meta import HexRealCoefficients.ReplayCells
public meta import Lean.Elab.Command
public section

/-! A third raw source through `Coefficients.prepare`, `build` and `check`: a
universal over the empty domain `(2, 1]` with one quadratic generator. -/

open Hex Hex.RCF Hex.RCF.RealCoefficients Lean Meta Qq
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option debug.skipKernelTC false
set_option Elab.async false

run_meta do
  let target := q(∀ x ∈ Set.Ioc (2 : ℝ) 1, x ^ 2 + Real.sqrt 2 < 0)
  let .ok prepared ← Coefficients.prepare target |
    throwError "empty-domain source preparation declined"
  unless prepared.arity == 1 && prepared.polynomial.degree? == some 2 do
    throwError "empty-domain source lost its quadratic coefficient field"
  unless prepared.divisors.isEmpty do throwError "empty-domain source gained a divisor"
  let cert ← prepared.build
  unless Replay.checkCells prepared.input cert == .ok true do
    throwError "empty-domain certificate rejected"
  let changed := {prepared.input with quantifier := .existsReal}
  unless Replay.checkCells changed cert == .error .binding do
    throwError "empty-domain certificate accepted for a different quantifier"
  let proof ← prepared.check cert
  let proof ← Hex.RCF.checkProof `Hex.RCF.RealCoefficients.PipelineCases.empty target proof
  addDecl (.thmDecl {
    name := `Hex.RCF.RealCoefficients.PipelineCases.empty
    levelParams := []
    type := target
    value := proof })
