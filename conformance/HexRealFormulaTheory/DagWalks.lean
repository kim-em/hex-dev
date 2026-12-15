/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexRealFormulaTheory.Reify

/-! Propositions whose terms share subterms. As trees, the inputs below have
more than `2^40` nodes; the proposition walk must follow the DAG, or stop at
the `formulaNodes` budget. The ring reifier walks terms as trees, polling
`Core.checkSystem`, so a shared term must stop at `maxHeartbeats`; the
proposition walk must decline at the `formulaNodes` budget where stated. -/

open Lean Meta Hex.RealFormula

namespace Hex.RealFormula.DagWalksTests

/-- `∀ x : ℝ, 0 < s` for `s = x * x + 1` squared `depth` times, sharing each
step's operands. -/
meta def squares (depth : Nat) : MetaM Expr :=
  withLocalDeclD `x (mkConst ``Real) fun x => do
    let one ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 1, none]
    let zero ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
    let mut s ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[x, x], one]
    for _ in [0:depth] do s ← mkAppM ``HMul.hMul #[s, s]
    mkForallFVars #[x] (← mkAppM ``LT.lt #[zero, s])

/-- `p ∧ p` nested `depth` times through `let` bindings, over `p := 0 < x`. -/
meta def conjunctions (depth : Nat) : MetaM Expr :=
  withLocalDeclD `x (mkConst ``Real) fun x => do
    let zero ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
    let rec go : Nat → Expr → MetaM Expr
      | 0, p => pure p
      | n + 1, p => do
          withLetDecl `p (mkSort 0) (mkApp2 (mkConst ``And) p p) fun p' => do
            mkLetFVars #[p'] (← go n p')
    mkForallFVars #[x] (← go depth (← mkAppM ``LT.lt #[zero, x]))

/-- info: stopped at maxHeartbeats -/
#guard_msgs in
run_meta do
  let goal ← squares 50
  let stopped ← withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 1000 * 1000 }) <|
    withCurrHeartbeats <| tryCatchRuntimeEx (do discard <| Reify.reify goal; pure false) fun ex =>
      if ex.isMaxHeartbeat then pure true else throw ex
  unless stopped do throwError "the walk finished or declined instead of polling"
  logInfo "stopped at maxHeartbeats"

-- Each `let` instantiation keeps the conjunct shared, and the expanded
-- proposition stops at the formula budget.
/-- info: formula budget -/
#guard_msgs in
run_meta do
  match ← Reify.reify (← conjunctions 40) with
  | .error ⟨_, .formulaBudget _ _⟩ => logInfo "formula budget"
  | .error d => throwError "unexpected decline: {d.reason.toMessageData}"
  | .ok _ => throwError "an exponential formula was accepted"

end Hex.RealFormula.DagWalksTests
