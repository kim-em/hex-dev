/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexRealFormulaTheory.Reify

/-!
Reifier walks over propositions whose terms share subterms. As trees, the inputs below
have more than `2^40` nodes.

Oracle: none. The expected outcome of each case follows from the cost model in the
reification contract of `HexRealFormula/SPEC/hex-real-formula.md`: the ring reifier, the
proposition walk and the closed-scalar walk visit trees and poll `Core.checkSystem`, while
the polynomial view is cached by source pointer. The denominator of a sum follows the
least-common-multiple rule that `Reify.arithmeticStep` applies to sums and differences,
which is stronger than the SPEC's positive common denominator.
Mode: always (`core` profile).

Covered operations: `Reify.reify` and `Reify.arithmetic` on shared terms.

Covered properties:
- a shared product, a `let`-shared conjunction and a shared closed-scalar divisor stop at
  `maxHeartbeats`, not with a result or a structured decline;
- the cached polynomial view of a shared sum completes within a heartbeat limit far below
  its tree size, and its denominator is the least common multiple `2` of its summands'
  denominators, not their product;
- the coordinate check of a shared divisor completes within the same limit, and declines
  its undeclared parameter by name.

These checks bound the work only by the heartbeat limit; they do not count visits or
cache reuse.

Covered edge cases: depth-50 squaring, a depth-40 `let` chain of conjunctions, a depth-40
doubling of `x / 2`, a depth-60 tower of zeroth powers, and a depth-60 product of an
undeclared parameter.

Not covered: the exact number of visits per distinct subterm.
-/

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

-- Each `let` instantiation keeps the conjunct shared, and the proposition walk, which
-- polls at every node it visits, stops at `maxHeartbeats`.
/-- info: stopped at maxHeartbeats -/
#guard_msgs in
run_meta do
  let goal ← conjunctions 40
  let stopped ← withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 1000 * 1000 }) <|
    withCurrHeartbeats <| tryCatchRuntimeEx (do discard <| Reify.reify goal; pure false) fun ex =>
      if ex.isMaxHeartbeat then pure true else throw ex
  unless stopped do throwError "the walk finished or declined instead of polling"
  logInfo "stopped at maxHeartbeats"

/-- The denominator of the polynomial view of `e` over the coordinates `coords`. -/
private meta def denominator (coords : Array Expr) (e : Expr) : MetaM Nat := do
  let config : Reify.Config := {}
  match ← ((Reify.arithmetic coords e).run
      { config, budget := .ofBudget config.ring.budget }).run with
  | .ok (r, _) => pure r.denominator
  | .error _ => throwError "the polynomial view declined"

-- `t + t` iterated 40 times from `x / 2`, sharing each step's operands. A sum is
-- cleared by the least common multiple of its denominators, so the view keeps
-- the denominator `2` rather than multiplying the summands' denominators at each step,
-- and the cached walk completes within a heartbeat limit far below the tree size.
run_meta do
  withLocalDeclD `x (mkConst ``Real) fun x => do
    let two ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 2, none]
    let mut t ← mkAppM ``HDiv.hDiv #[x, two]
    for _ in [0:40] do t ← mkAppM ``HAdd.hAdd #[t, t]
    let d ← withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 1000 * 1000 }) <|
      withCurrHeartbeats <| denominator #[x] t
    unless d == 2 do throwError "the shared sum has denominator {d}, not 2"

/-- `∀ x : ℝ, 0 < x / t` for the divisor `t = (s * s) ^ 0` iterated `depth` times
from `s = 1`, sharing each step's operands. -/
private meta def scalarTower (depth : Nat) : MetaM Expr :=
  withLocalDeclD `x (mkConst ``Real) fun x => do
    let zero ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
    let mut t ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 1, none]
    for _ in [0:depth] do t ← mkAppM ``HPow.hPow #[← mkAppM ``HMul.hMul #[t, t], toExpr (0 : Nat)]
    mkForallFVars #[x] (← mkAppM ``LT.lt #[zero, ← mkAppM ``HDiv.hDiv #[x, t]])

-- A closed scalar is bounded and normalized as a tree: every power resets the size
-- bound, so the shared divisor is not declined by size, and the scalar walk, which
-- polls at every node it visits, stops at `maxHeartbeats`.
/-- info: stopped at maxHeartbeats -/
#guard_msgs in
run_meta do
  let goal ← scalarTower 60
  let stopped ← withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 1000 * 1000 }) <|
    withCurrHeartbeats <| tryCatchRuntimeEx (do discard <| Reify.reify goal; pure false) fun ex =>
      if ex.isMaxHeartbeat then pure true else throw ex
  unless stopped do throwError "the scalar walk finished or declined instead of polling"
  logInfo "stopped at maxHeartbeats"

-- A divisor built from a parameter `z` that is not a coordinate, `z * z`
-- iterated 60 times with shared operands: the coordinate check completes within a
-- heartbeat limit far below the tree size, and the divisor walk then declines `z` as an
-- undeclared parameter, rather than the divisor being walked as a tree before
-- any heartbeat check.
/-- info: declined -/
#guard_msgs in
run_meta do
  withLocalDeclD `x (mkConst ``Real) fun x => do
  withLocalDeclD `z (mkConst ``Real) fun z => do
    let mut t := z
    for _ in [0:60] do t ← mkAppM ``HMul.hMul #[t, t]
    let config : Reify.Config := {}
    let r ← withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 1000 * 1000 }) <|
      withCurrHeartbeats <| ((Reify.arithmetic #[x] (← mkAppM ``HDiv.hDiv #[x, t])).run
        { config, budget := .ofBudget config.ring.budget }).run
    match r with
    | .error (.unsupported s reason) =>
      unless s == z && reason == "undeclared real parameter" do
        throwError "unexpected decline: {reason}"
      logInfo "declined"
    | .error _ => throwError "unexpected decline"
    | .ok _ => throwError "a divisor with a free parameter was accepted"

end Hex.RealFormula.DagWalksTests
