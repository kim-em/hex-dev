/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic
public meta import Lean.Elab.Command
public meta import Lean.Elab.Term

/-! Goals with hundreds of real binders. The reifier, the methods and their proof assembly
build terms whose depth is the number of binders, so each stage must be flat in that depth:
an attempt proves its goal, refutes it, declines with its own message, or stops at
`maxHeartbeats`, and never stops at `maxRecDepth`.

`wide% n` is `∀ x₀ … xₙ₋₁ : ℝ, x₀ > 0 ∧ … ∧ xₙ₋₁ > 0`, which is false; `last% n` is
`∀ x₀ … xₙ₋₁ : ℝ, xₙ₋₁ * xₙ₋₁ + 1 > 0`, which is true and has one atom under all `n`
binders. `outcome% tac goal` elaborates `example : goal := by tac` and reports how it ended:
`proved`, `heartbeats`, `recursion depth`, or the first line of the method's error, without the
values of a counterexample. -/

namespace Hex.RealTactic.Wide

open Lean Meta Elab

-- A failed attempt leaves the goal unchanged, which the linter would report after the command.
set_option linter.unusedTactic false

meta def binders (n : Nat) (body : Array Expr → MetaM Expr) : MetaM Expr := do
  let real := mkConst ``Real
  let decls := (Array.range n).map fun i => (Name.mkSimple s!"x{i}", fun _ => pure real)
  withLocalDeclsD decls fun xs => do mkForallFVars xs (← body xs)

meta def realLit (k : Nat) : MetaM Expr :=
  mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit k, none]

local elab "wide% " n:num : term => do
  let n := n.getNat
  binders n fun xs => do
    let zero ← realLit 0
    let mut c ← mkAppM ``GT.gt #[xs[n - 1]!, zero]
    for i in [0:n - 1] do
      c ← mkAppM ``And #[← mkAppM ``GT.gt #[xs[n - 2 - i]!, zero], c]
    return c

local elab "last% " n:num : term => do
  let n := n.getNat
  binders n fun xs => do
    let x := xs[n - 1]!
    mkAppM ``GT.gt #[← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[x, x], ← realLit 1],
      ← realLit 0]

meta def classify (text : String) : String :=
  let has (s : String) := (text.splitOn s).length > 1
  if has "maximum recursion depth" then "recursion depth"
  else if has "(kernel) deep recursion" then "kernel deep recursion"
  else if has "heartbeats" then "heartbeats"
  else ((text.splitOn "\n").headD "").splitOn ": x0 = " |>.headD ""

local elab "outcome% " tac:tactic " on " goal:term : command => do
  let saved := (← get).messages
  modify fun s => { s with messages := {} }
  Command.elabCommand (← `(command| example : $goal := by $tac:tactic))
  let mut verdict := "proved"
  for m in (← get).messages.toList do
    if m.severity == .error then
      verdict := classify (← m.data.toString)
      break
  modify fun s => { s with messages := saved }
  logInfo m!"{verdict}"

/-! The false goal. -/

/-- info: cad: the goal is false -/
#guard_msgs in outcome% cad on wide% 128
/-- info: cad: the goal is false -/
#guard_msgs in outcome% cad on wide% 256

/-- info: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only) -/
#guard_msgs in outcome% virtual_subst on wide% 128
/-- info: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only) -/
#guard_msgs in outcome% virtual_subst on wide% 256

/-- info: nra: the goal is false; the search found a counterexample -/
#guard_msgs in outcome% nra on wide% 128

/-! The true goal with one atom under all the binders. `nra` introduces the binders as the
parameters of its reification, so it also covers the valuation of 256 parameters and the
match of the proof with the goal over them. -/

/-- info: proved -/
#guard_msgs in outcome% virtual_subst on last% 128
/-- info: proved -/
#guard_msgs in outcome% virtual_subst on last% 256
/-- info: proved -/
#guard_msgs in outcome% virtual_subst on last% 512

/-- info: proved -/
#guard_msgs in outcome% nra on last% 256

end Hex.RealTactic.Wide
