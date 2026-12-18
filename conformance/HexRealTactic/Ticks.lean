/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lean
import HexMvGcd.Divide
import HexMvGcd.Instances

open Lean Meta

/-! # Ticked multivariate products and divisions

The monadic twins `MvPoly.mulM`, `MvPoly.divM` and `Mono.prodM`: heartbeats stop the first
two at a poll, and a counter in `StateM Nat` checks where each of the three ticks. -/

namespace Hex.RealTactic.Ticks

abbrev Poly := MvPoly 1 Rat Mono.lex

/-! Heartbeats stop a multivariate product and an exact division at a poll. `wideFactor`
has 2000 terms, so its square takes the dense branch of `MvPoly.mulM`, which polls before
each of the 2000 rows; dividing the square by `wideFactor` polls before each monomial of
the running remainder (`MvPoly.divM`). Under 1000 heartbeats each stops with the heartbeat
error named after the poll. -/

def wideFactor : Poly :=
  MvPoly.ofTerms ((List.range 2000).map fun k => (#v[k], ((k + 1 : Nat) : Rat)))

def productTick : MetaM Unit := Core.checkSystem "product"

/--
info: square: 3999 terms
---
info: (deterministic) timeout at `product`, maximum number of heartbeats (1000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
---
info: (deterministic) timeout at `product`, maximum number of heartbeats (1000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
run_meta do
  let p := wideFactor
  let square := p * p
  logInfo m!"square: {square.termCount} terms"
  for act in [(do let _ ← MvPoly.mulM productTick p p),
      (do let _ ← MvPoly.divM productTick square p)] do
    let init ← IO.getNumHeartbeats
    tryCatchRuntimeEx (do
      withTheReader Core.Context
        (fun c => { c with maxHeartbeats := 1000 * 1000, initHeartbeats := init }) act
      logInfo "completed") fun e => do logInfo e.toMessageData

/-- info: completed: true true -/
#guard_msgs in
run_meta do
  let p := wideFactor
  let square ← MvPoly.mulM productTick p p
  let q ← MvPoly.divM productTick square p
  logInfo m!"completed: {square == p * p} {q == p}"

/-! Tick counts, in `StateM Nat`: one per row of the dense branch, one per batch of 1024
products of the heap branch (and one more when the count is a multiple of 1024), one for a
single-term factor, one per monomial read by the division and one when it finds none left,
and one per multiplication of `Mono.prodM`. -/

def countTicks {α : Type} (act : StateM Nat PUnit → StateM Nat α) : α × Nat :=
  (act (modify (· + 1))).run 0

def denseFactor : Poly :=
  MvPoly.ofTerms ((List.range 40).map fun k => (#v[k], ((k + 1 : Nat) : Rat)))

def sparseFactor : Poly :=
  MvPoly.ofTerms ((List.range 40).map fun k => (#v[100 * k], ((k + 1 : Nat) : Rat)))

def monomialFactor : Poly :=
  MvPoly.ofTerms [(#v[3], 2)]

-- The dense branch: one tick per row of `denseFactor`.
#guard countTicks (fun t => MvPoly.mulM t denseFactor denseFactor) ==
  (denseFactor * denseFactor, 40)

-- The heap branch: 1600 products in two batches.
#guard countTicks (fun t => MvPoly.mulM t denseFactor sparseFactor) ==
  (denseFactor * sparseFactor, 2)

-- A single-term factor: one tick.
#guard countTicks (fun t => MvPoly.mulM t monomialFactor sparseFactor) ==
  (monomialFactor * sparseFactor, 1)

-- The division: one tick per monomial read, 1600 of them, and one at the end.
#guard countTicks (fun t => MvPoly.divM t (denseFactor * sparseFactor) sparseFactor) ==
  (denseFactor, 1601)

-- `2 ^ 5 * 3 ^ 3`: repeated squaring from `1` makes five multiplications for `2 ^ 5` and
-- four for `3 ^ 3`, and two more go into the accumulator.
#guard countTicks (fun t => Mono.prodM t (fun i : Fin 2 => ((i.val + 2 : Nat) : Rat)) #v[5, 3]) ==
  (864, 11)

end Hex.RealTactic.Ticks
