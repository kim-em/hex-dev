/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Preprocess
import all HexGroebner.Symbolic

@[expose] public section

/-! The closure loop of symbolic preprocessing, split off its fuel check.

`Fuel.close` is `SymbolicMatrix.prepareWith` up to its fuel check: it seeds
the support queue with the initial reducers and targets, then runs the closure
loop for `limits.monomials` iterations and returns the cache (which remembers
each monomial's reducer), the cursor and the reducers. `prepareWith_eq` states that `prepareWith` is `close` followed by
the check `cursor < queue.size`, which throws `.exhausted .monomials`, the
column sort and the recorded reducer choices. -/

namespace HexGroebnerTheory.Refines.Settle.Fuel
open Hex.Groebner Computation

/-- `SymbolicMatrix.prepareWith` up to its fuel check. -/
def close (context : Context) (limits : Limits) (index : ReducerIndex)
    (basis : Array BasisElement) (targets : Array BasisElement)
    (cache : ReducerCache) (initial : Array SymbolicReducer) (choices : Std.HashMap Nat Nat) :
    Hex.Groebner.Computation (ReducerCache × Nat × Array SymbolicReducer) := do
  let mut cache := cache
  resetSupport limits
  let mut closed : Std.HashSet Nat := {}
  let seeded := !initial.isEmpty
  for reducer in initial do
    let p := reducer.polynomial
    if p.size == 0 || closed.contains (p.monomial 0) then throw (.matrix .dimensions)
    closed := closed.insert (p.monomial 0)
    spend limits (p.size + 1)
    queueSupport limits p.support
  for target in targets do
    let p := target.polynomial
    spend limits p.size
    queueSupport limits p.support
  let mut cursor := 0
  let mut reducers := initial
  for _ in [:limits.monomials] do
    if cursor ≥ (← get).support.queue.size then break
    let monomial := (← get).support.queue[cursor]!
    cursor := cursor + 1
    if seeded && closed.contains monomial then continue
    if let some reducer ← index.choose context limits basis choices monomial (cache.hint monomial) (cache.stamp monomial) then
      let g := basis[reducer]!.polynomial
      let multiplier ← combine limits .quotient monomial (g.monomial 0)
      let (p, nextCache) ← (cache.remember monomial (reducer + 1) index.newest).multiply context limits g multiplier
      cache := nextCache
      reducers := reducers.push ⟨reducer, multiplier, p,
        basis[reducer]!.sugar + (← get).table.degree multiplier⟩
      spend limits p.size
      queueSupport limits p.support
    else cache := cache.remember monomial 0 0
  return (cache, cursor, reducers)

/-- `SymbolicMatrix.prepareWith` is `close`, then the fuel check, then the
column sort. -/
theorem prepareWith_eq (context : Context) (limits : Limits) (index : ReducerIndex)
    (basis targets : Array BasisElement) (cache : ReducerCache)
    (initial : Array SymbolicReducer) (choices : Std.HashMap Nat Nat) (record : Bool) :
    SymbolicMatrix.prepareWith context limits index basis targets cache initial choices record = (do
      let (cache, cursor, reducers) ← close context limits index basis targets cache initial choices
      if cursor < (← get).support.queue.size then throw (.exhausted .monomials)
      let columns ← sortSupport context limits
      spend limits (if record then choices.size + reducers.size else 0)
      return ⟨columns, reducers, targets, cache, if record then
        reducers.foldl (fun m r => m.insert (r.polynomial.monomial 0) r.basis) choices else {}⟩ :
        Hex.Groebner.Computation SymbolicMatrix) := by
  unfold SymbolicMatrix.prepareWith close
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rfl

end HexGroebnerTheory.Refines.Settle.Fuel
