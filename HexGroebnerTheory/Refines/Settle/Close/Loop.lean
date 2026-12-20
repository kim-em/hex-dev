/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Fuel
import all HexGroebner.Symbolic

@[expose] public section

/-! Symbolic preprocessing split into its phases.

`Close.prepareWith_eq`: `SymbolicMatrix.prepareWith` is the seeding phase
`Close.seedQueue` (reset the support scratch, queue the supports of the initial
reducers, collecting their leading identifiers, and of the targets), the
closure loop `for _ in [:limits.monomials]` with body `Close.body`, the fuel
check, the column sort and the recorded reducer choices. `Close.Input` collects the hypotheses of
`Preprocess.prepareWith_spec` at the starting workspace, together with
pairwise distinct leading identifiers of the initial reducers, which the
seeding phase checks. -/

namespace HexGroebnerTheory.Refines.Settle.Close
open Hex.Groebner Computation Preprocess

/-- The hypotheses of `Preprocess.prepareWith_spec` at `s`, with pairwise
distinct leading identifiers of the initial reducers. The arena `T₀` of the
reducer index may depend on `s`. -/
structure Input (context : Context) (index : ReducerIndex)
    (basis targets : Array BasisElement) (cache : ReducerCache) (initial : Array SymbolicReducer)
    (s : Workspace) : Prop where
  table : TableValid s.table context.variables
  support : Support.SupportValid s.support
  cached : Cache.Valid s.table context.variables cache
  base : ∃ T₀, Coherent T₀ context.variables ∧ Extends T₀ s.table ∧
    Index.Indexes index T₀ context.variables basis ∧ ∀ g ∈ basis, Canonical context T₀ g.polynomial
  multiples : ∀ r ∈ initial, RowMultiple s.table context.variables basis r
  target : ∀ t ∈ targets, Canonical context s.table t.polynomial
  distinct : (initial.toList.map lead).Nodup

/-- The state of the closure loop: the reducer cache, the cursor and the
reducers. -/
abbrev State := ReducerCache × Nat × Array SymbolicReducer

/-- Queue the support of an initial reducer, rejecting a zero or repeated
leading identifier, and record its leading identifier. -/
def seedStep (limits : Limits) (reducer : SymbolicReducer) (closed : Std.HashSet Nat) :
    Hex.Groebner.Computation (ForInStep (Std.HashSet Nat)) := do
  let p := reducer.polynomial
  if p.size == 0 || closed.contains (p.monomial 0) then throw (.matrix .dimensions)
  spend limits (p.size + 1)
  queueSupport limits p.support
  return .yield (closed.insert (p.monomial 0))

/-- Queue the support of a target. -/
def targetStep (limits : Limits) (target : BasisElement) (_ : PUnit) :
    Hex.Groebner.Computation (ForInStep PUnit) := do
  spend limits target.polynomial.size
  queueSupport limits target.polynomial.support
  return .yield ⟨⟩

/-- The seeding phase of symbolic preprocessing; returns the set of initial
leading identifiers. -/
def seedQueue (limits : Limits) (initial : Array SymbolicReducer) (targets : Array BasisElement) :
    Hex.Groebner.Computation (Std.HashSet Nat) := do
  resetSupport limits
  let closed ← forIn initial ∅ (seedStep limits)
  forIn targets PUnit.unit (targetStep limits)
  return closed

/-- One iteration of the closure loop: stop at the end of the queue; skip an
initial leading identifier; otherwise queue the support of the reducer of the
monomial at the cursor, if there is one, remembering it in the cache. -/
def body (context : Context) (limits : Limits) (index : ReducerIndex) (basis : Array BasisElement)
    (choices : Std.HashMap Nat Nat) (seeded : Bool) (closed : Std.HashSet Nat) (_ : Nat) (st : State) :
    Hex.Groebner.Computation (ForInStep State) := do
  if st.2.1 ≥ (← get).support.queue.size then return .done (st.1, st.2.1, st.2.2)
  let monomial := (← get).support.queue[st.2.1]!
  if seeded && closed.contains monomial then return .yield (st.1, st.2.1 + 1, st.2.2)
  match ← index.choose context limits basis choices monomial (st.1.hint monomial) (st.1.stamp monomial) with
  | some reducer =>
    let g := basis[reducer]!.polynomial
    let multiplier ← combine limits .quotient monomial (g.monomial 0)
    let (p, nextCache) ← (st.1.remember monomial (reducer + 1) index.newest).multiply context limits g multiplier
    let sugar := basis[reducer]!.sugar + (← get).table.degree multiplier
    spend limits p.size
    queueSupport limits p.support
    return .yield (nextCache, st.2.1 + 1, st.2.2.push ⟨reducer, multiplier, p, sugar⟩)
  | _ => return .yield (st.1.remember monomial 0 0, st.2.1 + 1, st.2.2)

/-- `SymbolicMatrix.prepareWith` is seeding, the closure loop, the fuel check
and the column sort. -/
theorem prepareWith_eq (context : Context) (limits : Limits) (index : ReducerIndex)
    (basis targets : Array BasisElement) (cache : ReducerCache)
    (initial : Array SymbolicReducer) (choices : Std.HashMap Nat Nat) (record : Bool) :
    SymbolicMatrix.prepareWith context limits index basis targets cache initial choices record = (do
      let closed ← seedQueue limits initial targets
      let st ← forIn [:limits.monomials] ((cache, 0, initial) : State)
        (body context limits index basis choices (!initial.isEmpty) closed)
      if st.2.1 < (← get).support.queue.size then throw (.exhausted .monomials)
      let columns ← sortSupport context limits
      spend limits (if record then choices.size + st.2.2.size else 0)
      return ⟨columns, st.2.2, targets, st.1, if record then
        st.2.2.foldl (fun m r => m.insert (r.polynomial.monomial 0) r.basis) choices else {}⟩ :
        Hex.Groebner.Computation SymbolicMatrix) := by
  unfold SymbolicMatrix.prepareWith seedQueue body seedStep targetStep
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rfl

end HexGroebnerTheory.Refines.Settle.Close
