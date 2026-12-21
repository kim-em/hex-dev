/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexGroebner
import HexGroebner.F4Fixtures
open Hex.Groebner
open Hex.Groebner.Computation
namespace Hex.Groebner.ReducerCacheConformance

private def field : PrimeField := ⟨7,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩
private def context : Context := ⟨field,2,.grevlex⟩
private def generators : Array RawPolynomial := #[#[⟨#[2,0],1⟩,⟨#[0,1],6⟩],#[⟨#[1,1],1⟩,⟨#[0,0],6⟩]]

def budgetChecks : Bool := Id.run do
  for work in [0,1,2,5,20,50,100,500,2000,10000,100000] do
    for bytes in [0,1,8,24,100,1000,10000,100000] do
      let limits : Limits := { route := .f4, work,packedBytes:=bytes }
      match computeWith context limits generators with
      | .candidate actual stats =>
        if stats.work > work || stats.allocatedBytes > bytes then return false
        let .candidate expected _ := computeWith context { route := .f4 } generators | return false
        if actual.polynomials != expected.polynomials then return false
      | .exhausted _ state =>
        let stats := state.workspace.statistics
        if stats.work > work || stats.allocatedBytes > bytes then return false
      | _ => return false
  return true
#guard budgetChecks

private def cacheChecks (seed : Nat) : Bool := Id.run do
  let limits : Limits := { route := .f4, work:=1000000,packedBytes:=1000000 }
  let action : Computation Bool := do
    let g ← Polynomial.normalize context limits 0 #[⟨#[1,0],1⟩,⟨#[0,0],1⟩]
    let h ← Polynomial.normalize context limits 0 #[⟨#[1,0],1⟩,⟨#[0,1],1⟩]
    let k ← Polynomial.normalize context limits 0 #[⟨#[1,0],1⟩,⟨#[0,0],(2+seed%5).toUInt64⟩]
    let target ← Polynomial.normalize context limits 0 #[⟨#[3+seed%2,0],1⟩]
    let basis : Array BasisElement := #[⟨g,1⟩]
    let targets : Array BasisElement := #[⟨target,3⟩]
    let index ← ReducerIndex.build context limits basis
    let first ← SymbolicMatrix.prepareWith context limits index basis targets
    let before := (← get).statistics
    let second ← SymbolicMatrix.prepareWith context limits index basis targets first.cache
    let after := (← get).statistics
    if first.reducers.size != second.reducers.size then return false
    for (a,b) in first.reducers.zip second.reducers do
      if a.polynomial.support != b.polynomial.support || a.polynomial.coefficients != b.polynomial.coefficients then return false
    -- Cache hits also reuse the workspace bitmap without a new payload charge.
    if after.allocatedBytes != before.allocatedBytes then return false
    -- Re-encoding the exponent arena must preserve cached polynomial IDs.
    let _ ← intern limits #[65536,0]
    if (← get).table.width != .u32 then return false
    let widened ← SymbolicMatrix.prepareWith context limits index basis targets second.cache
    if widened.reducers.size != first.reducers.size then return false
    for (a,b) in first.reducers.zip widened.reducers do
      if a.polynomial.support != b.polynomial.support || a.polynomial.coefficients != b.polynomial.coefficients then return false
    for polynomial in [h,k] do
      let changed : Array BasisElement := #[⟨polynomial,1⟩]
      let index ← ReducerIndex.build context limits changed
      let reused ← SymbolicMatrix.prepareWith context limits index changed targets second.cache
      let fresh ← SymbolicMatrix.prepareWith context limits index changed targets
      if reused.reducers.size != fresh.reducers.size then return false
      for (a,b) in reused.reducers.zip fresh.reducers do
        if a.polynomial.support != b.polynomial.support || a.polynomial.coefficients != b.polynomial.coefficients then return false
    return true
  let workspace : Workspace := {table:={arity:=context.variables}}
  match action.run workspace with
  | (.ok result,_) => return result
  | _ => return false

#guard cacheChecks 0

private def copy (bytes : ByteArray) : ByteArray := Id.run do
  let mut result := ByteArray.emptyWithCapacity bytes.size
  for i in [:bytes.size] do result := result.push bytes[i]!
  return result

private def longChecks (seed : Nat) : Bool := Id.run do
  let context : Context := ⟨field,1,.grevlex⟩
  let limits : Limits := { route := .f4, work := 1000000, packedBytes := 4000000 }
  let action : Computation Bool := do
    let p ← Polynomial.normalize context limits 0
      ((Array.range 4200).map fun i => RawTerm.mk #[2*i] 1)
    let multiplier ← intern limits #[1]
    let (first, cache) ← ReducerCache.empty.multiply context limits p multiplier
    let cloned : Polynomial := { support := copy p.support, coefficients := copy p.coefficients }
    let before := (← get).statistics.allocatedBytes
    let (hit, _) ← cache.multiply context limits cloned multiplier
    if (← get).statistics.allocatedBytes != before then return false
    if hit.support != first.support || hit.coefficients != first.coefficients then return false
    let replacement ← intern limits #[5399]
    let changedSupport := { cloned with
      support := Packed.set .u32 (copy cloned.support) 1500 replacement.toUInt64 }
    let (supportResult, _) ← cache.multiply context limits changedSupport multiplier
    let supportExpected ← changedSupport.multiply context limits multiplier
    if supportResult.support != supportExpected.support || supportResult.coefficients != supportExpected.coefficients then
      return false
    let changedTail := { cloned with support := Packed.set .u32 (copy cloned.support) 4199 multiplier.toUInt64 }
    let (tailResult, _) ← cache.multiply context limits changedTail multiplier
    let tailExpected ← changedTail.multiply context limits multiplier
    if tailResult.support != tailExpected.support || tailResult.coefficients != tailExpected.coefficients then return false
    for offset in [4096,4150,4199] do
      let changed := { cloned with coefficients := cloned.coefficients.set! offset (2 + seed%5).toUInt8 }
      let (actual, _) ← cache.multiply context limits changed multiplier
      let expected ← changed.multiply context limits multiplier
      if actual.support != expected.support || actual.coefficients != expected.coefficients then return false
    return true
  match action.run { table := { arity := 1 } } with
  | (.ok value, _) => return value
  | _ => return false

#guard longChecks 0

private def contextChecks (seed : Nat) : Bool := Id.run do
  let other : PrimeField := ⟨5,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩
  let action : Computation Bool := do
    let p ← Polynomial.normalize context {} 0 #[⟨#[1,0],1⟩,⟨#[0,0],(1+seed%3).toUInt64⟩]
    let multiplier ← intern {} #[1,0]
    let (_, cache) ← ReducerCache.empty.multiply context {} p multiplier
    for changed in [{ context with order := .lex }, { context with field := other }] do
      let before := (← get).statistics.allocatedBytes
      let (actual, _) ← cache.multiply changed {} p multiplier
      if (← get).statistics.allocatedBytes == before then return false
      let expected ← p.multiply changed {} multiplier
      if actual.support != expected.support || actual.coefficients != expected.coefficients then return false
    return true
  match action.run { table := { arity := context.variables } } with
  | (.ok value, _) => return value
  | _ => return false

#guard contextChecks 0

/-- Every reducer cache committed by plain F4 is consistent with its own arena,
at every checkpoint, with small batches so that priorities span several
batches. The largest such cache is nonempty, and it is not consistent with an
independent arena that interned the same monomials in another order. -/
private def driverChecks (seed : Nat) : Bool := Id.run do
  let field : PrimeField := ⟨65537,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩
  let context : Context := ⟨field,4,.grevlex⟩
  let mut generators : Array RawPolynomial := #[]
  for degree in [1:4] do
    let mut polynomial := #[]
    for start in [:4] do
      let mut exponents := Array.replicate 4 0
      for step in [:degree] do
        exponents := exponents.modify ((start+step)%4) (·+1)
      polynomial := polynomial.push ⟨exponents,1⟩
    generators := generators.push polynomial
  generators := generators.push #[⟨Array.replicate 4 1,1⟩,
    ⟨Array.replicate 4 0,(65537 - (seed%65536 + 1)).toUInt64⟩]
  for batchSize in [2, 1024] do
    let limits : Limits := { route := .f4, batchSize }
    let action : Computation (Option ReducerCache) := do
      let mut checkpoint : F4.Checkpoint := {}
      let mut kept := ReducerCache.empty
      for _ in [:10000] do
        if checkpoint.phase == .complete then break
        checkpoint ← F4.step context limits generators checkpoint
        let table := (← get).table
        if !(checkpoint.cache.consistent table && checkpoint.cache.consistent table false) then
          return none
        if checkpoint.cache.size > kept.size then kept := checkpoint.cache
      return if checkpoint.phase == .complete && kept.size > 0 then some kept else none
    let .ok (some cache) := (action.run { table := { arity := 4 } }).1 | return false
    -- Every monomial of degree at most 10, interned from the highest degree down.
    let foreign : Computation Bool := do
      for e in [:11] do
        let degree := 10 - e
        for a in [:degree+1] do
          for b in [:degree+1-a] do
            for c in [:degree+1-a-b] do
              let _ ← intern {} #[a.toUInt64, b.toUInt64, c.toUInt64, (degree-a-b-c).toUInt64]
      return !cache.consistent (← get).table
    let (.ok true, _) := foreign.run { table := { arity := 4 } } | return false
  return true

#guard driverChecks 0

/-- With a budget of two products per generation, a third product ages the
young generation into the old one when its hits returned at least a sixteenth
of its payload, and otherwise drops both generations. A young hit is free; an old hit returns the
stored product and also enters it in the young generation for its eight key
bytes, or leaves the cache unchanged when those do not fit. A product dropped
with the previous old generation is recomputed and recorded again. Every product
equals the uncached one. -/
private def generationChecks (seed : Nat) : Bool := Id.run do
  let context : Context := ⟨field,1,.grevlex⟩
  let action : Computation Bool := do
    let p ← Polynomial.normalize context {} 0 #[⟨#[1],1⟩,⟨#[0],(1+seed%3).toUInt64⟩]
    let ms ← [2,3,4,5].mapM fun e => intern {} #[e]
    let some m1 := ms[0]? | return false
    let some m2 := ms[1]? | return false
    let some m3 := ms[2]? | return false
    let some m4 := ms[3]? | return false
    let probe ← p.multiply context {} m1
    let check (limits : Limits) (cache : ReducerCache) (m : Nat) (charge : Nat → Bool) :
        Computation (Bool × ReducerCache) := do
      let before := (← get).statistics.allocatedBytes
      let (q, cache) ← cache.multiply context limits p m
      let charged := (← get).statistics.allocatedBytes - before
      let expected ← p.multiply context {} m
      return (q.support == expected.support && q.coefficients == expected.coefficients &&
        charge charged && cache.consistent (← get).table, cache)
    let cache := ReducerCache.ofBudget (2 * (probe.support.size + probe.coefficients.size))
    let (a, cache) ← check {} cache m1 (· > 8)
    let (b, cache) ← check {} cache m2 (· > 8)
    let two := cache.size == 2 && cache.young == 2
    let (unused, idle) ← check {} cache m3 (· > 8)
    let cleared := idle.size == 1 && idle.young == 1
    let (again, idle) ← check {} idle m1 (· > 8)
    let recomputed := idle.size == 2 && idle.young == 2
    let (b', cache) ← check {} cache m1 (· == 0)
    let (c, cache) ← check {} cache m3 (· > 8)
    let aged := cache.size == 3 && cache.young == 1
    let (d, cache) ← check {} cache m1 (· == 8)
    let moved := cache.size == 4 && cache.young == 2
    let (e, cache) ← check {} cache m1 (· == 0)
    let state ← get
    let tight : Limits := { packedBytes := state.statistics.allocatedBytes + state.table.bytes + 7 }
    let (f, kept) ← check tight cache m2 (· == 0)
    let unchanged := kept.size == 4 && kept.young == 2
    let (g, cache) ← check {} cache m4 (· > 8)
    let dropped := cache.size == 3 && cache.young == 1
    let (h, cache) ← check {} cache m2 (· > 8)
    let (k, _) ← check {} cache m4 (· == 0)
    return a && b && two && unused && cleared && again && recomputed && b' && c && aged && d && moved && e && f && unchanged && g && dropped && h && k
  match action.run { table := { arity := 1 } } with
  | (.ok value, _) => return value
  | _ => return false

#guard generationChecks 0

/-- Symbolic preprocessing keeps a recorded reducer choice while it is a nonzero
basis divisor and otherwise asks the index, and records every reducer it uses. -/
private def choiceChecks : Bool := Id.run do
  let limits : Limits := { route := .f4, work:=1000000,packedBytes:=1000000 }
  let action : Computation Bool := do
    let g ← Polynomial.normalize context limits 0 #[⟨#[1,0],1⟩]
    let h ← Polynomial.normalize context limits 0 #[⟨#[1,1],1⟩,⟨#[0,0],1⟩]
    let k ← Polynomial.normalize context limits 0 #[⟨#[0,2],1⟩]
    let target ← Polynomial.normalize context limits 0 #[⟨#[2,1],1⟩]
    let basis : Array BasisElement := #[⟨g,1⟩,⟨h,2⟩,⟨k,2⟩]
    let targets : Array BasisElement := #[⟨target,3⟩]
    let index ← ReducerIndex.build context limits basis
    let m := target.monomial 0
    let source (choices : Std.HashMap Nat Nat) : Computation (Option Nat) := do
      let M ← SymbolicMatrix.prepareWith context limits index basis targets .empty #[] choices
      return (M.reducers.find? (·.polynomial.monomial 0 == m)).map (·.basis)
    let fresh ← source {}
    let chosen ← source (({} : Std.HashMap Nat Nat).insert m 1)
    let outside ← source (({} : Std.HashMap Nat Nat).insert m 7)
    let other ← source (({} : Std.HashMap Nat Nat).insert m 2)
    let M ← SymbolicMatrix.prepareWith context limits index basis targets .empty #[] {} true
    let recorded := M.reducers.all fun r => M.choices[r.polynomial.monomial 0]? == some r.basis
    return fresh == some 0 && chosen == some 1 && outside == some 0 && other == some 0 && recorded
  match action.run { table := { arity := 2 } } with
  | (.ok value, _) => return value
  | _ => return false

#guard choiceChecks

/-- Compare every candidate field, accounting for the explicitly different
native-provider choices of the two computations. -/
def sameCandidate (actual expected : Candidate) : Bool :=
  decide (actual.context = expected.context) &&
  actual.polynomials == expected.polynomials &&
  actual.randomState == expected.randomState && actual.batchSize == expected.batchSize &&
  actual.nativeRows && actual.nativeMonomials && !expected.nativeRows && !expected.nativeMonomials &&
  actual.gebauerMoller == expected.gebauerMoller &&
  actual.batchInterreduce == expected.batchInterreduce && actual.scheduling == expected.scheduling

/-- Full F4 execution, called between native-counter observations by the harness. -/
def f4Checks (seed : Nat) : Bool := Id.run do
  let field : PrimeField := ⟨65537,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩
  let context : Context := ⟨field,5,.grevlex⟩
  let mut generators : Array RawPolynomial := #[]
  for degree in [1:5] do
    let mut polynomial := #[]
    for start in [:5] do
      let mut exponents := Array.replicate 5 0
      for step in [:degree] do
        exponents := exponents.modify ((start+step)%5) (·+1)
      polynomial := polynomial.push ⟨exponents,1⟩
    generators := generators.push polynomial
  generators := generators.push #[⟨Array.replicate 5 1,1⟩,
    ⟨Array.replicate 5 0,(65537 - (seed%65536 + 1)).toUInt64⟩]
  let .candidate actual statistics := computeWith context { route := .f4 } generators | return false
  let .candidate expected reference := computeWith context
    { route := .f4, nativeRows := false,nativeMonomials := false } generators | return false
  return !actual.polynomials.isEmpty && statistics.matrixCalls > 1 &&
    sameCandidate actual expected && statistics == reference

/-- Multi-chunk hits, coefficient-only changes, context changes and widening. -/
def runtimeChecks (seed : Nat) : Bool := cacheChecks seed && longChecks seed && contextChecks seed && driverChecks seed &&
  generationChecks seed

end Hex.Groebner.ReducerCacheConformance
