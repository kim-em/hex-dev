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
  let limits : Limits := { route := .f4, work := 1000000, packedBytes := 1000000 }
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

/-- Byte-equal identifiers from independent arenas must not validate a cached
product, even when the base and multiplier retain their exponent meanings. -/
private def arenaChecks (seed : Nat) : Bool := Id.run do
  let context : Context := ⟨field,1,.grevlex⟩
  let a := 1+seed%3
  let first : Computation ReducerCache := do
    let _ ← intern {} #[0]
    let p ← Polynomial.normalize context {} 0 #[⟨#[a],1⟩,⟨#[0],1⟩]
    let multiplier ← intern {} #[a.toUInt64]
    return (← ReducerCache.empty.multiply context {} p multiplier).2
  let (.ok cache, _) := first.run { table := { arity := 1 } } | return false
  for shifted in [false,true] do
    let second : Computation Bool := do
      let _ ← intern {} #[0]
      let exponent := if shifted then 2*a else a
      let p ← Polynomial.normalize context {} 0 #[⟨#[exponent],1⟩,⟨#[0],1⟩]
      let _ ← intern {} #[(3*a).toUInt64]
      let multiplier ← intern {} #[exponent.toUInt64]
      let (actual, _) ← cache.multiply context {} p multiplier
      let expected ← p.multiply context {} multiplier
      return actual.support == expected.support && actual.coefficients == expected.coefficients
    match second.run { table := { arity := 1 } } with
    | (.ok true, _) => pure ()
    | _ => return false
  return true

#guard arenaChecks 0

/-- The base and multiplier have identical meanings in two interned arenas.
Only the last two result IDs are swapped, beyond the first 4096-term chunk. -/
private def longArenaChecks (seed : Nat) : Bool := Id.run do
  let context : Context := ⟨field,1,.grevlex⟩
  let raw := (Array.range 4200).map fun i => RawTerm.mk #[2*(i+1)+seed%2] 1
  let first : Computation (ReducerCache × Polynomial) := do
    let p ← Polynomial.normalize context {} 0 raw
    let multiplier ← intern {} #[1]
    let (product, cache) ← ReducerCache.empty.multiply context {} p multiplier
    return (cache, product)
  let (.ok (cache, previous), _) := first.run { table := { arity := 1 } } | return false
  for native in [true,false] do
    let limits : Limits := { route := .f4, nativeMonomials := native }
    let second : Computation Bool := do
      let p ← Polynomial.normalize context limits 0 raw
      let multiplier ← intern limits #[1]
      for i in [:4200] do
        let position := if i == 4198 then 4199 else if i == 4199 then 4198 else i
        let _ ← intern limits #[(2*(4200-position)+seed%2+1).toUInt64]
      let (actual, _) ← cache.multiply context limits p multiplier
      let expected ← p.multiply context limits multiplier
      return actual.support != previous.support && actual.support == expected.support &&
        actual.coefficients == expected.coefficients
    match second.run { table := { arity := 1 } } with
    | (.ok true, _) => pure ()
    | _ => return false
  return true

#guard longArenaChecks 0

/-- A narrow cache keeps 65536 entries and a wide one, the cache of a pair
priority spanning several batches, 131072. -/
private def capacityChecks (seed : Nat) (wide : Bool) : Bool := Id.run do
  let capacity := if wide then 131072 else 65536
  let context : Context := ⟨field,1,.grevlex⟩
  let limits : Limits := { route := .f4, monomials := 2097152, work := 10000000000 }
  let action : Computation Bool := do
    let p ← Polynomial.normalize context limits 0 #[⟨#[1],1⟩,⟨#[0],(1+seed%3).toUInt64⟩]
    let mut cache := ReducerCache.empty.enter false wide
    if cache.capacity != capacity then return false
    for exponent in [1:capacity+1] do
      let multiplier ← intern limits #[exponent.toUInt64]
      cache := (← cache.multiply context limits p multiplier).2
    if cache.capacity != capacity then return false
    let last ← intern limits #[capacity.toUInt64]
    let before := (← get).statistics.allocatedBytes
    let _ ← cache.multiply context limits p last
    if (← get).statistics.allocatedBytes != before then return false
    let changed ← Polynomial.normalize context limits 0 #[⟨#[1],1⟩,⟨#[0],(4+seed%3).toUInt64⟩]
    let first ← intern limits #[1]
    let before := (← get).statistics.allocatedBytes
    let (actual, replaced) ← cache.multiply context limits changed first
    if (← get).statistics.allocatedBytes != before + 16 then return false
    let (hit, _) ← replaced.multiply context limits changed first
    if (← get).statistics.allocatedBytes != before + 16 || actual.support != hit.support ||
        actual.coefficients != hit.coefficients then return false
    let outside ← intern limits #[(capacity+1).toUInt64]
    let before := (← get).statistics.allocatedBytes
    let (_, full) ← replaced.multiply context limits changed outside
    if (← get).statistics.allocatedBytes != before + 8 then return false
    let _ ← full.multiply context limits changed outside
    return (← get).statistics.allocatedBytes == before + 16
  match action.run { table := { arity := 1 } } with
  | (.ok value, _) => return value
  | _ => return false

#guard capacityChecks 0 false
#guard capacityChecks 0 true

/-- A hit is free. Entering a one-batch priority keeps a narrow cache; a
several-batch priority, and the first priority after it, start from an empty
cache, so the product is recomputed and recorded again. -/
private def generationChecks (seed : Nat) : Bool := Id.run do
  let context : Context := ⟨field,1,.grevlex⟩
  let action : Computation Bool := do
    let p ← Polynomial.normalize context {} 0 #[⟨#[1],1⟩,⟨#[0],(1+seed%3).toUInt64⟩]
    let m ← intern {} #[2]
    let before := (← get).statistics.allocatedBytes
    let (first, cache) ← ReducerCache.empty.multiply context {} p m
    let miss := (← get).statistics.allocatedBytes - before
    let check (cache : ReducerCache) (charge : Nat) : Computation (Bool × ReducerCache) := do
      let before := (← get).statistics.allocatedBytes
      let (q, cache) ← cache.multiply context {} p m
      return (q.support == first.support && q.coefficients == first.coefficients &&
        (← get).statistics.allocatedBytes == before + charge, cache)
    let (current, cache) ← check cache 0
    let (kept, cache) ← check (cache.enter false false) 0
    let (split, cache) ← check (cache.enter true false) 0
    let (widened, cache) ← check (cache.enter true true) miss
    let wide := cache.capacity == 131072
    let (same, cache) ← check (cache.enter true true) 0
    let (last, cache) ← check (cache.enter true false) 0
    let (narrowed, cache) ← check (cache.enter false false) miss
    let narrow := cache.capacity == 65536
    let (fresh, cache) ← check (cache.enter false true) miss
    let (unchanged, _) ← check (cache.enter false false) miss
    return miss > 8 && current && kept && split && widened && wide && same && last && narrowed &&
      narrow && fresh && unchanged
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
def runtimeChecks (seed : Nat) : Bool := cacheChecks seed && longChecks seed && contextChecks seed && arenaChecks seed && longArenaChecks seed && capacityChecks seed false &&
  generationChecks seed

end Hex.Groebner.ReducerCacheConformance
