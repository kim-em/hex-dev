/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexGroebner
open Hex.Groebner
open Hex.Groebner.Computation
namespace Hex.Groebner.CloseConformance

private def field : PrimeField := ⟨7,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩

private def sameRows (a b : Array SymbolicReducer) : Bool :=
  a.size == b.size && (a.zip b).all fun (x,y) =>
    x.basis == y.basis && x.multiplier == y.multiplier && x.sugar == y.sugar &&
      x.polynomial.support == y.polynomial.support &&
      x.polynomial.coefficients == y.polynomial.coefficients

private def sameTable (a b : MonomialTable) : Bool :=
  a.arity == b.arity && a.width == b.width && a.exponents == b.exponents &&
    a.metadata == b.metadata && a.count == b.count && a.workspace == b.workspace &&
    a.index.slots == b.index.slots &&
    a.hashBits == b.hashBits && a.work == b.work

private def same (a b : SymbolicMatrix.Attempt) : Bool :=
  a.steps == b.steps && a.closure.2.1 == b.closure.2.1 && sameRows a.closure.2.2 b.closure.2.2 &&
    a.closure.1.size == b.closure.1.size && a.closure.1.young == b.closure.1.young &&
    a.closure.1.leads == b.closure.1.leads &&
    sameTable a.workspace.table b.workspace.table &&
    a.workspace.statistics == b.workspace.statistics &&
    a.workspace.support.bits == b.workspace.support.bits &&
    a.workspace.support.queue == b.workspace.support.queue

/-- A seeded closure state: a small basis, its index, the initial reducers and
target supports queued as `prepareWith` queues them. -/
private def setup (context : Context) (limits : Limits) (seed : Nat) (seeded : Bool) :
    Computation (ReducerIndex × Array BasisElement × Array SymbolicReducer × Std.HashSet Nat) := do
  let v := context.variables
  let mono := fun (e : List Nat) => (List.range v).toArray.map fun i => e.getD i 0
  let g₁ ← Polynomial.normalize context limits 0 #[⟨mono [2,0,0],1⟩,⟨mono [0,1,0],(1+seed%5).toUInt64⟩,⟨mono [0,0,1],1⟩]
  let g₂ ← Polynomial.normalize context limits 0 #[⟨mono [1,1,0],1⟩,⟨mono [0,0,0],6⟩]
  let g₃ ← Polynomial.normalize context limits 0 #[⟨mono [0,2,1],1⟩,⟨mono [1,0,0],3⟩,⟨mono [0,0,1],2⟩]
  let basis : Array BasisElement := #[⟨g₁,2⟩,⟨g₂,2⟩,⟨g₃,3⟩]
  let index ← ReducerIndex.build context limits basis
  let t₁ ← Polynomial.normalize context limits 0 #[⟨mono [4+seed%3,1,0],1⟩,⟨mono [1,3,1],2⟩,⟨mono [0,2,3],1⟩]
  let t₂ ← Polynomial.normalize context limits 0 #[⟨mono [3,2,2],1⟩,⟨mono [2,0,0],5⟩]
  resetSupport limits
  let mut closed : Std.HashSet Nat := {}
  let mut initial : Array SymbolicReducer := #[]
  if seeded then
    let q ← intern limits ((mono [2,1,0]).map (·.toUInt64))
    let p ← g₁.multiply context limits q
    initial := #[⟨0,q,p,2⟩]
    closed := closed.insert (p.monomial 0)
    queueSupport limits p.support
  for t in [t₁,t₂] do queueSupport limits t.support
  return (index,basis,initial,closed)

private def compare (context : Context) (limits : Limits) (seed : Nat) (seeded : Bool)
    (choices : Std.HashMap Nat Nat) : Option Bool :=
  let action := setup context { limits with work := 1000000000, packedBytes := 1000000000 } seed seeded
  match action.run { table := { arity := context.variables } } with
  | (.ok (index,basis,initial,closed),ws) => Id.run do
    let mut pruned := false
    for fuel in [0,1,2,3,1000] do
      let st : SymbolicMatrix.Closure := (.empty,0,initial)
      let actual := SymbolicMatrix.attempt context limits index basis choices seeded closed fuel st ws
      let expected := SymbolicMatrix.attemptPortable context limits index basis choices seeded closed fuel st ws
      if !same actual expected then return none
      -- Continue natively from the returned state, as `closeFast` does.
      if actual.steps != 0 then
        let again := SymbolicMatrix.attempt context limits index basis choices seeded closed fuel
          actual.closure actual.workspace
        let model := SymbolicMatrix.attemptPortable context limits index basis choices seeded closed fuel
          expected.closure expected.workspace
        if !same again model then return none
        -- Restart over the returned table, whose identifiers the cached products
        -- use, with the remembered reducers as seeds, and with arbitrary ones.
        let warm := SymbolicMatrix.attempt context limits index basis choices seeded closed fuel
          (actual.closure.1,0,initial) actual.workspace
        let cold := SymbolicMatrix.attemptPortable context limits index basis choices seeded closed fuel
          (expected.closure.1,0,initial) expected.workspace
        if !same warm cold then return none
        -- The same restart without remembered reducers.
        let blank := (List.range (actual.closure.1.leads.size/4)).foldl
          (fun c m => c.remember m 0) actual.closure.1
        let plain := SymbolicMatrix.attempt context limits index basis choices seeded closed fuel
          (blank,0,initial) actual.workspace
        if plain.workspace.statistics.work != warm.workspace.statistics.work then pruned := true
        let junk := [(0,3),(1,1),(2,0),(3,2),(4,4294967295),(5,1),(6,9),(40,2),(7,4294967296)].foldl
          (fun c (m,v) => c.remember m v) actual.closure.1
        let warm := SymbolicMatrix.attempt context limits index basis choices seeded closed fuel
          (junk,0,initial) actual.workspace
        let cold := SymbolicMatrix.attemptPortable context limits index basis choices seeded closed fuel
          (junk,0,initial) actual.workspace
        if !same warm cold then return none
    return some pruned
  | _ => none

/-- The native closure attempt equals `attemptPortable`, including declined
orders and disabled native monomials, reducer choices that do or do not
divide, seeded closed sets, allowances that end admission early, and
restarts seeded with remembered or arbitrary reducers, at least one of which
prunes a lookup. -/
def runtimeChecks (seed : Nat) : Bool := Id.run do
  let mut pruned := false
  for order in [TermOrder.grevlex,.grlex,.lex] do
    let context : Context := ⟨field,3,order⟩
    for native in [true,false] do
      for work in [0,100,2000,100000,1000000000] do
        for packedBytes in [0,2000,20000,1000000000] do
          for seeded in [false,true] do
            for choices in [({} : Std.HashMap Nat Nat), ({} : Std.HashMap Nat Nat).insert 5 1 |>.insert 9 0 |>.insert 12 7] do
              let limits : Limits := { route := .f4, work, packedBytes, nativeMonomials := native }
              match compare context limits seed seeded choices with
              | none => return false
              | some p => pruned := pruned || p
  return pruned

/-- The native reducer-cache index equals its portable definitions: probes of
random, zeroed, partly filled and full slot buffers of every slot count, with
trailing bytes or none, and placements into shared buffers. Keys share
a leading half or a multiplier often enough to collide. -/
def indexChecks (seed : Nat) : Bool := Id.run do
  let mut state := seed.toUInt64 * 6364136223846793005 + 1442695040888963407
  let next := fun (x : UInt64) => x * 6364136223846793005 + 1442695040888963407
  for round in [:400] do
    state := next state
    let count := if round % 16 == 0 then 0 else 2 ^ (round % 7) + (if round % 5 == 0 then 3 else 0)
    let extra := (state >>> 40).toNat % (if round % 3 == 0 then 16 else 1)
    let mut slots := ByteArray.mk (Array.replicate (16*count+extra) 0)
    let mut keys : Array UInt64 := #[]
    let filled := if round % 4 == 0 then count + 1 else (state >>> 20).toNat % (count/2 + 1)
    for i in [:filled] do
      state := next state
      let key := if state % 3 == 0 then state else ((state >>> 33) % 4) <<< 32 ||| (state >>> 50) % 8
      keys := keys.push key
      let value := if round % 6 == 0 then state >>> 7 else (i+1).toUInt64
      -- `slots` stays referenced, so the native placement copies a shared buffer.
      let native := cachePlace slots key value
      if native != cachePlacePortable slots key value then return false
      slots := native
    if round % 10 == 0 then
      -- Random words, including nonzero unused words and slots past the mask.
      let mut junk := slots
      for i in [:junk.size] do
        state := next state
        if state % 4 == 0 then junk := junk.set! i (state >>> 56).toUInt8
      slots := junk
    for key in keys do
      if cacheProbe slots key != cacheProbePortable slots key then return false
    for _ in [:8] do
      state := next state
      if cacheProbe slots state != cacheProbePortable slots state then return false
  return true

end Hex.Groebner.CloseConformance
