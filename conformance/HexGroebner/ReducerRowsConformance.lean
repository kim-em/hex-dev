/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexGroebner
import HexGroebner.F4Fixtures
open Hex.Groebner
open Hex.Groebner.Computation
open Hex.Groebner.Signature
namespace Hex.Groebner.ReducerRowsConformance

private def prime7 : PrimeField := ⟨7, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩
private def prime32003 : PrimeField := ⟨32003, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩

private def sameRows (a b : Array Row) : Bool :=
  a.size == b.size && (a.zip b).all fun (x, y) =>
    x.sig.index == y.sig.index && x.sig.schreyer == y.sig.schreyer && x.selected == y.selected &&
      x.source == y.source && x.multiplier == y.multiplier && x.duplicate == y.duplicate &&
      x.polynomial.support == y.polynomial.support &&
      x.polynomial.coefficients == y.polynomial.coefficients

private def sameTable (a b : MonomialTable) : Bool :=
  a.arity == b.arity && a.width == b.width && a.exponents == b.exponents &&
    a.metadata == b.metadata && a.count == b.count && a.workspace == b.workspace &&
    a.index.slots == b.index.slots && a.hashBits == b.hashBits && a.work == b.work

private def same (a b : RowsAttempt) : Bool :=
  a.next == b.next && sameRows a.rows.2 b.rows.2 && a.rows.1.size == b.rows.1.size &&
    a.rows.1.young == b.rows.1.young && a.rows.1.leads == b.rows.1.leads &&
    sameTable a.workspace.table b.workspace.table &&
    a.workspace.statistics == b.workspace.statistics &&
    a.workspace.support.bits == b.workspace.support.bits &&
    a.workspace.support.queue == b.workspace.support.queue

/-- The reducers of a labelled state and a wave of every interned monomial,
queued and looked up as `prepare` does. -/
private def setup (context : Context) (limits : Limits) (state : State) :
    Computation (Reducers × Array Nat × ByteArray) := do
  let reducers ← Reducers.build context limits state
  resetSupport limits
  let count := (← get).table.count
  queueSupport limits ((List.range count).foldl (fun b m => Native.Signature.push32 b m) {})
  let wave := (← get).support.queue
  let found ← reducers.findPacked context limits (wave.foldl Native.Signature.push32 {})
  return (reducers, wave, found)

/-- `attempt` against `attemptPortable` with `reducerStep` on one labelled
state, from several positions and fuels, continuing natively from the returned
state as `addReducersFast` does. Returns the number of positions the native
attempts performed and the dropped reducers counted, or `none` on a mismatch. -/
private def compareState (context : Context) (limits : Limits) (state : State) (cache : ReducerCache)
    (ws : Workspace) : Option (Nat × Nat) :=
  let roomy := { limits with work := ws.statistics.work + 1000000000,
                             packedBytes := ws.statistics.allocatedBytes + ws.table.bytes + 1000000000 }
  match (setup context roomy state).run ws with
  | (.ok (reducers, wave, found), ws) => Id.run do
    let mut performed := 0
    let mut dropped := 0
    let count := ws.table.count
    let indices := [0, state.leading.size]
    let monomials := [count / 2, count - 1]
    for order in [TermOrder.grevlex, .grlex, .lex] do
      let context := { context with order }
      for enabled in [true, false] do
        for work in [0, 20000, 1000000000] do
          for bytes in [0, 50000, 1000000000] do
            let limits : Limits := { limits with
              nativeMonomials := enabled
              work := ws.statistics.work + work
              packedBytes := ws.statistics.allocatedBytes + ws.table.bytes + bytes }
            for index in indices do
              for monomial in monomials do
                let largest : Sig := ⟨index, monomial⟩
                let step := reducerStep context limits state reducers largest wave found
                for fuel in [0, 1, 3, 1000000] do
                  for j in [0, wave.size / 2, wave.size] do
                    let st : Rows := (cache, #[])
                    let actual := attempt context limits state.basis state.labels.index
                      state.labels.schreyer reducers.elements largest wave found step fuel j st ws
                    let expected := attemptPortable context limits state.basis state.labels.index
                      state.labels.schreyer reducers.elements largest wave found step fuel j st ws
                    if !same actual expected then return none
                    performed := performed + (actual.next - j)
                    dropped := dropped + (actual.workspace.statistics.signature.droppedReducers -
                      ws.statistics.signature.droppedReducers)
                    if actual.next != j && actual.next < wave.size then
                      let again := attempt context limits state.basis state.labels.index
                        state.labels.schreyer reducers.elements largest wave found step fuel
                        actual.next actual.rows actual.workspace
                      let model := attemptPortable context limits state.basis state.labels.index
                        state.labels.schreyer reducers.elements largest wave found step fuel
                        expected.next expected.rows expected.workspace
                      if !same again model then return none
    return some (performed, dropped)
  | _ => none

/-- The native reducer-row attempt equals `attemptPortable` with
`reducerStep` on the labelled states of the first signature rounds of every F4
fixture over two primes, with the drivers' cache and with a cache whose
generations age at once: in graded and lexicographic orders, with native
monomials disabled, from several positions and fuels, against signatures above
and below the rows', and with work and byte allowances that end admission
early. Some attempts perform positions and some drop reducers. -/
def runtimeChecks : Bool := Id.run do
  let mut performed := 0
  let mut dropped := 0
  for field in [prime7, prime32003] do
    for c in F4Fixtures.cases field do
      let context : Context := ⟨field, c.variables, .grevlex⟩
      let limits : Limits := { route := .signature }
      let mut checkpoint : Checkpoint := {}
      let mut ws : Workspace := { table := { arity := c.variables } }
      for _ in [:4] do
        match (Signature.F4.step context limits c.generators checkpoint).run ws with
        | (.ok next, ws') =>
          checkpoint := next
          ws := ws'
        | _ => break
        if checkpoint.phase != Phase.rounds || checkpoint.state.basis.isEmpty then continue
        for cache in [checkpoint.cache, ReducerCache.ofBudget 0] do
          match compareState context limits checkpoint.state cache ws with
          | none => return false
          | some (p, d) =>
            performed := performed + p
            dropped := dropped + d
  return performed > 0 && dropped > 0

end Hex.Groebner.ReducerRowsConformance
