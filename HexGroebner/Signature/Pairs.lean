/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Signature.Basic

public section

/-! Labelled basis growth, syzygy signatures and pair installation for
signature-based F4. Each criterion's exact condition is stated beside it.
Buchberger's chain criterion and Gebauer–Möller retirement are not used. -/

namespace Hex.Groebner
namespace Signature
open Computation

namespace State

private def bump (f : SignatureStatistics → SignatureStatistics) : Computation Unit :=
  modify fun s => { s with statistics.signature := f s.statistics.signature }

/-- Whether the native frames serve `limits` and `context`. -/
private def native (context : Context) (limits : Limits) : Bool :=
  limits.nativeRows && 0 < context.variables && context.variables ≤ Native.Signature.maxArity

/-- Syzygy criterion: the signature with index `index` and Schreyer exponent
vector `q` (`u64` words, see `query`) is a syzygy signature when a syzygy
signature of the same index divides it. -/
def isSyzygy (context : Context) (limits : Limits) (state : State) (index : Nat)
    (q : ByteArray) : Computation Bool := do
  let some set := state.syzygies[index]? | return false
  let arity := context.variables
  if !set.valid arity || q.size != 8 * arity then throw (.matrix .dimensions)
  let result := if native context limits then Native.Signature.isSyzygy arity set q
    else some (set.find arity q 0)
  let some (found, work) := result | throw (.matrix .dimensions)
  spend limits work
  return found

/-- Screen the packed copies of a pending class (`Pending`,
`Native.Signature.screenCore`): byte `k` of the result is `1` when copy `k` is a
syzygy signature, `2` when it repeats an earlier copy of byte `0`, else `0`. -/
def screen (context : Context) (limits : Limits) (state : State) (pending : Pending) :
    Computation ByteArray := do
  let arity := context.variables
  let result := if native context limits then
      Native.Signature.screen arity state.syzygies pending.index pending.exps
    else Native.Signature.screenCore arity state.syzygies pending.index pending.exps
  let some (found, work) := result | throw (.matrix .dimensions)
  spend limits work
  return found

/-- Insert a syzygy signature (`u64` words, see `query`), keeping the set of
its index minimal. One to be inserted with an exponent above `2^32 - 1` is not
representable. -/
def addSyzygy (context : Context) (limits : Limits) (state : State) (index : Nat)
    (q : ByteArray) : Computation State := do
  let some set := state.syzygies[index]? | throw (.matrix .dimensions)
  let arity := context.variables
  if !set.valid arity || q.size != 8 * arity then throw (.matrix .dimensions)
  let result := if native context limits then Native.Signature.addSyzygy arity set q
    else set.insert arity q 0
  let some (set, inserted, work) := result | throw (.representation .exponent)
  spend limits work
  if !inserted then return state
  allocate limits (4 * context.variables + 8)
  bump fun s => { s with syzygies := s.syzygies + 1 }
  return { state with syzygies := state.syzygies.set! index set }

/-- Principal syzygies of element `n`: for every generator `fⱼ`, the syzygy
`fⱼ·u − g·eⱼ` of `(u, g)` has signature the larger of `lm(fⱼ)·sig(u)` and
`lm(g)·eⱼ`. Their Schreyer monomials share the factor `lm(fⱼ)`, so the
comparison is `sc(u)` against `lm(g)`, then the indices; nothing is inserted
when both terms are the same module term. For a generator this is its Koszul
syzygy with every other generator. -/
def principal (context : Context) (limits : Limits) (state : State) (n : Nat) : Computation State := do
  let table := (← get).table
  let k := state.labels.indexAt n
  let sc := state.labels.schreyerAt n
  let lead := state.leadingAt n
  spend limits (context.variables + 1)
  let c0 := table.compare context.order sc lead
  let mut state := state
  for j in [:state.generators] do
    let c := if c0 != .eq then c0 else Ord.compare k j
    if c == .eq then continue
    spend limits (context.variables + 1)
    let table := (← get).table
    if c == .gt then
      state ← state.addSyzygy context limits k (← query table #[state.leading[j]!, sc])
    else
      state ← state.addSyzygy context limits j (← query table #[lead, state.leading[j]!])
  return state

/-- Append a labelled element with signature `multiplier·e_index` and rank its ratio class. -/
def push (context : Context) (limits : Limits) (state : State) (g : BasisElement)
    (index multiplier schreyer : Nat) : Computation State := do
  if state.basis.size ≥ limits.basis then throw (.exhausted .basis)
  let labels ← state.labels.push limits index multiplier schreyer
  let table := (← get).table
  allocate limits (8 * context.variables)
  let leads := state.leads ++ (← pack table #[g.polynomial.monomial 0])
  let sigs := state.sigs ++ (← pack table #[schreyer])
  let state := { state with basis := state.basis.push g, labels, leads, sigs,
                            members := state.members.modify index (·.push state.basis.size) }
  bump fun s => { s with elements := s.elements + 1 }
  state.rankNewest context limits

/-- Sum of the coordinates `base + v`, `v < count`, of the packed u32 `exps`,
added to `acc`. -/
def degreeFrom (exps : @& ByteArray) (base : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | count + 1, acc => degreeFrom exps base count (acc + (Packed.read .u32 exps (base + count)).toNat)

/-- Pending entries `k, …, k + count - 1` of an installation plan (u32 indices
`index`, u32 exponent vectors `exps` of `arity` words), each appended to the
class of its total degree. `modify` hands the class to the appends unshared,
so they grow its buffers in place. -/
def enqueueFrom (arity : Nat) (index exps : @& ByteArray) (k : Nat) :
    Nat → Std.TreeMap Nat Pending → Std.TreeMap Nat Pending
  | 0, queue => queue
  | count + 1, queue =>
    let degree := degreeFrom exps (k * arity) arity 0
    let add (entry : Pending) : Pending :=
      { entry with index := index.copySlice (4 * k) entry.index entry.index.size 4 false
                   exps := exps.copySlice (4 * arity * k) entry.exps entry.exps.size (4 * arity) false }
    enqueueFrom arity index exps (k + 1) count
      (if degree ∈ queue then queue.modify degree add else queue.insert degree (add {}))

/-- Pairs of the new element `n` with every earlier element. A pair of equal
ratios is singular and is not formed. Otherwise its signature is the larger of
the two multiplied signatures, `(L/lm(x))·sig(x)` for the element `x` of larger
ratio and `L` the LCM of the leading monomials. A regular pair with coprime
leading monomials enters its signature as a syzygy signature (Koszul). A pair
signature divisible by a syzygy signature of its index is discarded. Every
other pair signature becomes pending at the degree of its Schreyer monomial. -/
def install (context : Context) (limits : Limits) (state : State) (n : Nat) : Computation State := do
  let s ← get
  if s.statistics.pairs + n > limits.pairs then throw (.exhausted .pairs)
  set { s with statistics.pairs := s.statistics.pairs + n }
  let arity := context.variables
  let plan := if native context limits then
      Native.Signature.install arity n state.leads state.sigs state.labels.index state.rank state.syzygies
    else Native.Signature.installCore arity n state.leads state.sigs state.labels.index state.rank
      state.syzygies
  if plan.status != 1 then throw (.representation .exponent)
  spend limits plan.work
  let pending := plan.pendingIndex.size / 4
  allocate limits (plan.inserted * (4 * arity + 8) + (4 * arity + 4) * pending)
  bump fun s => { s with singularPairs := s.singularPairs + plan.singular,
                         coprimePairs := s.coprimePairs + plan.coprime,
                         syzygyPairs := s.syzygyPairs + plan.syzygy,
                         syzygies := s.syzygies + plan.inserted,
                         signatures := s.signatures + pending }
  -- Each pending signature joins its degree class packed; it is interned only
  -- when selected (`Pending`).
  spend limits (pending * (arity + 2))
  let queue := enqueueFrom arity plan.pendingIndex plan.pendingExps 0 pending state.pending
  return { state with syzygies := plan.sets, pending := queue }

end State
end Signature
end Hex.Groebner
