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

/-- Syzygy criterion: the signature with index `index` and Schreyer exponent
vector `schreyer` is a syzygy signature when a syzygy signature of the same
index divides it. -/
def isSyzygy (context : Context) (limits : Limits) (state : State) (index : Nat)
    (schreyer : Array UInt64) : Computation Bool := do
  let some set := state.syzygies[index]? | return false
  let table := (← get).table
  let mask := divmask schreyer
  let mut work := 0
  let mut found := false
  for i in [:set.size] do
    work := work + 1
    let m := set.mask i
    if m &&& mask == m then
      work := work + context.variables
      if dividesValues table (set.id i) schreyer then
        found := true
        break
  spend limits work
  return found

/-- `isSyzygy` of the Schreyer monomial `lcmShift table a b c`, reading its
coordinates from the arena instead of building the exponent vector, with the
same answer and the same charges. -/
def isSyzygyShift (context : Context) (limits : Limits) (state : State) (index a b c : Nat) :
    Computation Bool := do
  let some set := state.syzygies[index]? | return false
  let table := (← get).table
  let n := table.arity
  let shift := fun (i : Nat) =>
    let x := table.exponent a i
    table.exponent c i + max x (table.exponent b i) - x
  let mut mask : UInt64 := 0
  if n > 64 then
    for i in [:n] do
      if shift i != 0 then mask := mask ||| ((1 : UInt64) <<< (i % 64).toUInt64)
  else if n != 0 then
    let width := 64 / n
    for i in [:n] do
      mask := mask ||| maskBits width i (shift i)
  let mut work := 0
  let mut found := false
  for i in [:set.size] do
    work := work + 1
    let m := set.mask i
    if m &&& mask == m then
      work := work + context.variables
      let id := set.id i
      let mut divides := true
      for k in [:n] do
        if table.exponent id k > shift k then
          divides := false
          break
      if divides then
        found := true
        break
  spend limits work
  return found

/-- Insert a syzygy signature, keeping the set of its index minimal. -/
def addSyzygy (context : Context) (limits : Limits) (state : State) (index : Nat)
    (schreyer : Array UInt64) : Computation State := do
  if ← state.isSyzygy context limits index schreyer then return state
  if schreyer.any (· > 4294967295) then throw (.representation .exponent)
  let id ← intern limits schreyer
  if id > 4294967295 then throw (.representation .index)
  let table := (← get).table
  let mask := divmask schreyer
  let set := state.syzygies[index]!
  spend limits (set.size * (context.variables + 1))
  let mut kept : Syzygies := {}
  for i in [:set.size] do
    if set.mask i &&& mask != mask || !table.divides id (set.id i) then
      kept := kept.push (set.mask i) (set.id i)
  allocate limits 12
  bump fun s => { s with syzygies := s.syzygies + 1 }
  return { state with syzygies := state.syzygies.set! index (kept.push mask id) }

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
      state ← state.addSyzygy context limits k (values table #[state.leading[j]!, sc] #[])
    else
      state ← state.addSyzygy context limits j (values table #[lead, state.leading[j]!] #[])
  return state

/-- Append a labelled element with signature `multiplier·e_index` and rank its ratio class. -/
def push (context : Context) (limits : Limits) (state : State) (g : BasisElement)
    (index multiplier schreyer : Nat) : Computation State := do
  if state.basis.size ≥ limits.basis then throw (.exhausted .basis)
  let labels ← state.labels.push limits index multiplier schreyer
  let state := { state with basis := state.basis.push g, labels,
                            members := state.members.modify index (·.push state.basis.size) }
  bump fun s => { s with elements := s.elements + 1 }
  state.rankNewest context limits

/-- Pairs of the new element `n` with every earlier element. A pair of equal
ratios is singular and is not formed. Otherwise its signature is the larger of
the two multiplied signatures, `(L/lm(x))·sig(x)` for the element `x` of larger
ratio and `L` the LCM of the leading monomials. A regular pair with coprime
leading monomials enters its signature as a syzygy signature (Koszul). A pair
signature divisible by a syzygy signature of its index is discarded. Every
other pair signature becomes pending at the degree of its Schreyer monomial. -/
def install (context : Context) (limits : Limits) (state : State) (n : Nat) : Computation State := do
  let mut state := state
  for i in [:n] do
    let s ← get
    if s.statistics.pairs ≥ limits.pairs then throw (.exhausted .pairs)
    set { s with statistics.pairs := s.statistics.pairs + 1 }
    spend limits (context.variables + 1)
    if state.rank[i]! == state.rank[n]! then
      bump fun s => { s with singularPairs := s.singularPairs + 1 }
      continue
    let (x, y) := if state.rank[i]! > state.rank[n]! then (i, n) else (n, i)
    let table := (← get).table
    let lx := state.leadingAt x
    let ly := state.leadingAt y
    let index := state.labels.indexAt x
    let sx := state.labels.schreyerAt x
    if coprime table lx ly then
      bump fun s => { s with coprimePairs := s.coprimePairs + 1 }
      state ← state.addSyzygy context limits index (lcmShift table lx ly sx)
    else if ← state.isSyzygyShift context limits index lx ly sx then
      bump fun s => { s with syzygyPairs := s.syzygyPairs + 1 }
    else
      let id ← intern limits (lcmShift table lx ly sx)
      let degree := (← get).table.degree id
      spend limits ((state.pending.size + 2).log2 + 2)
      allocate limits 8
      bump fun s => { s with signatures := s.signatures + 1 }
      state := { state with pending := state.pending.alter degree fun
        | some batch => some (batch.push ⟨index, id⟩)
        | none => some #[⟨index, id⟩] }
  return state

end State
end Signature
end Hex.Groebner
