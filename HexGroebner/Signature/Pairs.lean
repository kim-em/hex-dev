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

/-- Syzygy criterion: the signature with index `index` and Schreyer monomial
`lcmShift table a b c` is a syzygy signature when a syzygy signature of the
same index divides it. With `a = b = c` that monomial is `c`; with `a` the unit
monomial it is the product of `b` and `c`. Each entry visited is charged one
unit and each entry whose mask passes `variables` more. The scan is
`Native.Signature.syzygyShift`, whose answer counts the visited entries and
mask hits; when it declines, the scan below runs in Lean, reading the shift's
coordinates from the arena. -/
def isSyzygyShift (context : Context) (limits : Limits) (state : State) (index a b c : Nat) :
    Computation Bool := do
  let some set := state.syzygies[index]? | return false
  let table := (← get).table
  if a ≤ 4294967295 && b ≤ 4294967295 && c ≤ 4294967295 then
    if let some r := Native.Signature.decode
        (Native.Signature.syzygyShiftNative table set.ids set.masks a.toUInt64 b.toUInt64 c.toUInt64) then
      spend limits (r.visited + context.variables * r.hits)
      return r.found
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

/-- The identifier of `lcmShift table a b c`, the Schreyer monomial `lcm(a, b)·c / a`,
without building an exponent vector when `a = b` (it is `c`) or `a` is the unit
monomial `unit` (the packed product `b·c`). -/
def shift (limits : Limits) (unit a b c : Nat) : Computation Nat := do
  if a == b then return c
  if a == unit then return ← combine limits .product b c
  intern limits (lcmShift (← get).table a b c)

/-- Insert the syzygy signature with Schreyer monomial `lcmShift table a b c`,
keeping the set of its index minimal. Its monomial is interned only when it is
inserted. -/
def addSyzygy (context : Context) (limits : Limits) (state : State) (index a b c : Nat) :
    Computation State := do
  if ← state.isSyzygyShift context limits index a b c then return state
  let id ← shift limits state.unit a b c
  if id > 4294967295 then throw (.representation .index)
  let table := (← get).table
  let mask := divmaskAt table id
  let set := state.syzygies[index]!
  spend limits (set.size * (context.variables + 1))
  -- Entries the new signature divides leave the set. When there are none, the
  -- rebuilt set is the old one with the new entry appended, so append in place.
  let removed := fun i => set.mask i &&& mask == mask && table.divides id (set.id i)
  let mut any := false
  for i in [:set.size] do
    if removed i then
      any := true
      break
  allocate limits 12
  bump fun s => { s with syzygies := s.syzygies + 1 }
  -- Move the sets out of the state so that they are updated in place.
  let syzygies := state.syzygies
  let state := { state with syzygies := #[] }
  if !any then
    return { state with syzygies := syzygies.modify index (·.push mask id) }
  let mut kept : Syzygies := {}
  for i in [:set.size] do
    if !removed i then
      kept := kept.push (set.mask i) (set.id i)
  return { state with syzygies := syzygies.set! index (kept.push mask id) }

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
    -- `lcmShift table unit b c` is the product of `b` and `c`.
    if c == .gt then
      state ← state.addSyzygy context limits k state.unit state.leading[j]! sc
    else
      state ← state.addSyzygy context limits j state.unit state.leading[j]! lead
  return state

/-- Append a labelled element with signature `multiplier·e_index` and rank its ratio class. -/
def push (context : Context) (limits : Limits) (state : State) (g : BasisElement)
    (index multiplier schreyer : Nat) : Computation State := do
  if state.basis.size ≥ limits.basis then throw (.exhausted .basis)
  -- Move the buffers out of the state so that they grow in place.
  let ⟨leading, unit, basis, leads, labels, rank, classes, members, syzygies, pending⟩ := state
  let n := basis.size
  let labels ← labels.push limits index multiplier schreyer
  let state : State := ⟨leading, unit, basis.push g,
    Packed.push .u32 leads (g.polynomial.monomial 0).toUInt64, labels, rank, classes,
    members.modify index (·.push n), syzygies, pending⟩
  bump fun s => { s with elements := s.elements + 1 }
  state.rankNewest context limits

/-- The pair of position `i` with the new element `n`. A pair of equal ratios
is singular and is not formed. Otherwise its signature is the larger of the two
multiplied signatures, `(L/lm(x))·sig(x)` for the element `x` of larger ratio
and `L` the LCM of the leading monomials. A regular pair with coprime leading
monomials enters its signature as a syzygy signature (Koszul). A pair
signature divisible by a syzygy signature of its index is discarded. Every
other pair signature becomes pending at the degree of its Schreyer monomial.
`known` is the plan's decision for a regular pair: `some none` when its leading
monomials are coprime, `some (some r)` when they are not and its syzygy scan `r`
found no divisor; that scan is charged as `isSyzygyShift` charges it. -/
def pair (context : Context) (limits : Limits) (state : State) (n i : Nat)
    (known : Option (Option Native.Signature.Answer) := none) : Computation State := do
  let s ← get
  if s.statistics.pairs ≥ limits.pairs then throw (.exhausted .pairs)
  set { s with statistics.pairs := s.statistics.pairs + 1 }
  spend limits (context.variables + 1)
  if state.rank[i]! == state.rank[n]! then
    bump fun s => { s with singularPairs := s.singularPairs + 1 }
    return state
  let (x, y) := if state.rank[i]! > state.rank[n]! then (i, n) else (n, i)
  let table := (← get).table
  let lx := state.leadingAt x
  let ly := state.leadingAt y
  let index := state.labels.indexAt x
  let sx := state.labels.schreyerAt x
  if (match known with | some r => r.isNone | none => coprime table lx ly) then
    bump fun s => { s with coprimePairs := s.coprimePairs + 1 }
    -- Coprime leading monomials have `lcm(lx, ly) / lx = ly`.
    return ← state.addSyzygy context limits index state.unit ly sx
  let syzygy ← match known with
    | some (some r) => do spend limits (r.visited + context.variables * r.hits); pure r.found
    | _ => state.isSyzygyShift context limits index lx ly sx
  if syzygy then
    bump fun s => { s with syzygyPairs := s.syzygyPairs + 1 }
    return state
  -- The signature is interned only when it is selected; its coordinates are
  -- checked against the representation bound here, as interning would.
  spend limits (context.variables + (state.pending.size + 2).log2 + 2)
  let some degree := shiftDegree table lx ly sx | throw (.representation .exponent)
  allocate limits 8
  bump fun s => { s with signatures := s.signatures + 1 }
  let pending := state.pending
  let state := { state with pending := {} }
  return { state with pending := pending.alter degree fun
    | some batch => some (batch.push ⟨index, lx, ly, sx⟩)
    | none => some #[⟨index, lx, ly, sx⟩] }

/-- Pairs of the new element `n` with every earlier element, each as `pair`.
`Native.Signature.plan` classifies the positions up to the next one needing
`pair`: singular and syzygy pairs before it change no labelled state, so their
counters and charges, `v + 1` per position plus the syzygy scans, are
applied at once when the pair and work allowances admit them all, and
otherwise position by position with `pair`, which stops at the same charge. A
coprime pair adds a syzygy signature, so each plan ends at one and the next
plan sees it. The position ending a plan is installed with `pair`, reusing the
plan's scan of a pending pair. The result, counters and charges are those of
`pair` at every position in order. -/
def install (context : Context) (limits : Limits) (state : State) (n : Nat) : Computation State := do
  let mut state := state
  let mut i := 0
  for _ in [:n + 1] do
    if i ≥ n then break
    -- Look ahead no further than the pair and work allowances admit.
    let s ← get
    let p := Native.Signature.planNative s.table state.rank state.leads state.labels.index
      state.labels.schreyer state.syzygies n i (i + (limits.pairs - s.statistics.pairs))
      (limits.work - s.statistics.work)
    let len := p.stop - i
    let charge := len * (context.variables + 1) + p.visited + context.variables * p.hits
    let s ← get
    if s.statistics.pairs + len ≤ limits.pairs && s.statistics.work + charge ≤ limits.work then
      set { s with statistics.pairs := s.statistics.pairs + len,
                   statistics.work := s.statistics.work + charge }
      bump fun t => { t with singularPairs := t.singularPairs + p.singular,
                             syzygyPairs := t.syzygyPairs + p.syzygy }
    else
      for j in [i:p.stop] do state ← state.pair context limits n j
    if p.stop ≥ n then break
    -- At the lookahead bound (`event` 0), `pair` installs or rejects the next position.
    state ← state.pair context limits n p.stop
      (if p.event == 1 then some none
       else if p.event == 2 then some (some ⟨p.eventVisited, p.eventHits, false⟩) else none)
    i := p.stop + 1
  return state

end State
end Signature
end Hex.Groebner
