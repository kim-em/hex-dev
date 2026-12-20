/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner

public section

/-! Native-versus-portable conformance of the Gebauer–Möller installation plan,
of the generic plan and exponent-vector comparison used by block orders, and of
complete F4 runs and their exhaustion prefixes with the native plan on
and off. -/

namespace Hex.Groebner.InstallConformance
open Computation
open Native.Install

private def field : PrimeField := ⟨7,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩
private def limits : Limits := { route := .f4, work := 1000000000,packedBytes := 1000000000 }

private def same (a b : Plan) : Bool :=
  a.flags.data == b.flags.data && a.groups.data == b.groups.data &&
    a.row.data == b.row.data && a.products == b.products && a.duplicates == b.duplicates &&
    a.retire == b.retire && a.redundant == b.redundant && a.status == b.status

private def sameTally (a b : Tally) : Bool :=
  a.dominated == b.dominated && a.tests == b.tests && a.queued == b.queued

private def next (state : Nat) : Nat := (state*6364136223846793005+1442695040888963407) % 2^64

/-- Basis indices for the positions of `leads`: increasing, with gaps, so that
the product row spans several bytes. -/
private def indices (leads : Array Nat) : Array Nat :=
  (Array.range leads.size).map fun p => 3 * p + p % 2

/-- Compare the native frame with its portable model on one table snapshot,
with the table's metadata or with `metadata`. -/
private def compareWith (table : MonomialTable) (metadata : ByteArray) (leads ids : Array Nat)
    (new : Nat) : Bool := Id.run do
  for order in [0,1,2,7] do
    let a := scan order.toUInt8 table.width.bytes.toUInt8 table.arity.toUInt64 table.count.toUInt64
      new.toUInt64 table.exponents metadata leads ids
    let b := scanPortable order.toUInt8 table.width.bytes.toUInt8 table.arity.toUInt64 table.count.toUInt64
      new.toUInt64 table.exponents metadata leads ids
    if !same a b then return false
    if !sameTally (tally a.groups) (tallyPortable a.groups) then return false
    let reference := planReference order.toUInt8 table.width.bytes table.arity table.count new
      table.exponents metadata leads ids
    if b.status == 1 && !same b reference then return false
  -- The generic plan under `TermOrder.compareExponents` is the coded plan.
  for (code, order) in [(0, TermOrder.lex), (1, .grlex), (2, .grevlex)] do
    let generic := planWith (fun x y => order.compareExponents x y == .lt) table.width.bytes
      table.arity table.count new table.exponents metadata leads ids
    if !same generic (planReference code table.width.bytes table.arity table.count new
        table.exponents metadata leads ids) then return false
  return true

/-- All-ones support masks: every pair takes the exact path. -/
private def fullMasks (metadata : ByteArray) : ByteArray := Id.run do
  let mut out := metadata
  for r in [:metadata.size / 24] do
    for k in [:8] do out := out.set! (24*r+8+k) 255
  return out

private def compareAt (table : MonomialTable) (leads : Array Nat) (new : Nat) : Bool :=
  compareWith table table.metadata leads (indices leads) new &&
    compareWith table (fullMasks table.metadata) leads (indices leads) new

private def blockOrders : List TermOrder :=
  [.block [(.grevlex, 1)] .grevlex, .block [(.lex, 1), (.grlex, 1)] .grevlex,
    .block [(.grlex, 2), (.grevlex, 3)] .lex, .block [(.lex, 70)] .grlex]

/-- Exponent-vector comparison agrees with packed comparison, so block orders
sort the plan's distinct LCMs as the shared table orders monomials. -/
private def compareExponentsAt (table : MonomialTable) (ids : Array Nat) : Bool := Id.run do
  for order in [TermOrder.lex, .grlex, .grevlex] ++ blockOrders do
    for a in ids do
      for b in ids do
        if order.compareExponents (table.exponentsAt a) (table.exponentsAt b) !=
            table.compare order a b then return false
  return true

/-- Random tables over three exponent widths and many arities. Small exponent
ranges force equal LCMs, products, retirements and divisibility chains. -/
def runtimeChecks (seed : Nat) : Bool := Id.run do
  let mut state := seed+17
  for n in [1,2,3,5,8,63,64,65,300] do
    for base in [0,254,65534] do
      let mut values : Array (Array UInt64) := #[]
      for _ in [:48] do
        let mut v : Array UInt64 := #[]
        for _ in [:n] do
          state := next state
          let r := (state / 2^33) % 5
          v := v.push (if r < 2 then 0 else (base + r - 2).toUInt64)
        values := values.push v
      let trial : Computation Bool := do
        let mut ids : Array Nat := #[]
        for v in values do ids := ids.push (← intern limits v)
        let table := (← get).table
        if !compareExponentsAt table (ids.extract 0 12) then return false
        for k in [:12] do
          let leads := (ids.extract 0 (4*k)).filter (· != ids[4*k]!)
          if !compareAt table leads ids[4*k]! then return false
          let doubled := leads ++ leads.reverse
          if !compareAt table doubled ids[4*k+1]! then return false
        return true
      match trial.run { table := { arity := n }, statistics := {} } with
      | (.ok true,_) => pure ()
      | _ => return false
  return true

/-- Admission and invalid-geometry statuses agree with the portable model, and
the group tally agrees on arbitrary words, including a trailing partial group. -/
def boundaryChecks : Bool := Id.run do
  let mut state := 5
  for size in [0,1,11,12,13,24,35,36,120,1200] do
    let mut bytes : ByteArray := {}
    for _ in [:size] do
      state := next state
      bytes := bytes.push (if state / 2^40 % 3 == 0 then 255 else (state / 2^33 % 256).toUInt8)
    if !sameTally (tally bytes) (tallyPortable bytes) then return false
  for n in [1,2,4096,4097] do
    let trial : Computation Bool := do
      let a ← intern limits (Array.replicate n 1)
      let b ← intern limits ((Array.replicate n 0).set! 0 3)
      let table := (← get).table
      let full := min 1048576 (67108864 / n)
      for positions in [0,1,full,full+1] do
        let leads := Array.replicate positions a
        if positions ≤ 16385 && !compareAt table leads b then return false
        let plan := scanPortable 0 table.width.bytes.toUInt8 table.arity.toUInt64 table.count.toUInt64
          b.toUInt64 table.exponents table.metadata leads (indices leads)
        let admitted := n ≤ 4096 && positions ≤ 1048576 && positions*n ≤ 67108864
        if (plan.status == 3) == admitted then return false
      for leads in [#[a,b,2],#[a,2^64],#[a,2^70]] do
        if !compareAt table leads b then return false
      if !compareAt table #[a] 2 then return false
      for ids in [#[],#[0,1],#[2^32],#[2^32-1],#[2^64],#[2^70]] do
        if !compareWith table table.metadata #[a] ids b then return false
      for metadata in [table.metadata.extract 0 (table.metadata.size-1),{}] do
        if !compareWith table metadata #[a] #[0] b then return false
      for arena in [table.exponents.extract 0 (table.exponents.size-1),{}] do
        for width in [0,1,3,4] do
          let x := scan 0 width.toUInt8 table.arity.toUInt64 table.count.toUInt64 b.toUInt64 arena
            table.metadata #[a] #[0]
          let y := scanPortable 0 width.toUInt8 table.arity.toUInt64 table.count.toUInt64 b.toUInt64 arena
            table.metadata #[a] #[0]
          if !same x y then return false
      return true
    match trial.run { table := { arity := n }, statistics := {} } with
    | (.ok true,_) => pure ()
    | _ => return false
  return true

private def system (n : Nat) : Array RawPolynomial :=
  (Array.range n).map fun k => (Array.range n).map fun i =>
    ⟨(Array.range n).map fun j => if j == (i+k) % n then 1 + (i+k)%2 else if j == i then 1 else 0,
      ((i+k) % 6 + 1).toUInt64⟩

/-- Cyclic-n: elementary cyclic sums of consecutive products, and the product minus one. -/
private def cyclic (n : Nat) : Array RawPolynomial :=
  ((Array.range (n-1)).map fun d => (Array.range n).map fun i =>
    ⟨(Array.range n).map fun j => if (j+n-i) % n ≤ d then 1 else 0,1⟩).push
    #[⟨Array.replicate n 1,1⟩,⟨Array.replicate n 0,6⟩]

private def agree : ComputeResult → ComputeResult → Bool
  | .candidate x u,.candidate y v => x.polynomials == y.polynomials && u == v
  | .exhausted r x,.exhausted s y => r == s && x.workspace.statistics == y.workspace.statistics
  | _,_ => false

/-- Complete F4 runs and exhausted work and pair prefixes agree with the native
plan on and off, including all counters. -/
def f4Checks : Bool := Id.run do
  for n in [2,3,4] do
    for order in [TermOrder.lex,.grlex,.grevlex] ++ blockOrders do
      let context : Context := ⟨field,n,order⟩
      for generators in [system n,cyclic n] do
        let full := computeWith context { route := .f4 } generators
        if !agree full (computeWith context { route := .f4, nativeMonomials := false } generators) then return false
        let .candidate _ total := full | continue
        let step := max 1 (total.work / 120)
        for k in [:121] do
          for pairs in [1000000,total.pairs/2] do
            if !agree (computeWith context { route := .f4, work := k*step,pairs } generators)
                (computeWith context { route := .f4, work := k*step,pairs,nativeMonomials := false } generators) then
              return false
  return true

end Hex.Groebner.InstallConformance
