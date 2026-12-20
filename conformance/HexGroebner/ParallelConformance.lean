/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexGroebner.Elimination
public import HexGroebner.Fixtures

public section

/-! Multithreaded delayed prime-field and sparse F2 frames agree with the
sequential frame and the portable provider at every thread count, including
admission, counters, budget cuts and the sequential restart after a parallel
private-payload refusal. -/

namespace Hex.Groebner.ParallelConformance

private def same (a b : Elimination.Result) : Bool := Id.run do
  if a.stats != b.stats then return false
  match a.result,b.result with
  | .error a,.error b => return a == b
  | .ok (a,ar),.ok (b,br) =>
    if a.reducerRank != b.reducerRank || a.trace != b.trace ||
        a.rows.size != b.rows.size || ar.size != br.size then return false
    for (x,y) in a.rows.zip b.rows do
      if x.row.columns != y.row.columns || x.row.coefficients != y.row.coefficients ||
          x.fromTarget != y.fromTarget || x.derivation != y.derivation ||
          x.multiplier != y.multiplier || x.sugar != y.sugar then return false
    for (x,y) in ar.zip br do
      if x.row.columns != y.row.columns || x.row.coefficients != y.row.coefficients ||
          x.derivation != y.derivation || x.sugar != y.sugar then return false
    return true
  | _,_ => return false

private def sameAttempt (a b : Option Elimination.Result) : Bool :=
  match a,b with
  | none,none => true
  | some a,some b => same a b
  | _,_ => false

private def next (s : Nat) : Nat := (s*6364136223846793005+1442695040888963407)%2^64

/-- Known heads skip every third column; reducer tails, targets, repeated
targets, reducer copies, scalar multiples and empty rows use seeded supports
within `span` columns, followed by an optional final column that extends
scans beyond the dense prefix. -/
@[noinline] private def rows (field : PrimeField) (columns span targets nonce : Nat) :
    Option (Array SparseRow × Array SparseRow) := do
  let p := field.modulus.toNat
  let width := min span columns
  let mut s := nonce*2654435761+17
  let mut reducers := #[]
  for h in [:width] do
    if (h+nonce)%3 != 0 then
      s := next s
      let mut entries := #[(h,((s/65536)%(p-1)+1).toUInt64)]
      for j in [h+1:width] do
        s := next s
        if (s/4096)%7 == 0 then entries := entries.push (j,((s/65536)%(p-1)+1).toUInt64)
      if h%5 == 0 && columns > width then entries := entries.push (columns-1,1)
      reducers := reducers.push (← SparseRow.ofEntries field columns entries)
  let mut rs := #[]
  for t in [:targets] do
    if t%9 == 4 then rs := rs.push ({} : SparseRow)
    else if t%11 == 7 && rs.size > 0 then rs := rs.push rs[t/2]!
    else if t%13 == 5 && reducers.size > 0 then rs := rs.push reducers[t%reducers.size]!
    else
      let mut entries := #[]
      for j in [:width] do
        s := next s
        if (s/4096)%4 == 0 then entries := entries.push (j,((s/65536)%(p-1)+1).toUInt64)
      if t%3 == 0 && columns > width then entries := entries.push (columns-1,1)
      rs := rs.push (← SparseRow.ofEntries field columns entries)
  return (reducers,rs)

/-- Private parallel payload for `threads` helpers over `targets` rows. -/
private def parallelBytes (columns targets threads : Nat) : Nat :=
  let threads := min threads targets
  let ring := min (4*threads) targets
  (8*threads+4+12*ring)*columns

private def counts : List Nat := [0,1,2,3,4,8,16,255]

/-- Compare one shape at every thread count, then cut each budget below the
exact total with four threads. Packed-byte allowances step through the
private payload so that some frames start in parallel and restart a refused
target sequentially. -/
private def checkShape (field : PrimeField) (base : MatrixLimits) (columns span targets nonce : Nat) :
    Bool := Id.run do
  let some (er,et) := rows field columns span targets nonce | return false
  let some (ar,ats) := rows field columns span targets nonce | return false
  let sugars := (Array.range (er.size+et.size)).map fun i => (i*7+nonce)%53
  for independent in [false,true] do
    let some expected := Elimination.attemptPortable field base columns er et sugars independent
      | return false
    for threads in counts do
      let limits := { base with threads := threads.toUInt8 }
      if !sameAttempt (Elimination.attempt field limits columns ar ats sugars independent) (some expected) then
        return false
    let scratch := Elimination.delayedBytes field columns er.size et.size
    let bytes := expected.stats.packedBytes+scratch
    let extra := parallelBytes columns et.size 4
    let tight : MatrixLimits := { base with threads := 4,work := expected.stats.work,packedBytes := bytes }
    let mut budgets : List MatrixLimits := [tight,{ tight with work := expected.stats.work-1 },
      { tight with work := expected.stats.work/2 },{ tight with packedBytes := bytes-1 },
      { tight with outputEntries := expected.stats.outputEntries-1 },
      { tight with inputEntries := expected.stats.inputEntries-1 }]
    for k in [1:10] do
      budgets := { tight with packedBytes := bytes+k*extra/8 } :: budgets
    for budget in budgets do
      if !sameAttempt (Elimination.attempt field budget columns ar ats sugars independent)
          (Elimination.attemptPortable field budget columns er et sugars independent) then return false
  -- Borrowed inputs remain unchanged.
  return (ar.zip er).all (fun (a,b) => a.columns == b.columns && a.coefficients == b.coefficients) &&
    (ats.zip et).all (fun (a,b) => a.columns == b.columns && a.coefficients == b.coefficients)

/-- Delayed prime frames at every coefficient width and sparse F2 frames
above the packed dimension. Target counts cover fewer targets than the
parallel threshold, a partially used ring and many ring reuses. -/
def matrixChecks (nonce : Nat) : Bool := Id.run do
  if USize.size != 2^64 then return true
  let nonce := nonce%2^32
  for field in Fixtures.fields do
    if field.modulus > 2 then
      for (columns,targets) in [(1,9),(40,7),(97,9),(150,40),(301,100)] do
        if !checkShape field { delayedReduction := true } columns 400 targets nonce then return false
  let some binary := Fixtures.fields[0]? | return false
  for targets in [9,40] do
    if !checkShape binary { binaryPivots := true,columns := 2^20,rows := 2^20+4096 }
        131073 120 targets nonce then return false
  return true

/-- Cyclic-n generators: elementary cyclic sums and `x₀⋯xₙ₋₁ - 1`. -/
private def cyclic (field : PrimeField) (n : Nat) : Array RawPolynomial := Id.run do
  let mut out := #[]
  for k in [1:n] do
    let mut terms := #[]
    for i in [:n] do
      terms := terms.push ⟨(Array.range n).map fun v => if (v+n-i)%n < k then 1 else 0,1⟩
    out := out.push terms
  return out.push #[⟨Array.replicate n 1,1⟩,⟨Array.replicate n 0,field.modulus-1⟩]

/-- Complete F4 candidates and statistics are independent of the thread count. -/
def producerChecks (nonce : Nat) : Bool := Id.run do
  for field in Fixtures.fields.filter (fun f => f.modulus == 65521 || f.modulus == 2147483647) do
    let context : Context := ⟨field,6,.grevlex⟩
    let generators := cyclic field 6
    let limits : Limits := { route := .f4, delayedReduction := true,batchSize := 1+nonce%2*1023 }
    let .candidate expected reference := computeWith context limits generators | return false
    for threads in [2,4,7,300] do
      let .candidate actual stats := computeWith context { limits with threads } generators
        | return false
      if actual.polynomials != expected.polynomials || stats != reference then return false
  return true

end Hex.Groebner.ParallelConformance
