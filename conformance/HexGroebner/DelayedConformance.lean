/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexGroebner.Elimination
public import HexGroebner.Fixtures

public section

namespace Hex.Groebner.DelayedConformance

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

/-- Different nonces allocate independent, equal packed rows. Empty rows,
nonmonic reducers, duplicate targets and high coefficients exercise reset and
normalization. The final sparse tail also extends the scan beyond its input. -/
@[noinline] private def rows (field : PrimeField) (columns nonce : Nat) :
    Option (Array SparseRow × Array SparseRow) := do
  let salt := nonce%7
  let p := field.modulus.toNat
  let mut reducers := #[]
  for h in [:min 5 columns] do
    let mut entries := #[(h,(p-1).toUInt64)]
    for j in [h+1:columns] do
      if (j+salt+h)%3 == 0 || j+1 == columns then
        entries := entries.push (j,((j+salt)%(p-1)+1).toUInt64)
    reducers := reducers.push (← SparseRow.ofEntries field columns entries)
  let mut targets := #[]
  for t in [:8] do
    let mut entries := #[]
    if t%4 != 0 then
      for j in [:columns] do
        if (j+t+salt)%4 == 0 then entries := entries.push (j,(p-1).toUInt64)
    targets := targets.push (← SparseRow.ofEntries field columns entries)
  let empty ← SparseRow.ofEntries field columns #[]
  return (reducers,targets ++ #[targets[1]!,empty,targets[1]!])

/-- Native admission, complete result and immutable inputs agree with the
portable provider at every coefficient width and neighboring budget cuts. -/
def runtimeChecks (nonce : Nat) : Bool := Id.run do
  if USize.size != 2^64 then return true
  let nonce := nonce%2^32
  for field in Fixtures.fields do
    for columns in [0,1,5,17,63,64,65,127,257] do
      let some (er,et) := rows field columns (nonce+7) | return false
      let some (ar,actualTargets) := rows field columns nonce | return false
      let sugars := (Array.range (er.size+et.size)).map (fun i => (i*13+nonce)%97)
      for independent in [false,true] do
        let limits : MatrixLimits := { delayedReduction := true }
        let some expected := Elimination.attemptPortable field limits columns er et sugars independent
          | return false
        let some actual := Elimination.attempt field limits columns ar actualTargets sugars independent
          | return false
        if !same actual expected then return false
        if !((ar.zip er).all fun (a,b) => a.columns == b.columns && a.coefficients == b.coefficients) ||
            !((actualTargets.zip et).all fun (a,b) => a.columns == b.columns && a.coefficients == b.coefficients) then
          return false
        let scratch := if Elimination.delayedEnabled field limits then
          Elimination.delayedBytes field columns er.size et.size else 0
        let bytes := expected.stats.packedBytes+scratch
        let tight : MatrixLimits := { limits with packedBytes := bytes,work := expected.stats.work }
        if !(Elimination.attempt field tight columns ar actualTargets sugars independent).isSome then return false
        for budget in ([{ tight with work := expected.stats.work-1 },
            { tight with packedBytes := bytes-1 },
            { tight with outputEntries := expected.stats.outputEntries-1 },
            { tight with inputEntries := expected.stats.inputEntries-1 }] : List MatrixLimits) do
          if !sameAttempt (Elimination.attempt field budget columns ar actualTargets sugars independent)
              (Elimination.attemptPortable field budget columns er et sugars independent) then return false
  return true

/-- Sparse high columns cross the ordinary frame ceilings without allocating
a dense set of input entries, including frames wider than the 131072-column
head bitmap, where a duplicate head declines at installation. Independent mode
retains each target's scalar. -/
def boundaryChecks (nonce : Nat) : Bool := Id.run do
  if USize.size != 2^64 then return true
  for field in Fixtures.fields do
    if field.modulus > 2 then
      for columns in [131073,262144] do
        let some r := SparseRow.ofEntries field columns #[(5,1),(columns-1,field.modulus-1)] | return false
        let limits : MatrixLimits := { delayedReduction := true,work := 2^40,packedBytes := 2^30 }
        if (Elimination.attempt field limits columns #[r,r] #[r] #[] false).isSome ||
            (Elimination.attemptPortable field limits columns #[r,r] #[r] #[] false).isSome then
          return false
      for columns in [4097,65536,131071,131072,131073,262144,524289] do
        let some r := SparseRow.ofEntries field columns #[(0,field.modulus-1),(columns-1,field.modulus-1)] | return false
        let some t := SparseRow.ofEntries field columns #[(0,(nonce%(field.modulus.toNat-1)+1).toUInt64)] | return false
        let limits : MatrixLimits := { delayedReduction := true,work := 2^40,packedBytes := 2^30 }
        for independent in [false,true] do
          let some actual := Elimination.attempt field limits columns #[r] #[t,t] #[7,3,9] independent
            | return false
          let expected := Elimination.reference field limits columns #[r] #[t,t] #[7,3,9] independent
          if !same actual expected then return false
  return true

/-- A delayed frame with more targets than the former 4096-target ceiling, whose
target pivots join the known pivots of later grouped jobs, agrees with the
portable provider, including its work boundary. -/
def largeChecks (nonce : Nat) : Bool := Id.run do
  if USize.size != 2^64 then return true
  let columns := 96
  for field in Fixtures.fields do
    if field.modulus > 2 then
      let p := field.modulus.toNat
      let mut reducers := #[]
      for h in [:40] do
        let some r := SparseRow.ofEntries field columns
            #[(2*h,1),(2*h+1+(nonce+h)%3,((h*7+nonce)%(p-1)+1).toUInt64),(columns-1,(p-1).toUInt64)] | return false
        reducers := reducers.push r
      let mut targets := #[]
      for t in [:4200] do
        let mut entries := #[]
        for j in [:columns] do
          if (j*j+t*(j+3)+nonce)%5 == 0 then entries := entries.push (j,((j+t)%(p-1)+1).toUInt64)
        let some r := SparseRow.ofEntries field columns entries | return false
        targets := targets.push r
      let sugars := (Array.range (reducers.size+targets.size)).map fun i => (i*11+nonce)%89
      for independent in [false,true] do
        let limits : MatrixLimits := { delayedReduction := true,work := 2^40,packedBytes := 2^34 }
        let some expected := Elimination.attemptPortable field limits columns reducers targets sugars independent
          | return false
        if !sameAttempt (Elimination.attempt field limits columns reducers targets sugars independent) (some expected) then
          return false
        let cut : MatrixLimits := { limits with work := expected.stats.work-1 }
        if !sameAttempt (Elimination.attempt field cut columns reducers targets sugars independent)
            (Elimination.attemptPortable field cut columns reducers targets sugars independent) then return false
  return true

/-- The F4 producer forwards the option while retaining exact scalar behavior. -/
def producerChecks (nonce : Nat) : Bool := Id.run do
  let field : PrimeField := ⟨251,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩
  let context : Context := ⟨field,2,.grevlex⟩
  let generators : Array RawPolynomial := #[
    #[⟨#[2+nonce%7,0],250⟩,⟨#[0,1],1⟩],#[⟨#[1,1],249⟩,⟨#[0,0],1⟩]]
  let .candidate actual stats := computeWith context { route := .f4, delayedReduction := true } generators | return false
  let .candidate expected reference := computeWith context
    { route := .f4, delayedReduction := true,nativeRows := false,nativeMonomials := false } generators | return false
  return actual.polynomials == expected.polynomials && stats == reference


/-- Newly admitted reducer/target counts exercise real reductions. The optional
cap models the harness's smaller native work ceiling at its exact boundary. -/
def wideChecks (nonce : Nat) (cap : Nat := 2^48) (wide : Bool := false) : Option Nat := do
  let field : PrimeField := if wide then
    ⟨2147483647,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩
    else ⟨65521,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩
  let coefficient := field.modulus-1
  let columns := 2305
  let reducers ← (Array.range 1100).mapM fun h =>
    SparseRow.ofEntries field columns #[(h,1),(columns-1,coefficient)]
  let target ← SparseRow.ofEntries field columns
    (((Array.range 1100).map fun h => (h,(1:UInt64))).push (columns-1,coefficient))
  let targets := Array.replicate 80 target
  let sugars := (Array.range 1180).map fun i => (i+nonce%17)%101
  let limits : MatrixLimits := { delayedReduction := true }
  let mut work := 0
  for independent in [false,true] do
    let expected ← Elimination.attemptPortable field limits columns reducers targets sugars independent
    let actual := Elimination.attempt field limits columns reducers targets sugars independent
    if !sameAttempt actual (if expected.stats.work ≤ cap then some expected else none) then failure
    work := max work expected.stats.work
  return work

/-- Small delayed matrices also agree directly with fully scalar Lean updates,
including every joint-elimination row, label, alias and logical counter. -/
def scalarChecks (nonce : Nat) : Bool := Id.run do
  for field in Fixtures.fields do
    if field.modulus > 2 then
      for columns in [1,5,17,65] do
        let some (rs,ts) := rows field columns nonce | return false
        let limits : MatrixLimits := { delayedReduction := true }
        let sugars := (Array.range (rs.size+ts.size)).map (·+nonce%97)
        let actual := Elimination.run field limits columns rs ts false sugars true false
        let expected := eliminateWith field limits columns rs ts false sugars false
        if !same actual ⟨expected.result.map (fun e => (e,#[])),expected.stats⟩ then return false
  return true

/-- Dense preparation is charged only through its existing 65536-column
boundary even when a wider delayed frame is admitted. -/
def denseChecks (nonce : Nat) : Bool := Id.run do
  if USize.size != 2^64 then return true
  let field : PrimeField := ⟨2147483647,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩
  for columns in [256,65536,65537,131072] do
    let entries := ((Array.range 128).map fun i => (i,field.modulus-1)).push (169,1)
    let some row := SparseRow.ofEntries field columns entries | return false
    let limits : MatrixLimits := { delayedReduction := true,densePivots := true,work := 2^40 }
    let sugars := #[nonce%97,4,7]
    for independent in [false,true] do
      let some expected := Elimination.attemptPortable field limits columns #[row] #[row,row] sugars independent
        | return false
      let some actual := Elimination.attempt field limits columns #[row] #[row,row] sugars independent
        | return false
      if !same actual expected then return false
      let bytes := expected.stats.packedBytes+Elimination.delayedBytes field columns 1 2
      for work in [expected.stats.work-1,expected.stats.work] do
        for packedBytes in [bytes-1,bytes] do
          let tight := { limits with work,packedBytes }
          if !sameAttempt (Elimination.attempt field tight columns #[row] #[row,row] sugars independent)
              (Elimination.attemptPortable field tight columns #[row] #[row,row] sugars independent) then return false
  return true

/-- Reducer rows whose leading columns repeat, in the order signature-ordered
elimination supplies them. Outside packed and sparse F2 frames a repeated row is
reduced by the pivots before it and installed as a reducer pivot unless it
vanishes. Native rows, labels, aliases and counters equal the portable
provider's and the fully scalar Lean updates', with immediate, delayed and
dense-pivot accumulation, with helper threads for the targets that follow, in
both modes and at neighbouring budget cuts. Requested F2 frames still decline
repeated heads, and the shape bound counts every reducer after the first
repetition, which a cascade of reductions can reach. -/
def repeatedFailure (nonce : Nat) : Option String := Id.run do
  if USize.size != 2^64 then return none
  for field in Fixtures.fields do
    for columns in [1,5,17,65,257] do
      let some (rs,ts) := rows field columns nonce | return some "rows"
      let some (er,et) := rows field columns (nonce+7) | return some "rows"
      let reducers := ts ++ rs ++ ts.reverse
      let expectedReducers := et ++ er ++ et.reverse
      let targets := ts
      let expectedTargets := et
      let heads := reducers.filterMap fun r : SparseRow =>
        if r.size == 0 then none else some (Packed.read .u32 r.columns 0)
      let repeated := heads.toList.eraseDups.length != heads.size
      if columns ≥ 5 && !repeated then return some s!"distinct {field.modulus} {columns}"
      for limits in ([{ delayedReduction := true }, {}, { binaryPivots := true },
          { delayedReduction := true, densePivots := true },
          { delayedReduction := true, threads := 4 }] : List MatrixLimits) do
        for withTargets in [false,true] do
          let ts := if withTargets then targets else #[]
          let et := if withTargets then expectedTargets else #[]
          let sugars := (Array.range (reducers.size+ts.size)).map (fun i => (i*13+nonce)%97)
          for independent in [false,true] do
            let expected := Elimination.attemptPortable field limits columns expectedReducers et sugars independent
            let actual := Elimination.attempt field limits columns reducers ts sugars independent
            if !sameAttempt actual expected then return some s!"attempt {field.modulus} {columns} {withTargets} {independent} {actual.isSome} {expected.isSome}"
            if Elimination.binaryEnabled field limits then
              if repeated && expected.isSome then return some s!"binary {columns}"
              continue
            let some expected := expected | return some s!"declined {field.modulus} {columns} {withTargets} {independent}"
            let scalar := Elimination.run field limits columns expectedReducers et false sugars false independent
            if !same expected scalar then return some s!"scalar {field.modulus} {columns} {withTargets} {independent}"
            let scratch := if Elimination.delayedEnabled field limits then
              Elimination.delayedBytes field columns reducers.size ts.size else 0
            let bytes := expected.stats.packedBytes+scratch
            let tight : MatrixLimits := { limits with packedBytes := bytes,work := expected.stats.work }
            for budget in ([tight, { tight with work := expected.stats.work-1 },
                { tight with packedBytes := bytes-1 },
                { tight with outputEntries := expected.stats.outputEntries-1 }] : List MatrixLimits) do
              if !sameAttempt (Elimination.attempt field budget columns reducers ts sugars independent)
                  (Elimination.attemptPortable field budget columns expectedReducers et sugars independent) then
                return some s!"budget {field.modulus} {columns} {withTargets} {independent}"
  -- A repeated head whose pivot lands on the next reducer's head, and so on down
  -- a chain: every later reducer is reduced although its own head is unique.
  let field : PrimeField := ⟨7,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩
  let columns := 4096
  let some first := SparseRow.ofEntries field columns #[(0,1)] | return some "chain"
  let some second := SparseRow.ofEntries field columns #[(0,1),(1,1),(columns-1,1)] | return some "chain"
  let mut chain := #[first,second]
  for i in [1:150] do
    let some row := SparseRow.ofEntries field columns #[(i,1),(i+1,1),(columns-1,2)] | return some "chain"
    chain := chain.push row
  -- Its reference work exceeds the immediate frame's `2^20` cap, so the shape bound
  -- must refuse it before any charged work; the delayed frame admits it.
  if Elimination.fits field {} columns chain #[] #[] ||
      (Elimination.attempt field {} columns chain #[] #[] false).isSome then
    return some "chain admitted"
  let delayed : MatrixLimits := { delayedReduction := true }
  let some expected := Elimination.attemptPortable field delayed columns chain #[] #[] false |
    return some "chain declined"
  if !sameAttempt (Elimination.attempt field delayed columns chain #[] #[] false) (some expected) then
    return some "chain differs"
  if expected.stats.reductions < 150 || expected.stats.work ≤ 2^20 then return some "chain unreduced"
  -- Without the far column the same chain needs little reference work, so only
  -- the shape bound can refuse it in the immediate frame.
  let mut short := #[first]
  for i in [0:150] do
    let some row := SparseRow.ofEntries field columns #[(i,1),(i+1,1)] | return some "short"
    short := short.push row
  let some small := Elimination.attemptPortable field delayed columns short #[] #[] false |
    return some "short declined"
  if small.stats.work ≥ 2^20 then return some "short work"
  if Elimination.fits field {} columns short #[] #[] ||
      (Elimination.attempt field {} columns short #[] #[] false).isSome then
    return some "short admitted"
  -- Enough targets for several grouped jobs across four threads.
  let mut targets := #[]
  for j in [0:48] do
    let some row := SparseRow.ofEntries field columns #[(j,1),(j+3,2),(j+40,3)] | return some "targets"
    targets := targets.push row
  let threaded : MatrixLimits := { delayedReduction := true, threads := 4 }
  let sugars := (Array.range (short.size+targets.size)).map (· % 5)
  for independent in [false,true] do
    let expected := Elimination.attemptPortable field threaded columns short targets sugars independent
    if expected.isNone then return some "threaded declined"
    if !sameAttempt (Elimination.attempt field threaded columns short targets sugars independent) expected then
      return some s!"threaded {independent}"
  return none

def repeatedChecks (nonce : Nat) : Bool := (repeatedFailure nonce).isNone

end Hex.Groebner.DelayedConformance
