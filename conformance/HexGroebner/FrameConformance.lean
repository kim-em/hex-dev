/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import HexGroebner.Elimination
import HexGroebner.Fixtures

/-! Resumable delayed frames agree with their portable model at every pause.

Each native `Frame.resume` is compared with the portable `Frame.advance` from
the same saved state: cursor, slot map, pivots, remainders, rank, every counter
and status. Slices of zero pause after every validated row and at every
admissible elimination boundary (every reducer, and every target or every
sixteenth target). Alternate calls resume a
shared frame, which must be copied and left unchanged. The completed result
equals `attemptPortable` and the whole-frame native `attempt`, at thread
counts one and four and under budget cuts that decline the frame partway. -/

namespace Hex.Groebner.FrameConformance

open Elimination

private def sameRow (a b : SparseRow) : Bool :=
  a.columns == b.columns && a.coefficients == b.coefficients

private def samePivot (a b : Pivot) : Bool :=
  sameRow a.row b.row && a.fromTarget == b.fromTarget && a.derivation == b.derivation &&
    a.multiplier == b.multiplier && a.sugar == b.sugar

private def sameRemainder (a b : RemainderRow) : Bool :=
  sameRow a.row b.row && a.derivation == b.derivation && a.sugar == b.sugar

private def sameProgress (a b : Frame.Progress) : Bool :=
  a.row == b.row && a.checked == b.checked && a.slots == b.slots && a.rank == b.rank &&
    a.stats == b.stats &&
    a.status == b.status && a.pivots.size == b.pivots.size &&
    a.remainders.size == b.remainders.size &&
    (a.pivots.zip b.pivots).all (fun (x,y) => samePivot x y) &&
    (a.remainders.zip b.remainders).all (fun (x,y) => sameRemainder x y)

private def same (a b : Result) : Bool :=
  a.stats == b.stats &&
  match a.result,b.result with
  | .error a,.error b => a == b
  | .ok (a,ar),.ok (b,br) =>
    a.reducerRank == b.reducerRank && a.trace == b.trace &&
      a.rows.size == b.rows.size && ar.size == br.size &&
      (a.rows.zip b.rows).all (fun (x,y) => samePivot x y) &&
      (ar.zip br).all (fun (x,y) => sameRemainder x y)
  | _,_ => false

private def sameAttempt (a b : Option Result) : Bool :=
  match a,b with
  | none,none => true
  | some a,some b => same a b
  | _,_ => false

private def next (s : Nat) : Nat := (s*6364136223846793005+1442695040888963407)%2^64

/-- Seeded reducers with distinct heads (every third column is free), targets
with empty rows, repeats, reducer copies, and an optional far final column. -/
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

/-- Walk one frame: every native call against the portable continuation from
the same state, with alternate calls on a shared frame. Returns the native
result and the number of calls, or `none` on any mismatch. -/
private def walk (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (native portable : Array SparseRow × Array SparseRow) (sugars : Array Nat)
    (independent : Bool) (slice : Nat) : Option (Option Result × Nat) := Id.run do
  let (nr,nt) := native
  let (pr,pt) := portable
  let mut frame := Frame.start field limits columns nr nt sugars independent
  let model := Frame.startPortable field limits columns pr pt sugars independent
  if !sameProgress frame.progress model.progress then return none
  let input := model.input
  let mut state := model.progress
  let mut calls := 0
  for step in [:2*(nr.size+nt.size)+3] do
    if frame.progress.status != .running then break
    let expected := Frame.advance input state slice
    if step%2 == 1 then
      let held := frame
      frame := held.resume slice
      if !sameProgress held.progress state then return none
    else frame := frame.resume slice
    if !sameProgress frame.progress expected then return none
    state := expected
    calls := calls+1
  if frame.progress.status == .running then return none
  return some (frame.result,calls)

private def budgets (field : PrimeField) (base : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (expected : Result) : List MatrixLimits :=
  let bytes := expected.stats.packedBytes+delayedBytes field columns reducers.size targets.size
  let tight : MatrixLimits := { base with work := expected.stats.work,packedBytes := bytes }
  [tight,{ tight with work := expected.stats.work-1 },{ tight with work := expected.stats.work/2 },
    { tight with packedBytes := bytes-1 },
    { tight with outputEntries := expected.stats.outputEntries-1 },
    { tight with inputEntries := expected.stats.inputEntries-1 }]

/-- One shape: every slice, both modes, one and four threads and budget cuts.
Returns the largest number of native calls taken by a frame. -/
private def checkShape (field : PrimeField) (columns span targets nonce : Nat) : Option Nat := do
  let native ← rows field columns span targets nonce
  let portable ← rows field columns span targets nonce
  let sugars := (Array.range (native.1.size+native.2.size)).map fun i => (i*7+nonce)%53
  let mut calls := 0
  for independent in [false,true] do
    let base : MatrixLimits := { delayedReduction := true }
    let expected ← attemptPortable field base columns portable.1 portable.2 sugars independent
    let mut cases : List MatrixLimits := [base,{ base with threads := 4 }]
    for budget in budgets field base columns portable.1 portable.2 expected do
      cases := cases ++ [budget,{ budget with threads := 4 }]
    for limits in cases do
      let reference := attemptPortable field limits columns portable.1 portable.2 sugars independent
      let whole := attempt field limits columns native.1 native.2 sugars independent
      if !sameAttempt whole reference then failure
      for slice in [0,1,37,1000,2^60] do
        let (result,count) ← walk field limits columns native portable sugars independent slice
        if !sameAttempt result reference then failure
        calls := max calls count
      if !sameAttempt (Frame.start field limits columns native.1 native.2 sugars independent).finish
          reference then failure
  -- Borrowed inputs remain unchanged.
  if !((native.1.zip portable.1).all fun (a,b) => sameRow a b) ||
      !((native.2.zip portable.2).all fun (a,b) => sameRow a b) then failure
  return calls

/-- Delayed prime frames at every coefficient width. Target counts cover
unbatched frames, a batched frame paused at sixteen-target boundaries, and a
frame whose jobs wrap the grouped ring several times. -/
def frameChecks (nonce : Nat) : Bool := Id.run do
  if USize.size != 2^64 then return true
  let nonce := nonce%2^32
  for field in Fixtures.fields do
    if field.modulus > 2 then
      for (columns,targets) in [(1,9),(40,7),(97,40),(150,40),(301,100)] do
        let some calls := checkShape field columns 400 targets nonce | return false
        -- Zero slices pause at every admissible boundary, so frames take many calls.
        if columns ≥ 40 && calls < 8 then return false
  return true

/-- A declined frame stays declined and a completed frame stays complete. -/
def terminalChecks (nonce : Nat) : Bool := Id.run do
  if USize.size != 2^64 then return true
  let some field := Fixtures.fields.find? (·.modulus == 65521) | return false
  let some (rs,ts) := rows field 97 400 40 nonce | return false
  let sugars := (Array.range (rs.size+ts.size)).map (·%11)
  let limits : MatrixLimits := { delayedReduction := true }
  let done := (Frame.loop (2*(rs.size+ts.size)+2) (Frame.start field limits 97 rs ts sugars false) 0)
  if done.progress.status != .complete then return false
  let again := done.resume 0
  if !sameProgress again.progress done.progress ||
      !sameAttempt again.result done.result then return false
  let refused := Frame.start field { limits with work := 10 } 97 rs ts sugars false
  if refused.progress.status != .declined || (refused.resume 0).progress.status != .declined ||
      refused.result.isSome then return false
  -- Frames are only admitted for delayed prime fields.
  let ordinary := Frame.start field {} 97 rs ts sugars false
  return ordinary.progress.status == .declined

/-- Frames without rows, or with only empty targets, complete in one call. -/
def emptyChecks : Bool := Id.run do
  if USize.size != 2^64 then return true
  for field in Fixtures.fields do
    if field.modulus > 2 then
      for columns in [1,5] do
        for targets in [(#[] : Array SparseRow),#[{},{}]] do
          let sugars := targets.map fun _ => 3
          for independent in [false,true] do
            let limits : MatrixLimits := { delayedReduction := true }
            let reference := attemptPortable field limits columns #[] targets sugars independent
            if reference.isNone then return false
            for slice in [0,2^60] do
              let some (result,_) := walk field limits columns (#[],targets) (#[],targets) sugars
                  independent slice | return false
              if !sameAttempt result reference then return false
            if !sameAttempt (Frame.start field limits columns #[] targets sugars independent).finish
                reference then return false
  return true

/-- Dense-pivot preparation in resumed frames: preparation admitted and
charged, refused by the parent allowance, and admitted by the parent but beyond
the frame caps, at every pause. -/
def denseChecks (nonce : Nat) : Bool := Id.run do
  if USize.size != 2^64 then return true
  let field : PrimeField := ⟨2147483647,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩
  for columns in [256,65536,65537] do
    let entries := ((Array.range 128).map fun i => (i,field.modulus-1)).push (169,1)
    let some row := SparseRow.ofEntries field columns entries | return false
    let some other := SparseRow.ofEntries field columns #[(200,1),(columns-1,5)] | return false
    let reducers := #[row,other]
    let targets := #[row,row,other]
    let limits : MatrixLimits := { delayedReduction := true,densePivots := true,work := 2^40 }
    let sugars := #[nonce%97,4,7,2,9]
    for independent in [false,true] do
      let some expected := attemptPortable field limits columns reducers targets sugars independent
        | return false
      let bytes := expected.stats.packedBytes+delayedBytes field columns 2 3
      let mut cases := [limits]
      for work in [expected.stats.work-1,expected.stats.work] do
        for packedBytes in [bytes-1,bytes] do
          cases := cases ++ [{ limits with work,packedBytes }]
      for tight in cases do
        let reference := attemptPortable field tight columns reducers targets sugars independent
        for slice in [0,1,2^60] do
          let some (result,_) := walk field tight columns (reducers,targets) (reducers,targets) sugars
              independent slice | return false
          if !sameAttempt result reference then return false
  return true

#guard frameChecks 0
#guard terminalChecks 0
#guard emptyChecks
#guard denseChecks 0

end Hex.Groebner.FrameConformance
