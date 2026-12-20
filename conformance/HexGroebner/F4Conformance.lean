/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner
public meta import HexGroebner

public section

/-!
Oracle: none (core); independent basis oracles consume the fixture emitter.
Mode: always.
Covered operations: raw normalization, packed polynomial arithmetic, symbolic
preprocessing, deterministic F4, normal forms, and cumulative-state resumption.
Covered properties: canonical zero/unit conventions, completed S-pair work,
monic sorted reduced output, scalar-preserving remainders and exhaustion.
Covered edge cases: zero variables, duplicate/zero generators, nonmonic inputs,
characteristic two, inhomogeneous and positive-dimensional systems, lex order,
block elimination orders,
and missing final S-pairs.
-/

namespace Hex.Groebner.F4Conformance

local instance : BEq (Except String (Array RawPolynomial)) where
  beq a b := match a, b with
    | .ok x, .ok y => x == y
    | .error x, .error y => x == y
    | _, _ => false

private def field : PrimeField := ⟨7, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩
private def context : Context := ⟨field, 2, .grevlex⟩

private def input : Array RawPolynomial := #[
  #[⟨#[2, 0], 1⟩, ⟨#[0, 1], 6⟩],
  #[⟨#[1, 1], 1⟩, ⟨#[0, 0], 6⟩]]

private def minimalInput : Computation (Array BasisElement) := do
  let a ← Polynomial.normalize context {} 0 #[⟨#[2,1],1⟩]
  let b ← Polynomial.normalize context {} 1 #[⟨#[1,0],1⟩]
  let c ← Polynomial.normalize context {} 2 #[⟨#[0,1],1⟩]
  Computation.queueSupport {} a.support
  return #[⟨a,11⟩,⟨b,22⟩,⟨a,33⟩,⟨c,44⟩]

private def tableState (table : MonomialTable) :=
  (table.arity,table.width.bytes,table.count,table.exponents,table.metadata,
    table.workspace,table.index.slots,table.hashBits,table.work)

/-- For `[x²y,x,x²y,y]`, only `x,y` survive: the degree order `x,y,x²y,x²y`
costs four work units, then exactly five comparisons cost three each. Check every exhaustion cut, nonzero initial work,
duplicate ties, carried labels, an empty basis, and immutable shared scratch. -/
def minimalPrefixes : Bool := Id.run do
  let (result, workspace) := minimalInput.run { table := { arity := 2 } }
  let .ok basis := result | return false
  let payload := fun g : BasisElement =>
    (g.polynomial.support,g.polynomial.coefficients,g.sugar)
  for initial in #[0,4,37] do
    for budget in [:initial+37] do
      let statistics : Statistics := {
        work := initial, allocatedBytes := 19, pairs := 23, rounds := 29, matrixRows := 31 }
      let state := { workspace with statistics }
      let limits : Limits := { route := .f4, work := budget, packedBytes := 0 }
      let (actual, out) := (Computation.minimal context limits basis (·.polynomial)).run state
      let expectedWork := if budget - initial < 12 then initial + 3*((budget-initial)/3)
        else initial + 4 + 3*min 5 ((budget-initial-4)/3)
      if out.statistics != { statistics with work := expectedWork } ||
          tableState out.table != tableState state.table ||
          out.support.bits != state.support.bits || out.support.queue != state.support.queue then
        return false
      match actual with
      | .ok rows =>
        if budget < initial+19 || rows.map payload != #[payload basis[1]!,payload basis[3]!] then
          return false
      | .error (.exhausted .work) => if budget ≥ initial+19 then return false
      | _ => return false
      let wrapped := basis.zipIdx.map fun (g,i) => (g,100+i)
      let (actual, out) := (Computation.minimal context limits wrapped (·.1.polynomial)).run state
      if out.statistics != { statistics with work := expectedWork } then return false
      match actual with
      | .ok rows =>
        if budget < initial+19 || rows.map (·.2) != #[101,103] then return false
      | .error (.exhausted .work) => if budget ≥ initial+19 then return false
      | _ => return false
      let (empty, out) := (Computation.minimal context limits (#[] : Array BasisElement)
        (·.polynomial)).run state
      match empty with
      | .ok rows => if !rows.isEmpty || out.statistics != statistics then return false
      | _ => return false
  return true

#guard minimalPrefixes

private def orderInput : Computation (Array BasisElement) := do
  let a ← Polynomial.normalize context {} 0 #[⟨#[2,0],1⟩]
  let b ← Polynomial.normalize context {} 1 #[⟨#[1,0],1⟩]
  let c ← Polynomial.normalize context {} 2 #[⟨#[0,2],1⟩]
  return #[⟨a,1⟩,⟨b,2⟩,⟨c,3⟩,⟨b,4⟩,⟨c,5⟩]

/-- For `[x²,x,y²,x,y²]`, the degree order visits positions `1,3,0,2,4`: it
keeps the first `x` and the first `y²` of each tie, and redundant leading
monomials leave the retained set, so the order's five units and exactly seven
comparisons of three units each are charged. -/
def minimalOrder : Bool := Id.run do
  let (result, workspace) := orderInput.run { table := { arity := 2 } }
  let .ok basis := result | return false
  let state := { workspace with statistics := {} }
  let limits : Limits := { route := .f4, work := 1000, packedBytes := 0 }
  let (actual, out) := (Computation.minimal context limits basis (·.polynomial)).run state
  match actual with
  | .ok rows => rows.map (·.sugar) == #[2,3] && out.statistics.work == 26
  | _ => false

#guard minimalOrder

/-- One reducer `x`, then targets `1` and `x`: one free target pivot,
one pivot application and one zero row. No complete F4 computation is involved. -/
private def countMatrix (limits : Limits) : Computation Unit := do
  let x ← Polynomial.normalize context limits 0 #[⟨#[1,0],1⟩]
  let unit ← Polynomial.normalize context limits 1 #[⟨#[0,0],1⟩]
  let matrix ← SymbolicMatrix.prepare context limits #[⟨x,1⟩] #[⟨x,1⟩,⟨unit,0⟩]
  let rows ← matrix.eliminate context limits
  if rows.size != 1 || rows[0]!.polynomial.toRaw field (← get).table != #[⟨#[0,0],1⟩] then
    throw (.matrix .rowUpdate)

private def counts (s : Statistics) : Bool :=
  s.matrixCalls == 1 && s.matrixRows == 3 && s.matrixTargets == 2 &&
    s.matrixReductions == 1 && s.matrixZeroRows == 1

private def matrixCounts (native : Bool) : Bool := Id.run do
  let limits : Limits := { route := .f4, nativeRows := native }
  let (result, workspace) := (countMatrix limits).run { table := { arity := 2 }, statistics := {} }
  if !result.isOk || !counts workspace.statistics then return false
  -- Final pivot ordering charges two columns, followed by one support-translation unit.
  -- Leave only one ordering unit: the completed reduction/zero prefix survives.
  let capped := { limits with work := workspace.statistics.work-2 }
  let (result, failed) := (countMatrix capped).run { table := { arity := 2 }, statistics := {} }
  return match result with
    | .error (.exhausted .work) => counts failed.statistics &&
        failed.statistics.work == workspace.statistics.work-3
    | _ => false

#guard matrixCounts false
#guard matrixCounts true

private def result (context : Context) (input : Array RawPolynomial) :
    Except String (Array RawPolynomial) :=
  match computeWith context { route := .f4 } input with
  | .candidate candidate _ => .ok candidate.polynomials
  | .internal error _ => .error (reprStr error)
  | .invalid error _ => .error (reprStr error)
  | .exhausted resource _ => .error (reprStr resource)
  | .representation error _ => .error (reprStr error)

/-- info: Except.ok #[#[{ exponents := #[2, 0], coefficient := 1 }, { exponents := #[0, 1], coefficient := 6 }], #[{ exponents := #[1, 1], coefficient := 1 }, { exponents := #[0, 0], coefficient := 6 }], #[{ exponents := #[0, 2], coefficient := 1 }, { exponents := #[1, 0], coefficient := 6 }]] -/
#guard_msgs (whitespace := lax) in #eval result context input

#guard result context #[] == .ok #[]

-- Elimination: with `t` in the leading block of `(dp(1),dp(2))`, the basis of
-- `(x - t², y - t³)` meets `𝔽₇[x, y]` in the implicit equation `x³ - y²`.
#guard match result ⟨field, 3, .block [(.grevlex, 1)] .grevlex⟩ #[
    #[⟨#[0, 1, 0], 1⟩, ⟨#[2, 0, 0], 6⟩], #[⟨#[0, 0, 1], 1⟩, ⟨#[3, 0, 0], 6⟩]] with
  | .ok basis => basis.filter (·.all (·.exponents[0]! == 0)) == #[#[⟨#[0, 3, 0], 1⟩, ⟨#[0, 0, 2], 6⟩]]
  | .error _ => false
#guard result context #[#[], #[]] == .ok #[]
#guard result ⟨field, 0, .lex⟩ #[#[⟨#[], 3⟩]] == .ok #[#[⟨#[], 1⟩]]
#guard result ⟨field, 0, .grevlex⟩ #[#[], #[]] == .ok #[]
#guard result context #[#[⟨#[0, 0], 2⟩], input[0]!] == .ok #[#[⟨#[0, 0], 1⟩]]
#guard result context (input ++ input ++ #[#[]]) == result context input
#guard result ⟨field, 2, .lex⟩ input == .ok #[
  #[⟨#[1, 0], 1⟩, ⟨#[0, 2], 6⟩],
  #[⟨#[0, 3], 1⟩, ⟨#[0, 0], 6⟩]]

#guard match computeWith context { route := .f4, rounds := 0 } input with
  | .exhausted .rounds state =>
    match resumeWith { route := .f4 } state with
    | .candidate candidate statistics =>
      .ok candidate.polynomials == result context input &&
        statistics.work ≥ state.workspace.statistics.work && statistics.rounds > 0
    | _ => false
  | _ => false

#guard match computeWith context { route := .f4, work := 50 } input with
  | .exhausted .work state =>
    match resumeWith { route := .f4 } state with
    | .candidate candidate statistics =>
      .ok candidate.polynomials == result context input && statistics.work > state.workspace.statistics.work
    | _ => false
  | _ => false

#guard match computeWith context { route := .f4, packedBytes := 0 } input with
  | .exhausted .packedBytes state =>
    state.workspace.statistics.work > 0 && state.workspace.statistics.work < 100000000 &&
    match resumeWith { route := .f4 } state with
    | .candidate candidate _ => .ok candidate.polynomials == result context input
    | _ => false
  | _ => false

#guard match computeWith context { route := .f4, monomials := 1 } input with
  | .exhausted .monomials state =>
    match resumeWith { route := .f4 } state with
    | .candidate candidate _ => .ok candidate.polynomials == result context input
    | _ => false
  | _ => false

#guard match computeWith context { route := .f4 } #[#[⟨#[1], 0⟩]] with
  | .invalid (.arity 0 0) _ => true
  | _ => false
#guard match computeWith context { route := .f4 } #[#[⟨#[1, 0], 7⟩]] with
  | .invalid (.coefficient 0 0) _ => true
  | _ => false

#guard match computeWith context { route := .f4, work := 150 } input 37 with
  | .exhausted .work state =>
    match resumeWith { route := .f4, nativeRows := false } state with
    | .candidate candidate _ => .ok candidate.polynomials == result context input && candidate.randomState == 37
    | _ => false
  | _ => false

-- Matrix extraction must undo monic normalization for ordinary remainders.
#guard let calculation : Computation RawPolynomial := do
    let divisor ← Polynomial.normalize context {} 0 #[⟨#[1, 0], 1⟩, ⟨#[0, 0], 6⟩]
    let p ← Polynomial.normalize context {} 1 #[⟨#[2, 0], 3⟩, ⟨#[0, 1], 2⟩]
    let r ← Polynomial.remainder context {} #[⟨divisor, 1⟩] p
    return r.toRaw field (← get).table
  match calculation.run { table := { arity := 2 }, statistics := {} } with
  | (.ok r, _) => r == #[⟨#[0, 1], 2⟩, ⟨#[0, 0], 3⟩]
  | _ => false

private def budgets (context : Context) (input : Array RawPolynomial) : Bool := Id.run do
  -- Plain F4's budgets.
  let base : Limits := { route := .f4 }
  let expected := result context input
  let agrees := fun candidate => .ok candidate.polynomials == expected && candidate.randomState == 37
  let resume := fun state => match resumeWith base state with
    | .candidate candidate _ => agrees candidate
    | _ => false
  let boundaries : Array (Limits × F4Resource) := #[
    ({ base with work := 0 }, .work), ({ base with packedBytes := 0 }, .packedBytes),
    ({ base with monomials := 0 }, .monomials), ({ base with pairs := 0 }, .pairs),
    ({ base with rounds := 0 }, .rounds), ({ base with matrixEntries := 0 }, .matrixEntries),
    ({ base with matrixRows := 0 }, .matrixRows), ({ base with basis := 0 }, .basis),
    ({ base with variables := 0 }, .variables)]
  for (limits, resource) in boundaries do
    match computeWith context limits input 37 with
    | .exhausted r state => if r != resource || !resume state then return false
    | _ => return false
  let statistics := match computeWith context base input 37 with
    | .candidate _ statistics => statistics
    | _ => {}
  let total := statistics.work
  if total == 0 then return false
  let mut failedRound := false
  -- Every work boundary includes failures after selection has popped pairs.
  for work in [:total + 1] do
    match computeWith context { base with work } input 37 with
    | .candidate candidate _ => if !agrees candidate then return false
    | .exhausted .work state =>
      failedRound := failedRound || (state.workspace.statistics.rounds > 0 &&
        state.checkpoint.phase == .pairs)
      if !resume state then return false
    | _ => return false
  for bytes in [:2000:23] do
    match computeWith context { base with packedBytes := bytes } input 37 with
    | .candidate candidate _ => if !agrees candidate then return false
    | .exhausted .packedBytes state => if !resume state then return false
    | _ => return false
  let campaigns : Array (F4Resource × Nat) := #[
    (.pairs, statistics.pairs), (.matrixRows, statistics.matrixRows),
    (.matrixEntries, statistics.matrixEntries), (.basis, 5), (.monomials, 12),
    (.rounds, statistics.rounds)]
  for (resource, maximum) in campaigns do
    let mut later := false
    for value in [:maximum + 1] do
      let limits : Limits := match resource with
        | .pairs => { base with pairs := value }
        | .matrixRows => { base with matrixRows := value }
        | .matrixEntries => { base with matrixEntries := value }
        | .basis => { base with basis := value }
        | .monomials => { base with monomials := value }
        | .rounds => { base with rounds := value }
        | _ => base
      match computeWith context limits input 37 with
      | .candidate candidate _ => if !agrees candidate then return false
      | .exhausted r state =>
        if r != resource || !resume state then return false
        later := later || state.workspace.statistics.rounds > 0
      | _ => return false
    if !later then return false
  return failedRound

#guard budgets context input

#guard match computeWith { context with order := .lex } {} input,
    computeWith { context with order := .lex } { gebauerMoller := false } input with
  | .candidate actual stats, .candidate reference previous =>
    actual.polynomials == reference.polynomials && stats.pairs < previous.pairs
  | _, _ => false

#guard budgets { context with order := .lex } input

-- Empty generators still consume work proportional to the outer input size.
#guard match computeWith context { route := .f4, work := 20 } (Array.replicate 100 #[]) with
  | .exhausted .work _ => true
  | _ => false

-- An ordinary importing client cannot replace the identity of a checkpoint.
#check_failure fun (s : ResumeState) => ({ s with context := context } : ResumeState)
#check_failure ResumeState.mk

-- Check ordering, multiplicity and structural persistence against an
-- independently sorted array, including equal sugars with different indices.
private def queueAgreement : Bool := Id.run do
  let calculation : Computation Bool := do
    let mut queue : PairQueue := {}
    let mut expected : Array (Nat × Nat × Nat) := #[]
    for i in [:300] do
      let pair : QueuedPair := ⟨i % 17, i, (i * 37) % 23, (i * 37) % 23⟩
      queue ← queue.push {} pair
      expected := expected.push (pair.sugar, pair.left, pair.right)
    let saved := queue
    expected := expected.qsort (fun a b =>
      a.1 < b.1 || (a.1 == b.1 &&
        (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2))))
    for key in expected do
      let (pair, next) ← queue.pop {}
      queue := next
      match pair with
      | none => return false
      | some pair =>
        if (pair.sugar, pair.left, pair.right) != key then return false
    return queue.heap.isEmpty && saved.heap.size == 300 &&
      saved.heap.first?.any (fun p => (p.sugar, p.left, p.right) == expected[0]!)
  match calculation.run { table := { arity := 0 }, statistics := {} } with
  | (.ok ok, _) => ok
  | _ => false

#guard queueAgreement

-- A flat exhaustive scan is independent of trie paths, masks and degree filters.
private def reducerLookup : Bool := Id.run do
  for variables in [0, 1, 3, 7] do
    let context : Context := ⟨field, variables, .grevlex⟩
    let limits : Limits := { route := .f4, work := 1000000000 }
    let trial : Computation Bool := do
      let boundaries : Array Nat := #[0, 1, 2, 3, 255, 256, 65535, 65536, 4294967295]
      let mut basis : Array BasisElement := #[⟨{}, 0⟩]
      for k in [:72] do
        let powers := (Array.range variables).map fun i => boundaries[((k % 18) / (i + 1) + i) % boundaries.size]!
        let mut raw : RawPolynomial := #[⟨powers, 1⟩]
        if k % 3 == 0 then raw := raw.push ⟨Array.replicate variables 0, 1⟩
        let p ← Polynomial.normalize context limits k raw
        basis := basis.push ⟨p, 0⟩
      let index ← ReducerIndex.build context limits basis
      for k in [:100] do
        let powers := (Array.range variables).map fun i => boundaries[(k / (i + 1) + 2 * i) % boundaries.size]!
        let monomial ← Computation.intern limits (powers.map Nat.toUInt64)
        let table := (← get).table
        let mut expected : Array Nat := #[]
        for i in [:basis.size] do
          let p := basis[i]!.polynomial
          if p.size == 0 then continue
          let leading := p.monomial 0
          let divides := (Array.range variables).all fun j => table.exponent leading j ≤ powers[j]!.toUInt64
          if !divides then continue
          let mut representative := true
          for j in [:basis.size] do
            let q := basis[j]!.polynomial
            if q.size != 0 && q.monomial 0 == leading &&
                (q.size < p.size || (q.size == p.size && j < i)) then
              representative := false
          if representative then expected := expected.push i
        let divisors ← index.divisors context limits monomial
        if divisors.size != expected.size || !expected.all divisors.contains then return false
        let (plain, _) := ReducerIndex.findPortable context index basis table monomial 0 limits.work false
        let selected ← index.find context limits basis monomial
        match plain with
        | .ok reference => if selected != reference then return false
        | .error _ => return false
        match selected with
        | none => if !expected.isEmpty then return false
        | some i =>
          if !expected.contains i then return false
          let p := basis[i]!.polynomial
          for j in expected do
            let q := basis[j]!.polynomial
            if q.size < p.size || (q.size == p.size && table.degree (q.monomial 0) > table.degree (p.monomial 0)) then
              return false
      return true
    match trial.run { table := { arity := variables }, statistics := {} } with
    | (.ok true, _) => pure ()
    | _ => return false
  return true

#guard reducerLookup

-- Pair-set regressions distinguish proper LCM dependencies from equality and
-- from completed zero reductions. They test the queue state itself, not just
-- monomial systems whose S-polynomials happen to vanish.
private def pairCriteria (scheduling : Scheduling) : Bool := Id.run do
  let context : Context := ⟨field, 2, .grevlex⟩
  let limits : Limits := { route := .f4, scheduling }
  let setup (powers : Array (Array Nat)) : Computation (Array BasisElement) := do
    let mut basis := #[]
    for i in [:powers.size] do
      let p ← Polynomial.normalize context limits i #[⟨powers[i]!, 1⟩]
      basis := basis.push ⟨p, 0⟩
    return basis
  let proper : Computation Bool := do
    let basis ← setup #[#[2, 1], #[1, 2], #[1, 1]]
    let index ← ReducerIndex.build context limits basis
    let lcm ← Computation.combine limits .lcm (basis[0]!.polynomial.monomial 0)
      (basis[1]!.polynomial.monomial 0)
    let pair : CriticalPair := ⟨0, 1, lcm, 0, 0⟩
    let queue ← ({} : PairQueue).push limits ⟨0, 1, 0, 0⟩
    if (← queue.chain context limits index basis pair) != .proper then return false
    if (← queue.chain context { limits with gebauerMoller := false } index basis pair) != .keep then return false
    let (selected, queue) ← queue.select context limits index basis
    return selected.isEmpty && queue.heap.isEmpty && !queue.resolved.contains (PairQueue.key 0 1)
  let equal : Computation Bool := do
    let basis ← setup #[#[2, 0], #[1, 1], #[0, 1]]
    let index ← ReducerIndex.build context limits basis
    let lcm ← Computation.combine limits .lcm (basis[0]!.polynomial.monomial 0)
      (basis[1]!.polynomial.monomial 0)
    let pair : CriticalPair := ⟨0, 1, lcm, 0, 0⟩
    let queue ← ({} : PairQueue).install context limits basis 2
    if (← queue.chain context limits index basis pair) != .keep then return false
    let queue ← queue.resolve limits 1 2
    return (← queue.chain context limits index basis pair) == .resolved
  let product : Computation Bool := do
    let basis ← setup #[#[1, 1], #[0, 1], #[1, 0]]
    let queue ← ({} : PairQueue).install context limits basis 2
    let statistics := (← get).statistics
    -- The product pair (1, 2) is resolved and forms no LCM group, so the pair
    -- (0, 2) with the same LCM is queued rather than counted as its duplicate.
    return queue.heap.size == 1 && queue.heap.first?.any (fun p => p.left == 0 && p.right == 2) &&
      queue.resolved.contains (PairQueue.key 1 2) && !queue.resolved.contains (PairQueue.key 0 2) &&
      statistics.gmPairs == 0 && statistics.productPairs == 1 && queue.active == #[1, 2]
  let dominated : Computation Bool := do
    let basis ← setup #[#[2, 1], #[2, 0], #[1, 0], #[1, 1]]
    let queue ← ({} : PairQueue).install context limits basis 3
    return queue.heap.size == 1 && queue.heap.first?.any (fun p => p.left == 2 && p.right == 3) &&
      queue.resolved.isEmpty && (← get).statistics.gmPairs == 2
  let multiple : Computation Bool := do
    let basis ← setup #[#[2, 1], #[1, 2], #[1, 1], #[1, 0]]
    let mut queue : PairQueue := {}
    for new in [:basis.size] do queue ← queue.install context limits basis new
    if queue.heap.size != 4 then return false
    let index ← ReducerIndex.build context limits basis
    let mut selectedCount := 0
    for _ in [:4] do
      let (selected, next) ← queue.select context limits index basis
      selectedCount := selectedCount + selected.size
      queue := next
    return selectedCount == 3 && queue.heap.isEmpty && queue.resolved.isEmpty &&
      (← get).statistics.gmPairs == 1 && (← get).statistics.pairs == 4 &&
      queue.active == #[3] && queue.frontier == 4
  -- A new element whose leading monomial an eligible one divides gets its pairs
  -- but does not become eligible; the cached leads follow the eligible indices.
  let redundant : Computation Bool := do
    let basis ← setup #[#[1, 0], #[2, 0]]
    let mut queue : PairQueue := {}
    for new in [:basis.size] do queue ← queue.install context limits basis new
    return queue.active == #[0] && queue.frontier == 2 && queue.heap.size == 1 &&
      queue.leads == #[basis[0]!.polynomial.monomial 0]
  for trial in [proper, equal, product, dominated, multiple, redundant] do
    match trial.run { table := { arity := 2 }, statistics := {} } with
    | (.ok true, _) => pure ()
    | _ => return false
  return true

#guard pairCriteria .degree
#guard pairCriteria .sugar

private def retirementInput : Array RawPolynomial := #[
  #[⟨#[3,1],1⟩, ⟨#[0,0],1⟩], #[⟨#[2,1],1⟩, ⟨#[1,0],1⟩],
  #[⟨#[1,1],1⟩, ⟨#[0,1],1⟩], #[⟨#[3,0],1⟩, ⟨#[0,2],1⟩]]

/-- Equal-LCM replacement chains must retain the connecting obligations even
when the omitted S-polynomial is nonzero and irreducible by these leading terms. -/
private def retirementPairs : Bool := Id.run do
  let context := { context with order := TermOrder.lex }
  let limits : Limits := { route := .f4 }
  let trial : Computation Bool := do
    let raw := retirementInput
    let mut basis := #[]
    for i in [:raw.size] do
      let p ← Polynomial.normalize context limits i raw[i]!
      basis := basis.push ⟨p, 0⟩
    let mut queue : PairQueue := {}
    for i in [:basis.size] do queue ← queue.install context limits basis i
    if queue.active != #[2,3] || queue.frontier != 4 || queue.heap.size != 3 then return false
    let repeated ← queue.install context limits basis 1
    if repeated.active != queue.active || repeated.frontier != queue.frontier ||
        repeated.heap.size != 4 then return false
    let s ← Polynomial.sPolynomial context limits basis[0]!.polynomial basis[3]!.polynomial
    if s.size != 2 then return false
    let table := (← get).table
    for g in basis do
      for k in [:s.size] do
        if table.divides (g.polynomial.monomial 0) (s.monomial k) then return false
    let mut keys : Array (Nat × Nat) := #[]
    for _ in [:3] do
      let (pair, next) ← queue.pop limits
      queue := next
      let some pair := pair | return false
      keys := keys.push (PairQueue.key pair.left pair.right)
    return keys.contains (0,1) && keys.contains (1,2) && keys.contains (2,3) &&
      !keys.contains (0,3) && !keys.contains (1,3) && queue.resolved.isEmpty
  match trial.run { table := { arity := 2 }, statistics := {} } with
  | (.ok answer, _) => answer
  | _ => false

#guard retirementPairs

private def retirementChain : Bool := Id.run do
  let context := { context with order := TermOrder.lex }
  -- Descending leading terms preserve the chain; pairing any of its three
  -- members with y³ gives the same LCM xy³.
  let generators : Array RawPolynomial := #[
    #[⟨#[1,3],1⟩,⟨#[0,0],1⟩], #[⟨#[1,2],1⟩,⟨#[1,0],1⟩],
    #[⟨#[1,1],1⟩,⟨#[0,1],1⟩], #[⟨#[0,3],1⟩,⟨#[0,0],1⟩]]
  for scheduling in [Scheduling.degree,.sugar] do
    match (F4.step context { scheduling } generators {}).run { table := { arity := 2 }, statistics := {} } with
    | (.ok initial, workspace) =>
      if initial.basis.map (fun g => g.polynomial.toRaw context.field workspace.table) != generators ||
          initial.queue.active != #[2,3] || initial.queue.frontier != 4 ||
          workspace.statistics.pairs != 3 || workspace.statistics.gmPairs != 0 then return false
    | _ => return false
    match computeWith context { route := .f4, scheduling } generators,
        computeWith context { route := .f4, scheduling,gebauerMoller := false } generators with
    | .candidate actual statistics, .candidate reference referenceStats =>
      if actual.polynomials != reference.polynomials || statistics.pairs ≥ referenceStats.pairs then return false
    | _, _ => return false
  return true

#guard retirementChain

/-- The degree-6 Reimer-style system over GF(65537) in five variables. -/
private def reimer : Context × Array RawPolynomial := Id.run do
  let field : PrimeField := ⟨65537, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩
  let context : Context := ⟨field, 5, .grevlex⟩
  let mut generators : Array RawPolynomial := #[]
  for degree in [2:7] do
    let mut polynomial : RawPolynomial := #[]
    for i in [:5] do
      polynomial := polynomial.push ⟨(Array.replicate 5 0).set! i degree,
        if i % 2 == 0 then 2 else field.modulus - 2⟩
    polynomial := polynomial.push ⟨Array.replicate 5 0, field.modulus - 1⟩
    generators := generators.push polynomial
  return (context, generators)

/-- Retiring unrelated leading monomials loses the S-pair producing `xz²`.
This is in the ordinary characteristic-two polynomial ring. -/
private def retirementBasis (scheduling : Scheduling) : Bool := Id.run do
  let field : PrimeField := ⟨2, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩
  let context : Context := ⟨field, 3, .lex⟩
  let generators : Array RawPolynomial := #[
    #[⟨#[0,1,1],1⟩], #[⟨#[1,1,0],1⟩,⟨#[1,0,1],1⟩], #[⟨#[0,2,0],1⟩]]
  let expected : Array RawPolynomial := #[
    #[⟨#[1,1,0],1⟩,⟨#[1,0,1],1⟩], #[⟨#[1,0,2],1⟩],
    #[⟨#[0,2,0],1⟩], #[⟨#[0,1,1],1⟩]]
  match computeWith context { route := .f4, scheduling } generators with
  | .candidate candidate _ => candidate.polynomials == expected
  | _ => false

#guard retirementBasis .degree
#guard retirementBasis .sugar

private def strategyResume : Bool := Id.run do
  let context := { context with order := TermOrder.lex }
  let expected := result context input
  let mut gapCheckpoint := false
  let mut retiredCheckpoint := false
  for (strategy, batchInterreduce) in [(false, false), (false, true), (true, false), (true, true)] do
    let total := match computeWith context { route := .f4, gebauerMoller := strategy, batchInterreduce } input with
      | .candidate _ statistics => statistics.work
      | _ => 0
    if total == 0 then return false
    for work in [:total] do
      match computeWith context { route := .f4, work, gebauerMoller := strategy, batchInterreduce } input 37 with
      | .candidate candidate _ => if .ok candidate.polynomials != expected then return false
      | .exhausted .work state =>
        let queue := state.checkpoint.queue
        retiredCheckpoint := retiredCheckpoint || (strategy && queue.active.size < queue.frontier)
        gapCheckpoint := gapCheckpoint || (!strategy && queue.frontier < state.checkpoint.basis.size)
        match resumeWith { route := .f4, gebauerMoller := !strategy, batchInterreduce := !batchInterreduce } state with
        | .candidate candidate statistics =>
          if .ok candidate.polynomials != expected || candidate.randomState != 37 ||
              statistics.work < state.workspace.statistics.work then return false
        | _ => return false
      | _ => return false
  return retiredCheckpoint && gapCheckpoint

#guard strategyResume

private def doubleStrategyResume : Bool := Id.run do
  let context := { context with variables := 3,order := TermOrder.lex }
  let generators : Array RawPolynomial := #[
    #[⟨#[2,0,0],1⟩,⟨#[0,1,0],6⟩], #[⟨#[1,1,0],1⟩,⟨#[0,0,1],6⟩],
    #[⟨#[1,0,1],1⟩,⟨#[0,0,0],6⟩]]
  -- One-pair checkpoints: the probe would merge later batches of a class.
  let (expected,total) := match computeWith context { route := .f4, batchSize := 1,batchProbe := 0 } generators with
    | .candidate candidate statistics => (candidate.polynomials,statistics.work)
    | _ => (#[],0)
  if total == 0 then return false
  let mut first : Option ResumeState := none
  for work in [:total] do
    match computeWith context { route := .f4, work,batchSize := 1,batchProbe := 0 } generators 37 with
    | .exhausted .work state =>
      if state.checkpoint.queue.active.size < state.checkpoint.queue.frontier then
        first := some state
        break
    | _ => pure ()
  let some start := first | return false
  let mut second : Option ResumeState := none
  for work in [start.workspace.statistics.work:start.workspace.statistics.work+4*total] do
    match resumeWith { route := .f4, work,batchSize := 1,batchProbe := 0,gebauerMoller := false } start with
    | .exhausted .work state =>
      let queue := state.checkpoint.queue
      if queue.active.size < queue.frontier && queue.frontier < state.checkpoint.basis.size then
        second := some state
        break
    | _ => pure ()
  let some gap := second | return false
  for work in [gap.workspace.statistics.work:gap.workspace.statistics.work+4*total] do
    match resumeWith { route := .f4, work,batchSize := 1,batchProbe := 0,gebauerMoller := true } gap with
    | .exhausted .work state =>
      -- A new GM installation must have filled the old gap and pushed an index.
      if state.checkpoint.queue.frontier > gap.checkpoint.basis.size then
        match resumeWith { route := .f4, batchSize := 1,batchProbe := 0,gebauerMoller := true } state with
        | .candidate candidate _ =>
          return candidate.polynomials == expected && candidate.randomState == 37
        | _ => return false
    | _ => pure ()
  return false

#guard doubleStrategyResume

private def monomialResume : Bool := Id.run do
  let expected := result context input
  for nativeMonomials in [false, true] do
    let total := match computeWith context { route := .f4, nativeMonomials } input with
      | .candidate _ statistics => statistics.work
      | _ => 0
    if total == 0 then return false
    for work in [:total] do
      match computeWith context { route := .f4, work, nativeMonomials } input 37 with
      | .candidate candidate _ => if .ok candidate.polynomials != expected then return false
      | .exhausted .work state =>
        match resumeWith { route := .f4, nativeMonomials := !nativeMonomials } state with
        | .candidate candidate statistics =>
          if .ok candidate.polynomials != expected || candidate.randomState != 37 ||
              statistics.work < state.workspace.statistics.work then return false
        | _ => return false
      | _ => return false
  return true

#guard monomialResume

private def sameOutcome (a b : ComputeResult) : Bool :=
  match a, b with
  | .candidate a sa, .candidate b sb => a.polynomials == b.polynomials && sa == sb
  | .exhausted a sa, .exhausted b sb => a == b &&
      sa.workspace.statistics == sb.workspace.statistics && sa.workspace.table.bytes == sb.workspace.table.bytes
  | .representation a sa, .representation b sb => a == b &&
      sa.workspace.statistics == sb.workspace.statistics && sa.workspace.table.bytes == sb.workspace.table.bytes
  | .invalid a sa, .invalid b sb => a == b && sa == sb
  | .internal a sa, .internal b sb => a == b && sa == sb
  | _, _ => false

private def monomialBudgets : Bool := Id.run do
  let expected := result context input
  let .candidate _ statistics := computeWith context { route := .f4 } input | return false
  let mut completedBytes := false
  let mut cachedCheckpoint := false
  for bytes in [:statistics.allocatedBytes + 4096] do
    let native := computeWith context { route := .f4, packedBytes := bytes } input 37
    let portable := computeWith context { route := .f4, packedBytes := bytes, nativeMonomials := false } input 37
    if !sameOutcome native portable then return false
    match native with
    | .candidate candidate _ =>
      if .ok candidate.polynomials != expected then return false
      completedBytes := true
      break
    | .exhausted .packedBytes state =>
      cachedCheckpoint := cachedCheckpoint || state.workspace.table.workspace.size > 0
    | _ => return false
    for (outcome, nativeMonomials) in [(native, false), (portable, true)] do
      let .exhausted .packedBytes state := outcome | return false
      match resumeWith { route := .f4, nativeMonomials } state with
      | .candidate candidate statistics =>
        if .ok candidate.polynomials != expected || candidate.randomState != 37 ||
            statistics.work < state.workspace.statistics.work then return false
      | _ => return false
  let mut completedCount := false
  for count in [:64] do
    let native := computeWith context { route := .f4, monomials := count } input 37
    let portable := computeWith context { route := .f4, monomials := count, nativeMonomials := false } input 37
    if !sameOutcome native portable then return false
    match native with
    | .candidate _ _ => completedCount := true; break
    | .exhausted .monomials _ => pure ()
    | _ => return false
    for (outcome, nativeMonomials) in [(native, false), (portable, true)] do
      let .exhausted .monomials state := outcome | return false
      match resumeWith { route := .f4, nativeMonomials } state with
      | .candidate candidate statistics =>
        if .ok candidate.polynomials != expected || candidate.randomState != 37 ||
            statistics.work < state.workspace.statistics.work then return false
      | _ => return false
  return completedBytes && completedCount && cachedCheckpoint

#guard monomialBudgets

private def reimerBatch (scheduling : Scheduling) : Bool := Id.run do
  let (context, generators) := reimer
  let .candidate actual statistics := computeWith context { route := .f4, work := 1000000000, scheduling } generators
    | return false
  let .candidate reference previous := computeWith context { route := .f4, work := 1000000000, batchSize := 64, batchProbe := 0, scheduling } generators
    | return false
  return actual.polynomials == reference.polynomials && actual.polynomials.size == 38 &&
    actual.batchSize == 1024 && reference.batchSize == 64 &&
    statistics.largestBatch ≤ 1024 && previous.largestBatch ≤ 64 &&
    (scheduling != .sugar || (statistics == previous && statistics.largestBatch == 56))

#guard reimerBatch .degree
#guard reimerBatch .sugar

/-- Distinct x₀xᵢ leading terms produce 78 genuine same-sugar pairs. The wide
batch reduces them jointly; a cap of 64 needs another round and matrix. The
binomials `x₀xᵢ + 1` make `x₀` a unit, so `computeWith` would saturate them to
linear forms first; `computeCore` keeps the pairs this test exercises. -/
private def largeBatch (scheduling : Scheduling) : Bool := Id.run do
  let field : PrimeField := ⟨65537, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩
  let context : Context := ⟨field, 14, .grevlex⟩
  let mut generators : Array RawPolynomial := #[]
  for i in [1:14] do
    let exponents := (Array.replicate 14 0).set! 0 1 |>.set! i 1
    generators := generators.push #[⟨exponents,1⟩,⟨Array.replicate 14 0,1⟩]
  let .candidate actual statistics := computeCore context { route := .f4, work := 1000000000, scheduling } generators
    | return false
  let .candidate reference previous := computeCore context { route := .f4, work := 1000000000, batchSize := 64, batchProbe := 0, scheduling } generators
    | return false
  return actual.polynomials == reference.polynomials && actual.polynomials.size == 13 &&
    actual.batchSize == 1024 && statistics.largestBatch ≥ 78 && statistics.largestBatch ≤ 1024 &&
    previous.largestBatch == 64 &&
    (scheduling != .sugar || (statistics.largestBatch == 78 &&
      statistics.rounds < previous.rounds && statistics.matrixEntries < previous.matrixEntries)) &&
    statistics.peakMatrixRows > statistics.largestBatch && statistics.peakMatrixEntries > 0

#guard largeBatch .degree
#guard largeBatch .sugar

/-- Unit saturation fires on the binomials `x₀xᵢ + 1`: twelve of the thirteen
become linear, and the reduced basis is the one `computeCore` finds without
the rewrite. It does not fire under lex. -/
private def unitSaturation (order : TermOrder) : Bool := Id.run do
  let field : PrimeField := ⟨65537, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩
  let context : Context := ⟨field, 14, order⟩
  let mut generators : Array RawPolynomial := #[]
  for i in [1:14] do
    let exponents := (Array.replicate 14 0).set! 0 1 |>.set! i 1
    generators := generators.push #[⟨exponents,1⟩,⟨Array.replicate 14 0,1⟩]
  let rewritten := UnitSaturation.apply context generators
  let changed := (List.range 13).filter fun i => rewritten[i]! != generators[i]!
  let .candidate saturated _ := computeWith context { route := .f4, work := 1000000000 } generators
    | return false
  let .candidate plain _ := computeCore context { route := .f4, work := 1000000000 } generators
    | return false
  return saturated.polynomials == plain.polynomials &&
    changed.length == (if order = .grevlex then 12 else 0)

#guard unitSaturation TermOrder.grevlex
#guard unitSaturation TermOrder.lex

/-- Under a cap of 8, the batch after a class's first batch takes the rest of
the class when the probe allows it: fewer rounds, larger batches, the same
basis. Without the probe every batch is cut at 8. -/
private def probeBatch (scheduling : Scheduling) : Bool := Id.run do
  let (context, generators) := reimer
  let .candidate capped previous :=
      computeWith context { route := .f4, work := 1000000000, batchSize := 8, batchProbe := 0, scheduling } generators
    | return false
  let .candidate probed statistics :=
      computeWith context { route := .f4, work := 1000000000, batchSize := 8, batchProbe := 1000, scheduling } generators
    | return false
  let .candidate half _ :=
      computeWith context { route := .f4, work := 1000000000, batchSize := 8, batchProbe := 500, scheduling } generators
    | return false
  return probed.polynomials == capped.polynomials && half.polynomials == capped.polynomials &&
    probed.polynomials.size == 38 &&
    previous.largestBatch == 8 && statistics.largestBatch > 8 && statistics.rounds < previous.rounds

#guard probeBatch .degree
#guard probeBatch .sugar

/-- The threshold is inclusive: under a cap of 4 one continuation batch of this
system has pruned exactly half of its popped pairs on reaching the cap, so
`batchProbe := 500` continues it and `499` does not; `1000` continues further.
`sparseTerms := 0` keeps every class's first batch at the cap. -/
private def probeThreshold : Bool := Id.run do
  let (context, generators) := reimer
  let run (f : Nat) := computeWith context
    { route := .f4, work := 1000000000, batchSize := 4, batchProbe := f, sparseTerms := 0 } generators
  let .candidate below s₁ := run 499 | return false
  let .candidate mid s₂ := run 500 | return false
  let .candidate always s₃ := run 1000 | return false
  return below.polynomials == mid.polynomials && always.polynomials == mid.polynomials &&
    s₃.rounds < s₂.rounds && s₂.rounds < s₁.rounds

#guard probeThreshold

/-- This system's matrices have short rows, so under a cap of 4 the default
`sparseTerms` lets a class's first batch take the whole class: the same basis
in fewer rounds than with the rule disabled. -/
private def sparseClass : Bool := Id.run do
  let (context, generators) := reimer
  let run (t : Nat) := computeWith context
    { route := .f4, work := 1000000000, batchSize := 4, sparseTerms := t } generators
  let .candidate whole s₁ := run 256 | return false
  let .candidate capped s₂ := run 0 | return false
  return whole.polynomials == capped.polynomials && s₁.rounds < s₂.rounds &&
    s₁.largestBatch > s₂.largestBatch

#guard sparseClass

/-- The basis text `chargeCandidate` states are written with: `[`, the
`ResumeState.encodeMember` pieces in order, and `]`. -/
private def streamed (state : ResumeState) : ByteArray := Id.run do
  let mut out := ByteArray.empty.push '['.toUInt8
  for i in [:state.checkpoint.basis.size] do
    out := out ++ state.encodeMember i
  return out.push ']'.toUInt8

/-- `chargeCandidate` agrees with `decodeCandidate`: the same basis text through
`ResumeState.encodeMember` as `Native.Raw.encode` of its polynomials, statistics,
scheduling and random state, or the same failure and statistics. -/
private def sameCharge (limits : Limits) (state : ResumeState) : Bool :=
  match decodeCandidate limits state, chargeCandidate limits state with
  | .candidate c stats, .ok s =>
    stats == s.workspace.statistics && c.scheduling == s.scheduling &&
      c.randomState == s.randomState && c.batchSize == limits.batchSize &&
      Native.Raw.encode {} c.polynomials == streamed s
  | .exhausted r x, .error (.exhausted r' y) =>
    r == r' && x.workspace.statistics == y.workspace.statistics
  | .representation e x, .error (.representation e' y) =>
    e == e' && x.workspace.statistics == y.workspace.statistics
  | .invalid e x, .error (.invalid e' y) => e == e' && x == y
  | .internal e x, .error (.internal e' y) => e == e' && x == y
  | _, _ => false

/-- The first case where streamed candidate output differs from the decoded
candidate, over every coefficient width, exponents beyond one and two bytes,
both routes, an empty basis, and every work and packed-byte allowance through
the decoding charges. -/
def streamFailure (seed : Nat) : Option String := Id.run do
  let fields : List PrimeField := [field, ⟨65521,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩,
    ⟨2147483647,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩]
  for field in fields do
    for large in [1, 300, 70000] do
      let context : Context := ⟨field, 3, .grevlex⟩
      let c := fun (k : Nat) => ((k * 7919 + seed) % (field.modulus.toNat - 1) + 1).toUInt64
      let inputs : List (Array RawPolynomial) := [#[],
        #[#[⟨#[2,0,0],1⟩,⟨#[0,1,0],c 1⟩], #[⟨#[1,1,0],1⟩,⟨#[0,0,1],c 2⟩,⟨#[0,0,0],c 3⟩]],
        -- Coprime leading monomials keep the wide exponents to one product-criterion pair.
        #[#[⟨#[large,0,0],1⟩,⟨#[0,1,0],c 4⟩], #[⟨#[0,0,2],1⟩,⟨#[0,1,0],c 5⟩,⟨#[0,0,0],c 6⟩]]]
      for generators in inputs do
        for route in [Route.f4, .auto] do
          let case := s!"p={field.modulus} large={large} generators={generators.size} route={repr route}"
          let limits : Limits := { route }
          let some initial := initialState context limits generators | return some s!"{case}: no state"
          let .ok state := resumeBasis limits initial | return some s!"{case}: no basis"
          let .candidate _ total := decodeCandidate limits state | return some s!"{case}: no candidate"
          let base := state.workspace.statistics
          if !sameCharge limits state then return some s!"{case}: default limits"
          for work in [base.work - min base.work 1:total.work + 2] do
            if !sameCharge { limits with work } state then return some s!"{case}: work {work}"
          let bytes := total.allocatedBytes + state.workspace.table.bytes
          for packedBytes in [bytes - min bytes (total.allocatedBytes - base.allocatedBytes + 1):bytes + 2] do
            if !sameCharge { limits with packedBytes } state then
              return some s!"{case}: packed bytes {packedBytes}"
  return none

end Hex.Groebner.F4Conformance
