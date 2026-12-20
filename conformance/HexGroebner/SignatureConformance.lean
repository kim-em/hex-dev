/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner
public import HexGroebner.F4Fixtures
public meta import HexGroebner
public meta import HexGroebner.F4Fixtures

public section

/-!
Oracle: none (core); plain deterministic F4 is the reference. The corpus,
fixture and Singular comparisons run through `scripts/bench/groebner_signature_check.py`.
Mode: always.
Covered operations: signature-based F4 without handover (`Route.signature`) and
with the handover policy (`Route.auto`), route dispatch and rejection, the
handover gate, budgets, exhaustion and resumption.
Covered properties: the complete reduced basis equals plain F4's on every F4
fixture in degree reverse lexicographic order over three primes, with and without
a batch cap, and on cyclic-5 and cyclic-6; signature runs produce new labelled
elements and exercise the syzygy, coprime, singular-pair, 1-singular, rewrite,
duplicate-row, signature-bound and zero-reduction paths; the indexed generators
are in increasing leading-monomial order; a batch cap counts distinct
signatures; every
exhausted checkpoint resumes to the same basis and counters, keeps its route,
batch cap and pending signatures, rejects a different route, and enforces a
smaller basis allowance on its labelled basis; `Route.auto` returns plain F4's
basis on every fixture and on cyclic-5, where it hands over, runs plain F4 on
unsupported contexts and, before the first round, on binomial generators and on
generators with pairwise coprime leading monomials, takes each gate test at its
thresholds, and resumes across the handover; at the labelled round cap
`Route.auto` hands over and `Route.signature` fails with `ComputeError.route`.
Covered edge cases: empty and zero inputs, unit ideals, duplicate and nonmonic
generators, inhomogeneous and positive-dimensional systems, characteristic two
and lexicographic order (rejected), the largest supported prime.
-/

namespace Hex.Groebner.SignatureConformance

private def prime7 : PrimeField := ⟨7, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩
private def prime32003 : PrimeField := ⟨32003, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩
private def prime31 : PrimeField := ⟨2147483647, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩
private def prime2 : PrimeField := ⟨2, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩

private def basis (result : ComputeResult) : Option (Array RawPolynomial × Statistics) :=
  match result with
  | .candidate c s => some (c.polynomials, s)
  | _ => none

/-- Signature and plain F4 reduced bases agree on every fixture, with the default
and a unit batch cap. Returns whether some run grew the labelled basis, and the
summed criteria counters. -/
private def survey : Option (Bool × SignatureStatistics) := Id.run do
  let mut total : SignatureStatistics := {}
  let mut grown := false
  for field in [prime7, prime32003, prime31] do
    for c in F4Fixtures.cases field do
      let context : Context := ⟨field, c.variables, .grevlex⟩
      let some (plain, _) := basis (computeWith context { route := .f4 } c.generators) | return none
      for batchSize in [1024, 1] do
        let some (signature, stats) :=
          basis (computeWith context { route := .signature, batchSize } c.generators) | return none
        if signature != plain || stats.route != .signature then return none
        let s := stats.signature
        grown := grown || s.elements > c.generators.size
        total := { total with
          singularPairs := total.singularPairs + s.singularPairs
          coprimePairs := total.coprimePairs + s.coprimePairs
          syzygyPairs := total.syzygyPairs + s.syzygyPairs
          rewritten := total.rewritten + s.rewritten
          singular := total.singular + s.singular
          zeroReductions := total.zeroReductions + s.zeroReductions
          syzygySignatures := total.syzygySignatures + s.syzygySignatures }
  return some (grown, total)

/-- The fixtures exercise new elements and the criteria other than the
1-singular rule, which `cyclicFive` covers. -/
private def fixtures : Bool := match survey with
  | some (grown, total) => grown && total.coprimePairs > 0 && total.syzygyPairs > 0 &&
      total.zeroReductions > 0 && total.singularPairs > 0 && total.rewritten > 0 &&
      total.syzygySignatures > 0
  | none => false

#guard fixtures

/-- Characteristic two and orders other than degree reverse lexicographic reject
the route explicitly, before any work. -/
private def rejects : Bool := Id.run do
  let some c := (F4Fixtures.cases prime7)[4]? | return false
  for context in [(⟨prime2, c.variables, .grevlex⟩ : Context), ⟨prime7, c.variables, .lex⟩,
      ⟨prime7, c.variables, .grlex⟩] do
    match computeWith context { route := .signature } c.generators with
    | .invalid .route s => if s.work != 0 || s.route != .signature then return false
    | _ => return false
  return true

#guard rejects

/-- The indexed generators take increasing leading monomials: of `x² + 1, x`
the generator `x` is `f₀`. -/
private def increasing : Bool :=
  let context : Context := ⟨prime7, 1, .grevlex⟩
  match computeWith context { route := .signature, rounds := 0 }
      #[#[⟨#[2], 1⟩, ⟨#[0], 1⟩], #[⟨#[1], 1⟩]] with
  | .exhausted .rounds state =>
    state.signature.state.basis.map (·.polynomial.size) == #[1, 2]
  | .candidate _ _ => true
  | _ => false

#guard increasing

/-- A batch cap counts distinct signatures: the pending copies of a selected
signature are consumed together, whatever the cap. On `x²y, x²z, xyz + 1` two
pairs request one signature. -/
private def copies : Option (SignatureStatistics × SignatureStatistics) :=
  let context : Context := ⟨prime7, 3, .grevlex⟩
  let generators : Array RawPolynomial :=
    #[#[⟨#[2, 1, 0], 1⟩], #[⟨#[2, 0, 1], 1⟩], #[⟨#[1, 1, 1], 1⟩, ⟨#[0, 0, 0], 1⟩]]
  match basis (computeWith context { route := .signature, batchSize := 1 } generators),
      basis (computeWith context { route := .signature, batchSize := 10 } generators) with
  | some (a, s), some (b, t) => if a == b then some (s.signature, t.signature) else none
  | _, _ => none

#guard match copies with
  | some (s, t) => s.rewritten > 0 && t.rewritten > 0
  | none => false

/-- Cyclic-`n`: the elementary symmetric functions of `n` cyclically adjacent
products, with the product of all variables minus one. -/
private def cyclic (n : Nat) : Array RawPolynomial :=
  (Array.range n).map fun k =>
    let terms := (Array.range n).map fun i =>
      (⟨(Array.range n).map fun v => if (v + n - i) % n ≤ k then 1 else 0, 1⟩ : RawTerm)
    if k + 1 == n then #[terms[0]!, ⟨Array.replicate n 0, 32002⟩] else terms

/-- On cyclic-5 the signature basis equals plain F4's, with and without a batch
cap, and the run exercises the 1-singular rule, rounds without a matrix and the
signature bound on reducer rows. -/
private def cyclicFive : Bool :=
  let context : Context := ⟨prime32003, 5, .grevlex⟩
  match basis (computeWith context { route := .f4 } (cyclic 5)),
      basis (computeWith context { route := .signature } (cyclic 5)),
      basis (computeWith context { route := .signature, batchSize := 1 } (cyclic 5)) with
  | some (plain, _), some (a, s), some (b, _) =>
    a == plain && b == plain && s.signature.singular > 0 && s.signature.emptyRounds > 0 &&
      s.signature.droppedReducers > 0
  | _, _, _ => false

#guard cyclicFive

/-- On cyclic-6 the signature basis equals plain F4's at batch caps 1024, 2 and
1. Without a cap the run exercises the 1-singular rule and duplicate rows, and
every round budget exhausts at a checkpoint that resumes to the same basis. -/
private def cyclicSix : Bool := Id.run do
  let context : Context := ⟨prime32003, 6, .grevlex⟩
  let some (plain, _) := basis (computeWith context { route := .f4 } (cyclic 6)) | return false
  for batchSize in [1024, 2, 1] do
    let limits : Limits := { route := .signature, batchSize }
    let some (a, s) := basis (computeWith context limits (cyclic 6)) | return false
    if a != plain then return false
    if batchSize == 1024 then
      if s.signature.singular == 0 || s.signature.duplicates == 0 then return false
      for rounds in [:s.rounds] do
        let .exhausted .rounds state := computeWith context { limits with rounds } (cyclic 6) |
          return false
        let .candidate resumed _ := resumeWith limits state | return false
        if resumed.polynomials != plain then return false
  return true

#guard cyclicSix

private def katsura : Option F4Fixtures.Case := (F4Fixtures.cases prime32003).find? (·.name == "katsura-2")

/-- Every work and round budget either completes or exhausts at an atomic
checkpoint. Resuming that checkpoint completes with the reference basis and gives
the same counters as a control resumption, whatever batch cap the resuming
limits name. Resuming with the plain route is `ComputeError.route`, and an
allowance below the labelled basis size exhausts. Some exhausted checkpoints
hold pending signatures between rounds. -/
private def resumes : Bool := Id.run do
  let some c := katsura | return false
  let context : Context := ⟨prime32003, c.variables, .grevlex⟩
  let limits : Limits := { route := .signature }
  let some (expected, total) := basis (computeWith context limits c.generators) | return false
  if total.rounds < 2 then return false
  let mut pending := false
  let mut cases : Array Limits := #[]
  for work in [:total.work / 97 + 2] do cases := cases.push { limits with work := work * 97 }
  for rounds in [:total.rounds + 1] do cases := cases.push { limits with rounds }
  for pairs in [:total.pairs + 1] do cases := cases.push { limits with pairs }
  for basisSize in [:total.signature.elements + 1] do cases := cases.push { limits with basis := basisSize }
  for bounded in cases do
    match computeWith context bounded c.generators with
    | .candidate actual _ => if actual.polynomials != expected then return false
    | .exhausted _ state =>
      if state.route != .signature then return false
      pending := pending || (state.signature.phase == .rounds && !state.signature.state.pending.isEmpty)
      let .candidate control previous := resumeWith limits state | return false
      -- The batch cap is sealed with the labelled phase.
      let .candidate actual statistics := resumeWith { limits with batchSize := 1 } state | return false
      if control.polynomials != expected || actual.polynomials != expected ||
          statistics != previous || statistics.route != .signature then return false
      let .invalid .route _ := resumeWith { limits with route := .f4 } state | return false
      let live := state.signature.state.basis.size
      if live > 0 then
        let .exhausted .basis _ := resumeWith { limits with basis := live - 1 } state | return false
    | _ => return false
  return pending

#guard resumes

/-- `Route.auto` returns plain F4's basis on every fixture over three primes and
on cyclic-5, where it hands over at the gap test; the signature route never
hands over. -/
private def automatic : Bool := Id.run do
  for field in [prime7, prime32003, prime31] do
    for c in F4Fixtures.cases field do
      let context : Context := ⟨field, c.variables, .grevlex⟩
      let some (plain, _) := basis (computeWith context { route := .f4 } c.generators) | return false
      let some (auto, stats) := basis (computeWith context { route := .auto } c.generators) | return false
      if auto != plain || stats.route != .auto then return false
  let context : Context := ⟨prime32003, 5, .grevlex⟩
  let some (plain, _) := basis (computeWith context { route := .f4 } (cyclic 5)) | return false
  let some (auto, a) := basis (computeWith context { route := .auto } (cyclic 5)) | return false
  let some (_, s) := basis (computeWith context { route := .signature } (cyclic 5)) | return false
  return auto == plain && a.signature.handover == some .gap && a.signature.handoverRound > 0 &&
    s.signature.handover == none

#guard automatic

/-- Binomials `xᵢ·x₃ − xᵢ₊₁` and `x₃² − 1`, which plain F4 needs rounds for. -/
private def binomials : Array RawPolynomial :=
  let e := fun (v : List Nat) => (⟨v.toArray, 1⟩ : RawTerm)
  let neg := fun (v : List Nat) => (⟨v.toArray, 32002⟩ : RawTerm)
  #[#[e [1, 0, 0, 1], neg [0, 1, 0, 0]], #[e [0, 1, 0, 1], neg [0, 0, 1, 0]],
    #[e [0, 0, 1, 1], neg [0, 0, 0, 1]], #[e [0, 0, 0, 2], neg [0, 0, 0, 0]]]

/-- Trinomials `xᵢ³ − xᵢ₊₁ − xᵢ₊₂` (indices mod 4), whose leading monomials are
pairwise coprime. -/
private def trinomials : Array RawPolynomial :=
  (Array.range 4).map fun i =>
    let unit := fun j => (Array.range 4).map fun v => if v == j % 4 then 1 else 0
    #[⟨(Array.range 4).map fun v => if v == i then 3 else 0, 1⟩, ⟨unit (i + 1), 32002⟩,
      ⟨unit (i + 2), 32002⟩]

/-- Before the first round, `Route.auto` hands binomial generators and
generators with pairwise coprime leading monomials to plain F4 without labelled
state, and returns plain F4's basis; cyclic-5 and the signature route do not
hand over before a round. Every work budget either completes or exhausts at an
atomic checkpoint that resumes to the same basis and reason; exhaustion while
plain F4 installs the pairs keeps the reduced input, and resumption does not
eliminate it again. Empty and cancelling inputs do not hand over. -/
private def direct : Bool := Id.run do
  let context : Context := ⟨prime32003, 4, .grevlex⟩
  for (input, reason) in [(binomials, Handover.binomial), (trinomials, .coprime)] do
    let some (plain, p) := basis (computeWith context { route := .f4 } input) | return false
    let some (auto, a) := basis (computeWith context { route := .auto } input) | return false
    let some (signature, s) := basis (computeWith context { route := .signature } input) | return false
    if auto != plain || signature != plain || a.signature.handover != some reason ||
        a.signature.handoverRound != 0 || a.signature.elements != 0 ||
        a.rounds != p.rounds || s.signature.handover != none then return false
    if reason == .binomial && p.rounds == 0 then return false
    for work in [:a.work + 1] do
      match computeWith context { route := .auto, work } input with
      | .candidate actual _ => if actual.polynomials != plain then return false
      | .exhausted _ state =>
        let some (actual, t) := basis (resumeWith { route := .auto } state) | return false
        if actual != plain || t.signature.handover != some reason then return false
      | _ => return false
    -- Exhaustion while plain F4 installs the pairs keeps the handover and the
    -- reduced input; resuming does not eliminate the input again.
    let mut stopped := false
    for pairs in [:a.pairs + 1] do
      let .exhausted .pairs state := computeWith context { route := .auto, pairs } input | continue
      if state.signature.phase != .handover || state.checkpoint.phase != .input then continue
      if state.signature.echelon.isEmpty ||
          state.workspace.statistics.signature.handover != some reason then return false
      let calls := state.workspace.statistics.matrixCalls
      -- With no pair left after installation, plain F4 goes on to interreduce.
      match resumeWith { route := .auto, rounds := state.workspace.statistics.rounds } state with
      | .exhausted .rounds started =>
        if started.checkpoint.phase != .pairs || started.workspace.statistics.matrixCalls != calls then
          return false
      | .candidate actual _ => if reason == .binomial || actual.polynomials != plain then return false
      | _ => return false
      stopped := true
    if reason == .binomial && !stopped then return false
  -- Empty and cancelling inputs complete without a handover, as plain F4 does.
  let zero : RawPolynomial := #[⟨#[1, 0, 0, 0], 1⟩, ⟨#[1, 0, 0, 0], 32002⟩]
  for input in [#[], #[zero]] do
    let some (plain, p) := basis (computeWith context { route := .f4 } input) | return false
    let some (auto, a) := basis (computeWith context { route := .auto } input) | return false
    if auto != plain || a.signature.handover != none || a.matrixCalls != p.matrixCalls then
      return false
  let five : Context := ⟨prime32003, 5, .grevlex⟩
  let some (_, c) := basis (computeWith five { route := .auto } (cyclic 5)) | return false
  return c.signature.handoverRound > 0

#guard direct

/-- On contexts the signature route rejects, `Route.auto` runs plain F4 at once,
recording handover `.context` before the first round; every other counter equals
plain F4's. -/
private def contexts : Bool := Id.run do
  for (field, order) in [(prime2, TermOrder.grevlex), (prime7, .lex), (prime7, .grlex)] do
    let some c := (F4Fixtures.cases field)[4]? | return false
    let context : Context := ⟨field, c.variables, order⟩
    let some (plain, p) := basis (computeWith context { route := .f4 } c.generators) | return false
    let some (auto, s) := basis (computeWith context { route := .auto } c.generators) | return false
    if auto != plain || s.signature.handover != some .context ||
        { s with route := .f4, signature := {} } != p then return false
  return true

#guard contexts
/-- The handover gate's thresholds, on the boundaries of each test. -/
private def gates : Bool :=
  let test (g : Signature.Gate) (size : Nat) := (Signature.F4.handover g size).1
  let w := 1000000
  -- early: from 25 new elements, under 25% zero reductions or over 60% divisible
  test { fresh := 25, zero := 6, gap := 2, subs := w } 100 == some .early &&
  test { fresh := 25, zero := 7, gap := 2, subs := w } 100 == none &&
  test { fresh := 24, zero := 0, gap := 2, subs := w } 100 == none &&
  test { fresh := 25, zero := 7, divisible := 16, gap := 2, subs := w } 100 == some .early &&
  -- taken once: a later class reaching gap 2 is not tested again
  test { fresh := 25, zero := 0, gap := 2, early := true, subs := w } 100 == none &&
  -- gap: under half zero reductions, or over 60% divisible
  test { fresh := 10, zero := 4, gap := 4, early := true, subs := w } 100 == some .gap &&
  test { fresh := 10, zero := 5, gap := 4, early := true, subs := w } 100 == none &&
  test { fresh := 10, zero := 5, divisible := 7, gap := 4, early := true, subs := w } 100 == some .gap &&
  test { fresh := 10, zero := 5, divisible := 7, gap := 4, early := true, late := true, subs := w } 100 == none &&
  -- outgrown: from 5 new elements, at least 80% divisible
  test { fresh := 5, zero := 5, divisible := 4, subs := w } 100 == some .outgrown &&
  test { fresh := 4, zero := 5, divisible := 4, subs := w } 100 == none &&
  -- divisible: from 50 new elements, under 25% zero reductions and at least
  -- 30% divisible
  test { fresh := 50, zero := 12, divisible := 15, subs := w } 1000 == some .divisible &&
  test { fresh := 50, zero := 13, divisible := 15, subs := w } 1000 == none &&
  test { fresh := 50, zero := 12, divisible := 14, subs := w } 1000 == none &&
  test { fresh := 49, zero := 12, divisible := 15, subs := w } 1000 == none &&
  test { fresh := 52, zero := 13, divisible := 16, subs := w } 1000 == none &&
  -- earlier tests take precedence, and `divisible` precedes `pairs`
  test { fresh := 50, zero := 0, divisible := 15, gap := 2, subs := w } 1000 == some .early &&
  test { fresh := 50, zero := 20, divisible := 15, gap := 4, early := true, subs := w } 1000 ==
    some .gap &&
  test { fresh := 50, zero := 0, divisible := 40, subs := w } 1000 == some .outgrown &&
  test { fresh := 50, zero := 0, divisible := 15, subs := 0 } 1000 == some .divisible &&
  -- pairs: n·old + n(n-1)/2 ≥ 1000 and ≥ ⌊3w/2⌋
  test { fresh := 10, zero := 10, subs := 670 } 106 == some .pairs &&
  test { fresh := 10, zero := 10, subs := 671 } 106 == none &&
  test { fresh := 10, zero := 10, subs := 0 } 105 == none &&
  -- the multiply-add bound is `⌊3w/2⌋`
  test { fresh := 1, zero := 1, subs := 667 } 1001 == some .pairs &&
  test { fresh := 1, zero := 1, subs := 668 } 1001 == none &&
  test {} 100 == none &&
  -- msolve's round bound: none after a class without multiply-adds, else
  -- 24 times the previous class's and at least 2^27
  Signature.F4.workBound 0 == none && Signature.F4.workBound 1 == some (2^27) &&
  Signature.F4.workBound 5592405 == some (2^27) && Signature.F4.workBound 5592406 == some 134217744

#guard gates

/-- Every round budget either completes cyclic-5 under `Route.auto` or exhausts
at an atomic checkpoint, before and after the handover, with and without a batch
cap. Resuming completes with the reference basis, the same handover reason and
the same handover round, and rejects the signature route. -/
private def handoverResumes : Bool := Id.run do
  let context : Context := ⟨prime32003, 5, .grevlex⟩
  -- The autoreduced input plain F4 starts from.
  let .exhausted .rounds plain := computeWith context { route := .f4, rounds := 0 } (cyclic 5) | return false
  if plain.checkpoint.phase != .pairs then return false
  let raw := fun (state : ResumeState) (basis : Array BasisElement) =>
    basis.map (Polynomial.toRaw context.field state.workspace.table ·.polynomial)
  let echelon := raw plain plain.checkpoint.basis
  let mut before := false
  let mut after := false
  let mut restarted := false
  for batchSize in [1024, 1] do
    let limits : Limits := { route := .auto, batchSize }
    let some (expected, total) := basis (computeWith context limits (cyclic 5)) | return false
    let mut budgets := (List.range (total.rounds + 1)).map fun rounds => { limits with rounds }
    -- The least pair budgets that stop plain F4 while it installs the
    -- restart's pairs.
    for pairs in [:if batchSize == 1024 then total.pairs + 1 else 0] do
      let .exhausted reason state := computeWith context { limits with pairs } (cyclic 5) | break
      if state.signature.phase == .handover then
        if state.checkpoint.phase != .input then break
        if reason != .pairs then return false
        -- The restart installs the pairs without eliminating again.
        let calls := state.workspace.statistics.matrixCalls
        let .exhausted .rounds started :=
          resumeWith { limits with rounds := state.workspace.statistics.rounds } state | return false
        if started.checkpoint.phase != .pairs || !started.signature.echelon.isEmpty ||
            started.workspace.statistics.matrixCalls != calls then return false
        budgets := { limits with pairs } :: budgets
    for budget in budgets do
      match computeWith context budget (cyclic 5) with
      | .candidate actual _ => if actual.polynomials != expected then return false
      | .exhausted _ state =>
        if state.signature.phase == .handover then
          after := true
          -- Plain F4 restarts from the reduced input, which the handover
          -- carries until plain F4 has started.
          if (state.checkpoint.phase == .input) == state.signature.echelon.isEmpty then return false
          if state.checkpoint.phase == .input then
            restarted := true
            if raw state state.signature.echelon != echelon then return false
        if state.signature.phase == .rounds then before := true
        let some (actual, statistics) := basis (resumeWith limits state) | return false
        if actual != expected || statistics.signature.handover != total.signature.handover ||
            statistics.signature.handoverRound != total.signature.handoverRound then return false
        let .invalid .route _ := resumeWith { limits with route := .signature } state | return false
      | _ => return false
  return before && after && restarted

#guard handoverResumes

/-- The labelled round cap, forced on the checkpoint after cyclic-5's first
labelled round by setting its committed round count to `Signature.F4.roundCap`,
or one below it; `ResumeState` cannot be rebuilt, so the step is run directly.
At the cap, with signatures pending, the step charges only its unit of work,
and no round or rows, also with both allowances exactly consumed. `Route.auto`
hands over with reason `rounds` at round `roundCap + 1`, carrying the reduced
input plain F4 restarts from, as every handover does (`handoverResumes`).
`Route.signature` fails with `ComputeError.route` whatever the allowance. One
below the cap a round runs and commits; with no signature pending the cap does
not apply and the labelled phase ends. -/
private def capped : Bool := Id.run do
  let context : Context := ⟨prime32003, 5, .grevlex⟩
  let cap := Signature.F4.roundCap
  for route in [Route.auto, .signature] do
    let .exhausted .rounds state := computeWith context { route, rounds := 1 } (cyclic 5) |
      return false
    let checkpoint := state.signature
    if checkpoint.phase != .rounds || checkpoint.state.pending.isEmpty || checkpoint.ordinal != 1 ||
        checkpoint.echelon.isEmpty || checkpoint.policy != (route == .auto) then return false
    let before := state.workspace.statistics
    let run := fun (limits : Limits) (ordinal : Nat) =>
      (Signature.F4.step context { limits with batchSize := checkpoint.batchSize } state.generators
        { checkpoint with ordinal }).run state.workspace
    let terms := fun (echelon : Array BasisElement) =>
      echelon.map fun g => (g.polynomial.support.toList, g.polynomial.coefficients.toList)
    for limits in [({ route } : Limits), { route, rounds := before.rounds, work := before.work + 1 }] do
      let (result, workspace) := run limits cap
      let after := workspace.statistics
      if after.rounds != before.rounds || after.work != before.work + 1 ||
          after.signature.rows != before.signature.rows || after.matrixCalls != before.matrixCalls then
        return false
      match route, result with
      | .auto, .ok next =>
        if next.phase != .handover || after.signature.handover != some .rounds ||
            after.signature.handoverRound != cap + 1 || terms next.echelon != terms checkpoint.echelon then
          return false
      | .signature, .error .route => pure ()
      | _, _ => return false
    let (result, workspace) := run { route } (cap - 1)
    let .ok next := result | return false
    if workspace.statistics.rounds != before.rounds + 1 || next.ordinal != cap ||
        next.phase != .rounds then return false
    let (result, _) := (Signature.F4.step context { route } state.generators
      { checkpoint with ordinal := cap, state.pending := {} }).run state.workspace
    let .ok next := result | return false
    if next.phase != .interreduce then return false
  return true

#guard capped

end Hex.Groebner.SignatureConformance

