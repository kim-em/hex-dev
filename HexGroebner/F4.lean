/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Symbolic
public import HexGroebner.Pairs
public import HexGroebner.PairRows
public import HexGroebner.Signature.F4
public import HexGroebner.UnitSaturation
public import HexGroebner.ExitSearch

public section

/-! Deterministic finite-prime-field F4 candidate production. Degree/sugar batches use
symbolic preprocessing and joint Macaulay elimination. Candidates are explicitly
unchecked; no constructor promotes one to a certified result. -/

/-! `HexGroebner/Producer/F4.lean` mirrors this driver with shared polynomial
derivations. Scheduling and interreduction changes must preserve the default
output comparisons on every emitter fixture and both final-reduction strategies
on the named `TraceConformance` cases. -/

namespace Hex.Groebner
open Computation

namespace F4

/-- Atomic checkpoints delimit input normalization, F4 rounds and interreduction. -/
inductive Phase where
  | input | pairs | interreduce | complete
  deriving BEq, Inhabited

/-- Basis, unresolved pairs and reducer cache commit only after a whole stage succeeds.
On exhaustion the old checkpoint remains valid, including all pair obligations;
the driver retains it with an empty reducer cache, a checked memo, so the stage
owns the cache instead of copying it.
`choices` are the reducer choices of the earlier batches of pair priority
`priority`; the batches of one priority reuse them and their cached rows. The
map has at most one entry per interned monomial, so the monomial limit bounds
it, and it is cleared when the pair phase ends. `exit` is the basis size at the last
certified exit attempt (`Exit.attempt`); an attempt is retried only after the
basis has grown. `pure` marks the variables with a pure-power leading monomial
among the first `scanned` basis elements (`Exit.mark`), so that an attempt
whose staircase is not finite is skipped without rescanning the basis. -/
structure Checkpoint where
  basis : Array BasisElement := #[]
  queue : PairQueue := {}
  phase : Phase := .input
  cache : ReducerCache := .empty
  choices : Std.HashMap Nat Nat := {}
  priority : Nat := 0
  exit : Nat := 0
  pure : Array Bool := #[]
  scanned : Nat := 0

private def degree (limits : Limits) (p : Polynomial) : Computation Nat := do
  spend limits p.size
  let table := (← get).table
  let mut degree := 0
  for i in [:p.size] do degree := max degree (table.degree (p.monomial i))
  return degree

private def unit (limits : Limits) (basis : Array BasisElement) : Computation (Option BasisElement) := do
  spend limits basis.size
  let table := (← get).table
  return basis.find? fun g => g.polynomial.size != 0 && table.degree (g.polynomial.monomial 0) == 0

private def install (context : Context) (limits : Limits) (basis : Array BasisElement)
    (queue : PairQueue) (start : Nat) : Computation PairQueue := do
  if basis.size > limits.basis then throw (.exhausted .basis)
  let mut queue := queue
  for i in [start:basis.size] do queue ← queue.install context limits basis i
  return queue

/-- Normalized generators, in input order, and their autoreduced basis. -/
private def reduceInput (context : Context) (limits : Limits) (raw : Array RawPolynomial) :
    Computation (Array Polynomial × Array BasisElement) := do
  spend limits raw.size
  let mut normalized := #[]
  let mut inputs := #[]
  for i in [:raw.size] do
    let p ← Polynomial.normalize context limits i raw[i]!
    let sugar ← degree limits p
    normalized := normalized.push p
    if p.size != 0 then inputs := inputs.push ⟨p, sugar⟩
  let matrix ← SymbolicMatrix.prepare context limits #[] inputs
  return (normalized, ← matrix.eliminate context limits)

/-- Install the pair queue of an autoreduced input basis. -/
private def start (context : Context) (limits : Limits) (basis : Array BasisElement) :
    Computation Checkpoint := do
  if let some g ← unit limits basis then
    if limits.basis == 0 then throw (.exhausted .basis)
    return { basis := #[g], phase := .complete }
  let queue ← install context limits basis {} 0
  return { basis, queue, phase := .pairs }

private def inputBasis (context : Context) (limits : Limits) (raw : Array RawPolynomial) :
    Computation Checkpoint := do
  start context limits (← reduceInput context limits raw).2

/-- Start plain F4 from an autoreduced basis that signature-based F4 hands
over: the input in reduced row echelon form, so the input elimination is not
repeated. -/
def restart (context : Context) (limits : Limits) (basis : Array BasisElement) :
    Computation Checkpoint :=
  start context limits basis

private structure Batch where
  pairs : Array CriticalPair
  queue : PairQueue
  matrix : SymbolicMatrix

private def select (context : Context) (limits : Limits) (checkpoint : Checkpoint) :
    Computation (Checkpoint ⊕ Batch) := do
  if checkpoint.queue.heap.isEmpty then return .inl { checkpoint with phase := .interreduce, choices := {} }
  let s ← get
  if s.statistics.rounds ≥ limits.rounds then throw (.exhausted .rounds)
  set { s with statistics.rounds := s.statistics.rounds + 1 }
  let index ← ReducerIndex.build context limits (← checkpoint.queue.restrict context limits checkpoint.basis)
  let (pairs, queue) ← checkpoint.queue.select context limits index checkpoint.basis
    (some checkpoint.priority)
  modify fun s => { s with statistics.largestBatch := max s.statistics.largestBatch pairs.size }
  if pairs.isEmpty then return .inl { checkpoint with queue }
  -- A new priority discards the choices.
  let priority := pairs[0]!.priority
  let same := checkpoint.priority == priority
  let more := queue.heap.first?.any (·.priority == priority)
  -- Moving the cache out leaves `PairRows.prepare` its only owner.
  let cache := checkpoint.cache
  let checkpoint := { checkpoint with cache := .empty }
  let rows ← PairRows.prepare context limits checkpoint.basis pairs cache
  spend limits rows.targets.size
  let targets := rows.targets.map fun row => BasisElement.mk row.polynomial row.sugar
  let matrix ← SymbolicMatrix.prepareWith context limits index checkpoint.basis targets
    rows.cache rows.reducers (if same then checkpoint.choices else {}) more
  return .inr ⟨pairs,{ queue with density := some matrix.density },matrix⟩

private def commit (context : Context) (limits : Limits) (checkpoint : Checkpoint)
    (queue : PairQueue) (pairs : Array CriticalPair) (cache : ReducerCache)
    (choices : Std.HashMap Nat Nat) (new : Array BasisElement) : Computation Checkpoint := do
  let basis := checkpoint.basis ++ new
  if let some g ← unit limits new then
    if limits.basis == 0 then throw (.exhausted .basis)
    return { basis := #[g], phase := .complete }
  let mut queue := queue
  for pair in pairs do queue ← queue.resolve limits pair.left pair.right
  queue ← install context limits basis queue checkpoint.basis.size
  return { checkpoint with basis, queue, phase := .pairs, cache, choices,
                           priority := pairs[0]!.priority }

/-- The pair considerations of an installation (new elements times eligible and
new ones) from which a round attempts the certified exit before installing. Such
a round follows a whole class of pairs over a small basis, as on `triangular`
over GF(2), whose new elements often complete the basis; installing them first
would consider every pair of a basis many times the input's size. -/
def exitPairs : Nat := 1 <<< 24

/-- One round: select and eliminate a batch, then commit it. A round whose
installation would consider at least `exitPairs` pairs first attempts the
certified exit (`Exit.attempt`) on the enlarged basis, counting those pairs as
pending; a successful attempt goes straight to interreduction, and a failed one
leaves the attempt after installation to `pairs`. -/
private def round (context : Context) (limits : Limits) (raw : Array RawPolynomial)
    (checkpoint : Checkpoint) : Computation Checkpoint := do
  -- `commit` replaces the cache, so the round keeps none while `select` uses it.
  let rest := { checkpoint with cache := .empty }
  match ← select context limits checkpoint with
  | .inl checkpoint => return checkpoint
  | .inr batch =>
    -- Elimination is the matrix's last use, so translation can release its products.
    let cache := batch.matrix.cache
    let choices := batch.matrix.choices
    let new ← batch.matrix.eliminate context limits
    let considered := new.size * (batch.queue.active.size + new.size)
    if limits.certifiedExit && considered ≥ exitPairs then
      if ← Exit.attempt context limits raw (rest.basis ++ new) cache (batch.queue.heap.size + considered) then
        return { rest with basis := rest.basis ++ new, cache, choices := {}, phase := .interreduce }
      else commit context limits rest batch.queue batch.pairs cache choices new
    else commit context limits rest batch.queue batch.pairs cache choices new

/-- One `.pairs` step: the certified exit (`Exit.attempt`), when the flag is
set, pairs remain and the basis has grown since the last attempt, then a
round. The attempt is skipped while some variable has no pure power among
the leading monomials (`Exit.mark` over the elements added since the last
check), where its search would not run. A certified basis goes straight to
interreduction and its remaining pairs are discarded. -/
def pairs (context : Context) (limits : Limits) (raw : Array RawPolynomial)
    (checkpoint : Checkpoint) : Computation Checkpoint := do
  if limits.certifiedExit && !checkpoint.queue.heap.isEmpty &&
      checkpoint.exit != checkpoint.basis.size then
    let pure := Exit.mark context.variables (← get).table checkpoint.basis checkpoint.scanned checkpoint.pure
    let next := { checkpoint with exit := checkpoint.basis.size, pure, scanned := checkpoint.basis.size }
    if pure.all id then
      if ← Exit.attempt context limits raw checkpoint.basis checkpoint.cache checkpoint.queue.heap.size then
        return { next with phase := .interreduce, choices := {} }
      else round context limits raw next
    else round context limits raw next
  else round context limits raw checkpoint

private def interreduce (context : Context) (limits : Limits) (basis : Array BasisElement) (cache : ReducerCache) :
    Computation (Array BasisElement) := do
  let minimal ← Computation.minimal context limits basis (·.polynomial)
  let index ← ReducerIndex.build context limits minimal
  let mut inputs : Array BasisElement := #[]
  for g in minimal do
    let p := g.polynomial
    let mut tail : Polynomial := {}
    if p.size > 1 then
      allocate limits ((p.size - 1) * (4 + context.field.width.bytes))
      spend limits p.size
      tail := {
        support := p.support.extract 4 p.support.size
        coefficients := p.coefficients.extract context.field.width.bytes p.coefficients.size }
    inputs := inputs.push ⟨tail, g.sugar⟩
  let tails ← if limits.batchInterreduce then do
    spend limits inputs.size
    let nonzero := inputs.filter (fun p => p.polynomial.size != 0)
    if nonzero.isEmpty then pure inputs else
      let matrix ← SymbolicMatrix.prepareWith context limits index minimal nonzero cache
      let remainders ← matrix.reduce context limits
      let mut cursor := 0
      let mut output := #[]
      for p in inputs do
        spend limits 1
        if p.polynomial.size == 0 then output := output.push p else
          output := output.push remainders[cursor]!
          cursor := cursor + 1
      pure output
  else inputs.mapM fun tail => do
    return ⟨← Polynomial.remainderWith context limits index minimal tail.polynomial, tail.sugar⟩
  let mut reduced := #[]
  for i in [:minimal.size] do
    let g := minimal[i]!
    let p := g.polynomial
    let tail := tails[i]!.polynomial
    allocate limits ((tail.size + 1) * (4 + context.field.width.bytes))
    spend limits tail.size
    -- The leading term, then the tail's packed terms as they are.
    let w := context.field.width
    let support := Packed.push .u32 (.emptyWithCapacity (4 * (tail.size + 1))) (p.monomial 0).toUInt64 ++
      tail.support.extract 0 (4 * tail.size)
    let coefficients := Packed.push w (.emptyWithCapacity (w.bytes * (tail.size + 1)))
      (p.coefficient context.field 0) ++ tail.coefficients.extract 0 (w.bytes * tail.size)
    let p ← Polynomial.monic context limits { support, coefficients }
    reduced := reduced.push ⟨p, g.sugar⟩
  let leading := reduced.map fun g => g.polynomial.monomial 0
  let order ← sort context limits leading
  spend limits reduced.size
  let positions := (reduced.zipIdx).foldl
    (fun (m : Std.HashMap Nat Nat) (g, i) => m.insert (g.polynomial.monomial 0) i) {}
  return order.map fun id => reduced[positions[id]!]!

/-- Advance one atomic checkpoint. Temporary monomial interning may survive a
failed attempt, but no basis change or popped pair is committed on failure. -/
def step (context : Context) (limits : Limits) (raw : Array RawPolynomial)
    (checkpoint : Checkpoint) : Computation Checkpoint := do
  spend limits 1
  match checkpoint.phase with
  | .input => inputBasis context limits raw
  | .pairs => pairs context limits raw checkpoint
  | .interreduce =>
    let basis := checkpoint.basis
    let cache := checkpoint.cache
    let checkpoint := { checkpoint with basis := #[], cache := .empty }
    let basis ← interreduce context limits basis cache.trim
    return { checkpoint with basis, phase := .complete }
  | .complete => return checkpoint

end F4

/-- Unchecked reduced-basis candidate. Independent certification is required
before any normal-form or negative-membership result may claim completeness. -/
structure Candidate where
  /-- The field, variable count and order of the computation. -/
  context : Context
  /-- The candidate reduced basis, sorted by decreasing leading monomial. -/
  polynomials : Array RawPolynomial
  /-- The random state after the computation. -/
  randomState : UInt64
  /-- Cap supplied at completion; earlier resumed stages may use different caps,
  and `Limits.batchProbe` lets later batches of a class exceed it.
  `Statistics.largestBatch` records the largest batch actually selected. -/
  batchSize : Nat
  /-- Implementation controls at completion; resumed stages may have differed. -/
  nativeRows : Bool
  /-- The native monomial setting supplied at completion. -/
  nativeMonomials : Bool
  /-- The Gebauer–Möller setting supplied at completion. -/
  gebauerMoller : Bool
  /-- The shared tail-reduction setting supplied at completion. -/
  batchInterreduce : Bool
  /-- The critical-pair scheduling fixed when the computation started. -/
  scheduling : Scheduling

/-- A sealed resumable computation fixes its field, order, generators and random
state. Ordinary callers cannot substitute incompatible metadata or fabricate a
checkpoint that substitutes its generators or its pair state. Pair omissions
follow the producer's criteria and remain distinct from completed reductions. -/
structure ResumeState where
  private mk ::
  context : Context
  generators : Array RawPolynomial
  workspace : Workspace
  checkpoint : F4.Checkpoint
  randomState : UInt64
  scheduling : Scheduling
  /-- The candidate route, fixed at the start; resumption retains it. -/
  route : Route := .f4
  /-- Labelled-phase checkpoint of the signature route. After the labelled phase
  its basis moves into `checkpoint` for plain F4's final interreduction. -/
  signature : Signature.Checkpoint := {}

/-- Candidate production distinguishes invalid input, internal matrix failures,
representation exhaustion and consumed allowances. Only representation and
allowance exhaustion expose a resumable checkpoint. -/
inductive ComputeResult where
  | candidate (value : Candidate) (statistics : Statistics)
  | invalid (error : ComputeError) (statistics : Statistics)
  | internal (error : MatrixError) (statistics : Statistics)
  | exhausted (resource : F4Resource) (state : ResumeState)
  | representation (error : MonomialError) (state : ResumeState)

private def fail (state : ResumeState) (error : ComputeError) : ComputeResult :=
  match error with
  | .exhausted resource => .exhausted resource state
  | .representation error => .representation error state
  | .matrix error => .internal error state.workspace.statistics
  | error => .invalid error state.workspace.statistics

namespace F4

/-- `Polynomial.toRaw` of each element. Terms of one monomial share its
exponent array, decoded once: decoding does not intern, so the table is fixed. -/
private def decodeBasis (context : Context) (limits : Limits) (basis : Array BasisElement) :
    Computation (Array RawPolynomial) := do
  let field := context.field
  let table := (← get).table
  let mut decoded : Array (Option (Array Nat)) := Array.replicate table.count none
  let mut polynomials := #[]
  for g in basis do
    spend limits (g.polynomial.size * (context.variables + 1))
    allocate limits (8 * g.polynomial.size * (context.variables + 1))
    let p := g.polynomial
    let mut raw : RawPolynomial := Array.emptyWithCapacity p.size
    for i in [:p.size] do
      let id := p.monomial i
      let exponents ← match decoded[id]? with
        | some (some e) => pure e
        | some none => do
          let e := table.exponentsAt id
          decoded := decoded.set! id (some e)
          pure e
        | none => pure (table.exponentsAt id)
      raw := raw.push ⟨exponents, p.coefficient field i⟩
    polynomials := polynomials.push raw
  return polynomials

/-- The work and allocation charges of `decodeBasis`, in the same order,
without the decoded polynomials. -/
def decodeCharge (context : Context) (limits : Limits) (basis : Array BasisElement) :
    Computation Unit := do
  for g in basis do
    spend limits (g.polynomial.size * (context.variables + 1))
    allocate limits (8 * g.polynomial.size * (context.variables + 1))

end F4

private def decode (state : ResumeState) (limits : Limits) : Computation Candidate := do
  let polynomials ← F4.decodeBasis state.context limits state.checkpoint.basis
  return ⟨state.context, polynomials, state.randomState, limits.batchSize,
    limits.nativeRows, limits.nativeMonomials, limits.gebauerMoller, limits.batchInterreduce,
    state.scheduling⟩

/-- The completed state of `resumeWith` before its basis is decoded, or the
result of its failure. -/
def resumeBasis (limits : Limits) (initial : ResumeState) : Except ComputeResult ResumeState := Id.run do
  if limits.route != initial.route then return .error (.invalid .route initial.workspace.statistics)
  let fail state error := Except.error (fail state error)
  let limits := { limits with scheduling := initial.scheduling }
  let mut state := initial
  let statistics := state.workspace.statistics
  if statistics.work > limits.work then return fail state (.exhausted .work)
  if statistics.allocatedBytes + state.workspace.table.bytes > limits.packedBytes then
    return fail state (.exhausted .packedBytes)
  if statistics.pairs > limits.pairs then return fail state (.exhausted .pairs)
  if statistics.rounds > limits.rounds then return fail state (.exhausted .rounds)
  if statistics.matrixEntries > limits.matrixEntries then return fail state (.exhausted .matrixEntries)
  if statistics.matrixRows > limits.matrixRows then return fail state (.exhausted .matrixRows)
  if max state.checkpoint.basis.size state.signature.state.basis.size > limits.basis then
    return fail state (.exhausted .basis)
  if state.context.variables > limits.variables then return fail state (.exhausted .variables)
  if state.workspace.table.count > limits.monomials then return fail state (.exhausted .monomials)
  for _ in [:limits.rounds + 8] do
    -- Move the mutable workspace out before retaining the immutable identity.
    let workspace := state.workspace
    state := { state with workspace := { table := { arity := state.context.variables } } }
    if state.checkpoint.phase == .complete then return .ok { state with workspace }
    if state.route != .f4 && state.checkpoint.phase == .input &&
        (state.signature.phase == .input || state.signature.phase == .rounds) then
      let (result, workspace) :=
        (Signature.F4.step state.context { limits with batchSize := state.signature.batchSize }
          state.generators state.signature).run workspace
      match result with
      | .ok signature =>
        let checkpoint : F4.Checkpoint := match signature.phase with
          | .interreduce => { basis := signature.state.basis, phase := .interreduce, cache := signature.cache }
          | .complete => { basis := signature.state.basis, phase := .complete }
          | _ => state.checkpoint
        -- The labelled state is released once its basis has moved to plain F4.
        let signature := if checkpoint.phase == .input then signature else { phase := signature.phase }
        state := { state with workspace, signature, checkpoint }
      | .error error => return fail { state with workspace } error
      continue
    if state.checkpoint.phase == .input && state.signature.phase == .handover &&
        !state.signature.echelon.isEmpty then
      -- Plain F4 starts from the reduced generators the handover supplies.
      let (result, workspace) :=
        (F4.restart state.context limits state.signature.echelon).run workspace
      match result with
      | .ok checkpoint => state := { state with workspace, checkpoint, signature := { phase := .handover } }
      | .error error => return fail { state with workspace } error
      continue
    -- The retained checkpoint keeps its basis and queue for exhaustion but
    -- releases its reducer cache, a checked memo, so the step owns the cache.
    let checkpoint := state.checkpoint
    state := { state with checkpoint := { checkpoint with cache := .empty } }
    let (result, workspace) := (F4.step state.context limits state.generators checkpoint).run workspace
    match result with
    | .ok checkpoint => state := { state with workspace, checkpoint }
    | .error error => return fail { state with workspace } error
  return fail state (.exhausted .rounds)

private def decodeComplete (limits : Limits) (state : ResumeState) : ComputeResult :=
  match (decode state limits).run state.workspace with
  | (.ok candidate, workspace) => .candidate candidate workspace.statistics
  | (.error error, workspace) => fail { state with workspace } error

/-- Decode the completed reduced basis of `resumeBasis` into the interchange
format: the only conversion between the internal basis and the candidate. The
state first goes through `resumeBasis`, which returns a complete state at once,
so this is `resumeWith` on every state. -/
def decodeCandidate (limits : Limits) (state : ResumeState) : ComputeResult :=
  match resumeBasis limits state with
  | .ok state => decodeComplete limits state
  | .error result => result

/-- `decodeCandidate` without the decoded polynomials, for callers that encode
the basis themselves: the complete state whose workspace carries the decoding
charges, or the result `decodeCandidate` returns. On success the candidate of
`decodeCandidate` has the polynomials `Polynomial.toRaw` of `checkpoint.basis`
over `workspace.table`, and its statistics are `workspace.statistics`. -/
def chargeCandidate (limits : Limits) (state : ResumeState) : Except ComputeResult ResumeState :=
  match resumeBasis limits state with
  | .ok state =>
    match (F4.decodeCharge state.context limits state.checkpoint.basis).run state.workspace with
    | (.ok (), workspace) => .ok { state with workspace }
    | (.error error, workspace) => .error (fail { state with workspace } error)
  | .error result => .error result

/-- Piece `i` of the interchange basis text of `state.checkpoint.basis` over
`workspace.table`: a separating comma when `i > 0`, then the encoding of member
`i`. For a state from `chargeCandidate`, `[`, the pieces in order and `]` are
`Native.Raw.encode` of the polynomials of `decodeCandidate`, so the basis text
can be written one member at a time. -/
def ResumeState.encodeMember (state : ResumeState) (i : Nat) : ByteArray :=
  state.checkpoint.basis[i]!.polynomial.encodeRaw state.context.field state.workspace.table
    (if i == 0 then .empty else ByteArray.empty.push ','.toUInt8)

/-- Resume under new absolute cumulative allowances. Used work is never reset;
restarting an exhausted stage charges its work again. Identity is sealed inside
the state, so resumption cannot change its field, order, generators, scheduling or route:
a `limits.route` different from the state's route is `ComputeError.route`.
`limits.scheduling` is ignored in favor of the original state choice, and in the
labelled phase of the signature route so is `limits.batchSize`.
It is `resumeBasis`, then the decoding of `decodeCandidate`. -/
def resumeWith (limits : Limits) (initial : ResumeState) : ComputeResult :=
  match resumeBasis limits initial with
  | .ok state => decodeComplete limits state
  | .error result => result

/-- The initial state of `computeCore`, `none` for a context the route rejects. -/
def initialCore (context : Context) (limits : Limits) (generators : Array RawPolynomial)
    (randomState : UInt64 := 0) : Option ResumeState :=
  let supported := Signature.supports context
  if limits.route == .signature && !supported then none
  else
  let unsupported := limits.route == .auto && !supported
  let signature : Signature.Checkpoint := if unsupported then { phase := .handover }
    else { batchSize := limits.batchSize, policy := limits.route == .auto }
  let handover : Option Handover := if unsupported then some .context else none
  let statistics : Statistics := { route := limits.route, signature.handover := handover }
  some ⟨context, generators, { table := { arity := context.variables }, statistics }, {}, randomState,
    limits.scheduling, limits.route, signature⟩

/-- Deterministic finite-prime-field F4 with explicit degree/sugar batching, exact symbolic
closure, joint Macaulay elimination, product/chain criteria and final canonical
interreduction. `limits.route = .signature` selects signature-based F4
(`HexGroebner/Signature/F4.lean`) with the same final interreduction, rejecting
unsupported contexts with `ComputeError.route`. `limits.route = .auto` runs
signature-based F4 under its handover policy where supported, and plain F4
otherwise, recorded as handover `.context` before the first round. A handover
restarts plain F4 from the reduced row echelon form of `generators` that the
signature route computed, and a `.context` handover starts from `generators`.
After `Signature.F4.roundCap` labelled rounds with signatures pending,
`.auto` hands over (`Handover.rounds`) and `.signature` fails with
`ComputeError.route`. The default `Limits.route` is `.auto`. Part (1) of `computeWith_refines`
(`HexGroebnerTheory`) covers every route; part (2), settling, covers only
`limits.route = .f4`. Success is explicitly an
unchecked candidate. Deterministic execution consumes no random samples and
returns the supplied state unchanged. -/
def computeCore (context : Context) (limits : Limits) (generators : Array RawPolynomial)
    (randomState : UInt64 := 0) : ComputeResult :=
  let supported := Signature.supports context
  if limits.route == .signature && !supported then
    .invalid .route { route := .signature }
  else
  let unsupported := limits.route == .auto && !supported
  let signature : Signature.Checkpoint := if unsupported then { phase := .handover }
    else { batchSize := limits.batchSize, policy := limits.route == .auto }
  let handover : Option Handover := if unsupported then some .context else none
  let statistics : Statistics := { route := limits.route, signature.handover := handover }
  resumeWith limits ⟨context, generators,
    { table := { arity := context.variables }, statistics }, {}, randomState,
    limits.scheduling, limits.route, signature⟩

/-- `computeCore` resumes from `initialCore`. -/
theorem computeCore_eq (context : Context) (limits : Limits) (generators : Array RawPolynomial)
    (randomState : UInt64) :
    computeCore context limits generators randomState =
      match initialCore context limits generators randomState with
      | some state => resumeWith limits state
      | none => .invalid .route { route := .signature } := by
  unfold computeCore initialCore
  dsimp only
  split <;> rfl

/-- The initial state of `computeWith`: `initialCore` on the generators after
the gated, ideal-preserving unit saturation (`HexGroebner/UnitSaturation.lean`).
`none` for a context the route rejects. -/
def initialState (context : Context) (limits : Limits) (generators : Array RawPolynomial)
    (randomState : UInt64 := 0) : Option ResumeState :=
  initialCore context limits (UnitSaturation.apply context generators) randomState

/-- The candidate route: `computeCore` (documented above) on the generators after
the gated, ideal-preserving unit saturation (`HexGroebner/UnitSaturation.lean`).
The rewritten generators span the same ideal, so the candidate is the same
reduced basis; the rewrite only changes the work. -/
def computeWith (context : Context) (limits : Limits) (generators : Array RawPolynomial)
    (randomState : UInt64 := 0) : ComputeResult :=
  computeCore context limits (UnitSaturation.apply context generators) randomState

/-- `computeWith` is `computeCore` on the unit-saturated generators. -/
theorem computeWith_eq_computeCore (context : Context) (limits : Limits)
    (generators : Array RawPolynomial) (randomState : UInt64) :
    computeWith context limits generators randomState =
      computeCore context limits (UnitSaturation.apply context generators) randomState := by
  unfold computeWith
  rfl

/-- `computeWith` resumes from `initialState`, the entry the driver times. -/
theorem computeWith_eq (context : Context) (limits : Limits) (generators : Array RawPolynomial)
    (randomState : UInt64) :
    computeWith context limits generators randomState =
      match initialState context limits generators randomState with
      | some state => resumeWith limits state
      | none => .invalid .route { route := .signature } :=
  computeCore_eq context limits _ randomState

end Hex.Groebner
