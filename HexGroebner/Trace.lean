/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.F4
import all HexGroebner.Signature.F4
public import HexGroebner.F4
public import HexGroebner.Elimination

public section

/-! Learned F4 traces for repeated systems with the same support, in the style
of Groebner.jl's `learn`/`apply`. Learning runs deterministic F4 and records the
support of every normalized generator and of the autoreduced input basis, and,
for every pair batch, its column map, the multiplied reducer and target rows and
the supports and sugars of the new basis elements. Applying a trace to other coefficients
(another prime or another specialization) rebuilds exactly those rows from the
current basis, skipping pair selection, criteria and symbolic preprocessing, and
validates every step: generator supports, input-basis supports and sugars, row
supports within the recorded columns, the exact supports and sugars of every
batch's new basis elements and the final leading monomials. Every recorded
target row is reduced again. The check is per batch, not per target: a changed
cancellation is rejected when it changes the number, supports or sugars of the
batch's new elements, and otherwise the batch yields the same basis elements up
to coefficients. Any failure is reported as a mismatch so the caller can
compute afresh.

Pair selection, the criteria and symbolic preprocessing depend only on the
supports, leading monomials and sugars of the basis, so by induction over the
batches a validated application builds the same matrices as fresh F4 on the new
generators. The applied result is nevertheless an unchecked candidate: a trace
is neither a Gröbner certificate nor a proof for another input, and
`Checked.certifyFrom` decides.

Learning follows `Limits.route`. A signature run (`HexGroebner/Signature/F4.lean`)
that completes its labelled phase records the supports and order of the
reduced row echelon input generators, whose order by increasing leading
monomial is the order of the indexed generators, and, for every labelled round
that built a matrix, its columns, its rows in signature order (source element,
multiplier and mode), the selected signatures, the pivot rows and which of them
became new elements, and the supports and sugars of the new elements. Applying
it recomputes the reduced row echelon generators over the new field and checks
their supports and sugars, so their order and leading monomials; rebuilds every
recorded row from the labelled basis within the recorded columns; reduces the
rows in the recorded order under the recorded modes by the signature elimination
`SymbolicMatrix.ordered`; and requires the recorded pivot pattern and the
supports and sugars of the new elements. Rows reducing to zero are reduced
again. No signature is selected, rewritten or installed during application.

Selection, the syzygy and rewrite criteria, the 1-singular rule and signature
preprocessing read only the labels, supports and leading monomials of the
labelled basis and the syzygy signatures, which a zero row adds, so by induction
a validated labelled application builds the same rows as a fresh `.signature`
run. The handover policy of `.auto` also reads the multiply-adds of each
elimination, which depend on the coefficients, so a fresh `.auto` run over the
new coefficients may hand over at another round, or not at all. Application
follows the recorded schedule: a trace that completed its labelled phase
replays it, and a run that handed over records only the plain F4 run from the
autoreduced input basis, which is the reduced row echelon input that
`F4.restart` receives, so its application is a plain application. Either way
the applied result is an unchecked candidate that certification decides. -/

namespace Hex.Groebner.Trace
open Computation

/-- One multiplied row: source basis index, interned multiplier and sugar. -/
structure Row where
  basis : Nat
  multiplier : Nat
  sugar : Nat
  deriving BEq, Repr, Inhabited

/-- One recorded pair batch. Targets are every selected row, in selection order;
`basis` and `sugars` hold the packed supports and sugars of the batch's new
basis elements. -/
structure Round where
  columns : Array Nat
  reducers : Array Row
  targets : Array Row
  basis : Array ByteArray
  sugars : Array Nat
  deriving Inhabited

/-- One recorded labelled round of signature-based F4 that built a matrix. Rows
are in the signature order of the round. `rows` holds the packed `u32` pairs
(source element, multiplier) of the rows, `modes` their modes
(`Native.Signature.selectedMode`, `reducerMode`, `duplicateMode`) and
`selected` the packed `u32` pairs (index, Schreyer monomial) of the selected
signatures, in row order. `pivots` holds one packed `u32` word `2·row + kept`
per pivot, in increasing row order, where `kept` marks a pivot that became a
new labelled element; `basis` and `sugars` hold the supports and sugars of the
new elements. -/
structure Labelled where
  columns : ByteArray
  rows : ByteArray
  modes : ByteArray
  selected : ByteArray
  pivots : ByteArray
  basis : Array ByteArray
  sugars : Array Nat
  deriving Inhabited

end Hex.Groebner.Trace

namespace Hex.Groebner

/-- A learned trace fixes the variable count, order, pair scheduling and the
supports of the generators, and owns the monomial arena whose identifiers its
supports and rounds use. The field may change when applying it; coefficients
are never recorded. -/
structure Trace where
  private mk ::
  variables : Nat
  order : TermOrder
  scheduling : Scheduling
  table : MonomialTable
  /-- Packed supports of the normalized generators, in input order. -/
  inputs : Array ByteArray
  /-- Packed supports of the autoreduced input basis. -/
  basis : Array ByteArray
  /-- Sugars of the autoreduced input basis. -/
  sugars : Array Nat
  /-- Recorded plain F4 batches, from the autoreduced input basis: of a plain
  run, or of the plain run after a handover. Empty for a signature run that
  completed its labelled phase. -/
  rounds : Array Trace.Round
  final : Array Nat
  /-- The learned run ended at a unit basis element. -/
  unit : Bool
  /-- The route the trace was learned on. -/
  route : Route
  /-- Whether the learned run completed its labelled phase: application then
  replays `labelled` from the indexed generators, and otherwise `rounds`. -/
  signature : Bool
  /-- Recorded labelled rounds that built a matrix, when `signature`. -/
  labelled : Array Trace.Labelled
  /-- The handover of a signature run and the labelled round it ended
  (`SignatureStatistics.handoverRound`). -/
  handover : Option (Handover × Nat)

end Hex.Groebner

namespace Hex.Groebner.Trace
open Computation

/-- Why an application was abandoned. `round` numbers recorded batches;
`basis` reports new basis elements differing in number, support or sugar. -/
inductive Mismatch where
  | context
  | input
  | index (round : Nat)
  | support (round : Nat)
  | basis (round : Nat)
  /-- A labelled round's pivot rows or new-element pattern changed. -/
  | pivots (round : Nat)
  | final
  deriving BEq, Repr

/-- Learning reports `allocatedBytes` including the monomial arena retained by
the trace. -/
inductive LearnResult where
  | learned (trace : Trace) (candidate : Candidate) (statistics : Statistics)
  | invalid (error : ComputeError) (statistics : Statistics)
  | internal (error : MatrixError) (statistics : Statistics)
  | exhausted (resource : F4Resource) (statistics : Statistics)
  | representation (error : MonomialError) (statistics : Statistics)

/-- Application is one atomic bounded operation: exhaustion reports the
consumed counters and the caller retries with a larger allowance or falls back.
Reported `allocatedBytes` include the growth of the monomial arena beyond the
trace's; the whole live arena still counts against `packedBytes`. -/
inductive ApplyResult where
  | candidate (value : Candidate) (statistics : Statistics)
  | mismatch (reason : Mismatch) (statistics : Statistics)
  | invalid (error : ComputeError) (statistics : Statistics)
  | internal (error : MatrixError) (statistics : Statistics)
  | exhausted (resource : F4Resource) (statistics : Statistics)
  | representation (error : MonomialError) (statistics : Statistics)

private def leading (basis : Array BasisElement) : Array Nat :=
  basis.map fun g => if g.polynomial.size == 0 then 0 else g.polynomial.monomial 0

/-- Compare packed supports and sugars, charging both sides of every scan. -/
private def same (limits : Limits) (current recorded : Array (ByteArray × Nat)) : Computation Bool := do
  spend limits 1
  if current.size != recorded.size then return false
  let mut equal := true
  for (a,b) in current.zip recorded do
    if a.1.size != b.1.size || a.2 != b.2 then equal := false; break
    spend limits ((a.1.size+b.1.size)/4+1)
    if a.1.data != b.1.data then equal := false; break
  return equal

private def labels (basis : Array BasisElement) : Array (ByteArray × Nat) :=
  basis.map fun g => (g.polynomial.support,g.sugar)

private def row (r : SymbolicReducer) : Row := ⟨r.basis,r.multiplier,r.sugar⟩

/-- One learned F4 batch, mirroring `F4.round` and recording its rows. -/
private def learnRound (context : Context) (limits : Limits) (checkpoint : F4.Checkpoint) :
    Computation (F4.Checkpoint × Option Round) := do
  if checkpoint.queue.heap.isEmpty then return ({ checkpoint with phase := .interreduce, choices := {} },none)
  let s ← get
  if s.statistics.rounds ≥ limits.rounds then throw (.exhausted .rounds)
  set { s with statistics.rounds := s.statistics.rounds+1 }
  let index ← ReducerIndex.build context limits (← checkpoint.queue.restrict context limits checkpoint.basis)
  let (pairs,queue) ← checkpoint.queue.select context limits index checkpoint.basis
    (some checkpoint.priority)
  modify fun s => { s with statistics.largestBatch := max s.statistics.largestBatch pairs.size }
  if pairs.isEmpty then return ({ checkpoint with queue },none)
  let same := checkpoint.priority == pairs[0]!.priority
  let more := queue.heap.first?.any (·.priority == pairs[0]!.priority)
  let rows ← PairRows.prepare context limits checkpoint.basis pairs checkpoint.cache
  spend limits rows.targets.size
  let targets := rows.targets.map fun r => BasisElement.mk r.polynomial r.sugar
  let matrix ← SymbolicMatrix.prepareWith context limits index checkpoint.basis targets rows.cache rows.reducers
    (if same then checkpoint.choices else {}) more
  let new ← matrix.eliminate context limits
  spend limits (matrix.reducers.size+rows.targets.size+new.size+1)
  let round : Round := ⟨matrix.columns,matrix.reducers.map row,rows.targets.map row,
    new.map (·.polynomial.support),new.map (·.sugar)⟩
  return (← F4.commit context limits checkpoint { queue with density := some matrix.density } pairs
    matrix.cache matrix.choices new,some round)

/-- Learned plain F4 from an autoreduced input basis: the final basis, the
recorded batches and whether the run ended at a unit. -/
private def learnPlain (context : Context) (limits : Limits) (input : Array BasisElement) :
    Computation (Array BasisElement × Array Round × Bool) := do
  let mut checkpoint ← F4.start context limits input
  let mut rounds := #[]
  for _ in [:limits.rounds+1] do
    if checkpoint.phase != .pairs then break
    let (next,round) ← learnRound context limits checkpoint
    checkpoint := next
    if let some round := round then rounds := rounds.push round
  if checkpoint.phase == .pairs then throw (.exhausted .rounds)
  let unit := checkpoint.phase == .complete
  let basis ← if unit then pure checkpoint.basis else F4.interreduce context limits checkpoint.basis checkpoint.cache
  return (basis,rounds,unit)

/-- A learned run: the final basis, the normalized generator supports, the
autoreduced input basis, the plain batches, the labelled rounds, whether the
run ended at a unit and whether it completed its labelled phase. -/
private abbrev Learned :=
  Array BasisElement × Array ByteArray × Array BasisElement × Array Round × Array Labelled × Bool × Bool

private def learnRun (context : Context) (limits : Limits) (raw : Array RawPolynomial) :
    Computation Learned := do
  spend limits 1
  let (normalized,input) ← F4.reduceInput context limits raw
  let (basis,rounds,unit) ← learnPlain context limits input
  return (basis,normalized.map (·.support),input,rounds,#[],unit,false)

/-- Append a packed `u32` word; a value above the `u32` range is a
representation error, as for the signature labels. -/
private def push32 (b : ByteArray) (n : Nat) : Computation ByteArray := do
  if n > 4294967295 then throw (.representation .index)
  return Packed.push .u32 b n.toUInt64

@[inline] private def read32 (b : ByteArray) (k : Nat) : Nat := (Packed.read .u32 b k).toNat

/-- The record of a committed labelled round, from the rows `split` cleared,
their modes, the pivots of `SymbolicMatrix.ordered` and the new elements. -/
private def labelledOf (columns : Array Nat) (rows : Array Signature.Row) (modes : ByteArray)
    (pivots : Array (Nat × Nat × Option Polynomial)) (fresh : Array (Polynomial × Signature.Sig)) :
    Computation Labelled := do
  let table := (← get).table
  let mut cs := ByteArray.emptyWithCapacity (4*columns.size)
  for c in columns do cs ← push32 cs c
  let mut rs := ByteArray.emptyWithCapacity (8*rows.size)
  let mut selected := {}
  for r in rows do
    rs ← push32 (← push32 rs r.source) r.multiplier
    if r.selected then selected ← push32 (← push32 selected r.sig.index) r.sig.schreyer
  let mut ps := ByteArray.emptyWithCapacity (4*pivots.size)
  for (row,_,p) in pivots do ps ← push32 ps (2*row+(if p.isSome then 1 else 0))
  return ⟨cs,rs,modes,selected,ps,fresh.map (·.1.support),fresh.map fun (_,sig) => table.degree sig.schreyer⟩

/-- The indexed generators from the reduced row echelon input generators,
mirroring `Signature.F4.input` after its elimination. -/
private def labelledInput (context : Context) (limits : Limits) (echelon : Array BasisElement)
    (policy : Bool) : Computation Signature.Checkpoint := do
  if let some g := Signature.F4.unit (← get).table echelon then
    if limits.basis == 0 then throw (.exhausted .basis)
    return { phase := .complete, state := { basis := #[g] } }
  if policy && !echelon.isEmpty then
    if let some reason ← Signature.F4.direct context limits echelon then
      Signature.F4.bump fun s => { s with handover := some reason }
      return { phase := .handover, policy, echelon }
  let leads := (← sort context limits (echelon.map (·.polynomial.monomial 0))).reverse
  spend limits echelon.size
  let positions := echelon.zipIdx.foldl
    (fun (m : Std.HashMap Nat Nat) (g, i) => m.insert (g.polynomial.monomial 0) i) {}
  let generators := leads.map fun lead => echelon[positions[lead]!]!
  let one ← intern limits (Array.replicate context.variables 0)
  let m := generators.size
  let mut state : Signature.State := { leading := leads, members := Array.replicate m #[],
                                       syzygies := Array.replicate m {} }
  for i in [:m] do state ← state.push context limits generators[i]! i one leads[i]!
  for i in [:m] do state ← state.principal context limits i
  for i in [:m] do state ← state.install context limits i
  return { phase := .rounds, state, echelon }

/-- One learned labelled round, mirroring `Signature.F4.round` and recording
each committed round that built a matrix. -/
private def learnLabelled (context : Context) (limits : Limits) (checkpoint : Signature.Checkpoint) :
    Computation (Signature.Checkpoint × Option Labelled) := do
  if checkpoint.state.pending.isEmpty then return ({ checkpoint with phase := .interreduce },none)
  if checkpoint.ordinal ≥ Signature.F4.roundCap then
    if checkpoint.policy then return (← Signature.F4.handOver checkpoint .rounds,none)
    throw .route
  let s ← get
  if s.statistics.rounds ≥ limits.rounds then throw (.exhausted .rounds)
  set { s with statistics.rounds := s.statistics.rounds + 1 }
  let (selected, state, whole) ← Signature.F4.select context limits checkpoint.state
  modify fun s => { s with statistics.largestBatch := max s.statistics.largestBatch selected.size }
  let round ← if selected.isEmpty then pure ⟨#[], #[], checkpoint.cache⟩
    else Signature.prepare context limits state checkpoint.cache selected
  if round.rows.isEmpty then
    Signature.F4.bump fun s => { s with emptyRounds := s.emptyRounds + 1 }
    if !(checkpoint.policy && whole) then
      return ({ checkpoint with state, cache := round.cache, ordinal := checkpoint.ordinal + 1 },none)
    let (reason, gate) := Signature.F4.close checkpoint.gate state.basis.size
    if let some reason := reason then return (← Signature.F4.handOver checkpoint reason,none)
    return ({ checkpoint with state, cache := round.cache, gate, ordinal := checkpoint.ordinal + 1 },none)
  let total := round.rows.size
  let signed := round.rows.countP (·.selected)
  Signature.F4.bump fun s => { s with rows := s.rows + total, signatureRows := s.signatureRows + signed }
  spend limits round.rows.size
  let gate := checkpoint.gate
  let bound := if checkpoint.policy then Signature.F4.workBound gate.previous else none
  if bound.any (gate.subs > ·) then return (← Signature.F4.handOver checkpoint .work,none)
  if checkpoint.policy && Signature.F4.dense round then return (← Signature.F4.handOver checkpoint .dense,none)
  let modes := ByteArray.mk (round.rows.map fun r =>
    if r.selected then Native.Signature.selectedMode
    else if r.duplicate then Native.Signature.duplicateMode else Native.Signature.reducerMode)
  let cache := round.cache
  let columns := round.columns
  let (labels, rows) := Signature.F4.split round.rows
  let matrix : SymbolicMatrix := { columns, reducers := rows, targets := #[], cache }
  let cap := bound.map (· - gate.subs)
  let (some pivots, subs) ← matrix.ordered context limits modes (Signature.F4.kept modes) cap |
    return (← Signature.F4.handOver checkpoint .work,none)
  let zeros := (← get).statistics.signature.zeroReductions
  let (fresh, state) ← Signature.F4.classify context limits state labels pivots
  let zeroed := (← get).statistics.signature.zeroReductions - zeros
  let record ← labelledOf columns labels modes pivots fresh
  let table := (← get).table
  if let some (g, _) := fresh.find? fun (g, _) => table.degree (g.monomial 0) == 0 then
    if limits.basis == 0 then throw (.exhausted .basis)
    return ({ phase := .complete, state := { basis := #[⟨g, 0⟩] }, cache := cache },some record)
  let mut gate := { gate with fresh := gate.fresh + fresh.size, zero := gate.zero + zeroed,
                              subs := gate.subs + subs, built := true }
  if checkpoint.policy then
    let old := state.basis.size - (gate.fresh - fresh.size)
    let table := (← get).table
    let mut gap := gate.gap
    for (g, sig) in fresh do
      gap := max gap (table.degree sig.schreyer - table.degree (g.monomial 0))
    let divisible ← Signature.F4.divisible context limits state old fresh
    gate := { gate with gap := gap, divisible := gate.divisible + divisible }
    if whole then
      let (reason, next) := Signature.F4.close gate (state.basis.size + fresh.size)
      if let some reason := reason then return (← Signature.F4.handOver checkpoint reason,none)
      gate := next
  let start := state.basis.size
  let mut state := state
  for (g, sig) in fresh do
    let t ← combine limits .quotient sig.schreyer state.leading[sig.index]!
    state ← state.push context limits ⟨g, (← get).table.degree sig.schreyer⟩ sig.index t sig.schreyer
  for n in [start:state.basis.size] do state ← state.principal context limits n
  for n in [start:state.basis.size] do state ← state.install context limits n
  return ({ checkpoint with phase := .rounds, state, cache := cache, gate,
                            ordinal := checkpoint.ordinal + 1 },some record)

/-- A learned signature run (`policy` for `Route.auto`): the labelled phase,
then plain F4's final interreduction, or after a handover plain F4 from the
autoreduced input basis, which is the reduced row echelon input that
`F4.restart` receives. -/
private def learnSignature (context : Context) (limits : Limits) (raw : Array RawPolynomial)
    (policy : Bool) : Computation Learned := do
  spend limits 1
  let (normalized,input) ← F4.reduceInput context limits raw
  let supports := normalized.map (·.support)
  let mut checkpoint := { (← labelledInput context limits input policy) with
    batchSize := limits.batchSize, policy }
  let limits := { limits with batchSize := checkpoint.batchSize }
  let mut labelled := #[]
  for _ in [:limits.rounds+2] do
    if checkpoint.phase != .rounds then break
    spend limits 1
    let (next,record) ← learnLabelled context limits checkpoint
    checkpoint := { next with batchSize := checkpoint.batchSize }
    if let some record := record then labelled := labelled.push record
  match checkpoint.phase with
  | .rounds | .input => throw (.exhausted .rounds)
  | .complete => return (checkpoint.state.basis,supports,input,#[],labelled,true,!labelled.isEmpty)
  | .interreduce =>
    spend limits 1
    let basis ← F4.interreduce context limits checkpoint.state.basis checkpoint.cache
    return (basis,supports,input,#[],labelled,false,true)
  | .handover =>
    let (basis,rounds,unit) ← learnPlain context limits input
    return (basis,supports,input,rounds,#[],unit,false)

private def candidate (context : Context) (limits : Limits) (scheduling : Scheduling)
    (polynomials : Array RawPolynomial) : Candidate :=
  ⟨context,polynomials,0,limits.batchSize,limits.nativeRows,limits.nativeMonomials,limits.gebauerMoller,
    limits.batchInterreduce,scheduling⟩

/-- Counters including the monomial arena held by the workspace beyond the
`base` bytes it started from. -/
private def totals (base : Nat) (workspace : Workspace) : Statistics :=
  { workspace.statistics with
    allocatedBytes := workspace.statistics.allocatedBytes+(workspace.table.bytes-base) }

/-- The admission checks of `resumeWith` for a workspace about to run. -/
private def admit (context : Context) (limits : Limits) (table : MonomialTable) : Option F4Resource :=
  if context.variables > limits.variables then some .variables
  else if table.count > limits.monomials then some .monomials
  else if table.bytes > limits.packedBytes then some .packedBytes
  else none

/-- Learn a trace from a deterministic run on these generators and return its
unchecked candidate, the reduced basis `computeCore` computes, together with the
trace. The run follows `limits.route` as `computeCore` does: `.f4` runs plain F4;
`.signature` runs signature-based F4 without handover and rejects unsupported
contexts with `ComputeError.route`; `.auto` runs signature-based F4 under the
handover policy on supported contexts and plain F4 otherwise. A signature run
that completes its labelled phase records its labelled rounds; one that hands
over records only the plain run from the autoreduced input basis, which is the
reduced row echelon input plain F4 restarts from, and the handover itself. -/
def learnWith (context : Context) (limits : Limits) (generators : Array RawPolynomial) : LearnResult :=
  let table : MonomialTable := { arity := context.variables }
  let supported := Signature.supports context
  if limits.route == .signature && !supported then .invalid .route { route := .signature } else
  let labelled := limits.route != .f4 && supported
  let handover : Option Handover := if limits.route == .auto && !supported then some .context else none
  let statistics : Statistics := { route := limits.route, signature.handover := handover }
  match admit context limits table with
  | some resource => .exhausted resource statistics
  | none =>
    let action : Computation (Trace × Candidate) := do
      let (basis,inputs,input,rounds,labels,unit,signature) ←
        if labelled then learnSignature context limits generators (limits.route == .auto)
        else learnRun context limits generators
      let polynomials ← F4.decodeBasis context limits basis
      let s ← get
      let handover := s.statistics.signature.handover.map (·,s.statistics.signature.handoverRound)
      let trace : Trace := {
        variables := context.variables
        order := context.order
        scheduling := limits.scheduling
        table := s.table
        inputs := inputs
        basis := input.map (·.polynomial.support)
        sugars := input.map (·.sugar)
        rounds := rounds
        final := leading basis
        unit := unit
        route := limits.route
        signature := signature
        labelled := labels
        handover := handover }
      return (trace,candidate context limits limits.scheduling polynomials)
    match action.run { table, statistics } with
    | (.ok (trace,value),workspace) => .learned trace value (totals 0 workspace)
    | (.error (.exhausted resource),workspace) => .exhausted resource (totals 0 workspace)
    | (.error (.representation error),workspace) => .representation error (totals 0 workspace)
    | (.error (.matrix error),workspace) => .internal error (totals 0 workspace)
    | (.error error,workspace) => .invalid error (totals 0 workspace)

private abbrev Apply := ExceptT Mismatch Computation

private def rebuild (context : Context) (limits : Limits) (basis : Array BasisElement) (index : Nat)
    (columns : Std.HashSet Nat) (r : Row) : Apply SymbolicReducer := do
  if r.basis ≥ basis.size then throw (.index index)
  let g := basis[r.basis]!.polynomial
  if g.size == 0 then throw (.index index)
  let p ← (g.multiply context limits r.multiplier : Computation Polynomial)
  spend limits (p.size+1)
  for i in [:p.size] do
    if !columns.contains (p.monomial i) then throw (.support index)
  return ⟨r.basis,r.multiplier,p,r.sugar⟩

private def applyRound (context : Context) (limits : Limits) (basis : Array BasisElement)
    (index : Nat) (round : Round) : Apply (Array BasisElement) := do
  spend limits (round.columns.size+round.reducers.size+round.targets.size+1)
  allocate limits (16*round.columns.size)
  let s ← (get : Computation Workspace)
  if s.statistics.rounds ≥ limits.rounds then (throw (.exhausted .rounds) : Computation Unit)
  set { s with statistics.rounds := s.statistics.rounds+1 }
  let columns : Std.HashSet Nat := round.columns.foldl (·.insert ·) {}
  let reducers ← round.reducers.mapM (rebuild context limits basis index columns)
  let targets ← round.targets.mapM (rebuild context limits basis index columns)
  let matrix : SymbolicMatrix :=
    { columns := round.columns, reducers, targets := targets.map (fun r => ⟨r.polynomial,r.sugar⟩) }
  let new ← (matrix.eliminate context limits : Computation (Array BasisElement))
  if !(← same limits (labels new) (round.basis.zip round.sugars)) then throw (.basis index)
  return new

/-- One recorded labelled round over the current coefficients: the recorded
rows are rebuilt from the labelled basis within the recorded columns and
reduced in their recorded signature order under their recorded modes by the
signature elimination (`SymbolicMatrix.ordered`, without a work cap). The pivot
rows and which of them become elements must equal the recorded pattern, and the
new elements must have the recorded supports and sugars. -/
private def applyLabelledRound (context : Context) (limits : Limits) (basis : Array BasisElement)
    (index : Nat) (round : Labelled) : Apply (Array BasisElement) := do
  let n := round.modes.size
  let width := round.columns.size/4
  spend limits (width+n+1)
  allocate limits (16*width)
  let s ← (get : Computation Workspace)
  if s.statistics.rounds ≥ limits.rounds then (throw (.exhausted .rounds) : Computation Unit)
  set { s with statistics.rounds := s.statistics.rounds+1 }
  if round.rows.size != 8*n then throw (.index index)
  let columns := (Array.range width).map (read32 round.columns)
  let set : Std.HashSet Nat := columns.foldl (·.insert ·) {}
  let mut rows := Array.emptyWithCapacity n
  for i in [:n] do
    rows := rows.push (← rebuild context limits basis index set
      ⟨read32 round.rows (2*i),read32 round.rows (2*i+1),i⟩)
  let matrix : SymbolicMatrix := { columns, reducers := rows, targets := #[] }
  let (some pivots,_) ← (matrix.ordered context limits round.modes (Signature.F4.kept round.modes) :
      Computation _) | throw (.pivots index)
  spend limits (pivots.size+1)
  if 4*pivots.size != round.pivots.size then throw (.pivots index)
  let mut fresh := #[]
  for j in [:pivots.size] do
    let (row,_,p) := pivots[j]!
    if 2*row+(if p.isSome then 1 else 0) != read32 round.pivots j then throw (.pivots index)
    if let some p := p then fresh := fresh.push p
  if fresh.size != round.sugars.size then throw (.basis index)
  let new := (fresh.zip round.sugars).map fun (p,sugar) => BasisElement.mk p sugar
  if !(← same limits (labels new) (round.basis.zip round.sugars)) then throw (.basis index)
  return new

private def unitOf (limits : Limits) (basis : Array BasisElement) : Apply (Option BasisElement) :=
  (F4.unit limits basis : Computation (Option BasisElement))

private def exhaust (resource : F4Resource) : Apply Unit :=
  (throw (.exhausted resource) : Computation Unit)

/-- The labelled phase over the current coefficients, from the validated
reduced row echelon input generators: the indexed generators by increasing
leading monomial, every recorded labelled round, then plain F4's final
interreduction. No signature is selected, rewritten or installed. -/
private def applyLabelled (trace : Trace) (context : Context) (limits : Limits)
    (echelon : Array BasisElement) : Apply (Array BasisElement) := do
  let leads := (← (sort context limits (echelon.map (·.polynomial.monomial 0)) : Computation _)).reverse
  spend limits echelon.size
  let positions := echelon.zipIdx.foldl
    (fun (m : Std.HashMap Nat Nat) (g,i) => m.insert (g.polynomial.monomial 0) i) {}
  let mut basis := leads.map fun lead => echelon[positions[lead]!]!
  if basis.size > limits.basis then exhaust .basis
  for i in [:trace.labelled.size] do
    let new ← applyLabelledRound context limits basis i trace.labelled[i]!
    if i+1 == trace.labelled.size && trace.unit then
      let some g ← unitOf limits new | throw (.basis i)
      if limits.basis == 0 then exhaust .basis
      return #[⟨g.polynomial,0⟩]
    if (← unitOf limits new).isSome then throw (.basis i)
    if basis.size+new.size > limits.basis then exhaust .basis
    basis := basis ++ new
  if trace.unit then throw .final
  let reduced ← (F4.interreduce context limits basis .empty : Computation (Array BasisElement))
  if leading reduced != trace.final then throw .final
  return reduced

private def applyRun (trace : Trace) (context : Context) (limits : Limits) (raw : Array RawPolynomial) :
    Apply (Array BasisElement) := do
  spend limits 1
  let (normalized,basis) ← (F4.reduceInput context limits raw : Computation _)
  if !(← same limits (normalized.map ((·.support,0))) (trace.inputs.map ((·,0)))) then throw .input
  if !(← same limits (labels basis) (trace.basis.zip trace.sugars)) then throw .input
  if let some g ← unitOf limits basis then
    if !trace.unit || !trace.rounds.isEmpty || trace.signature then throw .input
    if limits.basis == 0 then exhaust .basis
    return #[g]
  if trace.signature then return ← applyLabelled trace context limits basis
  if trace.unit && trace.rounds.isEmpty then throw .input
  if basis.size > limits.basis then exhaust .basis
  let mut basis := basis
  for i in [:trace.rounds.size] do
    let new ← applyRound context limits basis i trace.rounds[i]!
    if i+1 == trace.rounds.size && trace.unit then
      let some g ← unitOf limits new | throw (.basis i)
      if limits.basis == 0 then exhaust .basis
      return #[g]
    if (← unitOf limits new).isSome then throw (.basis i)
    if basis.size+new.size > limits.basis then exhaust .basis
    basis := basis ++ new
  if trace.unit then throw .final
  let reduced ← (F4.interreduce context limits basis .empty : Computation (Array BasisElement))
  if leading reduced != trace.final then throw .final
  return reduced

/-- Apply a learned trace to generators with the same variable count, order and
generator supports, over any admitted prime field. The workspace starts from the
trace's monomial arena so recorded identifiers keep their meaning; a term added
to or removed from a generator fails the support check. No pairs are installed
or selected, and the candidate records the trace's scheduling. -/
def applyWith (trace : Trace) (context : Context) (limits : Limits) (generators : Array RawPolynomial) :
    ApplyResult :=
  if context.variables != trace.variables || context.order != trace.order ||
      generators.size != trace.inputs.size || trace.table.arity != context.variables then
    .mismatch .context {}
  else match admit context limits trace.table with
  | some resource => .exhausted resource {}
  | none =>
    let action : Computation (Except Mismatch Candidate) := do
      match ← (applyRun trace context limits generators).run with
      | .error reason => return .error reason
      | .ok basis =>
        return .ok (candidate context limits trace.scheduling (← F4.decodeBasis context limits basis))
    match action.run { table := trace.table } with
    | (.ok (.ok value),workspace) => .candidate value (totals trace.table.bytes workspace)
    | (.ok (.error reason),workspace) => .mismatch reason (totals trace.table.bytes workspace)
    | (.error (.exhausted resource),workspace) => .exhausted resource (totals trace.table.bytes workspace)
    | (.error (.representation error),workspace) => .representation error (totals trace.table.bytes workspace)
    | (.error (.matrix error),workspace) => .internal error (totals trace.table.bytes workspace)
    | (.error error,workspace) => .invalid error (totals trace.table.bytes workspace)

/-- Recorded batches, rebuilt rows, and target rows that reduced to zero when
learning; each is reduced again and must reduce to zero on application. -/
def shape (trace : Trace) : Nat × Nat × Nat :=
  (trace.rounds.size+trace.labelled.size,
   trace.rounds.foldl (fun n r => n+r.reducers.size+r.targets.size) 0+
     trace.labelled.foldl (fun n r => n+r.modes.size) 0,
   trace.rounds.foldl (fun n r => n+(r.targets.size-r.basis.size)) 0+
     trace.labelled.foldl (fun n r => n+(r.modes.size-r.pivots.size/4)) 0)

/-- Bytes of the recorded rounds: packed buffers at their size, and plain rows,
columns and sugars at one word per number. The monomial arena is
`trace.table.bytes`. -/
def bytes (trace : Trace) : Nat :=
  let supports (a : Array ByteArray) := a.foldl (· + ·.size) 0
  let plain := trace.rounds.foldl (fun n r =>
    n+8*r.columns.size+24*(r.reducers.size+r.targets.size)+supports r.basis+8*r.sugars.size) 0
  let labelled := trace.labelled.foldl (fun n r =>
    n+r.columns.size+r.rows.size+r.modes.size+r.selected.size+r.pivots.size+supports r.basis+
      8*r.sugars.size) 0
  plain+labelled+supports trace.inputs+supports trace.basis+8*(trace.sugars.size+trace.final.size)

end Hex.Groebner.Trace
