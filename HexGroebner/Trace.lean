/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.F4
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
`Checked.certifyFrom` decides. -/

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
  rounds : Array Trace.Round
  final : Array Nat
  /-- The learned run ended at a unit basis element. -/
  unit : Bool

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

private def learnRun (context : Context) (limits : Limits) (raw : Array RawPolynomial) :
    Computation (Array BasisElement × Array ByteArray × Array BasisElement × Array Round × Bool) := do
  spend limits 1
  let (normalized,input) ← F4.reduceInput context limits raw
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
  return (basis,normalized.map (·.support),input,rounds,unit)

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

/-- Learn a trace from deterministic F4 on these generators and return the
same unchecked candidate as `computeWith`, together with the trace. -/
def learnWith (context : Context) (limits : Limits) (generators : Array RawPolynomial) : LearnResult :=
  let table : MonomialTable := { arity := context.variables }
  match admit context limits table with
  | some resource => .exhausted resource {}
  | none =>
    let action : Computation (Trace × Candidate) := do
      let (basis,inputs,input,rounds,unit) ← learnRun context limits generators
      let polynomials ← F4.decodeBasis context limits basis
      let table := (← get).table
      return (⟨context.variables,context.order,limits.scheduling,table,inputs,
        input.map (·.polynomial.support),input.map (·.sugar),rounds,leading basis,unit⟩,
        candidate context limits limits.scheduling polynomials)
    match action.run { table } with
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

private def unitOf (limits : Limits) (basis : Array BasisElement) : Apply (Option BasisElement) :=
  (F4.unit limits basis : Computation (Option BasisElement))

private def exhaust (resource : F4Resource) : Apply Unit :=
  (throw (.exhausted resource) : Computation Unit)

private def applyRun (trace : Trace) (context : Context) (limits : Limits) (raw : Array RawPolynomial) :
    Apply (Array BasisElement) := do
  spend limits 1
  let (normalized,basis) ← (F4.reduceInput context limits raw : Computation _)
  if !(← same limits (normalized.map ((·.support,0))) (trace.inputs.map ((·,0)))) then throw .input
  if !(← same limits (labels basis) (trace.basis.zip trace.sugars)) then throw .input
  if let some g ← unitOf limits basis then
    if !trace.unit || !trace.rounds.isEmpty then throw .input
    if limits.basis == 0 then exhaust .basis
    return #[g]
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
  (trace.rounds.size,
   trace.rounds.foldl (fun n r => n+r.reducers.size+r.targets.size) 0,
   trace.rounds.foldl (fun n r => n+(r.targets.size-r.basis.size)) 0)

end Hex.Groebner.Trace
