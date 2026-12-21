/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Monomial
public import HexGroebner.NativeRaw
public import HexGroebner.NativeRows
public import HexGroebner.Elimination

public section

/-! Shared allowances for polynomial, symbolic and matrix work. Every nested
call consumes the remaining parent allowance; failures preserve charged work. -/

namespace Hex.Groebner

/-- Exact prime-field and variable/order identity for one computation. -/
structure Context where
  /-- The coefficient field `𝔽_p`. -/
  field : PrimeField
  /-- The number of variables, numbered from `0`. -/
  variables : Nat
  /-- The monomial order used for leading terms, division and the output. -/
  order : TermOrder := .grevlex
  deriving DecidableEq

/-- Number of terms in a canonical packed polynomial. -/
@[inline] def Polynomial.size (p : Polynomial) : Nat := p.support.size / 4

/-- Stable identifier of a term; callers supply an index below `size`. -/
@[inline] def Polynomial.monomial (p : @& Polynomial) (i : Nat) : Nat :=
  (Packed.read .u32 p.support i).toNat

/-- Canonical residue of a term. -/
@[inline] def Polynomial.coefficient (p : @& Polynomial) (field : PrimeField) (i : Nat) : UInt64 :=
  Packed.read field.width p.coefficients i

/-- Whole-computation resource categories. -/
inductive F4Resource where
  | work | packedBytes | monomials | pairs | rounds | matrixEntries | matrixRows | basis | variables
  deriving BEq, Repr

/-- Invalid input, representation exhaustion and consumed allowances are
distinct. Matrix errors indicate a broken invariant at the internal checked
matrix boundary. -/
inductive ComputeError where
  | arity (polynomial term : Nat)
  | coefficient (polynomial term : Nat)
  | representation (error : MonomialError)
  | exhausted (resource : F4Resource)
  | matrix (error : MatrixError)
  /-- The requested candidate route does not support this field or order, or
  differs from the route of the state being resumed, or `Route.signature`
  reached `Signature.F4.roundCap` labelled rounds. -/
  | route
  deriving BEq, Repr

/-- Deterministic critical-pair batching. Both orders break ties by stable
basis indices; propagated sugar labels remain available with either strategy. -/
inductive Scheduling where
  | degree | sugar
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Candidate route, fixed when a computation starts. Signature-based F4
(`HexGroebner/Signature/F4.lean`) supports degree reverse lexicographic order over
primes `2 < p < 2^31`.
- `f4`: plain F4.
- `signature`: signature-based F4 that never hands over, for testing; other
  contexts reject it with `ComputeError.route`, as does reaching
  `Signature.F4.roundCap` labelled rounds.
- `auto`: signature-based F4 with the handover policy of
  `Signature.F4.handover`, which restarts plain F4 from the indexed generators;
  other contexts run plain F4 at once. This is the default of `Limits.route`. -/
inductive Route where
  | f4 | signature | auto
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Why a signature run handed over to plain F4. -/
inductive Handover where
  /-- The context is not supported by signature-based F4. -/
  | context
  /-- A matrix of at least 1000 signature rows with density at least 10%. -/
  | dense
  /-- A degree class's multiply-adds exceeded `Signature.F4.workBound` of the
  previous class's. -/
  | work
  /-- The first degree class reaching signature-minus-lead degree 2 made few zero
  reductions or mostly divisible elements. -/
  | early
  /-- The first degree class reaching signature-minus-lead degree 4 made few zero
  reductions or mostly divisible elements. -/
  | gap
  /-- At least 80% of a degree class's new elements have a divisible leading monomial. -/
  | outgrown
  /-- At least 50 new elements of a degree class, zero reductions under 25% of
  them and at least 30% divisible: a Hex test, not one of msolve's. -/
  | divisible
  /-- The pairs of a degree class's new elements outweigh its multiply-adds. -/
  | pairs
  /-- Before the first round: every indexed generator is a binomial, so the
  rows plain F4 reduces stay binomials (`Signature.F4.direct`). -/
  | binomial
  /-- Before the first round: the indexed generators' leading monomials are
  pairwise coprime, so they already form a Gröbner basis. -/
  | coprime
  /-- The labelled phase reached `Signature.F4.roundCap` committed rounds, a
  fixed cap independent of the allowances. -/
  | rounds
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Absolute cumulative allowances, also used when resuming a computation.
`packedBytes` counts monomial arenas and a common workspace reservation plus cumulative polynomial/matrix packed
payload, plus growth of the reusable symbolic support bitmap, including eight
logical bytes per reducer-cache insertion and
64 logical bytes per recorded row-derivation operation.
It excludes other object headers and allocator capacity. Pair attempts bound
pair metadata, including attempts in retried stages. The basis limit bounds
basis metadata. Work units include exponent visits,
hash operations, sort comparison reservations, scalar operations and the matrix
kernel's work units. No timing result is implied by these operational limits. -/
structure Limits where
  /-- Cumulative work units. -/
  work : Nat := 100000000
  /-- Cumulative logical packed bytes, as described above. -/
  packedBytes : Nat := 256 * 1024 * 1024
  /-- Distinct interned monomials. -/
  monomials : Nat := 1000000
  /-- Critical-pair attempts. -/
  pairs : Nat := 1000000
  /-- F4 rounds. -/
  rounds : Nat := 10000
  /-- Cumulative matrix entries. -/
  matrixEntries : Nat := 10000000
  /-- Cumulative matrix rows. -/
  matrixRows : Nat := 10000000
  /-- Basis polynomials held at once. -/
  basis : Nat := 100000
  /-- Number of variables. -/
  variables : Nat := 10000
  /-- Critical-pair batch cap per round; a value of zero acts as one. With a
  nonzero `batchProbe`, a later batch of a priority class, and over GF(2) or
  after a matrix of at most `sparseTerms` terms per row a class's first batch,
  can exceed it. -/
  batchSize : Nat := 1024
  /-- Fixed when a computation starts; resumption retains the original choice. -/
  scheduling : Scheduling := .degree
  /-- Fixed when a computation starts; resumption retains the original route.
  The default is `.auto`. Part (1) of `computeWith_refines` (`HexGroebnerTheory`)
  covers every route; part (2), settling, covers only `.f4`. -/
  route : Route := .auto
  /-- Use bounded native row translation and elimination; false selects Lean models. -/
  nativeRows : Bool := true
  /-- Prepare checked dense M31 pivots in deterministic untraced matrices,
  within the parent work/memory bounds. Certificate and sampled routes retain
  their existing sparse pivots. -/
  densePivots : Bool := false
  /-- Private packed F2 pivots in bounded untraced matrix frames. -/
  binaryPivots : Bool := true
  /-- Exact delayed reduction, with grouped known-pivot reduction, for untraced
  prime-field matrices whose shape passes `Elimination.prefersDelayed`. Traced and
  certificate-producing matrices keep the immediate route; both produce the same
  rows and counters. -/
  delayedReduction : Bool := true
  /-- Threads for untraced delayed prime-field and sparse F2 matrix frames; values
  above 255 use 255. Results and every counter are independent of this choice. -/
  threads : Nat := 1
  /-- Use bounded packed monomial preparation and exact collision comparison. -/
  nativeMonomials : Bool := true
  /-- Enable minimal-LCM installation and proper-LCM chain pruning. -/
  gebauerMoller : Bool := true
  /-- Share symbolic preprocessing across independent final tail reductions. -/
  batchInterreduce : Bool := true
  /-- Shrink threshold, in thousandths, for continuing a priority class past
  `batchSize`. A batch whose priority is that of the last committed batch, so
  it is selected after that batch's basis elements were installed, does not
  stop at `batchSize` while at most this fraction of the pairs popped by the
  selection were pruned; it stops at the end of the class or as soon as more
  were. Over GF(2), or when the rows of the last matrix averaged at most
  `sparseTerms` terms, a class's first batch takes the whole class, up to
  `PairQueue.classFactor` pairs per basis element, since its elimination is
  cheap next to forming the reducer rows that splitting the class forms twice;
  otherwise it stops at `batchSize`, so its basis elements can prune the rest
  of the class. Zero always caps, as do the signature
  route's own batches. -/
  batchProbe : Nat := 500
  /-- Mean terms per row of the last plain-F4 Macaulay matrix at or below which,
  with a nonzero `batchProbe`, a priority class's first batch takes the whole
  class (see `batchProbe`). Zero disables the rule outside GF(2). -/
  sparseTerms : Nat := 256
  /-- Attempt the certified early exit of plain F4 (`Exit.attempt`): stop the
  pair phase once a witness proves the basis is already a Gröbner basis. The
  output is the same either way. -/
  certifiedExit : Bool := true
  deriving Inhabited

/-- Signature-route counters; all zero on the plain route. Pair attempts are
also counted in `Statistics.pairs`. -/
structure SignatureStatistics where
  /-- Pairs of equal ratio, which are not formed. -/
  singularPairs : Nat := 0
  /-- Regular pairs with coprime leading monomials, entered as syzygy signatures. -/
  coprimePairs : Nat := 0
  /-- Pair signatures discarded at installation by the syzygy criterion. -/
  syzygyPairs : Nat := 0
  /-- Pending signatures installed. -/
  signatures : Nat := 0
  /-- Pending signatures selected, including repeated and discarded ones. -/
  selected : Nat := 0
  /-- Selected pending copies repeating an earlier selected copy that the
  syzygy criterion keeps: the rewrite criterion yields one row per signature. -/
  rewritten : Nat := 0
  /-- Selected pending copies discarded by the syzygy criterion. -/
  syzygySignatures : Nat := 0
  /-- Selected signatures consumed by the 1-singular rule before preprocessing
  (`Signature.prepare`). Like the other counters, it counts attempted rounds,
  including one that later exhausts and is retried after resumption. -/
  singular : Nat := 0
  /-- Rounds without a matrix: the syzygy criterion discarded or the 1-singular
  rule consumed every selected signature, as when msolve's `sg_round` has no
  rows. -/
  emptyRounds : Nat := 0
  /-- Rows of labelled-phase matrices, and the selected signature rows among them. -/
  rows : Nat := 0
  signatureRows : Nat := 0
  /-- Matrix rows reduced to zero, each adding a syzygy signature. -/
  zeroReductions : Nat := 0
  /-- Symbolic reducer rows dropped by the signature bound. -/
  droppedReducers : Nat := 0
  /-- Reducer rows repeating an earlier row's signature. They reduce later rows
  but yield neither a labelled element nor a syzygy signature. -/
  duplicates : Nat := 0
  /-- Syzygy signatures inserted into the minimal sets. -/
  syzygies : Nat := 0
  /-- Labelled basis elements, including the indexed generators. -/
  elements : Nat := 0
  /-- The handover to plain F4, if any, and the labelled round it ended: the
  committed rounds plus one, zero for a handover before the first round, and
  `Signature.F4.roundCap + 1` at the round cap, a round that is neither run nor
  charged; retried rounds are not counted. -/
  handover : Option Handover := none
  handoverRound : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Cumulative counters survive failure and resumption. -/
structure Statistics where
  work : Nat := 0
  allocatedBytes : Nat := 0
  pairs : Nat := 0
  rounds : Nat := 0
  matrixEntries : Nat := 0
  matrixRows : Nat := 0
  matrixCalls : Nat := 0
  /-- Targets in calls that reach the elimination kernel, including retried stages. -/
  matrixTargets : Nat := 0
  /-- Completed pivot applications, including charged prefixes of failed calls. -/
  matrixReductions : Nat := 0
  /-- Rows found zero, including empty inputs and failed-call prefixes.
  F4 symbolic reducers have distinct leading columns, so successful F4
  computations count zero rows only among targets. -/
  matrixZeroRows : Nat := 0
  /-- Largest number of reducer and target rows supplied to one matrix call. -/
  peakMatrixRows : Nat := 0
  /-- Largest logical validated input-plus-output entry count of one matrix call. -/
  peakMatrixEntries : Nat := 0
  /-- Largest selected critical-pair batch, including exhausted attempts. -/
  largestBatch : Nat := 0
  productPairs : Nat := 0
  chainPairs : Nat := 0
  gmPairs : Nat := 0
  /-- Route that produced these counters. -/
  route : Route := .f4
  signature : SignatureStatistics := {}
  deriving Repr, BEq, Inhabited

/-- Merge one matrix call's counters, preserving consumed prefixes on failure.
Input payload is already live; only workspace/output bytes are newly allocated. -/
@[inline] def Statistics.recordMatrix (s : Statistics) (stats : MatrixStats)
    (inputBytes rows targets : Nat) : Statistics := { s with
  work := s.work + stats.work
  allocatedBytes := s.allocatedBytes + (stats.packedBytes - inputBytes)
  matrixEntries := s.matrixEntries + stats.inputEntries + stats.outputEntries
  matrixRows := s.matrixRows + rows
  matrixCalls := s.matrixCalls + 1
  matrixTargets := s.matrixTargets + targets
  matrixReductions := s.matrixReductions + stats.reductions
  matrixZeroRows := s.matrixZeroRows + stats.zeroRows
  peakMatrixRows := max s.peakMatrixRows rows
  peakMatrixEntries := max s.peakMatrixEntries (stats.inputEntries + stats.outputEntries) }

/-- Reusable symbolic membership storage. Only the computation operations can
construct nonempty scratch, preserving that every marked bit has a queued ID. -/
structure SupportWorkspace where
  private mk ::
  bits : ByteArray
  queue : Array Nat

/-- Empty scratch can be supplied to any fresh or reset workspace. -/
def SupportWorkspace.empty : SupportWorkspace := ⟨{},#[]⟩

/-- `Native.Support.queuePortable` from the start of `ids`, on the scratch. -/
def SupportWorkspace.enqueuePortable (count : UInt64) (ids : @& ByteArray) (terms : Nat)
    (scratch : SupportWorkspace) : Option SupportWorkspace :=
  (Native.Support.queuePortable count ids 0 terms scratch.bits scratch.queue).map
    fun (bits, queue) => ⟨bits, queue⟩

/-- Bounded native support queue on owned scratch, updated in place: the scratch
is returned rather than a new pair of its buffers. -/
@[extern "lean_hex_groebner_queue_owned"]
def SupportWorkspace.enqueue (count : UInt64) (ids : @& ByteArray) (terms : @& Nat)
    (scratch : SupportWorkspace) : Option SupportWorkspace :=
  scratch.enqueuePortable count ids terms

/-- Mutable logical workspace, separate from the immutable computation identity. -/
structure Workspace where
  table : MonomialTable
  statistics : Statistics := {}
  /-- Scratch survives checkpoints; its payload is charged only on growth. -/
  support : SupportWorkspace := .empty

/-- The shared bounded computation monad. -/
abbrev Computation := ExceptT ComputeError (StateM Workspace)

namespace Computation

/-- Charge work before executing a bounded block. -/
@[inline] def spend (limits : Limits) (amount : Nat) : Computation Unit := do
  let s ← get
  let work := s.statistics.work + amount
  if work > limits.work then throw (.exhausted .work)
  set { s with statistics.work := work }

/-- Exactly `count` successive `spend limits unit` calls, in one state update. On
exhaustion the completed prefix of charges is retained, as in the sequential loop. -/
def spendEach (limits : Limits) (count unit : Nat) : Computation Unit := do
  if count == 0 then return
  let s ← get
  let work := s.statistics.work + count * unit
  if work ≤ limits.work then
    set { s with statistics.work := work }
  else
    -- Charges complete while they fit (none when `unit = 0`).
    let done := (limits.work - s.statistics.work) / unit
    set { s with statistics.work := s.statistics.work + done * unit }
    throw (.exhausted .work)

/-- Reserve packed payload before allocation, including current monomial arenas. -/
def allocate (limits : Limits) (amount : Nat) : Computation Unit := do
  let s ← get
  let allocated := s.statistics.allocatedBytes + amount
  let total := allocated + s.table.bytes
  if total > limits.packedBytes then throw (.exhausted .packedBytes)
  if amount ≥ USize.size then throw (.representation .address)
  set { s with statistics.allocatedBytes := allocated }

/-! Compiled twins of `spend` and `allocate`. Each returns the workspace
unchanged on failure, so the compiled `{ s with statistics.work := work }`
keeps `s` alive while it updates `statistics` and copies the whole
`Statistics` record on every charge. The twins update the counter in a
separate non-inlined function that owns the workspace, so the record is
updated in place. -/

/-- `{ s with statistics.work := work }`, updating `statistics` in place. -/
@[noinline] def withWork (s : Workspace) (work : Nat) : Workspace :=
  match s with
  | ⟨table, statistics, support⟩ => ⟨table, { statistics with work }, support⟩

/-- `{ s with statistics.allocatedBytes := allocatedBytes }`, updating
`statistics` in place. -/
@[noinline] def withAllocated (s : Workspace) (allocatedBytes : Nat) : Workspace :=
  match s with
  | ⟨table, statistics, support⟩ => ⟨table, { statistics with allocatedBytes }, support⟩

/-- Compiled `spend` (`spend_eq_spendFast`). -/
@[inline] def spendFast (limits : Limits) (amount : Nat) : Computation Unit :=
  ExceptT.mk fun s =>
    let work := s.statistics.work + amount
    if work > limits.work then (.error (.exhausted .work), s) else (.ok (), withWork s work)

private theorem run_bind {α β : Type} (x : Computation α) (f : α → Computation β) (s : Workspace) :
    (x >>= f).run.run s = match x.run.run s with
      | (.ok a, s') => (f a).run.run s'
      | (.error e, s') => (.error e, s') := by
  simp only [ExceptT.run_bind, StateT.run_bind]
  rcases x.run.run s with ⟨_ | _, _⟩ <;> rfl

private theorem run_get (s : Workspace) : (get : Computation Workspace).run.run s = (.ok s, s) := rfl

private theorem run_set (s s' : Workspace) : (set s' : Computation PUnit).run.run s = (.ok (), s') := rfl

private theorem run_throw {α : Type} (e : ComputeError) (s : Workspace) :
    (throw e : Computation α).run.run s = (.error e, s) := rfl

@[csimp] theorem spend_eq_spendFast : @spend = @spendFast := by
  funext limits amount s
  show (spend limits amount).run.run s = (spendFast limits amount).run.run s
  obtain ⟨table, statistics, support⟩ := s
  by_cases h : statistics.work + amount > limits.work <;>
    simp only [spend, run_bind, run_get, run_throw, run_set, h, ite_true, ite_false] <;>
    simp only [spendFast, ExceptT.run_mk, StateT.run, h, ite_true, ite_false] <;> rfl

/-- Compiled `spendEach` (`spendEach_eq_spendEachFast`). -/
@[inline] def spendEachFast (limits : Limits) (count unit : Nat) : Computation Unit :=
  ExceptT.mk fun s =>
    if count == 0 then (.ok (), s) else
    let work := s.statistics.work + count * unit
    if work ≤ limits.work then (.ok (), withWork s work)
    else (.error (.exhausted .work),
      withWork s (s.statistics.work + (limits.work - s.statistics.work) / unit * unit))

@[csimp] theorem spendEach_eq_spendEachFast : @spendEach = @spendEachFast := by
  funext limits count unit s
  show (spendEach limits count unit).run.run s = (spendEachFast limits count unit).run.run s
  obtain ⟨table, statistics, support⟩ := s
  by_cases h : (count == 0) = true <;>
  by_cases h' : statistics.work + count * unit ≤ limits.work <;>
    simp only [spendEach, run_bind, run_get, run_throw, run_set, h, h', ite_true, ite_false,
      Bool.false_eq_true] <;>
    simp only [spendEachFast, ExceptT.run_mk, StateT.run, h, h', ite_true, ite_false,
      Bool.false_eq_true] <;> rfl

/-- Compiled `allocate` (`allocate_eq_allocateFast`). -/
@[inline] def allocateFast (limits : Limits) (amount : Nat) : Computation Unit :=
  ExceptT.mk fun s =>
    let allocated := s.statistics.allocatedBytes + amount
    if allocated + s.table.bytes > limits.packedBytes then (.error (.exhausted .packedBytes), s)
    else if amount ≥ USize.size then (.error (.representation .address), s)
    else (.ok (), withAllocated s allocated)

@[csimp] theorem allocate_eq_allocateFast : @allocate = @allocateFast := by
  funext limits amount s
  show (allocate limits amount).run.run s = (allocateFast limits amount).run.run s
  obtain ⟨table, statistics, support⟩ := s
  by_cases h : statistics.allocatedBytes + amount + table.bytes > limits.packedBytes <;>
  by_cases h' : amount ≥ USize.size <;>
    simp only [allocate, run_bind, run_get, run_throw, run_set, h, h', ite_true, ite_false] <;>
    simp only [allocateFast, ExceptT.run_mk, StateT.run, h, h', ite_true, ite_false] <;> rfl

/-- A charge that fits adds to the work counter and succeeds. -/
theorem spend_run_of_le {limits : Limits} {amount : Nat} {s : Workspace}
    (h : s.statistics.work + amount ≤ limits.work) :
    (spend limits amount).run.run s = (.ok (), { s with statistics.work := s.statistics.work + amount }) := by
  have h' : ¬ s.statistics.work + amount > limits.work := Nat.not_lt.2 h
  simp only [spend, run_bind, run_get, run_set, h', ite_false]

/-- Charges that fit together add to the work counter and succeed. -/
theorem spendEach_run_of_le {limits : Limits} {count unit : Nat} {s : Workspace}
    (h : s.statistics.work + count * unit ≤ limits.work) :
    (spendEach limits count unit).run.run s =
      (.ok (), { s with statistics.work := s.statistics.work + count * unit }) := by
  by_cases h0 : (count == 0) = true
  · have : count = 0 := by simpa using h0
    subst this
    simp only [spendEach, h0, ite_true, Nat.zero_mul, Nat.add_zero]
    rfl
  · simp only [spendEach, run_bind, run_get, run_set, h0, h, ite_true, Bool.false_eq_true, ite_false]

/-- Move scratch buffers out of the state before calling an owned operation.
Invalid internal geometry discards scratch only; charged state is preserved.
A later raw retry after that representation error must reserve fresh payload;
ordinary allowance exhaustion preserves the existing scratch. -/
private def supportStep (operation : ByteArray → Array Nat → Option (ByteArray × Array Nat)) :
    Computation Unit := ExceptT.mk fun state =>
  let bits := state.support.bits
  let queue := state.support.queue
  let state := { state with support := .empty }
  match operation bits queue with
  | some (bits,queue) => (.ok (),{ state with support := ⟨bits,queue⟩ })
  | none => (.error (.representation .index),state)

/-- Reset only the previous preparation's visited IDs. An exhausted attempt
retains both scratch buffers, so resumption reuses their paid-for payload. -/
def resetSupport (limits : Limits) : Computation Unit := do
  let count := (← get).support.queue.size
  spend limits count
  for chunk in [:(count+4095)/4096] do
    let start := chunk*4096
    let terms := min 4096 (count-start)
    supportStep fun bits queue => do
      let bits ← if limits.nativeMonomials then Native.Support.clear bits queue start terms
        else Native.Support.clearPortable bits queue start terms
      return (bits,queue)
  modify fun state => { state with support := ⟨state.support.bits,#[]⟩ }

/-- Queue each arena identifier once, growing the reusable bitmap only when
necessary. Growth and clearing work count against the parent allowances. -/
def queueSupport (limits : Limits) (support : ByteArray) : Computation Unit := do
  if support.size%4 != 0 then throw (.representation .index)
  if support.isEmpty then return
  let count := (← get).table.count
  let size := (count+7)/8
  if size ≥ USize.size then throw (.representation .address)
  let oldSize := (← get).support.bits.size
  if oldSize < size then
    let extra := size-oldSize
    spend limits extra
    allocate limits extra
    for chunk in [:(extra+4095)/4096] do
      let amount := min 4096 (extra-chunk*4096)
      supportStep fun bits queue => do
        let bits ← if limits.nativeMonomials then Native.Columns.zeros bits amount
          else Native.Columns.zerosPortable bits amount
        return (bits,queue)
  for chunk in [:((support.size/4)+4095)/4096] do
    let start := chunk*4096
    let terms := min 4096 ((support.size/4)-start)
    supportStep fun bits queue => if limits.nativeMonomials then
        Native.Support.queue count.toUInt64 support start terms bits queue
      else Native.Support.queuePortable count.toUInt64 support start terms bits queue

/-- One `queueSupport` slice of `terms` identifiers from the start of `support`,
with no bitmap growth, on an owned workspace: no closure, and the support
buffers are moved through the native queue. -/
@[noinline] def queueSlice (native : Bool) (count : Nat) (support : @& ByteArray) (terms : Nat)
    (s : Workspace) : Except ComputeError Unit × Workspace :=
  match s with
  | ⟨table, statistics, scratch⟩ =>
    let result := if native then scratch.enqueue count.toUInt64 support terms
      else scratch.enqueuePortable count.toUInt64 support terms
    match result with
    | some scratch => (.ok (), ⟨table, statistics, scratch⟩)
    | none => (.error (.representation .index), ⟨table, statistics, .empty⟩)

/-- Compiled `queueSupport` (`queueSupport_eq_queueSupportFast`): a nonempty
support of at most one slice that needs no bitmap growth is queued by
`queueSlice`. -/
@[inline] def queueSupportFast (limits : Limits) (support : ByteArray) : Computation Unit :=
  ExceptT.mk fun s =>
    let count := s.table.count
    if support.size % 4 == 0 && !support.isEmpty && support.size / 4 ≤ 4096 &&
        (count + 7) / 8 < USize.size && (count + 7) / 8 ≤ s.support.bits.size then
      queueSlice limits.nativeMonomials count support (support.size / 4) s
    else (queueSupport limits support).run s

private theorem run_bind' {α β : Type} (x : Computation α) (f : α → Computation β) (s : Workspace) :
    ExceptT.run (x >>= f) s = match ExceptT.run x s with
      | (.ok a, s') => ExceptT.run (f a) s'
      | (.error e, s') => (.error e, s') :=
  run_bind x f s

private theorem run_get' (s : Workspace) : ExceptT.run (get : Computation Workspace) s = (.ok s, s) := rfl

private theorem run_mk' {α : Type} (f : Workspace → Except ComputeError α × Workspace) (s : Workspace) :
    ExceptT.run (ExceptT.mk f : Computation α) s = f s := rfl

@[csimp] theorem queueSupport_eq_queueSupportFast : @queueSupport = @queueSupportFast := by
  funext limits support s
  show (queueSupport limits support).run.run s = (queueSupportFast limits support).run.run s
  simp only [queueSupportFast, ExceptT.run_mk, StateT.run]
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h4, hne⟩, hn⟩, hus⟩, hbits⟩ := h
    obtain ⟨table, statistics, ⟨bits, queue⟩⟩ := s
    simp only at hbits hus
    have hpos : 0 < support.size := by
      simp only [ByteArray.isEmpty, beq_eq_false_iff_ne, ne_eq] at hne; omega
    have hn1 : (support.size / 4 + 4095) / 4096 = 1 := by omega
    have hmin : min 4096 (support.size / 4) = support.size / 4 := by omega
    unfold queueSupport
    simp [run_bind', run_get', run_mk', h4, hne, hn1, hmin, Nat.not_le.mpr hus,
      Nat.not_lt.mpr hbits, supportStep, queueSlice, SupportWorkspace.enqueue,
      SupportWorkspace.enqueuePortable, Native.Support.queue]
    rcases Native.Support.queuePortable (UInt64.ofNat table.count) support 0 (support.size / 4)
      bits queue with _ | ⟨_, _⟩ <;> rfl
  · rfl

@[inline] private def tableError : MonomialError → ComputeError
  | .work => .exhausted .work
  | .monomials => .exhausted .monomials
  | .packedBytes => .exhausted .packedBytes
  | error => .representation error

@[inline] private def tableResult (limits : Limits)
    (operation : MonomialTable → Nat → Nat → Nat → InternResult) : Computation Nat :=
  ExceptT.mk fun state =>
    let statistics := state.statistics
    let table := { state.table with work := statistics.work }
    let outcome := operation table limits.monomials
      (limits.packedBytes - statistics.allocatedBytes) limits.work
    match outcome.result with
    | .ok id =>
      (.ok id, { state with table := outcome.table, statistics := { statistics with work := outcome.table.work } })
    | .error failure =>
      let error := tableError failure.error
      (.error error, { state with table := outcome.table, statistics := { statistics with work := failure.work } })

/-- Multiply one support slice against the remaining parent allowance. Batch
failures retain the scalar table prefix and its separately charged failure work.
The caller reserves the complete output support before processing any slice. -/
def products (limits : Limits) (support : ByteArray) (monomial start count : Nat) :
    Computation ByteArray :=
  ExceptT.mk fun state =>
    let statistics := state.statistics
    let table := { state.table with work := statistics.work }
    let outcome := table.productsWith support monomial start count limits.monomials
      (limits.packedBytes-statistics.allocatedBytes) limits.work limits.nativeMonomials
    match outcome.result with
    | .ok support =>
      (.ok support, { state with table := outcome.table, statistics := { statistics with work := outcome.table.work } })
    | .error failure =>
      let error := tableError failure.error
      (.error error, { state with table := outcome.table, statistics := { statistics with work := failure.work } })

/-- `products` after a deferred native batch, from the table it returned. The
workspace's own table is not read. -/
def productsRefused (limits : Limits) (support : ByteArray) (monomial start count : Nat)
    (table : MonomialTable) : Computation ByteArray :=
  ExceptT.mk fun state =>
    let statistics := state.statistics
    let outcome := table.productsReference support monomial start count limits.monomials
      (limits.packedBytes-statistics.allocatedBytes) limits.work true
    match outcome.result with
    | .ok support =>
      (.ok support, { state with table := outcome.table, statistics := { statistics with work := outcome.table.work } })
    | .error failure =>
      let error := tableError failure.error
      (.error error, { state with table := outcome.table, statistics := { statistics with work := failure.work } })

/-- Compiled `products` (`products_eq_productsHit`). An accepted native batch
updates the workspace directly, so the result pair can take the batch's cell. -/
def productsHit (limits : Limits) (support : ByteArray) (monomial start count : Nat) :
    Computation ByteArray :=
  if !limits.nativeMonomials then products limits support monomial start count else
  ExceptT.mk fun state =>
    let statistics := state.statistics
    let table := { state.table with work := statistics.work }
    match MonomialTable.productsHit table support monomial start count limits.monomials
        (limits.packedBytes-statistics.allocatedBytes) limits.work with
    | ⟨returned, output⟩ =>
      if output.size != 0 then
        (.ok output, { state with table := returned, statistics := { statistics with work := returned.work } })
      else productsRefused limits support monomial start count returned
        { state with table := returned, statistics := { statistics with work := returned.work } }

@[csimp] theorem products_eq_productsHit : @products = @productsHit := by
  funext limits support monomial start count
  unfold productsHit
  cases hn : limits.nativeMonomials with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    unfold products productsRefused
    congr 1
    funext state
    simp only [MonomialTable.productsWith_spec, hn]
    have spec := MonomialTable.productsHit_spec { state.table with work := state.statistics.work }
      support monomial start count limits.monomials
      (limits.packedBytes-state.statistics.allocatedBytes) limits.work
    generalize MonomialTable.productsHit _ support monomial start count _ _ _ = h at spec ⊢
    obtain ⟨returned, output⟩ := h
    have spec := spec _ rfl
    by_cases hc : output.size = 0
    · have e := spec.2 hc
      simp only at e
      subst e
      simp [hc, ExceptT.mk]
    · rw [← spec.1 hc]
      simp [hc, ExceptT.mk]

/-- Intern a raw monomial using the remaining shared allowance. -/
def intern (limits : Limits) (values : Array UInt64) : Computation Nat :=
  tableResult limits fun table count bytes work => table.internOwned values count bytes work

/-- Intern the `k`-th packed `u32` vector of `arity` coordinates of `exps`
using the remaining shared allowance. -/
def internPacked (limits : Limits) (exps : ByteArray) (arity k : Nat) : Computation Nat :=
  tableResult limits fun table count bytes work => table.internPacked exps arity k count bytes work

/-- `internPacked` interns the decoded vector. -/
theorem internPacked_eq (limits : Limits) (exps : ByteArray) (arity k : Nat) :
    internPacked limits exps arity k =
      intern limits ((Array.range arity).map fun v => Packed.read .u32 exps (k * arity + v)) := by
  simp only [internPacked, intern, MonomialTable.internPacked, MonomialTable.internPackedPortable]

/-- Multiply, divide or take an LCM without wrapping exponents. -/
def combine (limits : Limits) (operation : MonomialTable.Operation) (a b : Nat) : Computation Nat :=
  tableResult limits fun table count bytes work => table.combineOwned operation a b count bytes work limits.nativeMonomials

/-- `combine` after a refused native attempt, from the table it returned. The
workspace's own table is not read. -/
def combineRefused (limits : Limits) (operation : MonomialTable.Operation) (a b : Nat)
    (table : MonomialTable) : Computation Nat :=
  tableResult limits fun _ count bytes work =>
    table.combineReference operation a b count bytes work true

/-- Compiled `combine` (`combine_eq_combineHit`). An accepted native attempt
updates the workspace directly, so the result pair can take the attempt's
cell. -/
def combineHit (limits : Limits) (operation : MonomialTable.Operation) (a b : Nat) :
    Computation Nat :=
  if !limits.nativeMonomials then combine limits operation a b else
  ExceptT.mk fun state =>
    let statistics := state.statistics
    let table := { state.table with work := statistics.work }
    match MonomialTable.hit table operation a b limits.monomials
        (limits.packedBytes - statistics.allocatedBytes) limits.work true with
    | ⟨returned, code⟩ =>
      if code != 0 then
        (.ok (code-1), { state with table := returned, statistics := { statistics with work := returned.work } })
      else combineRefused limits operation a b returned
        { state with table := returned, statistics := { statistics with work := returned.work } }

@[csimp] theorem combine_eq_combineHit : @combine = @combineHit := by
  funext limits operation a b
  unfold combineHit
  cases hn : limits.nativeMonomials with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    unfold combine combineRefused tableResult
    congr 1
    funext state
    rw [MonomialTable.combineOwned_eq_combineFlat]
    simp only [MonomialTable.combineFlat, hn, Bool.not_true, Bool.false_eq_true, ite_false]
    generalize MonomialTable.hit _ operation a b _ _ _ true = h
    obtain ⟨returned, code⟩ := h
    by_cases hc : code = 0 <;> simp [hc, ExceptT.mk]

/-- Exact multiplicative inverse, with all products charged to the parent. -/
def inverse (field : PrimeField) (limits : Limits) (a : UInt64) : Computation UInt64 := do
  if a == 1 then return 1
  let ctx := field.barrett
  let mut a := a
  let mut exponent := field.modulus.toNat - 2
  let mut result : UInt64 := 1
  for _ in [:field.modulus.toNat.log2 + 1] do
    if exponent == 0 then break
    if exponent % 2 == 1 then
      spend limits 1
      result := ctx.mulMod result a
    exponent := exponent / 2
    if exponent > 0 then
      spend limits 1
      a := ctx.mulMod a a
  return result

/-- Stable decreasing sort of identifiers, natively when admitted. Reserves the
worst-case number of exponent comparisons before sorting; it never allocates
exponent vectors. -/
private def sortIds (table : MonomialTable) (order : TermOrder) (ids : Array Nat) : Array Nat :=
  table.sortDescending order ids

/-- Reserve comparisons before moving identifiers into the stable sort. -/
def sort (context : Context) (limits : Limits) (ids : Array Nat) : Computation (Array Nat) := do
  let table := (← get).table
  spend limits (ids.size * (ids.size.log2 + 1) * (context.variables + 1))
  return sortIds table context.order ids

/-- Sort the owned visited queue and retain the resulting columns for clearing.
This avoids holding a second owner of the unsorted ping-pong buffer. -/
def sortSupport (context : Context) (limits : Limits) : Computation (Array Nat) := do
  let count := (← get).support.queue.size
  spend limits (count * (count.log2 + 1) * (context.variables + 1))
  let table := (← get).table
  supportStep fun bits queue => some (bits,sortIds table context.order queue)
  return (← get).support.queue

end Computation
end Hex.Groebner
