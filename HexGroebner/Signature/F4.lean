/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Signature.Symbolic

public section

/-! Deterministic signature-based F4 rounds (SPEC `## Signature-based F4`).
`computeWith` dispatches here on `Limits.route = .signature`, which never hands
over, and on `.auto`, which applies the handover policy `F4.handover` and then
restarts plain F4 from the indexed generators. The labelled phase ends in plain F4's final
minimisation and interreduction (`F4.step` in phase `.interreduce`). The result
is an unchecked candidate like plain F4's. No termination or completeness claim
is made: certification establishes whether a completed candidate is the reduced
basis, and acceptance never reads signatures. -/

namespace Hex.Groebner
namespace Signature
open Computation

/-- Signature-route phases. `interreduce` hands the labelled basis to plain F4's
final interreduction; `complete` carries the unit basis; `handover` abandons the
labelled state for plain F4 from the indexed generators. -/
inductive Phase where
  | input | rounds | interreduce | complete | handover
  deriving BEq, Inhabited

/-- Handover-gate counters of the current degree class: the rounds selecting one
degree's pending signatures, which are a single round without a batch cap. -/
structure Gate where
  /-- New elements, zero reductions, new elements whose leading monomial an
  older element's divides, and elimination work of the class so far. -/
  fresh : Nat := 0
  zero : Nat := 0
  divisible : Nat := 0
  work : Nat := 0
  /-- Largest Schreyer degree minus leading degree of a new element of the class. -/
  gap : Nat := 0
  /-- Elimination work of the previous class that built a matrix, as msolve
  compares with its previous round and forms no round without rows. -/
  previous : Nat := 0
  /-- Whether the early and gap tests have been taken. -/
  early : Bool := false
  late : Bool := false
  deriving Inhabited

/-- Atomic checkpoint: the indexed generators, labelled basis, syzygy and pending
signatures and reducer cache commit only after a whole stage succeeds. On
exhaustion the previous checkpoint remains valid with every pending signature. -/
structure Checkpoint where
  phase : Phase := .input
  state : State := {}
  cache : ReducerCache := .empty
  /-- Batch cap of the labelled phase, fixed when the computation starts. -/
  batchSize : Nat := 1024
  /-- Whether the handover policy applies (`Route.auto`), fixed at the start. -/
  policy : Bool := false
  gate : Gate := {}
  /-- Committed labelled rounds, which number a handover's round. -/
  ordinal : Nat := 0
  /-- The reduced row echelon input generators, in elimination order: the
  indexed generators before sorting, and the basis plain F4 starts from at a
  handover. -/
  echelon : Array BasisElement := #[]
  deriving Inhabited

namespace F4

private def unit (table : MonomialTable) (basis : Array BasisElement) : Option BasisElement :=
  basis.find? fun g => g.polynomial.size != 0 && table.degree (g.polynomial.monomial 0) == 0

private def degree (limits : Limits) (p : Polynomial) : Computation Nat := do
  spend limits p.size
  let table := (← get).table
  let mut degree := 0
  for i in [:p.size] do degree := max degree (table.degree (p.monomial i))
  return degree

private def bump (f : SignatureStatistics → SignatureStatistics) : Computation Unit :=
  modify fun s => { s with statistics.signature := f s.statistics.signature }

/-- The handover policy's decision before the first round, from the nonempty
reduced row echelon generators alone. Two shapes of input go to plain F4:
- `binomial`: every generator has at most two terms. The ideal is then a
  binomial ideal: an S-polynomial of two binomials is a binomial, and so is the
  result of cancelling a term of a binomial with a multiple of another, so the
  rows plain F4 reduces stay narrow and its zero reductions are cheap. This is
  a performance heuristic: signature criteria can still avoid some rows.
- `coprime`: the leading monomials are pairwise coprime. The generators then
  already form a Gröbner basis (Buchberger's first criterion), and plain F4's
  product criterion discards every pair without a round.
Neither test changes the result: a handover returns plain F4's reduced basis,
which is unique. -/
def direct (context : Context) (limits : Limits) (echelon : Array BasisElement) :
    Computation (Option Handover) := do
  spend limits (echelon.size + 1)
  if echelon.all (·.polynomial.size ≤ 2) then return some .binomial
  let table := (← get).table
  for i in [:echelon.size] do
    for j in [:i] do
      spend limits (context.variables + 1)
      if !coprime table (echelon[i]!.polynomial.monomial 0) (echelon[j]!.polynomial.monomial 0) then
        return none
  return some .coprime

/-- Input normalization: deterministic elimination brings the generators to
reduced row echelon form, discarding zero rows; sorted by increasing leading
monomial they are the indexed generators `fᵢ` with signatures `eᵢ`. Their
principal syzygies are the Koszul syzygy signatures, and their pairs are
installed. Under the handover policy (`policy`), `direct` may hand nonempty
reduced row echelon generators to plain F4 before any labelled state is built.
The empty echelon form goes on to the labelled phase, which ends at once. -/
def input (context : Context) (limits : Limits) (raw : Array RawPolynomial)
    (policy : Bool := false) : Computation Checkpoint := do
  spend limits raw.size
  let mut inputs := #[]
  for i in [:raw.size] do
    let p ← Polynomial.normalize context limits i raw[i]!
    let sugar ← degree limits p
    if p.size != 0 then inputs := inputs.push ⟨p, sugar⟩
  let matrix ← SymbolicMatrix.prepare context limits #[] inputs
  let echelon ← matrix.eliminate context limits
  if let some g := unit (← get).table echelon then
    if limits.basis == 0 then throw (.exhausted .basis)
    return { phase := .complete, state := { basis := #[g] } }
  if policy && !echelon.isEmpty then
    if let some reason ← direct context limits echelon then
      bump fun s => { s with handover := some reason }
      return { phase := .handover, policy, echelon }
  -- `sort` is decreasing; the indexed generators take increasing leading monomials.
  let leads := (← sort context limits (echelon.map (·.polynomial.monomial 0))).reverse
  spend limits echelon.size
  let positions := echelon.zipIdx.foldl
    (fun (m : Std.HashMap Nat Nat) (g, i) => m.insert (g.polynomial.monomial 0) i) {}
  let generators := leads.map fun lead => echelon[positions[lead]!]!
  let one ← intern limits (Array.replicate context.variables 0)
  let m := generators.size
  let mut state : State := { leading := leads, unit := one, members := Array.replicate m #[],
                             syzygies := Array.replicate m {} }
  for i in [:m] do state ← state.push context limits generators[i]! i one leads[i]!
  for i in [:m] do state ← state.principal context limits i
  for i in [:m] do state ← state.install context limits i
  return { phase := .rounds, state, echelon }

/-- Select the pending signatures of least selection degree, as an
increasing-signature prefix of at most `batchSize` distinct signatures when the
batch limit caps the degree class; every pending copy of a selected signature is
consumed with it. Repeated signatures yield one row; signatures passing the
syzygy criterion are kept. The syzygy sets do not change during selection, so
when the degree class has at most `batchSize` pending copies it is taken whole,
the criterion is applied to each copy before its signature is interned, and only
the survivors are interned and sorted. `syzygySignatures` then counts discarded
copies and `rewritten` the repeated copies among the survivors. A class with
more copies is interned and sorted whole, its unselected rest staying pending
as stored signatures. -/
private def select (context : Context) (limits : Limits) (state : State) :
    Computation (Array Sig × State × Bool) := do
  let some (degree, batch) := state.pending.minEntry? | return (#[], state, true)
  spend limits (batch.size * (batch.size.log2 + 1) * (context.variables + 1) + 1)
  let cap := max 1 limits.batchSize
  if batch.size ≤ cap then
    let state := { state with pending := state.pending.erase degree }
    bump fun s => { s with selected := s.selected + batch.size }
    let mut kept : Array Sig := #[]
    for p in batch do
      if ← state.isSyzygyShift context limits p.index p.a p.b p.c then
        bump fun s => { s with syzygySignatures := s.syzygySignatures + 1 }
        continue
      kept := kept.push ⟨p.index, ← State.shift limits state.unit p.a p.b p.c⟩
    let table := (← get).table
    let sorted := (kept.toList.mergeSort fun a b => compareSig table context.order a b != .gt).toArray
    let mut selected : Array Sig := #[]
    for s in sorted do
      if selected.back?.any (· == s) then
        bump fun s => { s with rewritten := s.rewritten + 1 }
        continue
      selected := selected.push s
    return (selected, state, true)
  let mut sigs : Array Sig := #[]
  for p in batch do sigs := sigs.push ⟨p.index, ← State.shift limits state.unit p.a p.b p.c⟩
  let table := (← get).table
  let sorted := (sigs.toList.mergeSort fun a b => compareSig table context.order a b != .gt).toArray
  -- The prefix holds `cap` distinct signatures and every pending copy of each.
  let cap := max 1 limits.batchSize
  let mut stop := 0
  let mut distinct := 0
  for i in [:sorted.size] do
    if i == 0 || !(sorted[i-1]! == sorted[i]!) then
      if distinct == cap then break
      distinct := distinct + 1
    stop := i + 1
  let taken := sorted.extract 0 stop
  let rest := (sorted.extract stop sorted.size).map fun s => (⟨s.index, s.schreyer, s.schreyer, s.schreyer⟩ : Pending)
  let pending := if rest.isEmpty then state.pending.erase degree else state.pending.insert degree rest
  let state := { state with pending }
  bump fun s => { s with selected := s.selected + taken.size }
  let mut selected : Array Sig := #[]
  for s in taken do
    if selected.back?.any (· == s) then
      bump fun s => { s with rewritten := s.rewritten + 1 }
      continue
    if ← state.isSyzygyShift context limits s.index s.schreyer s.schreyer s.schreyer then
      bump fun s => { s with syzygySignatures := s.syzygySignatures + 1 }
      continue
    selected := selected.push s
  return (selected, state, rest.isEmpty)

/-- Reduce the rows in signature order and classify each row. A duplicate row
is only a pivot. Any other row reducing to zero adds its signature to the
syzygy signatures. Every other row is a pivot. It becomes a new labelled element
unless it is a reducer row whose leading column was free before reduction, or
the 1-singular rule consumes it.

1-singular rule. A selected row `a·g` at signature `s`, with `(u, g)` its
rewriter, is consumed without a new element when (i) no element of strictly
smaller ratio than `g` has a leading monomial dividing `L = lm(a·g)`, and
(ii) after reduction its leading monomial is still `L`. Then no pivot of smaller
signature in the round, from the old basis or from new rows of smaller
signature, top-reduces it: `a·g` admits no regular top reduction at `s` given
every smaller signature of the round, and the signature is represented by that
multiple of an existing element, as the signature Gröbner-basis criterion
requires at `s`. The row remains a pivot for later rows. -/
private def kept (rows : Array Row) (k lead : Nat) : Bool :=
  let r := rows[k]!
  !r.duplicate && (lead != r.polynomial.monomial 0 || (r.selected && !r.singular))

private def classify (context : Context) (limits : Limits) (state : State) (rows : Array Row)
    (pivots : Array (Nat × Nat × Option Polynomial)) : Computation (Array (Polynomial × Sig) × State) := do
  spend limits (rows.size + pivots.size)
  let mut at_ : Array (Option (Nat × Option Polynomial)) := Array.replicate rows.size none
  for (k, lead, p) in pivots do at_ := at_.set! k (some (lead, p))
  let mut state := state
  let mut fresh := #[]
  for k in [:rows.size] do
    let r := rows[k]!
    if r.duplicate then continue
    match at_[k]! with
    | none =>
      bump fun s => { s with zeroReductions := s.zeroReductions + 1 }
      state ← state.addSyzygy context limits r.sig.index r.sig.schreyer r.sig.schreyer r.sig.schreyer
    | some (_, some p) => fresh := fresh.push (p, r.sig)
    | some (lead, none) =>
      if lead == r.polynomial.monomial 0 && r.selected then
        bump fun s => { s with singular := s.singular + 1 }
  return (fresh, state)

/-- Settle the selected signatures `prepare` set aside: the 1-singular ones
above every other selected signature of the round. Such a signature `s`, with
rewriter `g` and `L = lm(a·g)`, has no element of strictly smaller ratio than
`g` whose leading monomial divides `L`. It is consumed without a row unless a
new element `h` of the round regularly top-reduces `L`: `lm(h)` divides `L` and
`(L / lm(h))·sig(h)` is below `s`. Otherwise it and the set-aside signatures
above it return to the pending signatures; every new element of the round has
a smaller signature, so none depends on them.

The test covers the old basis and the round's new elements, as the in-matrix
1-singular rule of `classify` and msolve's `sg_round` do. A pair installed
later can bring a smaller signature of the same degree class, and an element
`h` it yields may regularly top-reduce `L`. That `h` and the rewriter form a
regular pair whose signature divides `s`, and it is selected in turn. The route
makes no completeness claim; its result is an unchecked candidate. -/
private def settle (context : Context) (limits : Limits) (state : State) (round : Round)
    (fresh : Array (Polynomial × Sig)) (whole : Bool) : Computation (State × Bool) := do
  spend limits (round.singular.size * (fresh.size + 1) * (context.variables + 1))
  let table := (← get).table
  let late := round.singular.findIdx? fun (s, lead) => fresh.any fun (g, t) =>
    table.divides (g.monomial 0) lead &&
      compareSigValues table context.order t.index
        (lcmShift table (g.monomial 0) lead t.schreyer) s == .lt
  let cut := late.getD round.singular.size
  bump fun s => { s with singular := s.singular + cut }
  if cut == round.singular.size then return (state, whole)
  let again := (round.singular.extract cut round.singular.size).map (·.1)
  spend limits (again.size * ((state.pending.size + 2).log2 + 2))
  let mut pending := state.pending
  for t in again do
    let p : Pending := ⟨t.index, t.schreyer, t.schreyer, t.schreyer⟩
    pending := pending.alter (table.degree t.schreyer) fun
      | some batch => some (batch.push p)
      | none => some #[p]
  bump fun s => { s with deferred := s.deferred + again.size }
  return ({ state with pending }, false)

/-- The handover decision after a degree class made `fresh` new elements, with
the thresholds of msolve's `sg_hand_over` (`src/neogb/sigf4.c`, 037477e3):
- `early`: at the first class whose gap (Schreyer degree minus leading degree of
  a new element) reaches 2, at least 25 new elements and fewer zero reductions
  than 25% of them, or more than 60% of them divisible;
- `gap`: at the first class whose gap reaches 4, fewer zero reductions than half
  the new elements, or more than 60% of them divisible;
- `outgrown`: at least 5 new elements, at least 80% of them divisible;
- `divisible`: at least 50 new elements, fewer zero reductions than 25% of them
  and at least 30% of them divisible. msolve has no such test; on the corpus
  cyclic and reimer systems it fires before msolve's `early`, `gap` or work
  tests, and it does not fire on kat, dense-quadratic, noon or minrank, which
  msolve keeps in signature mode;
- `pairs`: the pairs the new elements form, `n·old + n(n-1)/2`, at least 1000
  and at least `⌊3w/2⌋` for the class's elimination work `w`.
A new element is divisible when the leading monomial of an element older than
its class divides its leading monomial. The gate's `early` and `late` flags
record which tests have been taken. -/
def handover (gate : Gate) (size : Nat) : Option Handover × Gate := Id.run do
  let n := gate.fresh
  let mut gate := gate
  if n == 0 then return (none, gate)
  if !gate.early && gate.gap ≥ 2 then
    gate := { gate with early := true }
    if n ≥ 25 && (100 * gate.zero < 25 * n || 10 * gate.divisible > 6 * n) then
      return (some .early, gate)
  if !gate.late && gate.gap ≥ 4 then
    gate := { gate with late := true }
    if 2 * gate.zero < n || 10 * gate.divisible > 6 * n then return (some .gap, gate)
  if n ≥ 5 && 10 * gate.divisible ≥ 8 * n then return (some .outgrown, gate)
  if n ≥ 50 && 100 * gate.zero < 25 * n && 10 * gate.divisible ≥ 3 * n then
    return (some .divisible, gate)
  let old := size - n
  let pairs := n * old + n * (n - 1) / 2
  if pairs ≥ 1000 && pairs ≥ 3 * gate.work / 2 then return (some .pairs, gate)
  return (none, gate)

/-- Test the gate at the end of a degree class of `size` elements, and start the
next class. -/
private def close (gate : Gate) (size : Nat) : Option Handover × Gate :=
  let (reason, next) := handover gate size
  (reason, { next with fresh := 0, zero := 0, divisible := 0, work := 0, gap := 0,
                       previous := if gate.work > 0 then gate.work else gate.previous })

/-- Hand over to plain F4, which restarts from the reduced row echelon input
generators, as msolve does. The labelled basis is discarded. -/
private def handOver (checkpoint : Checkpoint) (reason : Handover) : Computation Checkpoint := do
  bump fun s => { s with handover := some reason }
  modify fun s => { s with statistics.signature.handoverRound := checkpoint.ordinal + 1 }
  return { phase := .handover, batchSize := checkpoint.batchSize, policy := checkpoint.policy,
           ordinal := checkpoint.ordinal + 1, echelon := checkpoint.echelon }

/-- msolve's least stopped round, `SG_WORK_MIN = 2^27` multiply-adds, in Hex
elimination work units: `2^29`. Elimination work charges several units per
multiply-add; the factor 4 makes the stops on kat12 and kat14 (none) and on
kat16 and kat17 (in degree 5) agree with msolve's. A degree class of only
1-singular signatures set aside has no elimination and keeps the previous
class's work as `Gate.previous`, as msolve keeps the multiply-adds of its last
round with a matrix. -/
def workMin : Nat := 2 ^ 29

/-- Whether a round's matrix is dense, as msolve's test before its sparse
elimination: at least 1000 signature rows and at least 10% of all row-column
positions nonzero. -/
private def dense (round : Round) : Bool :=
  let signed := (round.rows.filter (·.selected)).size
  let entries := round.rows.foldl (fun n r => n + r.polynomial.size) 0
  signed ≥ 1000 && 10 * entries ≥ round.rows.size * round.columns.size

/-- New elements whose leading monomial an element below `old` divides. -/
private def divisible (context : Context) (limits : Limits) (state : State) (old : Nat)
    (fresh : Array (Polynomial × Sig)) : Computation Nat := do
  let table := (← get).table
  let mut count := 0
  for (g, _) in fresh do
    -- Each element reserves its mask probes, then each exact comparison.
    spend limits (old + 1)
    let lead := g.monomial 0
    let mask := table.mask lead
    let mut found := false
    for k in [:old] do
      let l := state.leadingAt k
      if table.mask l &&& mask == table.mask l then
        spend limits context.variables
        if table.divides l lead then
          found := true
          break
    if found then count := count + 1
  return count

/-- One atomic round: select, rewrite, preprocess, reduce in signature order,
then install the syzygy signatures and pairs of the new elements before testing
for completion. Under the handover policy a dense matrix hands over before
elimination; a degree class whose elimination work exceeds 24 times that of
the previous class (`Gate.previous`), and `workMin`, stops and hands over; and the gate `handover` is tested when a
degree class is complete. A handover discards the round's elements. -/
def round (context : Context) (limits : Limits) (checkpoint : Checkpoint) :
    Computation Checkpoint := do
  if checkpoint.state.pending.isEmpty then return { checkpoint with phase := .interreduce }
  let s ← get
  if s.statistics.rounds ≥ limits.rounds then throw (.exhausted .rounds)
  set { s with statistics.rounds := s.statistics.rounds + 1 }
  let (selected, state, whole) ← select context limits checkpoint.state
  modify fun s => { s with statistics.largestBatch := max s.statistics.largestBatch selected.size }
  if selected.isEmpty then
    -- A class whose last batch the syzygy criterion discards still ends here.
    if !(checkpoint.policy && whole) then return { checkpoint with state, ordinal := checkpoint.ordinal + 1 }
    let (reason, gate) := close checkpoint.gate state.basis.size
    if let some reason := reason then return ← handOver checkpoint reason
    return { checkpoint with state, gate, ordinal := checkpoint.ordinal + 1 }
  let round ← prepare context limits state checkpoint.cache selected
  let total := round.rows.size
  let signed := (round.rows.filter (·.selected)).size
  bump fun s => { s with rows := s.rows + total, signatureRows := s.signatureRows + signed }
  spend limits round.rows.size
  if checkpoint.policy && dense round then return ← handOver checkpoint .dense
  let rows := round.rows.zipIdx.map fun (r, i) => SymbolicReducer.mk r.source r.multiplier r.polynomial i
  let matrix : SymbolicMatrix := ⟨round.columns, rows, #[], round.cache⟩
  let gate := checkpoint.gate
  let before := (← get).statistics.work
  -- msolve's `SG_WORK_GROWTH` and `SG_WORK_MIN`, applied to the degree class.
  let allowed := max (24 * gate.previous) workMin
  let capped := checkpoint.policy && gate.previous > 0 && before + (allowed - gate.work) < limits.work
  let bounded := if capped then { limits with work := before + (allowed - gate.work) } else limits
  -- The cap is applied only below the caller's allowance; a charge crossing
  -- both is a handover, after which plain F4 meets the caller's allowance.
  -- A round whose selected rows were all set aside has no matrix.
  let attempt ← if round.rows.isEmpty then pure (some #[]) else
    tryCatch (some <$> matrix.ordered context bounded (kept round.rows)) fun error =>
      if capped && error matches .exhausted .work then pure none else throw error
  let some pivots := attempt | return ← handOver checkpoint .work
  let work := (← get).statistics.work - before
  let zeros := (← get).statistics.signature.zeroReductions
  let (fresh, state) ← classify context limits state round.rows pivots
  let zero := (← get).statistics.signature.zeroReductions - zeros
  let table := (← get).table
  let (state, whole) ← settle context limits state round fresh whole
  if let some (g, _) := fresh.find? fun (g, _) => table.degree (g.monomial 0) == 0 then
    if limits.basis == 0 then throw (.exhausted .basis)
    return { phase := .complete, state := { basis := #[⟨g, 0⟩] }, cache := round.cache }
  let mut gate := { gate with fresh := gate.fresh + fresh.size, zero := gate.zero + zero,
                              work := gate.work + work }
  if checkpoint.policy then
    -- Elements older than the degree class.
    let old := state.basis.size - (gate.fresh - fresh.size)
    let table := (← get).table
    let mut gap := gate.gap
    for (g, sig) in fresh do
      gap := max gap (table.degree sig.schreyer - table.degree (g.monomial 0))
    gate := { gate with gap, divisible := gate.divisible + (← divisible context limits state old fresh) }
    if whole then
      let (reason, next) := close gate (state.basis.size + fresh.size)
      if let some reason := reason then return ← handOver checkpoint reason
      gate := next
  let start := state.basis.size
  let mut state := state
  for (g, sig) in fresh do
    let t ← combine limits .quotient sig.schreyer state.leading[sig.index]!
    state ← state.push context limits ⟨g, (← get).table.degree sig.schreyer⟩ sig.index t sig.schreyer
  for n in [start:state.basis.size] do state ← state.principal context limits n
  for n in [start:state.basis.size] do state ← state.install context limits n
  return { checkpoint with phase := .rounds, state, cache := round.cache, gate,
                           ordinal := checkpoint.ordinal + 1 }

/-- Advance one atomic checkpoint of the labelled phase. The caller supplies
`limits.batchSize` from the checkpoint. -/
def step (context : Context) (limits : Limits) (raw : Array RawPolynomial)
    (checkpoint : Checkpoint) : Computation Checkpoint := do
  spend limits 1
  match checkpoint.phase with
  | .input => return { (← input context limits raw checkpoint.policy) with
      batchSize := checkpoint.batchSize, policy := checkpoint.policy }
  | .rounds => return { (← round context limits checkpoint) with batchSize := checkpoint.batchSize }
  | .interreduce | .complete | .handover => return checkpoint

end F4

/-- Whether the signature route supports a context: degree reverse
lexicographic order over a prime `2 < p < 2^31`. -/
def supports (context : Context) : Bool :=
  context.order == .grevlex && context.field.modulus > 2

end Signature
end Hex.Groebner
