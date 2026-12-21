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
is an unchecked candidate like plain F4's. A labelled phase runs at most
`F4.roundCap` committed rounds; at the cap `.auto` hands over and `.signature`
fails with `ComputeError.route`. No completeness claim is made for the
labelled phase: certification establishes whether a completed candidate is the
reduced basis, and acceptance never reads signatures. -/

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
degree's pending signatures, which are a single round without a batch cap, and
a single round of msolve's signature F4, which has no batch cap. -/
structure Gate where
  /-- New elements, zero reductions, new elements whose leading monomial an
  older element's divides, and multiply-adds of the class so far. The
  multiply-adds are msolve's `nsubs`: for each pivot applied in elimination, its
  entries, leading entry included, times the rows applying it
  (`Native.Signature.Step.subs`). -/
  fresh : Nat := 0
  zero : Nat := 0
  divisible : Nat := 0
  subs : Nat := 0
  /-- Whether a round of the class built a matrix. -/
  built : Bool := false
  /-- Largest Schreyer degree minus leading degree of a new element of the class. -/
  gap : Nat := 0
  /-- Multiply-adds of the previous class that built a matrix: msolve's `psubs`,
  which a round without rows leaves unchanged, since `sg_round` returns before
  it counts. -/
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
  let mut state : State := { leading := leads, members := Array.replicate m #[],
                             syzygies := Array.replicate m {} }
  for i in [:m] do state ← state.push context limits generators[i]! i one leads[i]!
  for i in [:m] do state ← state.principal context limits i
  for i in [:m] do state ← state.install context limits i
  return { phase := .rounds, state, echelon }

/-- Select the pending signatures of least selection degree, as an
increasing-signature prefix of at most `batchSize` distinct signatures when the
batch limit caps the degree class; every pending copy of a selected signature is
consumed with it. Repeated signatures yield one row; signatures passing the
syzygy criterion are kept. `syzygySignatures` counts the copies the criterion
discards and `rewritten` the other repeated copies.

The syzygy sets do not change during selection, so the criterion is applied to
the whole class before the cap whenever it can be: when the class has no packed
copies, or `Native.Signature.screenAdmits` admits its packed copies, which are
then screened before interning (`Native.Signature.screen`) and only the first
copy of each signature the criterion keeps is interned (`Pending`). The cap
then counts only signatures that yield rows, and the kept rest of the class
stays pending interned. Otherwise the class is interned whole, the cap takes
its sorted prefix and the criterion is applied to the prefix alone. -/
private def select (context : Context) (limits : Limits) (state : State) :
    Computation (Array Sig × State × Bool) := do
  let some (degree, batch) := state.pending.minEntry? | return (#[], state, true)
  let arity := context.variables
  let copies := batch.size
  spend limits (copies * (copies.log2 + 1) * (arity + 1) + 1)
  let cap := max 1 limits.batchSize
  -- The admission test reads every syzygy set once.
  let screened := 0 < batch.packed &&
    Native.Signature.screenAdmits arity state.syzygies batch.packed
  if 0 < batch.packed then spend limits (state.syzygies.size + 1)
  let tested := batch.packed == 0 || screened
  let found ← if screened then state.screen context limits batch else pure {}
  let mut sigs : Array Sig := Array.emptyWithCapacity copies
  let mut discarded := 0
  let mut repeats := 0
  for k in [:batch.packed] do
    if tested && found[k]! == 1 then
      discarded := discarded + 1
      continue
    if tested && found[k]! == 2 then
      repeats := repeats + 1
      continue
    sigs := sigs.push ⟨(Packed.read .u32 batch.index k).toNat, ← internAt limits arity batch.exps k⟩
  -- Interned copies are sorted (`rest` of a capped round), so a repeat follows
  -- its signature and shares its test.
  let mut previous : Option (Sig × Bool) := none
  for s in batch.sigs do
    if tested then
      let mut syzygy := false
      if let some (t, found) := previous then syzygy := found
      if !(previous.any (·.1 == s)) then
        syzygy ← state.isSyzygy context limits s.index (← query (← get).table #[s.schreyer])
      previous := some (s, syzygy)
      if syzygy then
        discarded := discarded + 1
        continue
    sigs := sigs.push s
  let table := (← get).table
  let sorted := Native.Vectors.sortSigs table context.order sigs
  -- The prefix holds `cap` distinct signatures and every pending copy of each.
  let mut stop := sorted.size
  if cap < sorted.size then
    let mut distinct := 0
    stop := 0
    for i in [:sorted.size] do
      if i == 0 || !(sorted[i-1]! == sorted[i]!) then
        if distinct == cap then break
        distinct := distinct + 1
      stop := i + 1
  let taken := sorted.extract 0 stop
  let rest := sorted.extract stop sorted.size
  let pending := if rest.isEmpty then state.pending.erase degree
    else state.pending.insert degree { sigs := rest }
  let state := { state with pending }
  bump fun s => { s with selected := s.selected + taken.size + discarded + repeats,
                         syzygySignatures := s.syzygySignatures + discarded,
                         rewritten := s.rewritten + repeats }
  -- Each distinct signature is tested once; its repeats count with it.
  let mut selected : Array Sig := #[]
  let mut syzygy := false
  for i in [:taken.size] do
    let s := taken[i]!
    if i == 0 || !(taken[i-1]! == s) then
      syzygy := false
      if !tested then
        syzygy ← state.isSyzygy context limits s.index (← query (← get).table #[s.schreyer])
      if !syzygy then
        selected := selected.push s
        continue
    if syzygy then bump fun s => { s with syzygySignatures := s.syzygySignatures + 1 }
    else bump fun s => { s with rewritten := s.rewritten + 1 }
  return (selected, state, rest.isEmpty)

/-- Reduce the rows in signature order and classify each row. A duplicate row
is only a pivot. Any other row reducing to zero adds its signature to the
syzygy signatures. Every other row is a pivot. It becomes a new labelled element
unless it is a reducer row whose leading column was free before reduction. A
reducer row is reduced exactly when its leading column already has a pivot,
and its pivot then has a smaller leading monomial, so the rows decoded as
elements (`kept`) are the selected rows and the reduced reducer rows; `kept`
reads only the row modes, not the rows. The 1-singular rule consumes signatures before preprocessing (`prepare`), so every
selected row that does not reduce to zero becomes an element. -/
private def kept (modes : ByteArray) (k _lead : Nat) (reduced : Bool) : Bool :=
  let m := modes[k]!
  m == Native.Signature.selectedMode || (m == Native.Signature.reducerMode && reduced)

private def classify (context : Context) (limits : Limits) (state : State) (rows : Array Row)
    (pivots : Array (Nat × Nat × Option Polynomial)) : Computation (Array (Polynomial × Sig) × State) := do
  spend limits (rows.size + pivots.size)
  let mut state := state
  let mut fresh := #[]
  -- The pivots come in increasing row order (`SymbolicMatrix.ordered`), so a
  -- cursor meets each row's pivot.
  let mut next := 0
  for k in [:rows.size] do
    let r := rows[k]!
    let hit := next < pivots.size && pivots[next]!.1 == k
    let p := if hit then pivots[next]!.2.2 else none
    if hit then next := next + 1
    if r.duplicate then continue
    if !hit then
      bump fun s => { s with zeroReductions := s.zeroReductions + 1 }
      state ← state.addSyzygy context limits r.sig.index (← query (← get).table #[r.sig.schreyer])
    else if let some p := p then fresh := fresh.push (p, r.sig)
  return (fresh, state)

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
  and at least `⌊3w/2⌋` for the class's multiply-adds `w`.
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
  if pairs ≥ 1000 && pairs ≥ 3 * gate.subs / 2 then return (some .pairs, gate)
  return (none, gate)

/-- Test the gate at the end of a degree class of `size` elements, and start the
next class. -/
private def close (gate : Gate) (size : Nat) : Option Handover × Gate :=
  let (reason, next) := handover gate size
  (reason, { next with fresh := 0, zero := 0, divisible := 0, subs := 0, built := false, gap := 0,
                       previous := if gate.built then gate.subs else gate.previous })

/-- Hand over to plain F4, which restarts from the reduced row echelon input
generators, as msolve does. The labelled basis is discarded. -/
private def handOver (checkpoint : Checkpoint) (reason : Handover) : Computation Checkpoint := do
  bump fun s => { s with handover := some reason }
  modify fun s => { s with statistics.signature.handoverRound := checkpoint.ordinal + 1 }
  return { phase := .handover, batchSize := checkpoint.batchSize, policy := checkpoint.policy,
           ordinal := checkpoint.ordinal + 1, echelon := checkpoint.echelon }

/-- msolve's work bound of a round (`sg_round`, `src/neogb/sigf4.c`, 037477e3):
more than `SG_WORK_GROWTH = 24` times the multiply-adds of the previous round
that built a matrix, and more than `SG_WORK_MIN = 2^27`; no bound when that
round made no multiply-adds. -/
def workBound (previous : Nat) : Option Nat :=
  if previous == 0 then none else some (max (24 * previous) (2 ^ 27))

/-- The fixed cap on committed labelled rounds (`Checkpoint.ordinal`), the
fallback that bounds the labelled phase: no theorem bounds the number of
labelled rounds of this rewrite rule. At the cap `.auto` hands over
(`Handover.rounds`), so its labelled phase commits at most `roundCap` rounds,
and a termination proof for `.auto` reduces to the executable plain F4 restart.
`.signature` cannot hand over and fails with `ComputeError.route`, as on a
context it does not support: the cap is a property of the route, not an
allowance, so resuming with larger allowances cannot pass it.

The threshold is a constant, independent of the input and of every allowance.
Whether a run reaches it still depends on the batch size fixed at the start,
since a batch cap splits degree classes into more rounds. Measured labelled
rounds on the 126 corpus inputs (primary, held out and lex, all three primes),
each run for at most 300 s:
- batch size 1024 (the default): at most 40 under `.auto` (kat14) and 42 under
  `.signature` (reimer6) on completed runs; runs still in the labelled phase
  at 300 s had reached at most 17 (`.auto`) and 207 (`.signature`, eco14).
  Without the 300 s limit `.signature` completes KLYZ22 in 247 rounds, and
  KLYZ12 had reached 247 at 3600 s;
- batch size 1: at most 18520 on completed runs of either route
  (dense-quadratic12, held out), and 19907 on a run stopped at 300 s
  (`.signature`, KLYZ22).
These counts were taken when the cap also counted the signatures the syzygy
criterion discards, which splits a class into more rounds than `select` now does.
A cap of `10⁶` is 25000 times the default-batch maximum and 50 times the
batch-1 maximum, so it fires on none of these runs, and the conformance runs at
batch size 1 stay below it. A cap near `10⁴` would already fire at batch
size 1. -/
def roundCap : Nat := 1000000

/-- Whether a round's matrix is dense, as msolve's test before its sparse
elimination: at least 1000 signature rows and at least 10% of all row-column
positions nonzero. -/
private def dense (round : Round) : Bool :=
  let signed := round.rows.countP (·.selected)
  let entries := round.rows.foldl (fun n r => n + r.polynomial.size) 0
  signed ≥ 1000 && 10 * entries ≥ round.rows.size * round.columns.size

/-- New elements whose leading monomial an element below `old` divides: the
portable scan of the arena's leading monomials, which reserves each element's
mask probes, then each exact comparison. -/
private def divisibleLoop (context : Context) (limits : Limits) (state : State) (old : Nat)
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

/-- The count and charges of `divisibleLoop` from the words `2 * hits + found`
of `Native.Signature.divisible`, one per new element. -/
private def charge (limits : Limits) (arity old n : Nat) (found : ByteArray) : Computation Nat := do
  let mut count := 0
  for j in [:n] do
    spend limits (old + 1)
    let e := Native.read found 8 (8 * j)
    spendEach limits (e / 2) arity
    count := count + e % 2
  return count

/-- New elements whose leading monomial an element below `old` divides. The
native scan (`Native.Signature.divisible`) reads the packed leading vectors of
the elements, whose support masks are the arena's, and reports each element's
mask hits, so it charges what `divisibleLoop` charges; `divisibleLoop` serves
any frame the scan rejects. -/
private def divisible (context : Context) (limits : Limits) (state : State) (old : Nat)
    (fresh : Array (Polynomial × Sig)) : Computation Nat := do
  let table := (← get).table
  let arity := context.variables
  let scan := if limits.nativeRows && 0 < arity && arity ≤ Native.Signature.maxArity &&
      table.count ≤ 4294967296 then
      Native.Signature.divisible table.width.bytes.toUInt8 arity old table.exponents state.leads
        (fresh.foldl (fun b (g, _) => Native.Signature.push32 b (g.monomial 0)) {})
    else none
  match scan with
  | some found =>
    if found.size == 8 * fresh.size then charge limits arity old fresh.size found
    else divisibleLoop context limits state old fresh
  | none => divisibleLoop context limits state old fresh

/-- The rows of a round with their polynomials cleared, which is all
`classify` reads, and the matrix reducer of each row. -/
def split (rows : Array Row) : Array Row × Array SymbolicReducer :=
  (rows.map fun r => { r with polynomial := {} },
    rows.mapIdx fun i r => SymbolicReducer.mk r.source r.multiplier r.polynomial i)

/-- `split` of the `n` rows from position `i`: each row is taken out of the
array while its polynomial moves into its reducer, so the row is updated in
place. -/
def splitFrom : Nat → Nat → Array Row → Array SymbolicReducer → Array Row × Array SymbolicReducer
  | 0, _, rows, out => (rows, out)
  | n + 1, i, rows, out =>
    let (r, rest) := rows.swapAt! i default
    splitFrom n (i + 1) (rest.set! i { r with polynomial := {} })
      (out.push (SymbolicReducer.mk r.source r.multiplier r.polynomial i))

/-- `splitFrom` clears the rows from `i` on and appends their reducers. -/
theorem splitFrom_eq (n i : Nat) (rows : Array Row) (out : Array SymbolicReducer)
    (hsz : out.size = i) (hn : i + n = rows.size) :
    splitFrom n i rows out =
      (rows.mapIdx fun j r => if i ≤ j then { r with polynomial := {} } else r,
        out ++ (rows.mapIdx fun j r => SymbolicReducer.mk r.source r.multiplier r.polynomial j).extract
          i rows.size) := by
  induction n generalizing i rows out with
  | zero =>
    refine Prod.ext ?_ ?_
    · dsimp only [splitFrom]
      apply Array.ext (by simp)
      intro j h1 h2
      simp [show ¬ i ≤ j by omega]
    · dsimp only [splitFrom]
      rw [Array.extract_eq_empty_of_le (by simp; omega), Array.append_empty]
  | succ n ih =>
    have h : i < rows.size := by omega
    simp only [splitFrom, Array.swapAt!_def h]
    rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_def, dite_eq_left_of_eq_true (by simp; omega),
      ih _ _ _ (by simp [hsz]) (by simp; omega)]
    rw [Array.set_set]
    refine Prod.ext ?_ ?_
    · dsimp only
      apply Array.ext (by simp)
      intro j h1 h2
      simp only [Array.getElem_mapIdx, Array.getElem_set]
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hle : i ≤ j
        · have : i + 1 ≤ j := by omega
          simp [hij, hle, this]
        · have : ¬ i + 1 ≤ j := by omega
          simp [hij, hle, this]
    · dsimp only
      apply Array.ext (by simp; omega)
      intro j h1 h2
      simp only [Array.size_append, Array.size_push, Array.size_extract, Array.size_mapIdx,
        Array.size_set, hsz] at h1 h2
      simp only [Array.getElem_append, Array.getElem_push, Array.getElem_extract,
        Array.getElem_mapIdx, Array.getElem_set, Array.size_push, hsz]
      by_cases hj : j < i
      · simp [hj, show j < i + 1 by omega]
      · by_cases hj' : j = i
        · subst hj'; simp
        · have h3 : ¬ j < i + 1 := by omega
          have h4 : ¬ i = i + 1 + (j - (i + 1)) := by omega
          simp only [hj, h3, h4, dite_false, ite_false]
          have e1 : i + 1 + (j - (i + 1)) = j := by omega
          have e2 : i + (j - i) = j := by omega
          simp only [e1, e2]

/-- Compiled `split` (`split_eq_splitImpl`). -/
def splitImpl (rows : Array Row) : Array Row × Array SymbolicReducer :=
  splitFrom rows.size 0 rows (Array.emptyWithCapacity rows.size)

@[csimp] theorem split_eq_splitImpl : @split = @splitImpl := by
  funext rows
  rw [splitImpl, splitFrom_eq _ 0 rows _ (by simp) (by simp), Array.emptyWithCapacity_eq, Array.empty_append]
  refine Prod.ext ?_ ?_ <;> dsimp only [split] <;> apply Array.ext (by simp) <;> intro j h1 h2 <;> simp

/-- One atomic round: select, rewrite, preprocess, reduce in signature order,
then install the syzygy signatures and pairs of the new elements before testing
for completion. Under the handover policy a dense matrix hands over before
elimination; a degree class whose multiply-adds exceed `workBound` of the
previous class's (`Gate.previous`) stops and hands over; and the gate
`handover` is tested when a degree class is complete. A handover discards the
round's elements. A labelled phase with pending signatures after `roundCap`
committed rounds stops before charging a round or any work beyond `step`'s
unit: `.auto` hands over (`Handover.rounds`, numbered as the next round,
`roundCap + 1`) and `.signature` fails with `ComputeError.route`. -/
def round (context : Context) (limits : Limits) (checkpoint : Checkpoint) :
    Computation Checkpoint := do
  if checkpoint.state.pending.isEmpty then return { checkpoint with phase := .interreduce }
  if checkpoint.ordinal ≥ roundCap then
    if checkpoint.policy then return ← handOver checkpoint .rounds
    throw .route
  let s ← get
  if s.statistics.rounds ≥ limits.rounds then throw (.exhausted .rounds)
  set { s with statistics.rounds := s.statistics.rounds + 1 }
  let (selected, state, whole) ← select context limits checkpoint.state
  modify fun s => { s with statistics.largestBatch := max s.statistics.largestBatch selected.size }
  let round ← if selected.isEmpty then pure ⟨#[], #[], checkpoint.cache⟩
    else prepare context limits state checkpoint.cache selected
  if round.rows.isEmpty then
    -- No matrix: the syzygy criterion discarded or the 1-singular rule consumed
    -- every selected signature. A degree class whose last batch has no matrix
    -- still ends here.
    bump fun s => { s with emptyRounds := s.emptyRounds + 1 }
    if !(checkpoint.policy && whole) then
      return { checkpoint with state, cache := round.cache, ordinal := checkpoint.ordinal + 1 }
    let (reason, gate) := close checkpoint.gate state.basis.size
    if let some reason := reason then return ← handOver checkpoint reason
    return { checkpoint with state, cache := round.cache, gate, ordinal := checkpoint.ordinal + 1 }
  let total := round.rows.size
  let signed := round.rows.countP (·.selected)
  bump fun s => { s with rows := s.rows + total, signatureRows := s.signatureRows + signed }
  spend limits round.rows.size
  let gate := checkpoint.gate
  -- msolve's work bound, applied to the degree class: an earlier batch past it
  -- stops the class before this batch's rows.
  let bound := if checkpoint.policy then workBound gate.previous else none
  if bound.any (gate.subs > ·) then return ← handOver checkpoint .work
  if checkpoint.policy && dense round then return ← handOver checkpoint .dense
  let modes := ByteArray.mk (round.rows.map fun r =>
    if r.selected then Native.Signature.selectedMode
    else if r.duplicate then Native.Signature.duplicateMode else Native.Signature.reducerMode)
  -- `classify` reads only signatures and flags, so the matrix holds the only
  -- reference to each row polynomial and translation can release it.
  let cache := round.cache
  let columns := round.columns
  let (labels, rows) := split round.rows
  let matrix : SymbolicMatrix := { columns, reducers := rows, targets := #[], cache }
  let cap := bound.map (· - gate.subs)
  let (some pivots, subs) ← matrix.ordered context limits modes (kept modes) cap |
    return ← handOver checkpoint .work
  let zeros := (← get).statistics.signature.zeroReductions
  let (fresh, state) ← classify context limits state labels pivots
  let zero := (← get).statistics.signature.zeroReductions - zeros
  let table := (← get).table
  if let some (g, _) := fresh.find? fun (g, _) => table.degree (g.monomial 0) == 0 then
    if limits.basis == 0 then throw (.exhausted .basis)
    return { phase := .complete, state := { basis := #[⟨g, 0⟩] }, cache := cache }
  let mut gate := { gate with fresh := gate.fresh + fresh.size, zero := gate.zero + zero,
                              subs := gate.subs + subs, built := true }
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
  return { checkpoint with phase := .rounds, state, cache := cache, gate,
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
