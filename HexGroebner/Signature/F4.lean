/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Signature.Symbolic

public section

/-! Deterministic signature-based F4 rounds (SPEC `## Signature-based F4`),
with handover to plain F4 disabled. `computeWith` dispatches here on
`Limits.route = .signature`; the labelled phase ends in plain F4's final
minimisation and interreduction (`F4.step` in phase `.interreduce`). The result
is an unchecked candidate like plain F4's. No termination or completeness claim
is made: certification establishes whether a completed candidate is the reduced
basis, and acceptance never reads signatures. -/

namespace Hex.Groebner
namespace Signature
open Computation

/-- Signature-route phases. `interreduce` hands the labelled basis to plain F4's
final interreduction; `complete` carries the unit basis. -/
inductive Phase where
  | input | rounds | interreduce | complete
  deriving BEq, Inhabited

/-- Atomic checkpoint: the indexed generators, labelled basis, syzygy and pending
signatures and reducer cache commit only after a whole stage succeeds. On
exhaustion the previous checkpoint remains valid with every pending signature. -/
structure Checkpoint where
  phase : Phase := .input
  state : State := {}
  cache : ReducerCache := .empty
  /-- Batch cap of the labelled phase, fixed when the computation starts. -/
  batchSize : Nat := 1024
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

/-- Input normalization: deterministic elimination brings the generators to
reduced row echelon form, discarding zero rows; sorted by increasing leading
monomial they are the indexed generators `fᵢ` with signatures `eᵢ`. Their
principal syzygies are the Koszul syzygy signatures, and their pairs are
installed. -/
def input (context : Context) (limits : Limits) (raw : Array RawPolynomial) :
    Computation Checkpoint := do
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
  return { phase := .rounds, state }

private def bump (f : SignatureStatistics → SignatureStatistics) : Computation Unit :=
  modify fun s => { s with statistics.signature := f s.statistics.signature }

/-- Select the pending signatures of least selection degree, as an
increasing-signature prefix of at most `batchSize` distinct signatures when the
batch limit caps the degree class; every pending copy of a selected signature is
consumed with it. Repeated signatures yield one row; signatures passing the
syzygy criterion are kept. -/
private def select (context : Context) (limits : Limits) (state : State) :
    Computation (Array Sig × State) := do
  let some (degree, batch) := state.pending.minEntry? | return (#[], state)
  spend limits (batch.size * (batch.size.log2 + 1) * (context.variables + 1) + 1)
  let table := (← get).table
  let sorted := (batch.toList.mergeSort fun a b => compareSig table context.order a b != .gt).toArray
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
  let rest := sorted.extract stop sorted.size
  let pending := if rest.isEmpty then state.pending.erase degree else state.pending.insert degree rest
  let state := { state with pending }
  bump fun s => { s with selected := s.selected + taken.size }
  let mut selected : Array Sig := #[]
  for s in taken do
    if selected.back?.any (· == s) then
      bump fun s => { s with rewritten := s.rewritten + 1 }
      continue
    if ← state.isSyzygy context limits s.index (← query (← get).table #[s.schreyer]) then
      bump fun s => { s with syzygySignatures := s.syzygySignatures + 1 }
      continue
    selected := selected.push s
  return (selected, state)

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
      state ← state.addSyzygy context limits r.sig.index (← query (← get).table #[r.sig.schreyer])
    | some (_, some p) => fresh := fresh.push (p, r.sig)
    | some (lead, none) =>
      if lead == r.polynomial.monomial 0 && r.selected then
        bump fun s => { s with singular := s.singular + 1 }
  return (fresh, state)

/-- One atomic round: select, rewrite, preprocess, reduce in signature order,
then install the syzygy signatures and pairs of the new elements before testing
for completion. -/
def round (context : Context) (limits : Limits) (checkpoint : Checkpoint) :
    Computation Checkpoint := do
  if checkpoint.state.pending.isEmpty then return { checkpoint with phase := .interreduce }
  let s ← get
  if s.statistics.rounds ≥ limits.rounds then throw (.exhausted .rounds)
  set { s with statistics.rounds := s.statistics.rounds + 1 }
  let (selected, state) ← select context limits checkpoint.state
  modify fun s => { s with statistics.largestBatch := max s.statistics.largestBatch selected.size }
  if selected.isEmpty then return { checkpoint with state }
  let round ← prepare context limits state checkpoint.cache selected
  if round.rows.isEmpty then
    bump fun s => { s with singular := s.singular + selected.size,
                           inertRounds := s.inertRounds + 1 }
    return { phase := .rounds, state, cache := round.cache }
  let total := round.rows.size
  let signed := (round.rows.filter (·.selected)).size
  bump fun s => { s with rows := s.rows + total, signatureRows := s.signatureRows + signed }
  spend limits round.rows.size
  let rows := round.rows.zipIdx.map fun (r, i) => SymbolicReducer.mk r.source r.multiplier r.polynomial i
  let matrix : SymbolicMatrix := ⟨round.columns, rows, #[], round.cache⟩
  let modes := ByteArray.mk (round.rows.map fun r =>
    if r.selected then Native.Signature.selectedMode
    else if r.duplicate then Native.Signature.duplicateMode else Native.Signature.reducerMode)
  let pivots ← matrix.ordered context limits modes (kept round.rows)
  let (fresh, state) ← classify context limits state round.rows pivots
  let table := (← get).table
  if let some (g, _) := fresh.find? fun (g, _) => table.degree (g.monomial 0) == 0 then
    if limits.basis == 0 then throw (.exhausted .basis)
    return { phase := .complete, state := { basis := #[⟨g, 0⟩] }, cache := round.cache }
  let start := state.basis.size
  let mut state := state
  for (g, sig) in fresh do
    let t ← combine limits .quotient sig.schreyer state.leading[sig.index]!
    state ← state.push context limits ⟨g, (← get).table.degree sig.schreyer⟩ sig.index t sig.schreyer
  for n in [start:state.basis.size] do state ← state.principal context limits n
  for n in [start:state.basis.size] do state ← state.install context limits n
  return { phase := .rounds, state, cache := round.cache }

/-- Advance one atomic checkpoint of the labelled phase. The caller supplies
`limits.batchSize` from the checkpoint. -/
def step (context : Context) (limits : Limits) (raw : Array RawPolynomial)
    (checkpoint : Checkpoint) : Computation Checkpoint := do
  spend limits 1
  match checkpoint.phase with
  | .input => return { (← input context limits raw) with batchSize := checkpoint.batchSize }
  | .rounds => return { (← round context limits checkpoint) with batchSize := checkpoint.batchSize }
  | .interreduce | .complete => return checkpoint

end F4

/-- Whether the signature route supports a context: degree reverse
lexicographic order over a prime `2 < p < 2^31`. -/
def supports (context : Context) : Bool :=
  context.order == .grevlex && context.field.modulus > 2

end Signature
end Hex.Groebner
