/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Adapter
public import HexGroebner.PairRows

public section

/-! F4 over the codes of a finite-field adapter on the prime route's symbolic
machinery.

The unchecked candidate of `Adapter.computeWith` over a packed `GF(2^n)`
(`Adapter.gf2n` or `Adapter.gf2nPoly`) or a tabulated quotient field `GF(p^k)`
with a native elimination kernel comes from here. Monomials are interned in the shared `MonomialTable`; polynomials are the
packed `Polynomial`s of the prime route, whose coefficient bytes hold field
codes at the width of the field size. Critical pairs live in the shared
`PairQueue` with the Gebauer–Möller criteria, pair rows come from
`PairRows.prepare`, and symbolic preprocessing is `SymbolicMatrix.prepareWith`
with its divisibility trie, reducer choices and the `ReducerCache` kept across
rounds. None of these reads a coefficient: they see the `Context` only for the
variable count, the order and the characteristic, so the computation runs in
the context of the prime subfield `GF(p)` (`context`).

The field-specific parts are here: input packing, the elimination of each
Macaulay matrix by the extension kernel (`Extension.eliminate`, with the codes
of `Adapter.fast` when the native kernel declines), back-substitution among the
new pivots, the independent reduction of the final tails and decoding. The
driver follows `HexGroebner.F4` round for round. Certificates and checked
results stay on the generic route (`HexGroebner.Extension`). -/

namespace Hex.Groebner
namespace CodeF4
open Computation

private instance : ZMod64.PrimeModulus 2 := ⟨Hex.Nat.isPrimeTrial_isPrime (by decide)⟩

/-- Adapters this producer serves: the packed fields of `Adapter.gf2n` and
`Adapter.gf2nPoly` and the tabulated quotient fields of `Adapter.gfq` with a
native elimination kernel, whose codes fit 32 bits and whose characteristic is
below `2^31`. -/
def admits (A : Adapter) : Bool :=
  (A.arithmetic == .binary || A.arithmetic == .extension || A.arithmetic == .polynomial) &&
    A.characteristic < 2 ^ 31 &&
    A.size ≤ 2 ^ 32 && A.kernel.isSome

/-- Packed width of the codes of `A`. -/
def width (A : Adapter) : Width :=
  if A.size ≤ 256 then .u8 else if A.size ≤ 65536 then .u16 else .u32

/-- The prime subfield `GF(p)` of characteristic `p`, or `GF(2)` when `p` fails
the primality test or the bound `p < 2^31`. -/
def subfield (p : Nat) : PrimeField :=
  if h : p < 2 ^ 31 ∧ Hex.Nat.isPrimeTrial p = true then
    have hp : (UInt64.ofNat p).toNat = p :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h.1 (by decide))
    { modulus := UInt64.ofNat p
      prime := by rw [hp]; exact Hex.Nat.isPrimeTrial_isPrime h.2
      bound := by rw [hp]; exact h.1 }
  else PrimeField.ofZMod64 2

/-- The shared machinery's context: the prime subfield of characteristic `p`,
the variables and the order. -/
def context (p n : Nat) (order : TermOrder) : Context := ⟨subfield p, n, order⟩

variable (A : Adapter) (context : Context) (limits : Limits)

/-- The code of term `i`. -/
@[inline] def code (p : Polynomial) (i : Nat) : Nat :=
  (Packed.read (width A) p.coefficients i).toNat

/-- Pack a canonical code list: intern its exponents and sort its terms. -/
def ofCertificate (f : Certificate.Polynomial) : Computation Polynomial := do
  let w := width A
  spend limits (f.length * (context.variables + 1))
  let mut codes : Std.HashMap Nat Nat := {}
  for (e, c) in f do
    if e.length != context.variables || c == 0 || c ≥ A.size then throw (.matrix .dimensions)
    let mut exponents := Array.emptyWithCapacity context.variables
    for x in e do
      if x > 4294967295 then throw (.representation .exponent)
      exponents := exponents.push x.toUInt64
    let id ← intern limits exponents
    if codes.contains id then throw (.matrix .dimensions)
    codes := codes.insert id c
  let ids ← sort context limits (codes.toArray.map Prod.fst)
  allocate limits (ids.size * (4 + w.bytes))
  let mut support := ByteArray.emptyWithCapacity (4 * ids.size)
  let mut coefficients := ByteArray.emptyWithCapacity (w.bytes * ids.size)
  for id in ids do
    support := Packed.push .u32 support id.toUInt64
    coefficients := Packed.push w coefficients (codes.getD id 0).toUInt64
  return { support, coefficients }

/-- Descending-lex certificate storage of a packed polynomial. -/
def toCertificate (table : MonomialTable) (p : Polynomial) : Certificate.Polynomial :=
  let terms := (List.range p.size).map fun i =>
    ((table.exponentsAt (p.monomial i)).toList, code A p i)
  match context.order with
  | .lex => terms
  | _ => terms.mergeSort fun a b => (Hex.MvPoly.Kernel.expCmp a.1 b.1).isGE

/-- The total degree of `p`. -/
def degree (p : Polynomial) : Computation Nat := do
  spend limits p.size
  let table := (← get).table
  return (List.range p.size).foldl (fun d i => max d (table.degree (p.monomial i))) 0

private def unit (basis : Array BasisElement) : Computation (Option BasisElement) := do
  spend limits basis.size
  let table := (← get).table
  return basis.find? fun g => g.polynomial.size != 0 && table.degree (g.polynomial.monomial 0) == 0

/-- The packed kernel row of `p`: its columns and its codes as they are. -/
private def row (positions : ColumnMap) (p : Polynomial) : Computation SparseRow := do
  spend limits (p.size * positions.lookupCost)
  allocate limits p.support.size
  let some columns := positions.encode p.support limits.nativeRows |
    throw (.representation .index)
  return ⟨columns, p.coefficients⟩

/-- The polynomial of a packed kernel row over the column monomials. -/
private def decode (columns : Array Nat) (r : SparseRow) : Computation Polynomial := do
  let size := r.columns.size / 4
  spend limits size
  allocate limits r.columns.size
  let mut support := ByteArray.emptyWithCapacity r.columns.size
  for i in [:size] do
    support := Packed.push .u32 support columns[(Packed.read .u32 r.columns i).toNat]!.toUInt64
  return { support, coefficients := r.coefficients }

/-- One kernel call within the remaining work allowance. -/
private def run (columns : Nat) (reducers targets : Array SparseRow) (independent : Bool) :
    Computation (Array Extension.PackedPivot) := do
  let budget := limits.work - (← get).statistics.work
  let C := A.fast
  let some E := Extension.eliminatePacked A.kernel C.add C.mul C.neg A.inv (width A) columns
    reducers targets budget independent | throw (.matrix .dimensions)
  spend limits E.work
  if !E.complete then throw (.exhausted .work)
  modify fun s => { s with statistics.matrixCalls := s.statistics.matrixCalls + 1 }
  return E.rows

/-- Joint elimination of a symbolic matrix: its new monic pivots, then
back-substituted among themselves unless one is the unit, as in
`SymbolicMatrix.eliminate`. Targets are ordered by decreasing leading column,
then increasing size. -/
def eliminate (matrix : SymbolicMatrix) : Computation (Array BasisElement) := do
  if matrix.columns.size > 4294967295 then throw (.representation .index)
  let positions ← ColumnMap.build limits matrix.columns
  let reducers ← matrix.reducers.mapM fun r => row limits positions r.polynomial
  let size := matrix.columns.size
  let lead (g : BasisElement) :=
    if g.polynomial.size == 0 then size else positions.getD (g.polynomial.monomial 0) size
  let targets := if matrix.targets.size ≤ 1 then matrix.targets else
    (matrix.targets.toList.mergeSort fun a b =>
      lead a > lead b || (lead a == lead b && a.polynomial.size ≤ b.polynomial.size)).toArray
  spend limits (2 * targets.size * (targets.size + 1).log2 * positions.lookupCost)
  let rows ← targets.mapM fun g => row limits positions g.polynomial
  let pivots ← run A limits size reducers rows false
  let mut found := pivots.map fun p => (p.row, targets[p.target]!.sugar)
  let table := (← get).table
  let leading (r : SparseRow) := (Packed.read .u32 r.columns 0).toNat
  let isUnit := found.any fun (r, _) =>
    r.columns.size != 0 && table.degree (matrix.columns[leading r]!) == 0
  if found.size ≥ 2 && !isUnit then
    -- Lowest leading monomial first, so each pivot is reduced by the lower ones.
    spend limits (found.size * (found.size.log2 + 1))
    let sorted := found.qsort fun a b => leading a.1 > leading b.1
    let reduced ← run A limits size #[] (sorted.map (·.1)) false
    if reduced.size != sorted.size then throw (.matrix .dimensions)
    found := reduced.map fun p => (p.row, sorted[p.target]!.2)
  found.mapM fun (r, sugar) => return ⟨← decode limits matrix.columns r, sugar⟩

/-- Reduce every target by the reducers alone, keeping target positions, zero
rows and scalars, as in `SymbolicMatrix.reduce`. -/
def reduce (matrix : SymbolicMatrix) : Computation (Array BasisElement) := do
  if matrix.columns.size > 4294967295 then throw (.representation .index)
  let positions ← ColumnMap.build limits matrix.columns
  let reducers ← matrix.reducers.mapM fun r => row limits positions r.polynomial
  let rows ← matrix.targets.mapM fun g => row limits positions g.polynomial
  let pivots ← run A limits matrix.columns.size reducers rows true
  let mut output := matrix.targets.map fun g => (⟨{}, g.sugar⟩ : BasisElement)
  for p in pivots do
    if p.target ≥ output.size then throw (.matrix .dimensions)
    output := output.set! p.target ⟨← decode limits matrix.columns p.row, output[p.target]!.sugar⟩
  return output

/-- `queue` with the pairs of the basis elements from `start` on. -/
def install (basis : Array BasisElement) (queue : PairQueue) (start : Nat) :
    Computation PairQueue := do
  if basis.size > limits.basis then throw (.exhausted .basis)
  let mut queue := queue
  for i in [start:basis.size] do queue ← queue.install context limits basis i
  return queue

/-- Keep the minimal elements, reduce their tails jointly by them and sort them
by decreasing leading monomial, as in the final interreduction of `F4`. -/
def interreduce (basis : Array BasisElement) (cache : ReducerCache) :
    Computation (Array BasisElement) := do
  let w := width A
  let minimal ← Computation.minimal context limits basis (·.polynomial)
  let index ← ReducerIndex.build context limits minimal
  let mut inputs : Array BasisElement := #[]
  for g in minimal do
    let p := g.polynomial
    let mut tail : Polynomial := {}
    if p.size > 1 then
      allocate limits ((p.size - 1) * (4 + w.bytes))
      spend limits p.size
      tail := {
        support := p.support.extract 4 p.support.size
        coefficients := p.coefficients.extract w.bytes p.coefficients.size }
    inputs := inputs.push ⟨tail, g.sugar⟩
  spend limits inputs.size
  let nonzero := inputs.filter (fun p => p.polynomial.size != 0)
  let remainders ← if nonzero.isEmpty then pure #[] else do
    let matrix ← SymbolicMatrix.prepareWith context limits index minimal nonzero cache
    reduce A limits matrix
  let mut cursor := 0
  let mut reduced := #[]
  for i in [:minimal.size] do
    let g := minimal[i]!
    let p := g.polynomial
    let tail := if inputs[i]!.polynomial.size == 0 then inputs[i]!.polynomial else
      remainders[cursor]!.polynomial
    if inputs[i]!.polynomial.size != 0 then cursor := cursor + 1
    -- Basis elements are monic, so the leading term is `1` times its monomial.
    if p.size == 0 || code A p 0 != 1 then throw (.matrix .dimensions)
    allocate limits ((tail.size + 1) * (4 + w.bytes))
    spend limits tail.size
    let support := Packed.push .u32 (.emptyWithCapacity (4 * (tail.size + 1))) (p.monomial 0).toUInt64 ++
      tail.support.extract 0 (4 * tail.size)
    let coefficients := Packed.push w (.emptyWithCapacity (w.bytes * (tail.size + 1))) 1 ++
      tail.coefficients.extract 0 (w.bytes * tail.size)
    reduced := reduced.push (⟨{ support, coefficients }, g.sugar⟩ : BasisElement)
  let leading := reduced.map fun g => g.polynomial.monomial 0
  let order ← sort context limits leading
  spend limits reduced.size
  let positions := (reduced.zipIdx).foldl
    (fun (m : Std.HashMap Nat Nat) (g, i) => m.insert (g.polynomial.monomial 0) i) {}
  return order.map fun id => reduced[positions[id]!]!

/-- The reduced basis of nonzero packed generators, by F4 with the batches,
criteria, reducer reuse and final interreduction of `HexGroebner.F4`. -/
def basis (generators : Array Polynomial) : Computation (Array BasisElement) := do
  let mut inputs := #[]
  for p in generators do
    if p.size != 0 then inputs := inputs.push ⟨p, ← degree limits p⟩
  let mut basis ← eliminate A limits (← SymbolicMatrix.prepare context limits #[] inputs)
  if let some g ← unit limits basis then return #[g]
  let mut queue ← install context limits basis {} 0
  let mut cache := ReducerCache.empty
  let mut choices : Std.HashMap Nat Nat := {}
  let mut priority := 0
  for _ in [:limits.rounds] do
    if queue.heap.isEmpty then break
    let s ← get
    set { s with statistics.rounds := s.statistics.rounds + 1 }
    let index ← ReducerIndex.build context limits (← queue.restrict context limits basis)
    let (pairs, next) ← queue.select context limits index basis (some priority)
    modify fun s => { s with statistics.largestBatch := max s.statistics.largestBatch pairs.size }
    queue := next
    if pairs.isEmpty then continue
    -- A new priority discards the choices.
    let current := pairs[0]!.priority
    let same := priority == current
    let more := queue.heap.first?.any (·.priority == current)
    let rows ← PairRows.prepare context limits basis pairs cache
    spend limits rows.targets.size
    let targets := rows.targets.map fun row => BasisElement.mk row.polynomial row.sugar
    let matrix ← SymbolicMatrix.prepareWith context limits index basis targets
      rows.cache rows.reducers (if same then choices else {}) more
    let new ← eliminate A limits matrix
    if let some g ← unit limits new then return #[g]
    queue := { queue with density := some matrix.density }
    let start := basis.size
    basis := basis ++ new
    for pair in pairs do queue ← queue.resolve limits pair.left pair.right
    queue ← install context limits basis queue start
    cache := matrix.cache
    choices := matrix.choices
    priority := current
  if !queue.heap.isEmpty then throw (.exhausted .rounds)
  interreduce A context limits basis cache

/-- Allowances for a run with `work` units: every other resource is bounded
only by the representation. -/
def limitsOf (work : Nat) : Limits :=
  { work, packedBytes := 2 ^ 62, monomials := 2 ^ 31, pairs := 2 ^ 62, rounds := 2 ^ 62,
    matrixEntries := 2 ^ 62, matrixRows := 2 ^ 62, basis := 2 ^ 62, variables := 2 ^ 62 }

/-- The reduced basis of canonical code lists in descending lex storage, with
the work it consumed. -/
def candidate (n : Nat) (order : TermOrder) (work : Nat)
    (generators : Array Certificate.Polynomial) :
    Except ComputeError (Array Certificate.Polynomial) × Nat :=
  let context := CodeF4.context A.characteristic n order
  let limits := limitsOf work
  let action : Computation (Array Certificate.Polynomial) := do
    let packed ← generators.mapM (ofCertificate A context limits)
    let reduced ← basis A context limits packed
    let table := (← get).table
    return reduced.map (toCertificate A context table ·.polynomial)
  let (result, workspace) := action.run { table := { arity := n } }
  (result, workspace.statistics.work)

end CodeF4
end Hex.Groebner
