/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.FieldTable
public import HexGroebner.Packed

@[expose] public section

/-! Macaulay-matrix elimination over extension-field codes.

The extension-field F4 producer (`HexGroebner.ExtensionF4`) eliminates each
symbolic matrix here. Columns are numbered in decreasing monomial order and
every row lists its columns in increasing order. Reducer rows are monic with
distinct leading columns. Each target row in turn is loaded into a dense
accumulator and reduced, column by column, by the pivot of every column that
has one; the columns without a pivot form its remainder, whose first column is
new. A nonzero remainder is made monic and becomes the pivot of that column
for the later targets. The result lists these new pivots in creation order
with an optional provenance trace.

The interface mirrors the prime-field `eliminateWith` of `HexGroebner.Elimination`
(`Echelon`, `Pivot`, `RowOp`, an explicit work allowance and an optional trace),
with coefficient codes as natural numbers and only target pivots returned, so
that a later shared elimination over a field interface can absorb both.

`eliminateWith` is the portable elimination over any code arithmetic.
`Elimination.attempt` is a bounded native provider (`ffi/extension_eliminate.c`)
for three kinds of `Field`: logarithm tables, with exclusive-or addition in
characteristic two, `GF(2^n)` for `n ≤ 63` by carry-less products whose
reduction is delayed until a column is read, once per column (above `n = 32`
the delayed sums take 128 bits), and residues modulo a prime `p < 2^62` on
64-bit words. Its Lean body,
`Elimination.attemptPortable`, is `eliminateWith` on the admitted range
(`Elimination.fits`) and `none` outside it. The F4 producer is unchecked: its
results are accepted only through the independent certificate check. -/

namespace Hex.Groebner
namespace Extension

/-- Coefficient arithmetic of the native elimination kernels. -/
inductive Field where
  /-- Logarithm tables; `binary` fields add codes as exclusive or. -/
  | table (T : Coefficients.Table) (binary : Bool)
  /-- `GF(2^degree) = F₂[x]/(x^degree + irr)` on bit-pattern codes. -/
  | binary (degree irr : Nat)
  /-- Residues modulo `p`, for `p < 2^62`, on codes below `p`. -/
  | prime (p : Nat)
  deriving Inhabited

namespace Field

/-- Carry-less product of `a` with the low `i` bits of `b`, added to `acc`. -/
def clmul (a b : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => clmul a b i (if b.testBit i then acc ^^^ (a <<< i) else acc)

/-- Reduce the bits `n + j` for `j < fuel`, from the top, by
`x^n = irr`. -/
def reduceFrom (n irr : Nat) : Nat → Nat → Nat
  | 0, a => a
  | j + 1, a =>
    reduceFrom n irr j (if a.testBit (n + j) then a ^^^ ((1 <<< (n + j)) ||| (irr <<< j)) else a)

/-- Product in `F₂[x]/(x^n + irr)` of codes below `2^n`. -/
def binaryMul (n irr a b : Nat) : Nat := reduceFrom n irr (n - 1) (clmul a b n 0)

/-- `a^e` by `fuel` square-and-multiply steps from the low bit. -/
def binaryPower (n irr : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, acc, _, _ => acc
  | fuel + 1, acc, a, e =>
    let acc := if e % 2 == 1 then binaryMul n irr acc a else acc
    binaryPower n irr fuel acc (binaryMul n irr a a) (e / 2)

/-- `a^e mod p` by `fuel` square-and-multiply steps from the low bit. -/
def primePower (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, acc, _, _ => acc
  | fuel + 1, acc, a, e =>
    let acc := if e % 2 == 1 then acc * a % p else acc
    primePower p fuel acc (a * a % p) (e / 2)

/-- Number of codes. -/
def size : Field → Nat
  | table T _ => T.size
  | binary n _ => 2 ^ n
  | prime p => p

/-- Code sum. -/
def add : Field → Nat → Nat → Nat
  | table T b, x, y => if b then x ^^^ y else T.add x y
  | binary .., x, y => x ^^^ y
  | prime p, x, y => (x + y) % p

/-- Code product. -/
def mul : Field → Nat → Nat → Nat
  | table T _, x, y => T.mul x y
  | binary n irr, x, y => binaryMul n irr x y
  | prime p, x, y => x * y % p

/-- Code negation. -/
def neg : Field → Nat → Nat
  | table T b, x => if b then x else T.neg x
  | binary .., x => x
  | prime p, x => (p - x) % p

/-- Code inverse of a nonzero code. -/
def inv : Field → Nat → Nat
  | table T _, x => T.inv x
  | binary n irr, x => binaryPower n irr n 1 x (2 ^ n - 2)
  | prime p, x => primePower p 62 1 x (p - 2)

/-- The native range: tables of at most `Coefficients.Table.limit` codes whose
entries index within the tables and whose exponentials are nonzero codes, of a
power-of-two size when sums are exclusive or, `GF(2^n)` with `1 ≤ n ≤ 63`
and `irr < 2^n`, or residues modulo `2 ≤ p < 2^62`. Every sum, product and
negation of codes is then a code; for tables, products and negations of
nonzero codes are nonzero. The residue arithmetic needs no primality: `inv x`
is `x^(p-2) mod p` (62 steps cover every exponent below `2^62`), the inverse
when `p` is prime. -/
def valid : Field → Bool
  | table T b =>
    let m := T.size - 1
    2 ≤ T.size && T.size ≤ Coefficients.Table.limit && T.exp.size == 2 * m &&
      (!b || T.size &&& m == 0) &&
      T.log.size == T.size && T.zech.size == m && T.negOne < m &&
      T.exp.toList.all (fun x => 0 < x && x < T.size) && T.log.toList.all (· < m) &&
      T.zech.toList.all (· ≤ m)
  | binary n irr => 1 ≤ n && n ≤ 63 && irr < 2 ^ n
  | prime p => 2 ≤ p && p < 2 ^ 62

end Field

/-- A sparse row: strictly increasing columns with nonzero codes. -/
structure Row where
  columns : Array Nat := #[]
  coefficients : Array Nat := #[]
  deriving Inhabited, BEq, Repr

/-- Row provenance. Nodes are numbered reducers first, then targets, then the
operations of the trace in order: `addScaled l r c` is `l + c * r` and
`scale r c` is `c * r`. -/
inductive RowOp where
  | addScaled (left right coefficient : Nat)
  | scale (row coefficient : Nat)
  deriving Inhabited, BEq, Repr

/-- A monic pivot made from target `target`; `multiplier` is the scalar that
made its remainder monic, and `derivation` its trace node when provenance was
requested. -/
structure Pivot where
  row : Row
  target : Nat
  derivation : Option Nat
  multiplier : Nat
  deriving Inhabited, BEq, Repr

/-- The new pivots in creation order, with the trace and the consumed work.
An incomplete elimination exhausted its allowance and returns no rows. -/
structure Echelon where
  rows : Array Pivot
  trace : Array RowOp
  work : Nat
  complete : Bool
  deriving Inhabited, BEq, Repr

/-- Eliminate `targets` by `reducers` and by each other in `columns` columns,
with the code arithmetic `add`, `mul`, `neg` and `inv`, within `budget` work:
one unit per scanned column and per entry of every row update and scaling.
Allowance is checked after every row update and every target. With
`independent`, every target is reduced by the reducers alone: its nonzero
remainder is returned with multiplier `1`, unscaled, and does not become a
pivot for the later targets. -/
def eliminateWith (add mul : Nat → Nat → Nat) (neg inv : Nat → Nat) (columns : Nat)
    (reducers targets : Array Row) (provenance : Bool) (budget : Nat)
    (independent := false) : Echelon := Id.run do
  let r := reducers.size
  let base := r + targets.size
  let mut pivots : Array Row := reducers
  let mut nodes : Array Nat := Array.range r
  let mut pivotOf : Array Nat := Array.replicate columns 0
  for i in [:r] do
    pivotOf := pivotOf.set! reducers[i]!.columns[0]! (i + 1)
  let mut rows : Array Pivot := #[]
  let mut trace : Array RowOp := #[]
  let mut work := 0
  let mut acc : Array Nat := Array.replicate columns 0
  for ti in [:targets.size] do
    let t := targets[ti]!
    if t.columns.size == 0 then continue
    for k in [:t.columns.size] do
      acc := acc.set! t.columns[k]! t.coefficients[k]!
    let mut node := r + ti
    let mut last := t.columns[t.columns.size - 1]!
    let mut keys : Array Nat := #[]
    let mut values : Array Nat := #[]
    let mut col := t.columns[0]!
    while col ≤ last do
      work := work + 1
      let a := acc[col]!
      if a != 0 then
        acc := acc.set! col 0
        let p := pivotOf[col]!
        if p == 0 then
          keys := keys.push col
          values := values.push a
        else
          let row := pivots[p - 1]!
          let c := neg a
          -- The leading entry cancels `a`; the others update later columns.
          for k in [1:row.columns.size] do
            let j := row.columns[k]!
            acc := acc.set! j (add acc[j]! (mul c row.coefficients[k]!))
          work := work + row.columns.size
          last := max last row.columns[row.columns.size - 1]!
          if provenance then
            trace := trace.push (.addScaled node nodes[p - 1]! c)
            node := base + trace.size - 1
          if work > budget then return ⟨#[], #[], work, false⟩
      col := col + 1
    if keys.size != 0 && independent then
      rows := rows.push ⟨⟨keys, values⟩, ti, if provenance then some node else none, 1⟩
    else if keys.size != 0 then
      let lead := values[0]!
      let m := if lead == 1 then 1 else inv lead
      if m != 1 then
        values := values.map (mul m)
        work := work + values.size
        if provenance then
          trace := trace.push (.scale node m)
          node := base + trace.size - 1
      pivotOf := pivotOf.set! keys[0]! (pivots.size + 1)
      pivots := pivots.push ⟨keys, values⟩
      nodes := nodes.push node
      rows := rows.push ⟨⟨keys, values⟩, ti, if provenance then some node else none, m⟩
    if work > budget then return ⟨#[], #[], work, false⟩
  return ⟨rows, trace, work, true⟩

namespace Elimination

/-- Strictly increasing columns below `columns` with nonzero codes below `q`. -/
def rowFits (q columns : Nat) (row : Row) : Bool :=
  row.columns.size == row.coefficients.size &&
    (List.range row.columns.size).all (fun k =>
      row.columns[k]! < columns && 0 < row.coefficients[k]! && row.coefficients[k]! < q &&
        (k == 0 || row.columns[k - 1]! < row.columns[k]!))

/-- The native range: a valid field, fewer than `2^31` columns and rows,
well-formed rows, nonempty monic reducers with distinct leading columns, and
few enough targets that the work bound `columns² + 2 columns + 1` per target
stays below `2^63`, so every allowance from `2^63` on is never exceeded. -/
def fits (F : Field) (columns : Nat) (reducers targets : Array Row) : Bool :=
  F.valid && columns < 2147483648 && reducers.size + targets.size < 2147483648 &&
    targets.size * (columns * columns + 2 * columns + 1) < 2 ^ 63 &&
    reducers.toList.all (fun row => rowFits F.size columns row && row.columns.size != 0 &&
      row.coefficients[0]! == 1) &&
    targets.toList.all (rowFits F.size columns) &&
    (reducers.map (·.columns[0]!)).toList.Nodup

/-- `eliminateWith` in `F`'s arithmetic on the native range. -/
def attemptPortable (F : Field) (columns : Nat) (reducers targets : Array Row)
    (provenance : Bool) (budget : Nat) (independent := false) : Option Echelon :=
  if fits F columns reducers targets then
    some (eliminateWith F.add F.mul F.neg F.inv columns reducers targets provenance budget
      independent)
  else none

/-- Native elimination in `F`'s arithmetic, or `none` outside `fits`. -/
@[extern "lean_hex_groebner_extension_eliminate"]
def attempt (F : @& Field) (columns : @& Nat) (reducers targets : @& Array Row)
    (provenance : Bool) (budget : @& Nat) (independent := false) : Option Echelon :=
  attemptPortable F columns reducers targets provenance budget independent

end Elimination

/-- The row of packed storage (`u32` columns, codes at `width`), or `none` when
the buffers do not hold the same whole number of entries. -/
def Row.ofPacked (width : Width) (r : SparseRow) : Option Row :=
  let n := r.columns.size / 4
  if r.columns.size != 4 * n || r.coefficients.size != width.bytes * n then none
  else some ⟨(Array.range n).map fun i => (Packed.read .u32 r.columns i).toNat,
    (Array.range n).map fun i => (Packed.read width r.coefficients i).toNat⟩

/-- Packed storage of a row. -/
def Row.toPacked (width : Width) (r : Row) : SparseRow :=
  ⟨r.columns.foldl (fun b c => Packed.push .u32 b c.toUInt64) .empty,
    r.coefficients.foldl (fun b c => Packed.push width b c.toUInt64) .empty⟩

/-- A new pivot, or a remainder of independent reduction, in packed storage,
with the index of its target. -/
structure PackedPivot where
  row : SparseRow
  target : Nat
  deriving Inhabited

/-- `Echelon` without provenance, in packed storage. -/
structure PackedEchelon where
  rows : Array PackedPivot
  work : Nat
  complete : Bool
  deriving Inhabited

/-- The result of `eliminateWith` in packed storage. -/
def Echelon.toPacked (width : Width) (E : Echelon) : PackedEchelon :=
  ⟨E.rows.map fun p => ⟨p.row.toPacked width, p.target⟩, E.work, E.complete⟩

namespace Elimination

/-- `attemptPortable` without provenance on packed rows whose codes fit
`width`, with the budget checked once the elimination is done: the rows when
its work is at most `budget`, and no rows with the work otherwise. Neither the
rows nor the work of a complete elimination depend on the order in which the
pivots reduce a target, so the native code reduces groups of targets at once.
`none` when a buffer is not whole entries, or a code of `F` does not fit
`width`. -/
def attemptPackedPortable (F : Field) (width : Width) (columns : Nat)
    (reducers targets : Array SparseRow) (budget : Nat) (independent : Bool) :
    Option PackedEchelon := do
  if F.size > 2 ^ (8 * width.bytes) then none
  let reducers ← reducers.mapM (Row.ofPacked width)
  let targets ← targets.mapM (Row.ofPacked width)
  let E ← attemptPortable F columns reducers targets false (2 ^ 63) independent
  return if E.work ≤ budget then E.toPacked width else ⟨#[], E.work, false⟩

/-- Native packed elimination in `F`'s arithmetic, or `none` outside its range. -/
@[extern "lean_hex_groebner_extension_eliminate_packed"]
def attemptPacked (F : @& Field) (width : Width) (columns : @& Nat)
    (reducers targets : @& Array SparseRow) (budget : @& Nat) (independent : Bool) :
    Option PackedEchelon :=
  attemptPackedPortable F width columns reducers targets budget independent

end Elimination

/-- Packed elimination without provenance: natively when `F` is supplied and
the matrix is in range, with the portable code arithmetic otherwise; `none`
when a row buffer is not whole entries. -/
def eliminatePacked (F : Option Field) (add mul : Nat → Nat → Nat) (neg inv : Nat → Nat)
    (width : Width) (columns : Nat) (reducers targets : Array SparseRow) (budget : Nat)
    (independent : Bool) : Option PackedEchelon :=
  match F.bind fun F =>
      Elimination.attemptPacked F width columns reducers targets budget independent with
  | some e => some e
  | none => do
    let reducers ← reducers.mapM (Row.ofPacked width)
    let targets ← targets.mapM (Row.ofPacked width)
    return (eliminateWith add mul neg inv columns reducers targets false budget independent).toPacked
      width

/-- Eliminate natively when `F` is supplied and the matrix is in range, with
the portable code arithmetic `add`, `mul`, `neg` and `inv` otherwise. -/
def eliminate (F : Option Field) (add mul : Nat → Nat → Nat) (neg inv : Nat → Nat)
    (columns : Nat) (reducers targets : Array Row) (provenance : Bool) (budget : Nat)
    (independent := false) : Echelon :=
  match F.bind fun F =>
      Elimination.attempt F columns reducers targets provenance budget independent with
  | some e => e
  | none => eliminateWith add mul neg inv columns reducers targets provenance budget independent

end Extension
end Hex.Groebner
