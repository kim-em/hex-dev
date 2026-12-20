/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Monomial

public section

/-! Packed polynomials, symbolic reducers and the batch column encoding of the
reducer rows of one Macaulay matrix.

`RowBatch.remapPortable` is the reference: `SymbolicMatrix.translate` is stated
with one `ColumnMap.encode` per reducer, and its `@[csimp]` twin uses this batch
only after proving it equal to that loop. The `@[extern]` `RowBatch.remap`
computes the same function natively (`HexGroebner/ffi/row_update.c`); the
carrier `HexGroebnerRowBatchNative` takes its symbol from the row carrier. -/

namespace Hex.Groebner

/-- Internal packed polynomials require canonical coefficients and identifiers
from their associated workspace; raw construction does not enforce this invariant.
Supports use stable monomial identifiers in decreasing
mathematical order. Unlike matrix columns, identifiers need not be increasing. -/
structure Polynomial where
  support : ByteArray := {}
  coefficients : ByteArray := {}
  deriving Inhabited

/-- One symbolic reducer, with the basis row and quotient monomial retained for
derivation recording and future validated trace reuse. -/
structure SymbolicReducer where
  basis : Nat
  multiplier : Nat
  polynomial : Polynomial
  sugar : Nat

namespace SymbolicMatrix

/-- Reducer rows of one matrix with the totals `translate` accumulates: the
rows and sugars in reducer order, the summed term counts and support bytes the
per-row charges consume, and the entry and input-payload totals. -/
structure RowBatch where
  rows : Array SparseRow := #[]
  sugars : Array Nat := #[]
  terms : Nat := 0
  bytes : Nat := 0
  entries : Nat := 0
  inputBytes : Nat := 0

namespace RowBatch

/-- `support` through packed positions in slices of at most 4096 identifiers:
the packed, native case of `ColumnMap.encode`. -/
@[expose] def encode (positions support : @& ByteArray) : Option ByteArray := Id.run do
  let mut output := ByteArray.emptyWithCapacity support.size
  let count := support.size / 4
  for chunk in [:(count + 4095) / 4096] do
    let start := chunk * 4096
    let size := min 4096 (count - start)
    let some next := Native.Columns.remap positions support start size output | return none
    output := next
  return some output

/-- One reducer: its support encoded through packed positions, as `row` does. -/
@[expose] def step (positions : @& ByteArray) (b : RowBatch) (r : SymbolicReducer) : Option RowBatch :=
  match encode positions r.polynomial.support with
  | none => none
  | some columns => some {
      rows := b.rows.push ⟨columns, r.polynomial.coefficients⟩
      sugars := b.sugars.push r.sugar
      terms := b.terms + r.polynomial.support.size / 4
      bytes := b.bytes + r.polynomial.support.size
      entries := b.entries + columns.size / 4
      inputBytes := b.inputBytes + columns.size + r.polynomial.coefficients.size }

/-- Reference batch encoding of every reducer, `none` when any support has an
identifier outside the positions. -/
@[expose] def remapPortable (positions : @& ByteArray) (reducers : @& Array SymbolicReducer) :
    Option RowBatch :=
  reducers.foldlM (step positions) {}

/-- Native batch encoding in `ffi/row_update.c`, equal to `remapPortable`. The
positions and reducers are borrowed; each row's coefficients are shared with its
reducer. One call reads every reducer once, prefetching later reducers and
remapping sixteen identifiers per AVX-512 gather when available, and mutates no
Lean object. -/
@[expose, extern "lean_hex_groebner_batch_rows"]
def remap (positions : @& ByteArray) (reducers : @& Array SymbolicReducer) : Option RowBatch :=
  remapPortable positions reducers

/-- `remap` when its charges fit, `work + terms ≤ workLimit`,
`used + bytes ≤ byteLimit` and `bytes < USize.size`; otherwise the reducers. -/
@[expose, export lean_hex_groebner_take_portable]
def takePortable (positions : ByteArray) (reducers : Array SymbolicReducer)
    (work workLimit used byteLimit : Nat) : Except (Array SymbolicReducer) RowBatch :=
  match remap positions reducers with
  | some b =>
    if work + b.terms ≤ workLimit ∧ used + b.bytes ≤ byteLimit ∧ b.bytes < USize.size then .ok b
    else .error reducers
  | none => .error reducers

/-- Native `takePortable` in `ffi/row_update.c`. The reducers are owned: a
support reachable only through them is overwritten with its row's columns and
becomes that row's column array, so the batch needs no second copy of it. -/
@[expose, extern "lean_hex_groebner_take_rows"]
def take (positions : @& ByteArray) (reducers : Array SymbolicReducer)
    (work workLimit used byteLimit : @& Nat) : Except (Array SymbolicReducer) RowBatch :=
  takePortable positions reducers work workLimit used byteLimit

end RowBatch

end SymbolicMatrix

namespace Native.Columns

/-- Direct column positions: `count` zero u32 words, then word `columns[i]` set
to `i + 1` in order, so a repeated identifier keeps its final position.
Identifiers at least `count` are skipped, as by the total `Packed.set`. -/
@[expose] def directPortable (count : @& Nat) (columns : @& Array Nat) : ByteArray := Id.run do
  let mut positions := ByteArray.emptyWithCapacity (count * 4)
  for _ in [:count * 4] do positions := positions.push 0
  for i in [:columns.size] do
    positions := Packed.set .u32 positions columns[i]! (i + 1).toUInt64
  return positions

/-- Native direct positions in `ffi/row_update.c`, equal to `directPortable`.
The provider keeps one thread-local buffer that is zero except at the
identifiers its previous call wrote; it clears exactly those words, so a call
costs one write per column once the buffer has grown. It reuses the buffer
only while it holds the sole reference, and otherwise allocates a zeroed one. -/
@[expose, extern "lean_hex_groebner_direct_columns"]
def direct (count : @& Nat) (columns : @& Array Nat) : ByteArray :=
  directPortable count columns

/-- Either provider of the direct positions is the portable reference. -/
theorem direct_native (count : Nat) (columns : Array Nat) (b : Bool) :
    (if b = true then direct count columns else directPortable count columns) =
      directPortable count columns := by
  split <;> rfl

end Native.Columns

end Hex.Groebner
