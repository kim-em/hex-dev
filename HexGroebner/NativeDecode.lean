/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Packed

@[expose] public section

/-! Column-to-monomial remap of decoded matrix rows.

`remapPortable` is the reference: the proofs about `SymbolicMatrix.decode`
are about it. The `@[extern]` `remap` computes the same function natively
(`HexGroebner/ffi/decode_remap.c`) when every selected column identifier is a
scalar natural, and passes its arguments to the exported portable definition
otherwise. -/

namespace Hex.Groebner.Native.Decode

/-- Map every little-endian u32 column of `row` to the low 32 bits of its
monomial identifier in `columns`, as packed u32 support. A column beyond
`columns` reads the default identifier 0. -/
@[export lean_hex_groebner_remap_rows_portable]
def remapPortable (columns : Array Nat) (row : ByteArray) : ByteArray :=
  (List.range (row.size / 4)).foldl
    (fun b i => Packed.push .u32 b (columns[(Packed.read .u32 row i).toNat]!).toUInt64)
    (ByteArray.emptyWithCapacity row.size)

/-- Native `remapPortable`. Borrows both arguments and allocates only the
result; the exported portable definition takes its own references. -/
@[extern "lean_hex_groebner_remap_rows"]
def remap (columns : @& Array Nat) (row : @& ByteArray) : ByteArray :=
  remapPortable columns row

end Hex.Groebner.Native.Decode
