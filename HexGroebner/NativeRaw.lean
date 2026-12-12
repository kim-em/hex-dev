/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Monomial

public section

/-! Interchange terms, and their bounded native decoding from a packed support
and coefficient buffer. The native carrier `HexGroebnerRawNative` links
`ffi/raw_decode.c`. -/

namespace Hex.Groebner

/-- One raw interchange term, with arbitrary-precision input exponents. -/
structure RawTerm where
  exponents : Array Nat
  coefficient : UInt64
  deriving Repr, BEq, Inhabited, Hashable

/-- A raw polynomial is normalized by combining repeated monomials. -/
abbrev RawPolynomial := Array RawTerm

namespace Native.Raw

/-- Whether every packed read of interchange decoding lies in bounds on the
64-bit ABI, with at most `2^20` variables: the coefficient of each of the
`support.size / 4` terms, and each coordinate of each support identifier's
exponent vector. -/
@[expose] def fits (field : PrimeField) (table : MonomialTable)
    (support coefficients : ByteArray) : Bool :=
  USize.size == 2^64 && table.arity ≤ 2^20 &&
    support.size / 4 * field.width.bytes ≤ coefficients.size &&
    (Array.range (support.size / 4)).all fun i =>
      ((Packed.read .u32 support i).toNat + 1) * table.arity * table.width.bytes ≤
        table.exponents.size

/-- Interchange terms of a packed polynomial: the exponent vector of each
support identifier and its coefficient, in support order, when `fits` holds.
The native provider reads each term once and allocates only the result. -/
@[expose, extern "lean_hex_groebner_to_raw"]
def decode (field : PrimeField) (table : @& MonomialTable) (support coefficients : @& ByteArray) :
    Option RawPolynomial :=
  if fits field table support coefficients then
    some ((Array.range (support.size / 4)).map fun i =>
      ⟨table.exponentsAt (Packed.read .u32 support i).toNat, Packed.read field.width coefficients i⟩)
  else none

end Native.Raw
end Hex.Groebner
