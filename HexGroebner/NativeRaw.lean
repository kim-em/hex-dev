/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Monomial

public section

/-! Interchange terms, their bounded native decoding from a packed support
and coefficient buffer, and their numeric JSON encoding. The native carrier
`HexGroebnerRawNative` links `ffi/raw_decode.c`. -/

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

/-- Decimal digits of `n`, most significant first, appended to `out`. -/
@[expose] def pushNat (out : ByteArray) (n : Nat) : ByteArray :=
  if h : n < 10 then out.push (48 + n).toUInt8 else (pushNat out (n / 10)).push (48 + n % 10).toUInt8
termination_by n
decreasing_by omega

/-- `out` followed by the numeric interchange encoding `[[[e,…,e],c],…]` of one
polynomial, an element of the basis list of `encode`. -/
@[expose] def encodeTerms (out : ByteArray) (polynomial : RawPolynomial) : ByteArray := Id.run do
  let mut out := out.push '['.toUInt8
  for j in [:polynomial.size] do
    if j != 0 then out := out.push ','.toUInt8
    out := (out.push '['.toUInt8).push '['.toUInt8
    let term := polynomial[j]!
    for k in [:term.exponents.size] do
      if k != 0 then out := out.push ','.toUInt8
      out := pushNat out term.exponents[k]!
    out := (out.push ']'.toUInt8).push ','.toUInt8
    out := pushNat out term.coefficient.toNat
    out := out.push ']'.toUInt8
  return out.push ']'.toUInt8

/-- `out` followed by the numeric interchange basis `[[[[e,…,e],c],…],…]`: JSON
with only ASCII punctuation and decimal naturals, without whitespace. The
native provider sizes the result in one pass and writes each byte once. -/
@[expose, extern "lean_hex_groebner_encode_raw"]
def encode (out : ByteArray) (polynomials : @& Array RawPolynomial) : ByteArray := Id.run do
  let mut out := out.push '['.toUInt8
  for i in [:polynomials.size] do
    if i != 0 then out := out.push ','.toUInt8
    out := encodeTerms out polynomials[i]!
  return out.push ']'.toUInt8

/-- `encodeTerms out` of the interchange terms of a packed polynomial, when
`fits` holds. The native provider writes each term's digits straight from the
support and coefficient buffers and allocates no interchange term. -/
@[expose, extern "lean_hex_groebner_encode_packed"]
def encodePacked (out : ByteArray) (field : PrimeField) (table : @& MonomialTable)
    (support coefficients : @& ByteArray) : Option ByteArray :=
  (decode field table support coefficients).map (encodeTerms out)

end Native.Raw
end Hex.Groebner
