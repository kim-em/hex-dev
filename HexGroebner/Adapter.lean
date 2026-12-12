/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Certificate
public import HexGFqField.Operations
public import HexGF2.Field
public import HexGF2.RabinSoundness

@[expose] public section

/-! Finite-field adapters.

An adapter fixes an exact field presentation: characteristic, extension
degree, defining polynomial and the canonical natural code of every element.
Certificates store these codes, and their arithmetic is the field arithmetic
read through the encoding. Prime fields use residues. `gfq` presents the
quotient fields of `HexGFqField` by the base-`p` digits of the reduced
representative. `gf2n` presents the packed single-word fields of `HexGF2` by
the representative's bit pattern, with carry-less multiplication; `binary?`
builds that adapter from raw words after the checked Rabin irreducibility
test. Equal cardinalities do not make encodings interchangeable: the adapter
identity includes the defining polynomial. -/

namespace Hex.Groebner

/-- Coefficient arithmetic selected by an adapter. -/
inductive Arithmetic where
  /-- Residues modulo a prime. -/
  | prime
  /-- Generic quotient-field arithmetic of `HexGFqField`. -/
  | extension
  /-- Packed carry-less characteristic-two arithmetic of `HexGF2`. -/
  | binary
  deriving DecidableEq, Repr, Inhabited

/-- A finite field presented by natural codes. -/
structure Adapter where
  /-- Field characteristic. -/
  characteristic : Nat
  /-- Degree over the prime field. -/
  degree : Nat
  /-- Defining polynomial as residue coefficients from the constant term
  upward. A prime field uses `x`. -/
  modulus : List Nat
  /-- The coefficient arithmetic reported for this field. -/
  arithmetic : Arithmetic
  /-- Code arithmetic used by certificates. -/
  coefficients : Coefficients
  /-- Code of the inverse of a nonzero code. Only unchecked producers use it. -/
  inv : Nat → Nat

namespace Adapter

/-- Exact presentation identity: characteristic, degree, defining polynomial
and arithmetic. -/
def identity (A : Adapter) : Nat × Nat × List Nat × Arithmetic :=
  (A.characteristic, A.degree, A.modulus, A.arithmetic)

/-- Number of field elements. -/
def size (A : Adapter) : Nat := A.coefficients.size

/-- Certificate setting for `n` variables in the given order. -/
def setting (A : Adapter) (variables : Nat) (order : TermOrder) : Setting :=
  ⟨A.coefficients, variables, order⟩

/-- Code arithmetic read through an encoding of a field type. -/
def codec {K : Type} [Add K] [Mul K] [Neg K] (size : Nat) (encode : K → Nat)
    (decode : Nat → K) : Coefficients :=
  .ops size (fun a b => encode (decode a + decode b)) (fun a b => encode (decode a * decode b))
    (fun a => encode (-decode a))

/-- Residues modulo a prime with primality evidence. -/
def prime (field : PrimeField) : Adapter where
  characteristic := field.modulus.toNat
  degree := 1
  modulus := [0, 1]
  arithmetic := .prime
  coefficients := .prime field.modulus.toNat
  inv a :=
    let p := field.modulus.toNat
    -- Fermat inversion with ordinary residues.
    (List.range (p - 2).log2.succ).foldl
      (fun (acc : Nat × Nat) i =>
        let (value, power) := acc
        let value := if (p - 2).testBit i then value * power % p else value
        (value, power * power % p))
      (1, a % p) |>.1

section GFq

variable {p : Nat} [ZMod64.Bounds p]

/-- Base-`p` code of the first `degree` coefficients. -/
def digits (degree : Nat) (g : FpPoly p) : Nat :=
  (List.range degree).foldl (fun acc i => acc + (g.coeff i).toNat * p ^ i) 0

/-- Polynomial with the base-`p` digits of `index` as its first `degree`
coefficients. -/
def undigits (degree index : Nat) : FpPoly p :=
  FpPoly.ofCoeffs <| ((List.range degree).map fun i => ZMod64.ofNat p (index / p ^ i)).toArray

/-- The quotient field `F_p[x]/(f)` of `HexGFqField`, with the positive-degree
and irreducibility evidence retained in its element type. Codes are the
base-`p` digits of reduced representatives. -/
def gfq (f : FpPoly p) (hf : 0 < FpPoly.degree f) (hp : Hex.Nat.Prime p)
    (hirr : FpPoly.Irreducible f) : Adapter :=
  let k := FpPoly.degree f
  let encode : GFqField.FiniteField f hf hp hirr → Nat := fun x => digits k (GFqField.repr x)
  let decode : Nat → GFqField.FiniteField f hf hp hirr := fun c =>
    GFqField.ofPoly f hf hp hirr (undigits k c)
  { characteristic := p
    degree := k
    modulus := (List.range (k + 1)).map fun i => (f.coeff i).toNat
    arithmetic := .extension
    coefficients := codec (p ^ k) encode decode
    inv := fun a => encode (decode a)⁻¹ }

end GFq

section GF2n

/-- Read a code as a packed word below `2^n`. -/
def word (n : Nat) (_hn64 : n < 64) (c : Nat) : UInt64 := (c % 2 ^ n).toUInt64

theorem word_lt (n : Nat) (hn64 : n < 64) (c : Nat) : (word n hn64 c).toNat < 2 ^ n := by
  have h : c % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have h64 : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hn64
  unfold word
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h h64)]
  exact h

/-- The packed single-word field `GF(2^n) = F_2[x]/(x^n + irr)` of `HexGF2`.
Codes are bit patterns; multiplication is carry-less followed by reduction. -/
def gf2n (n : Nat) (irr : UInt64) (hn : 0 < n) (hn64 : n < 64)
    (hirr : GF2Poly.Irreducible (GF2Poly.ofUInt64Monic irr n)) : Adapter :=
  let encode : GF2n n irr hn hn64 hirr → Nat := fun x => x.val.toNat
  let decode : Nat → GF2n n irr hn hn64 hirr := fun c => ⟨word n hn64 c, word_lt n hn64 c⟩
  { characteristic := 2
    degree := n
    modulus := (List.range (n + 1)).map fun i =>
      if i = n then 1 else ((irr >>> i.toUInt64) &&& 1).toNat
    arithmetic := .binary
    coefficients := codec (2 ^ n) encode decode
    inv := fun a => encode (decode a)⁻¹ }

/-- Build a packed characteristic-two adapter from raw words. The degree must
be positive and below 64, `irr` must hold only the coefficients below `x^n`, and
the modulus `x^n + irr` must pass the checked Rabin test; constant, oversized
and reducible moduli are rejected rather than truncated. -/
def binary? (n : Nat) (irr : UInt64) : Option Adapter :=
  if hn : 0 < n then
    if hn64 : n < 64 then
      if irr.toNat < 2 ^ n then
        if hr : GF2Poly.rabinTest (GF2Poly.ofUInt64Monic irr n) = true then
          some (gf2n n irr hn hn64 (GF2Poly.rabinTest_imp_irreducible _ hr))
        else none
      else none
    else none
  else none

/-- An admitted raw modulus is the packed field adapter for exactly that word,
so `HexGroebnerTheory.Presentation.gf2n` presents it. -/
theorem binary?_eq_some {n : Nat} {irr : UInt64} {A : Adapter} (h : binary? n irr = some A) :
    irr.toNat < 2 ^ n ∧ ∃ hn hn64 hirr, A = gf2n n irr hn hn64 hirr := by
  unfold binary? at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h
          exact ⟨by assumption, _, _, _, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

end GF2n

end Adapter
end Hex.Groebner
