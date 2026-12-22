/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Certificate
public import HexGroebner.FieldCodes
public import HexGroebner.FieldTable
public import HexGroebner.ExtensionMatrix
public import HexGF2.RabinSoundness

@[expose] public section

/-! Finite-field adapters.

An adapter fixes an exact field presentation: characteristic, extension
degree, defining polynomial and the canonical natural code of every element.
Certificates store these codes, and their arithmetic is the field arithmetic
read through the encoding. Prime fields use residues: `primeOf` admits every
prime with supplied evidence, including primes at and above `2^31`, through the
portable route with no native kernel. `gfq` presents the
quotient fields of `HexGFqField` by the base-`p` digits of the reduced
representative. `gf2n` presents the packed single-word fields of `HexGF2` by
the representative's bit pattern, with carry-less multiplication; `binary?`
builds that adapter from raw words after the checked Rabin irreducibility
test. `gf2nPoly` presents the arbitrary-degree packed fields `GF2nPoly` by the
bit pattern of the reduced representative, and `gf2nPoly?` builds it from a
raw modulus after the same test. Equal cardinalities do not make encodings
interchangeable: the adapter identity includes the defining polynomial. -/

namespace Hex.Groebner

/-- Coefficient arithmetic selected by an adapter. -/
inductive Arithmetic where
  /-- Residues modulo a prime. -/
  | prime
  /-- Generic quotient-field arithmetic of `HexGFqField`. -/
  | extension
  /-- Packed carry-less characteristic-two arithmetic of `HexGF2`. -/
  | binary
  /-- Arbitrary-degree packed characteristic-two arithmetic of `HexGF2.GF2nPoly`. -/
  | polynomial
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
  /-- Code arithmetic used by unchecked producers, with the same codes; it
  need only agree with `coefficients` for the producers to succeed. -/
  fast : Coefficients := coefficients
  /-- Code of the inverse of a nonzero code. Only unchecked producers use it. -/
  inv : Nat → Nat
  /-- Native elimination arithmetic with the codes of `fast`, when one applies.
  Only unchecked producers use it. -/
  kernel : Option Extension.Field := none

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

/-- Residues modulo any prime `p`, given primality evidence, as natural codes
below `p` with ordinary residue arithmetic. No bound on `p` is required: the
codes are naturals, so this adapter is lawful for primes at and above `2^31`,
where `ZMod64.Bounds` and the packed prime-field kernels do not apply. Below
`2^62` it installs the native residue elimination kernel (`Extension.Field.prime`),
on 64-bit words; from `2^62` on there is no kernel and elimination takes the
portable generic route. Either way the producer is unchecked and its results
are accepted only through the independent certificate check. -/
def primeOf (p : Nat) (_hp : Hex.Nat.Prime p) : Adapter where
  characteristic := p
  degree := 1
  modulus := [0, 1]
  arithmetic := .prime
  coefficients := .prime p
  inv a :=
    -- Fermat inversion with ordinary residues.
    (List.range (p - 2).log2.succ).foldl
      (fun (acc : Nat × Nat) i =>
        let (value, power) := acc
        let value := if (p - 2).testBit i then value * power % p else value
        (value, power * power % p))
      (1, a % p) |>.1
  kernel := if p < 2 ^ 62 then some (.prime p) else none

/-- Residues modulo a prime of the optimized range `2 ≤ p < 2^31`. This is
`primeOf` for the field's modulus, so both adapters present the same codes. -/
def prime (field : PrimeField) : Adapter := primeOf field.modulus.toNat field.prime

section GFq

variable {p : Nat} [ZMod64.Bounds p]

/-- The quotient field `F_p[x]/(f)` of `HexGFqField`, with the positive-degree
and irreducibility evidence retained in its element type. Codes are the
base-`p` digits of reduced representatives. Arithmetic is `gfqAdd`, `gfqMul`
and `gfqNeg`, through validated tables (`Coefficients.Table.of?`) for fields of
at most `Coefficients.Table.limit` elements; certificates add codes digitwise
and carry those tables (`Coefficients.digitCodes`). -/
def gfq (f : FpPoly p) (hf : 0 < FpPoly.degree f) (hp : Hex.Nat.Prime p)
    (hirr : FpPoly.Irreducible f) : Adapter :=
  let k := FpPoly.degree f
  let base : Coefficients :=
    .ops (p ^ k) (gfqAdd f hf hp hirr) (gfqMul f hf hp hirr) (gfqNeg f hf hp hirr)
  let table := Coefficients.Table.of? base
  { characteristic := p
    degree := k
    modulus := (List.range (k + 1)).map fun i => (f.coeff i).toNat
    arithmetic := .extension
    coefficients := Coefficients.digitCodes p k base (table.map (·.1))
    fast := match table with
      | some T => T.1.coefficients
      | none => base
    inv := match table with
      | some T => T.1.inv
      | none => fun a => gfqEncode f hf hp hirr (gfqDecode f hf hp hirr a)⁻¹
    kernel := table.map fun T => .table T.1 false }

end GFq

section GF2n

/-- The packed single-word field `GF(2^n) = F_2[x]/(x^n + irr)` of `HexGF2`.
Codes are bit patterns; multiplication is carry-less followed by reduction,
through validated tables for fields of at most `Coefficients.Table.binaryLimit`
elements, above which the native kernel's carry-less products are faster;
certificates add codes as exclusive or and carry those tables
(`Coefficients.digitCodes 2 n`). -/
def gf2n (n : Nat) (irr : UInt64) (hn : 0 < n) (hn64 : n < 64)
    (hirr : GF2Poly.Irreducible (GF2Poly.ofUInt64Monic irr n)) : Adapter :=
  let base : Coefficients := .ops (2 ^ n) (gf2nAdd n irr hn hn64 hirr)
    (gf2nMul n irr hn hn64 hirr) (gf2nNeg n irr hn hn64 hirr)
  let table := Coefficients.Table.of? base Coefficients.Table.binaryLimit
  { characteristic := 2
    degree := n
    modulus := (List.range (n + 1)).map fun i =>
      if i = n then 1 else ((irr >>> i.toUInt64) &&& 1).toNat
    arithmetic := .binary
    coefficients := Coefficients.digitCodes 2 n base (table.map (·.1))
    fast := match table with
      | some T => T.1.coefficients
      | none => base
    inv := match table with
      | some T => T.1.inv
      | none => fun a => (gf2nDecode n irr hn hn64 hirr a)⁻¹.val.toNat
    kernel := match table with
      | some T => some (.table T.1 true)
      | none => some (.binary n irr.toNat) }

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

section GF2nPoly

/-- The arbitrary-degree packed field `GF(2^n) = F_2[x]/(f)`, `n = natDegree f`,
of `HexGF2.GF2nPoly`, with `GF2nPoly.fieldOfDegreePos` installed from the
positive-degree proof. Codes are bit patterns of reduced representatives.
Arithmetic is the field arithmetic of `GF2nPoly` read through the codes,
through validated tables for fields of at most `Coefficients.Table.binaryLimit`
elements; certificates add codes as exclusive or and carry those tables
(`Coefficients.digitCodes 2 n`). Above the tables, for `n ≤ 63`, the native
kernel is the carry-less elimination of `F_2[x]/(x^n + irr)` with `irr` the
code of `f` below `x^n`, whose codes are these bit patterns; larger fields take
the portable elimination of the generic route. -/
def gf2nPoly (f : GF2Poly) (hirr : GF2Poly.Irreducible f) (hdeg : 0 < f.natDegree) : Adapter :=
  letI : Lean.Grind.Field (GF2nPoly f hirr) := GF2nPoly.fieldOfDegreePos hdeg
  let n := f.natDegree
  let base : Coefficients :=
    .ops (2 ^ n) (gf2nPolyAdd f hirr) (gf2nPolyMul f hirr) (gf2nPolyNeg f hirr)
  let table := Coefficients.Table.of? base Coefficients.Table.binaryLimit
  { characteristic := 2
    degree := n
    modulus := (List.range (n + 1)).map fun i => if f.coeff i then 1 else 0
    arithmetic := .polynomial
    coefficients := Coefficients.digitCodes 2 n base (table.map (·.1))
    fast := match table with
      | some T => T.1.coefficients
      | none => base
    inv := match table with
      | some T => T.1.inv
      | none => fun a => gf2nPolyEncode f hirr (gf2nPolyDecode f hirr a)⁻¹
    kernel := match table with
      | some T => some (.table T.1 true)
      | none => if n ≤ 63 then some (.binary n (polyCode f % 2 ^ n)) else none }

/-- Build an arbitrary-degree packed adapter from a raw modulus. The modulus
must have positive degree and pass the checked Rabin test; constant moduli,
including `0` and `1`, and reducible moduli are rejected. -/
def gf2nPoly? (f : GF2Poly) : Option Adapter :=
  if hdeg : 0 < f.natDegree then
    if hr : GF2Poly.rabinTest f = true then
      some (gf2nPoly f (GF2Poly.rabinTest_imp_irreducible f hr) hdeg)
    else none
  else none

/-- An admitted raw modulus is the arbitrary-degree packed adapter for exactly
that polynomial, so `HexGroebnerTheory.Presentation.gf2nPoly` presents it. -/
theorem gf2nPoly?_eq_some {f : GF2Poly} {A : Adapter} (h : gf2nPoly? f = some A) :
    ∃ hirr hdeg, A = gf2nPoly f hirr hdeg := by
  unfold gf2nPoly? at h
  split at h
  · split at h
    · cases h
      exact ⟨_, _, rfl⟩
    · cases h
  · cases h

end GF2nPoly

end Adapter
end Hex.Groebner
