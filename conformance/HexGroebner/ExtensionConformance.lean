/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexGroebner.ExtensionFixtures

/-!
Oracle: none (core); `EmitExtension` supplies the Singular profile.
Mode: always.
Covered operations: finite-field adapters, generic reduced bases, candidate
certification, division, membership and complete certificate replay over
`HexGFqField` quotient fields, packed `HexGF2` fields and arbitrary-degree
packed `GF2nPoly` fields.
Covered properties: presentation identity, field arithmetic through codes,
independent certificate acceptance, normal forms and membership answers.
Covered edge cases: constant, oversized and reducible packed moduli, zero,
constant and reducible `GF2nPoly` moduli, moduli at the 64-bit word boundary, codes
outside the field, wrong candidates, corrupted forward and backward
derivations, missing, zeroed, self-citing and out-of-range sparse S-pair
witnesses, the unbounded representation of the missing-S-pair example,
cross-field replay, zero, duplicate and empty generators, the
unit ideal and work exhaustion; native digitwise sums and digit-code replay
against their Lean models, including malformed certificates, products outside
the field and the boundaries of the native range; the shared-machinery
candidate (`CodeF4`) against the certified basis, its fallback beyond 32-bit
exponents and its exhaustion, and packed and independent native elimination
against their models, including malformed buffers, too narrow widths, several
groups of targets and budgets at and just below the work.
`HexGroebner/ffi/extension_group_selftest.c` checks every grouped row update
level against the sequential elimination.
-/

namespace Hex.Groebner.ExtensionConformance

open ExtensionFixtures

def A := gf625
def B := binary 8 0x1B

-- Presentation identity: characteristic, degree, defining polynomial, route.
#guard A.identity = (5, 4, [2, 0, 0, 0, 1], .extension)
#guard A.size = 625
#guard B.identity = (2, 8, [1, 1, 0, 1, 1, 0, 0, 0, 1], .binary)
#guard (conway 2 4).identity.2.2.2 = .extension
#guard (conway 2 4).size = (binary 4 0b0011).size
#guard (conway 2 4).identity != (binary 4 0b0011).identity

-- Field arithmetic through codes: `a^4 = -2 = 3` in `GF(5^4)`; AES inverses.
#guard A.coefficients.mul 25 25 = 3
#guard A.coefficients.mul 5 (A.inv 5) = 1
#guard (List.range 625).all fun c => c == 0 || A.coefficients.mul c (A.inv c) == 1
#guard B.coefficients.mul 0x53 0xCA = 1
#guard B.inv 0x53 = 0xCA
#guard B.coefficients.add 0x53 0xCA = 0x53 ^^^ 0xCA
#guard (List.range 256).all fun c => B.coefficients.neg c == c
#guard (List.range 256).all fun c => c == 0 || B.coefficients.mul c (B.inv c) == 1

-- Admission of packed moduli: positive degree below 64, checked irreducibility.
#guard (Adapter.binary? 8 0x1B).isSome
#guard (Adapter.binary? 63 0b11).isSome
#guard (Adapter.binary? 16 0x2D).isSome
#guard (Adapter.binary? 3 0b011).isSome
#guard (Adapter.binary? 0 0).isNone
#guard (Adapter.binary? 0 1).isNone
#guard (Adapter.binary? 64 0x1B).isNone
#guard (Adapter.binary? 8 0x1A).isNone
#guard (Adapter.binary? 2 0b01).isNone
#guard (Adapter.binary? 4 0b0101).isNone
-- Bits at or above `x^n` are rejected, not masked away: `0x21B` would
-- otherwise truncate to the AES modulus `0x1B`.
#guard (Adapter.binary? 8 0x21B).isNone
#guard fields.all fun (_, F) => F.arithmetic != .prime && F.size == F.characteristic ^ F.degree

-- Arbitrary-degree packed fields (`GF2nPoly`): positive degree and checked
-- irreducibility. The defining polynomial and the arithmetic are part of the
-- identity, so the packed single-word presentation of the same modulus is a
-- different adapter although its codes coincide.
#guard (packed [4, 1, 0]).identity = (2, 4, [1, 1, 0, 0, 1], .polynomial)
#guard (packed [4, 1, 0]).size = (binary 4 0b0011).size
#guard (packed [4, 1, 0]).identity != (binary 4 0b0011).identity
#guard (packed [4, 1, 0]).identity != (packed [4, 3, 0]).identity
#guard (packed [128, 7, 2, 1, 0]).identity.2.1 = 128
#guard (packed [128, 7, 2, 1, 0]).size = 2 ^ 128
#guard (Adapter.gf2nPoly? (modulus [8, 4, 3, 1, 0])).isSome
#guard (Adapter.gf2nPoly? (modulus [1])).isSome
#guard (Adapter.gf2nPoly? (modulus [1, 0])).isSome
#guard (Adapter.gf2nPoly? (modulus [64, 4, 3, 1, 0])).isSome
#guard (Adapter.gf2nPoly? (modulus [127, 1, 0])).isSome
#guard (Adapter.gf2nPoly? (modulus [128, 7, 2, 1, 0])).isSome
#guard (Adapter.gf2nPoly? 0).isNone
#guard (Adapter.gf2nPoly? 1).isNone
#guard (Adapter.gf2nPoly? (modulus [0])).isNone
#guard (Adapter.gf2nPoly? (modulus [2, 0])).isNone
#guard (Adapter.gf2nPoly? (modulus [4, 2, 0])).isNone
#guard (Adapter.gf2nPoly? (modulus [8, 4, 3, 1])).isNone
#guard (Adapter.gf2nPoly? (modulus [64, 0])).isNone
#guard (Adapter.gf2nPoly? (modulus [128, 0])).isNone

-- `GF2nPoly` codes are the bit patterns of the single-word presentation of the
-- same modulus: every code pair of `GF(2^8)`, sampled codes of `GF(2^16)` and
-- `GF(2^63)`.
def packedAgree (P F : Adapter) (cs : List Nat) : Bool :=
  cs.all fun a => P.coefficients.neg a == F.coefficients.neg a &&
    (a == 0 || P.inv a == F.inv a) &&
    cs.all fun b => P.coefficients.add a b == F.coefficients.add a b &&
      P.coefficients.mul a b == F.coefficients.mul a b
#guard packedAgree (packed [8, 4, 3, 1, 0]) B (List.range 256)
#guard packedAgree (packed [16, 5, 3, 2, 0]) (binary 16 0x2D)
  ((List.range 40).map fun i => (i * 0x9E37 + 7) % 2 ^ 16)
#guard packedAgree (packed [63, 1, 0]) (binary 63 0b11)
  ((List.range 24).map (fun i => (i * 0x9E3779B97F4A7C15 + 3) % 2 ^ 63) ++ [2 ^ 63 - 1])
-- `a · a^63 = a^4 + a^3 + a + 1` in `F_2[a]/(a^64 + a^4 + a^3 + a + 1)` and
-- `a · a^127 = a^7 + a^2 + a + 1` in the GHASH field.
#guard (packed [64, 4, 3, 1, 0]).coefficients.mul 2 (2 ^ 63) = 0x1B
#guard (packed [128, 7, 2, 1, 0]).coefficients.mul 2 (2 ^ 127) = 0x87
#guard (packed [128, 7, 2, 1, 0]).coefficients.add (2 ^ 127 + 5) 3 = 2 ^ 127 + 6
#guard (packed [128, 7, 2, 1, 0]).coefficients.neg (2 ^ 127 + 5) = 2 ^ 127 + 5
#guard [packed [64, 4, 3, 1, 0], packed [128, 7, 2, 1, 0]].all fun F =>
  ([1, 2, 3, 0x87, 2 ^ 63, 2 ^ 64 - 1, 0x0123456789ABCDEF].filter (· < F.size)).all fun c =>
    F.coefficients.mul c (F.inv c) == 1
-- Native kernels: the validated tables up to `Coefficients.Table.binaryLimit`
-- elements, the carry-less elimination of the single-word presentation of the
-- same modulus up to `n = 63`, and none beyond.
#guard (packed [4, 1, 0]).kernel.isSome && (packed [64, 4, 3, 1, 0]).kernel.isNone
#guard (packed [128, 7, 2, 1, 0]).kernel.isNone
#guard (match (packed [12, 3, 0]).kernel with | some (.table T true) => T.size == 4096 | _ => false)

/-- `P` and the single-word field `F` carry the same native kernel, whose
arithmetic is `P`'s on the sampled codes. -/
def packedKernel (P F : Adapter) (cs : List Nat) : Bool :=
  (match P.kernel, F.kernel with
    | some (.binary n irr), some (.binary m irr') => n == m && irr == irr'
    | some (.table T true), some (.table T' true) => T.size == T'.size
    | _, _ => false) &&
  match P.kernel with
  | some K => cs.all fun a => cs.all fun b => K.mul a b == P.coefficients.mul a b
  | none => false

def samples (n : Nat) : List Nat :=
  ((List.range 16).map fun i => (i * 0x9E3779B97F4A7C15 + 3) % 2 ^ n) ++ [1, 2 ^ (n - 1), 2 ^ n - 1]

#guard packedKernel (packed [8, 4, 3, 1, 0]) B (samples 8)
#guard packedKernel (packed [13, 4, 3, 1, 0]) (binary 13 0b11011) (samples 13)
#guard packedKernel (packed [16, 5, 3, 2, 0]) (binary 16 0x2D) (samples 16)
#guard packedKernel (packed [40, 5, 4, 3, 0]) (binary 40 0x39) (samples 40)
#guard packedKernel (packed [63, 1, 0]) (binary 63 0b11) (samples 63)
#guard (match (packed [16, 5, 3, 2, 0]).kernel with | some (.binary 16 0x2D) => true | _ => false)
#guard (match (packed [63, 1, 0]).kernel with | some (.binary 63 3) => true | _ => false)
-- With a native kernel and codes of at most 32 bits, the arbitrary-degree
-- packed fields take the packed path of `CodeF4`, as the single-word fields do;
-- above 32 bits or without a kernel they stay on the generic route.
#guard [packed [4, 1, 0], packed [8, 4, 3, 1, 0], packed [12, 3, 0], packed [16, 5, 3, 2, 0]].all
  CodeF4.admits
#guard ![packed [40, 5, 4, 3, 0], packed [63, 1, 0], packed [64, 4, 3, 1, 0],
  packed [128, 7, 2, 1, 0]].any CodeF4.admits

-- Native code arithmetic agrees with the portable definitions: every code pair
-- of small fields, sampled and boundary codes of larger ones, codes outside
-- the field (below and above `2^63` and `2^64`) and fields outside the native
-- range (`q ≥ 2^32`). `fieldCodes` is also run compiled by `EmitExtension`.

/-- Codes `0, …, q-1` when `q ≤ all`, otherwise a sample plus the boundary;
always followed by codes outside the field and above the scalar range. -/
def codes (q all : Nat) : List Nat :=
  (if q ≤ all then List.range q
   else List.range 24 ++ (List.range 40).map (fun i => (i * 7919 + 13) % q) ++ [q - 2, q - 1]) ++
  [q, q + 1, 2 * q + 3, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 5, 2 ^ 100 + 1]

def gfqAgree {p : Nat} [ZMod64.Bounds p] (f : FpPoly p) (hf : 0 < FpPoly.degree f)
    (hp : Hex.Nat.Prime p) (hirr : FpPoly.Irreducible f) (all : Nat) : Bool :=
  let cs := codes (p ^ FpPoly.degree f) all
  cs.all fun a => Adapter.gfqNeg f hf hp hirr a == Adapter.gfqNegPortable f hf hp hirr a &&
    cs.all fun b =>
      Adapter.gfqAdd f hf hp hirr a b == Adapter.gfqAddPortable f hf hp hirr a b &&
      Adapter.gfqMul f hf hp hirr a b == Adapter.gfqMulPortable f hf hp hirr a b

def conwayAgree (p n : Nat) [ZMod64.Bounds p] [h : GFq.CommittedEntry p n] (all : Nat) : Bool :=
  gfqAgree (Conway.conwayPoly p n h.entry) (Conway.conwayPoly_nonconstant p n h.entry)
    h.entry.prime (Conway.conwayPoly_irreducible p n h.entry) all

def gf2nAgree (n : Nat) (irr : UInt64) (all : Nat) : Bool :=
  if hn : 0 < n then
    if hn64 : n < 64 then
      if hr : GF2Poly.rabinTest (GF2Poly.ofUInt64Monic irr n) = true then
        let hirr := GF2Poly.rabinTest_imp_irreducible _ hr
        let cs := codes (2 ^ n) all
        cs.all fun a => Adapter.gf2nNeg n irr hn hn64 hirr a ==
            Adapter.gf2nNegPortable n irr hn hn64 hirr a &&
          cs.all fun b =>
            Adapter.gf2nAdd n irr hn hn64 hirr a b == Adapter.gf2nAddPortable n irr hn hn64 hirr a b &&
            Adapter.gf2nMul n irr hn hn64 hirr a b == Adapter.gf2nMulPortable n irr hn hn64 hirr a b
      else false
    else false
  else false

def fieldCodes : Bool :=
  gfqAgree GFqField.Example.modulus GFqField.Example.modulus_pos_degree
    GFqField.Example.prime_five GFqField.Example.modulus_irreducible 0 &&
  conwayAgree 2 1 64 && conwayAgree 2 4 64 && conwayAgree 3 2 64 && conwayAgree 7 3 0 &&
  conwayAgree 2 16 0 && conwayAgree 3 8 0 && conwayAgree 271 4 0 &&
  gf2nAgree 1 1 64 && gf2nAgree 3 0b011 64 && gf2nAgree 8 0x1B 0 && gf2nAgree 16 0x2D 0 &&
  gf2nAgree 63 0b11 0 &&
  -- Moduli `x^n + low` with `n ≤ 32` and `deg low < n / 2`, the folded
  -- reduction of `ffi/field_codes.c`: every code pair of `GF(2^6)` and
  -- `GF(2^7)`, and samples at the edge `n = 32`.
  gf2nAgree 6 0b11 64 && gf2nAgree 7 0b11 128 && gf2nAgree 31 0b1001 0 &&
  gf2nAgree 32 0x8D 0

#guard fieldCodes

-- Digitwise sums: the native fast range (including `p = 2`), its edges
-- (`p^k` at `2^32`, `p` at `2^31`) and the portable fallbacks agree with
-- `digitAddPortable`, also on out-of-range and non-scalar codes.
def digitAgree (p k all : Nat) : Bool :=
  let cs := codes (p ^ k) all
  cs.all fun a => cs.all fun b => digitAdd p k a b == digitAddPortable p k a b

def digitCodes : Bool :=
  digitAgree 2 1 64 && digitAgree 2 16 0 && digitAgree 2 31 0 && digitAgree 2 32 0 &&
  digitAgree 2 33 0 && digitAgree 3 2 64 && digitAgree 5 4 0 && digitAgree 7 3 0 &&
  digitAgree 271 4 0 && digitAgree 65521 2 0 && digitAgree 65537 2 0 &&
  digitAgree 2147483647 1 0 && digitAgree 2147483659 1 0 && digitAgree 3 0 8 &&
  digitAgree 0 3 8 && digitAgree 1 3 8 && digitAgree (2 ^ 64 + 13) 1 0

#guard digitCodes

-- On field codes the digitwise sum is the field sum.
def digitField : Bool :=
  let f := GFqField.Example.modulus
  let hf := GFqField.Example.modulus_pos_degree
  let hp := GFqField.Example.prime_five
  let hirr := GFqField.Example.modulus_irreducible
  ((List.range 625).all fun a => (List.range 625).all fun b =>
    digitAdd 5 4 a b == Adapter.gfqAddPortable f hf hp hirr a b) &&
  (if hr : GF2Poly.rabinTest (GF2Poly.ofUInt64Monic 0x1B 8) = true then
    let hirr := GF2Poly.rabinTest_imp_irreducible _ hr
    (List.range 256).all fun a => (List.range 256).all fun b =>
      digitAdd 2 8 a b == Adapter.gf2nAddPortable 8 0x1B (by decide) (by decide) hirr a b
  else false)

#guard digitField

-- Validated tables: built for fields of at most `Table.limit` elements, and
-- their arithmetic agrees with the code arithmetic they were built from.
def tableAgree (C : Coefficients) (all : Nat) : Bool :=
  match Coefficients.Table.of? C with
  | none => false
  | some T =>
    let cs := (codes C.size all).filter (· < C.size)
    cs.all fun a => T.1.neg a == C.neg a && (a == 0 || C.mul a (T.1.inv a) == 1) &&
      cs.all fun b => T.1.add a b == C.add a b && T.1.mul a b == C.mul a b

def base (n : Nat) (irr : UInt64) : Coefficients :=
  if hn : 0 < n then
    if hn64 : n < 64 then
      if hr : GF2Poly.rabinTest (GF2Poly.ofUInt64Monic irr n) = true then
        let hirr := GF2Poly.rabinTest_imp_irreducible _ hr
        .ops (2 ^ n) (Adapter.gf2nAddPortable n irr hn hn64 hirr)
          (Adapter.gf2nMulPortable n irr hn hn64 hirr) (Adapter.gf2nNegPortable n irr hn hn64 hirr)
      else .ops 0 (fun _ _ => 0) (fun _ _ => 0) id
    else .ops 0 (fun _ _ => 0) (fun _ _ => 0) id
  else .ops 0 (fun _ _ => 0) (fun _ _ => 0) id

def gf625Base : Coefficients :=
  let f := GFqField.Example.modulus
  let hf := GFqField.Example.modulus_pos_degree
  let hp := GFqField.Example.prime_five
  let hirr := GFqField.Example.modulus_irreducible
  .ops 625 (Adapter.gfqAddPortable f hf hp hirr) (Adapter.gfqMulPortable f hf hp hirr)
    (Adapter.gfqNegPortable f hf hp hirr)

#guard tableAgree gf625Base 0
#guard tableAgree (base 1 1) 64
#guard tableAgree (base 3 0b011) 64
#guard tableAgree (base 8 0x1B) 0
#guard tableAgree (base 12 0b1001) 0
#guard (Adapter.binary? 12 0b1001).isSome && (Adapter.binary? 13 0b11011).isSome
#guard (Coefficients.Table.of? (base 13 0b11011) Coefficients.Table.binaryLimit).isNone
#guard (Coefficients.Table.of? (base 16 0x2D) Coefficients.Table.binaryLimit).isNone
#guard (Coefficients.Table.of? (base 17 0b1001)).isNone
-- Quotient fields are tabulated up to `Table.limit`; packed binary fields
-- above `Table.binaryLimit` keep the carry-less kernel.
#guard match (conway 3 8).kernel with
  | some (.table T false) => T.size == 6561
  | _ => false
#guard match (binary 13 0b11011).kernel with
  | some (.binary 13 _) => true
  | _ => false
#guard [(33, 0x2001), (40, 0x39), (63, 0b11)].all fun (n, irr) =>
  match (Adapter.binary? n irr).bind (·.kernel) with
  | some (.binary m _) => m == n
  | _ => false
-- A table is only trusted after validation: a non-generator fails it.
#guard !Coefficients.Table.valid (base 8 0x1B) 1 (Coefficients.Table.build (base 8 0x1B) 1)
#guard !Coefficients.Table.valid gf625Base 625 (Coefficients.Table.build gf625Base 625)
#guard fields.all fun (_, F) => F.size > Coefficients.Table.binaryLimit ||
  (List.range F.size).all fun c => c == 0 || F.coefficients.mul c (F.inv c) == 1

def pair : Array Certificate.Polynomial := #[
  [([2, 0], 1), ([0, 1], 4)], [([1, 1], 1), ([0, 0], 4)]]

def twisted (F : Adapter) : Array Certificate.Polynomial :=
  ((systems.find? (·.name == "twisted")).map fun s => (s.generators.map (realize F)).toArray).getD #[]

def basis? (F : Adapter) (n : Nat) (order : TermOrder) (g : Array Certificate.Polynomial) :
    Option (F.Basis n order g) :=
  match F.basisWith n order {} g with
  | .success b _ => some b
  | _ => none

def polynomials (F : Adapter) (n : Nat) (order : TermOrder) (g : Array Certificate.Polynomial) :
    Option (Array Certificate.Polynomial) :=
  (basis? F n order g).map (·.polynomials)

-- `[x² - y, x*y - 1]` is not itself a basis: `y² - x` is added.
#guard polynomials A 2 .grevlex pair =
  some #[[([2, 0], 1), ([0, 1], 4)], [([1, 1], 1), ([0, 0], 4)], [([1, 0], 4), ([0, 2], 1)]]
#guard (match A.computeWith 2 .grevlex {} pair with
  | .ok candidate => some candidate == polynomials A 2 .grevlex pair | .error _ => false)
#guard (match A.certifyWith 2 .grevlex {} pair pair with | .rejected _ => true | _ => false)
#guard (match A.certifyWith 2 .grevlex {} pair ((polynomials A 2 .grevlex pair).getD #[]) with
  | .success .. => true | _ => false)

-- Every fixture case is certified over every field and order.
#guard fields.all fun (_, F) => orders.all fun (_, order) => systems.all fun s =>
  (basis? F s.variables order (s.generators.map (realize F)).toArray).isSome

-- The unit ideal, the zero ideal and duplicate generators.
#guard polynomials B 1 .lex #[[([1], 2), ([0], 1)], [([1], 1)]] = some #[[([0], 1)]]
#guard polynomials B 2 .lex #[] = some #[]
#guard polynomials B 2 .lex #[[], []] = some #[]
#guard polynomials B 2 .lex #[[([1, 0], 3)], [([1, 0], 3)], []] = some #[[([1, 0], 1)]]

-- Codes outside the field and noncanonical inputs are invalid.
#guard (match A.basisWith 2 .grevlex {} #[[([1, 0], 625)]] with | .invalid 0 => true | _ => false)
#guard (match B.basisWith 2 .grevlex {} #[[], [([1, 0], 256)]] with | .invalid 1 => true | _ => false)
#guard (match B.basisWith 2 .grevlex {} #[[([1, 0], 0)]] with | .invalid 0 => true | _ => false)
#guard (match B.basisWith 2 .grevlex {} #[[([1], 1)]] with | .invalid 0 => true | _ => false)

-- Work exhaustion is reported separately.
#guard (match A.basisWith 2 .grevlex { work := 20 } pair with | .exhausted _ => true | _ => false)

-- Replay of a reduction merges the terms already moved to the remainder as
-- well, and the work allowance covers it: dividing `x^m + ⋯ + x + y^m` by
-- `y + 1` in lex order cancels `y^m, …, y` one by one past the `m` terms in
-- `x`, so the charge grows quadratically in `m`.
def staircase (m : Nat) : Array Certificate.Polynomial :=
  #[[([0, 1], 1), ([0, 0], 1)],
    ((List.range m).reverse.map fun i => ([i + 1, 0], 1)) ++ [([0, m], 1)]]
#guard (match B.basisWith 2 .lex {} (staircase 64) with
  | .success _ work => work ≥ 3 * 64 * 64 | _ => false)

-- Independent replay rejects each corrupted obligation.
structure Certified where
  polynomials : Array Certificate.Polynomial
  certificate : Certificate.Basis
  deriving Inhabited

def certified : Certified :=
  ((basis? B 2 .grevlex (twisted B)).map fun b => ⟨b.polynomials, b.certificate⟩).get!
def setting := B.setting 2 .grevlex
#guard certified.polynomials.size > 0
#guard setting.checkBasis (twisted B) certified.polynomials certified.certificate
#guard certified.certificate.pairs.any fun | .reduce _ _ (_ :: _) => true | _ => false
-- A missing S-pair justification.
#guard !setting.checkBasis (twisted B) certified.polynomials
  { certified.certificate with pairs := certified.certificate.pairs.dropLast }
-- Zeroed quotient rows no longer represent their S-polynomials.
#guard !setting.checkBasis (twisted B) certified.polynomials
  { certified.certificate with pairs := certified.certificate.pairs.map fun
      | .reduce i j qs => .reduce i j (qs.map fun e => (e.1, []))
      | pair => pair }
-- A chain entry cannot cite the pair it justifies.
#guard !setting.checkBasis (twisted B) certified.polynomials
  { certified.certificate with pairs := certified.certificate.pairs.map fun
      | .reduce i j _ => .chain i j i
      | pair => pair }
-- Out-of-range quotient and chain indices.
#guard !setting.checkBasis (twisted B) certified.polynomials
  { certified.certificate with pairs := certified.certificate.pairs.map fun
      | .reduce i j qs => .reduce i j (qs.map fun e => (e.1 + certified.polynomials.size, e.2))
      | pair => pair }
-- Three monomials with one common LCM `xyz`: the last pair visited is
-- justified by the chain criterion through the other two.
def monomials : Array Certificate.Polynomial :=
  #[[([1, 0, 1], B.coefficients.mul 2 2)], [([0, 1, 1], 1)], [([1, 1, 0], 2)]]
def chained : Certified :=
  ((basis? B 3 .grevlex monomials).map fun b => ⟨b.polynomials, b.certificate⟩).get!
def chainSetting := B.setting 3 .grevlex
#guard chained.polynomials = #[[([1, 1, 0], 1)], [([1, 0, 1], 1)], [([0, 1, 1], 1)]]
#guard chained.certificate.pairs.any fun | .chain .. => true | _ => false
#guard chainSetting.checkBasis monomials chained.polynomials chained.certificate
#guard !chainSetting.checkBasis monomials chained.polynomials
  { chained.certificate with pairs := chained.certificate.pairs.map fun
      | .chain i j _ => .chain i j chained.polynomials.size
      | pair => pair }
-- A chain entry needs both of its pairs to be justified earlier.
#guard !chainSetting.checkBasis monomials chained.polynomials
  { chained.certificate with pairs := chained.certificate.pairs.reverse }
#guard !setting.checkBasis (twisted B) certified.polynomials
  { certified.certificate with forward := ⟨certified.certificate.forward.nodes, #[]⟩ }
#guard !setting.checkBasis (twisted B) certified.polynomials
  { certified.certificate with backward := ⟨[], certified.certificate.backward.roots⟩ }
#guard !setting.checkBasis (twisted B) (certified.polynomials.push [([0, 0], 1)]) certified.certificate
#guard !setting.checkBasis #[[([1, 0], 1)]] certified.polynomials certified.certificate
-- Equal-cardinality presentations are not interchangeable.
#guard !((binary 8 0x1D).setting 2 .grevlex).checkBasis (twisted B) certified.polynomials
  certified.certificate
#guard !((Adapter.prime ⟨2, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩).setting 2
  .grevlex).checkBasis (twisted B) certified.polynomials certified.certificate

-- The SPEC's missing-S-pair example over `GF(5^4)`: `S(x² - y, xy - 1) = x - y²`
-- is the combination `y·(x² - y) - x·(xy - 1)` of the generators, but those
-- products reach the pair LCM `x²y`, so the row is not a bounded representation.
-- After adding `y² - x` the S-polynomial has the bounded row `-(y² - x)`.
def closed : Array Certificate.Polynomial := pair.push [([1, 0], 4), ([0, 2], 1)]
def pairCheck (basis : Array Certificate.Polynomial) (entry : Certificate.Pair) : Bool :=
  (Certificate.checkPair A.coefficients 2 .grevlex basis
    (basis.map (Certificate.leading .grevlex)) 0
    entry).isSome
#guard !pairCheck pair (.reduce 0 1 [(0, [([0, 1], 1)]), (1, [([1, 0], 4)])])
#guard !pairCheck closed (.reduce 0 1 [(0, [([0, 1], 1)]), (1, [([1, 0], 4)])])
#guard pairCheck closed (.reduce 0 1 [(2, [([0, 0], 4)])])
#guard !pairCheck closed (.reduce 0 1 [(2, [([0, 0], 1)])])
#guard !Certificate.checkPairs A.coefficients 2 .grevlex pair []
#guard (polynomials A 2 .grevlex pair).all fun b =>
  b.size == 3 && b.all fun g => closed.contains g

-- Division and membership use the same independent checkers.
def withBasis (f : A.Basis 2 .grevlex pair → Bool) : Bool :=
  match basis? A 2 .grevlex pair with
  | some b => f b
  | none => false

#guard withBasis fun b => match A.divideWith 2 .grevlex {} b [([1, 0], 1)] with
  | .ok d => d.value.remainder == [([1, 0], 1)] | .error _ => false
#guard withBasis fun b => match A.divideWith 2 .grevlex {} b [([1, 0], 1), ([0, 2], 4)] with
  | .ok d => d.value.remainder.isEmpty | .error _ => false
#guard withBasis fun b => match A.normalFormWith 2 .grevlex {} b [([1, 0], 4), ([0, 2], 1)] with
  | .ok d => d.value.remainder.isEmpty | .error _ => false
#guard withBasis fun b => match A.normalFormWith 2 .grevlex {} b [([1, 0], 1)] with
  | .ok d => d.value.remainder == [([1, 0], 1)] | .error _ => false
#guard withBasis fun b => match A.memberWith 2 .grevlex {} b [([1, 0], 4), ([0, 2], 1)] with
  | .ok (.member ..) => true | _ => false
#guard withBasis fun b => match A.memberWith 2 .grevlex {} b [([1, 0], 5)] with
  | .ok (.nonmember ..) => true | _ => false
#guard withBasis fun b => match A.memberWith 2 .grevlex {} b [([1, 0], 625)] with
  | .error (.invalid 0) => true | _ => false
#guard withBasis fun b => !Certificate.checkDivision A.coefficients 2 .grevlex b.polynomials
  [([1, 0], 1)] ⟨#[[], [], []], []⟩


-- Native digit-code replay (`combinationDigitsAttempt`,
-- `containmentDigitsAttempt`) agrees with its Lean model on random canonical
-- inputs with true and false identities, on malformed inputs (unsorted, zero,
-- out-of-field and wrong-length terms, invalid references, scaling codes at
-- the field size, wrong root counts), on products leaving the packed exponent
-- range and on the fallback range (products outside the field or above the
-- scalar range, exponents at `2^32`, fields at `2^32` elements, `p < 2`). Each
-- corpus reaches all three answers.
namespace Replay

open Certificate

def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
def pick (s m : Nat) : Nat := s / 65536 % m

def lexGt : List Nat → List Nat → Bool
  | a :: as, b :: bs => a > b || (a == b && lexGt as bs)
  | _, _ => false

/-- Descending, duplicate-free order of the generated terms. -/
def canon (ts : List (List Nat × Nat)) : Certificate.Polynomial :=
  let sorted := ts.mergeSort fun a b => !lexGt b.1 a.1
  sorted.foldr (fun t acc => match acc with
    | u :: _ => if t.1 == u.1 then acc else t :: acc
    | [] => [t]) []

def exps (n : Nat) : Nat → Nat → List Nat × Nat
  | 0, s => ([], s)
  | i + 1, s => let (e, s') := exps n i (next s); (pick s 4 :: e, s')

def terms (q n : Nat) : Nat → Nat → List (List Nat × Nat) × Nat
  | 0, s => ([], s)
  | i + 1, s =>
    let (e, s) := exps n n s
    let c := 1 + pick s (q - 1)
    let (rest, s) := terms q n i (next s)
    ((e, c) :: rest, s)

/-- A canonical polynomial, or with probability `1/8` a malformed one. -/
def poly (q n s : Nat) : Certificate.Polynomial × Nat :=
  let (ts, s') := terms q n (pick s 6) (next s)
  let f := canon ts
  let s'' := next s'
  match pick s' 32 with
  | 0 => (f.reverse, s'')
  | 1 => (f.map fun t => (t.1, 0), s'')
  | 2 => (f.map fun t => (t.1, q), s'')
  | 3 => (f.map fun t => (0 :: t.1, t.2), s'')
  | _ => (f, s'')

def polys (q n : Nat) : Nat → Nat → List Certificate.Polynomial × Nat
  | 0, s => ([], s)
  | i + 1, s => let (f, s) := poly q n s; let (fs, s) := polys q n i s; (f :: fs, s)

/-- Digit codes below `p^k` with the product `mul`, or with the products and
negations of `table` when it is given (the table providers). -/
structure Field where
  p : Nat
  k : Nat
  mul : Nat → Nat → Nat
  table : Option Coefficients.Table := none

def C (F : Field) : Coefficients :=
  match F.table with
  | some T => .logs F.p F.k T
  | none => .digits F.p F.k F.mul id

/-- The tables an adapter's certificates carry. -/
def tablesOf (F : Adapter) : Coefficients.Table :=
  match F.coefficients with
  | .logs _ _ T => T
  | _ => default

#guard (match A.coefficients with | .logs 5 4 _ => true | _ => false)
#guard (match B.coefficients with | .logs 2 8 _ => true | _ => false)
#guard (match (binary 16 0x2D).coefficients with | .digits 2 16 .. => true | _ => false)

/-- Table digit codes, read through the table products. -/
def tabled (p k : Nat) (T : Coefficients.Table) : Field := ⟨p, k, T.mul, some T⟩

/-- The validated tables of `A` and `B`, and malformed tables that exercise
every default of `Table.mul` and `Table.neg`: exponential entries at the field
size and above the scalar range, short exponential and logarithm arrays,
logarithms and `negOne` past the exponential table or above the scalar range,
and empty tables. -/
def tableFields : List Field :=
  let TA := tablesOf A
  let TB := tablesOf B
  [tabled 5 4 TA, tabled 2 8 TB,
   tabled 5 4 { TA with exp := TA.exp.set! 3 625 },
   tabled 5 4 { TA with exp := (TA.exp.set! 5 (2 ^ 70)).set! 900 (2 ^ 64) },
   tabled 5 4 { TA with exp := TA.exp.extract 0 600 },
   tabled 5 4 { TA with log := TA.log.extract 0 300 },
   tabled 5 4 { TA with exp := TA.exp.mapIdx (fun i c => if i % 3 == 0 then 625 + i else c) },
   tabled 5 4 { TA with log := TA.log.extract 0 40 },
   tabled 5 4 { TA with log := (TA.log.set! 7 (2 ^ 64)).set! 9 5000, negOne := 2 ^ 65 },
   tabled 2 8 { TB with negOne := 600, log := TB.log.set! 3 509 },
   tabled 2 8 { TB with exp := TB.exp.map (fun c => if c == 7 then 0 else c) },
   tabled 5 2 ⟨0, #[], #[], #[], 0⟩,
   tabled 3 2 ⟨9, #[1, 2, 7, 8], #[0, 0, 1, 2, 3, 0, 1, 2, 3, 3], #[], 1⟩]

/-- Table, packed, skew and partial products, boundary sizes and `p < 2`, with
closures and with tables. -/
def fields : List Field :=
  [⟨5, 4, A.coefficients.mul, none⟩, ⟨2, 8, B.coefficients.mul, none⟩,
   ⟨3, 2, fun a b => (3 * a + b + a * b) % 9, none⟩,
   ⟨5, 2, fun a b => if a == 7 && b == 3 then 25 else a * b % 25, none⟩,
   ⟨5, 2, fun a b => if a == 2 then 2 ^ 70 else a * b % 25, none⟩,
   ⟨65521, 2, fun a b => a * b % (65521 * 65521), none⟩,
   ⟨65537, 2, fun a b => a * b % (65537 * 65537), none⟩,
   ⟨1, 3, fun _ _ => 0, none⟩] ++ tableFields

/-- The native and model answers of the combination provider for `F`. -/
def combinationRun (F : Field) (n : Nat) (basis : Array Certificate.Polynomial)
    (quotients : List (Nat × Certificate.Polynomial)) (target : Certificate.Polynomial) :
    Option Bool × Option Bool :=
  match F.table with
  | some T => (combinationLogsAttempt F.p F.k T n basis quotients target,
    combinationLogsAttemptPortable F.p F.k T n basis quotients target)
  | none => (combinationDigitsAttempt F.p F.k F.mul id n basis quotients target,
    combinationDigitsAttemptPortable F.p F.k F.mul id n basis quotients target)

/-- The native and model answers of the containment provider for `F`. -/
def containmentRun (F : Field) (n : Nat) (generators targets : Array Certificate.Polynomial)
    (certificate : Containment) : Option Bool × Option Bool :=
  match F.table with
  | some T => (containmentLogsAttempt F.p F.k T n generators targets certificate,
    containmentLogsAttemptPortable F.p F.k T n generators targets certificate)
  | none => (containmentDigitsAttempt F.p F.k F.mul id n generators targets certificate,
    containmentDigitsAttemptPortable F.p F.k F.mul id n generators targets certificate)

def combinationCase (F : Field) (s : Nat) : Option Bool × Option Bool × Nat :=
  let q := F.p ^ F.k
  let n := 2
  let (basis, s) := polys q n 4 s
  let basis := basis.toArray
  let (count, s) := (pick s 4, next s)
  let rec entries : Nat → Nat → List (Nat × Certificate.Polynomial) × Nat
    | 0, s => ([], s)
    | i + 1, s =>
      let (f, s) := poly q n s
      let (rest, s') := entries i (next s)
      ((pick s 5, f) :: rest, s')
  let (quotients, s) := entries count s
  let truth := match sparseProducts (C F) basis quotients with
    | some rows => sum (C F) rows
    | none => []
  let (other, s) := poly q n s
  let target := match pick s 3 with
    | 0 => other
    | 1 => truth.drop 1
    | _ => truth
  let s := next s
  let (native, model) := combinationRun F n basis quotients target
  (native, model, s)

def nodes (q n : Nat) : Nat → Nat → Nat → List Node × Nat
  | 0, _, s => ([], s)
  | i + 1, j, s =>
    -- Mostly earlier nodes; sometimes the current or a later one.
    let bound := if pick s 8 == 0 then j + 2 else max j 1
    let s := next s
    let r := pick s bound
    let s := next s
    let r' := pick s bound
    let s := next s
    let (node, s) := match pick s 9 with
      | 0 => (Node.zero, next s)
      | 1 | 2 => (.generator (pick s 4), next s)
      | 3 | 4 => (.add r r', next s)
      | 5 => (.scale (pick s (q + 1)) r, next s)
      | _ => let (f, s) := poly q n (next s); (.multiply f r, s)
    let (rest, s) := nodes q n i (j + 1) s
    (node :: rest, s)

def containmentCase (F : Field) (s : Nat) : Option Bool × Option Bool × Nat :=
  let q := F.p ^ F.k
  let n := 2
  let (generators, s) := polys q n 3 s
  let generators := generators.toArray
  let (derivation, s) := nodes q n (1 + pick s 8) 0 (next s)
  let (roots, s) := (List.range (1 + pick s 3)).foldl (fun (rs, s) _ =>
    (rs.push (pick s (derivation.length + 1)), next s)) ((#[] : Array Nat), next s)
  let (other, s) := polys q n roots.size s
  let targets := match replay (C F) n generators derivation #[], pick s 4 with
    | some values, 0 | some values, 1 | some values, 2 =>
      roots.map fun r => values[r]?.getD []
    | _, _ => other.toArray
  let roots := if pick s 16 == 0 then roots.push 0 else roots
  let s := next s
  let certificate : Containment := ⟨derivation, roots⟩
  let (native, model) := containmentRun F n generators targets certificate
  (native, model, s)

/-- Run `cases` cases per field; the counts of `some true`, `some false` and
`none` answers, or `none` at the first disagreement. -/
def corpus (run : Field → Nat → Option Bool × Option Bool × Nat) (cases : Nat) :
    Option (Nat × Nat × Nat) :=
  fields.foldl (fun acc F => acc.bind fun counts =>
    ((List.range cases).foldl (fun (acc : Option (Nat × Nat × Nat) × Nat) _ =>
      match acc with
      | (none, s) => (none, s)
      | (some (t, f, u), s) =>
        let (native, model, s) := run F s
        if native != model then (none, s) else
        match native with
        | some true => (some (t + 1, f, u), s)
        | some false => (some (t, f + 1, u), s)
        | none => (some (t, f, u + 1), s)) (some counts, F.p * 7919 + F.k)).1) (some (0, 0, 0))

def covered : Option (Nat × Nat × Nat) → Bool
  | some (t, f, u) => t > 0 && f > 0 && u > 0
  | none => false

/-- Static range edges: exponents at `2^32` and fields at `2^32` elements. -/
def edges : Bool :=
  let F : Field := ⟨5, 4, A.coefficients.mul, none⟩
  let big : Certificate.Polynomial := [([4294967296, 0], 1)]
  let ok : Certificate.Polynomial := [([4294967295, 0], 1)]
  containmentDigitsAttempt 5 4 F.mul id 2 #[big] #[big] ⟨[.generator 0], #[0]⟩ == none &&
  containmentDigitsAttempt 5 4 F.mul id 2 #[ok] #[ok] ⟨[.generator 0], #[0]⟩ == some true &&
  containmentDigitsAttempt 5 4 F.mul id 2 #[ok] #[ok]
    ⟨[.generator 0, .multiply big 0], #[0]⟩ == none &&
  -- A product whose exponent reaches `2^31` from inputs below it.
  let edge : Certificate.Polynomial := [([2147483647, 0], 1)]
  let past : Certificate.Polynomial := [([2147483648, 0], 1)]
  let grown : Containment := ⟨[.generator 0, .multiply [([1, 0], 1)] 0], #[1]⟩
  containmentDigitsAttempt 5 4 F.mul id 2 #[edge] #[past] grown == some true &&
  containmentDigitsAttempt 5 4 F.mul id 2 #[edge] #[edge] grown == some false &&
  containmentDigitsAttempt 2 32 (fun a b => a * b) id 2 #[] #[] ⟨[], #[]⟩ == none &&
  containmentDigitsAttempt 2 31 (fun a b => a * b) id 2 #[] #[] ⟨[], #[]⟩ == some true &&
  combinationDigitsAttempt 2 32 (fun a b => a * b) id 2 #[] [] [] == none &&
  combinationDigitsAttempt 2 31 (fun a b => a * b) id 2 #[] [] [] == some true

/-- Products a used pair maps outside the field, or above the scalar range,
are unsupported; so are fields with `p ≥ 2^32`, also when `k = 0`. -/
def products : Bool :=
  let mulq (bad : Nat) : Nat → Nat → Nat := fun a b => if a == 3 then bad else a * b % 25
  let one : Certificate.Polynomial := [([0, 0], 1)]
  let three : Certificate.Polynomial := [([0, 0], 3)]
  let comb (mul : Nat → Nat → Nat) :=
    let native := combinationDigitsAttempt 5 2 mul id 2 #[one] [(0, three)] three
    if native == combinationDigitsAttemptPortable 5 2 mul id 2 #[one] [(0, three)] three
    then native else some false
  let cont (mul : Nat → Nat → Nat) (node : Node) :=
    let c : Containment := ⟨[.generator 0, node], #[1]⟩
    let native := containmentDigitsAttempt 5 2 mul id 2 #[one] #[three] c
    if native == containmentDigitsAttemptPortable 5 2 mul id 2 #[one] #[three] c
    then native else some false
  comb (mulq 3) == some true && comb (mulq 25) == none && comb (mulq (2 ^ 70)) == none &&
  cont (mulq 3) (.scale 3 0) == some true && cont (mulq 25) (.scale 3 0) == none &&
  cont (mulq (2 ^ 70)) (.scale 3 0) == none &&
  cont (mulq 3) (.multiply three 0) == some true &&
  cont (mulq 25) (.multiply three 0) == none &&
  cont (mulq (2 ^ 70)) (.multiply three 0) == none &&
  combinationDigitsAttempt (2 ^ 64) 0 (fun a b => a * b) id 2 #[] [] [] == none &&
  combinationDigitsAttemptPortable (2 ^ 64) 0 (fun a b => a * b) id 2 #[] [] [] == none &&
  containmentDigitsAttempt (2 ^ 64) 0 (fun a b => a * b) id 2 #[] #[] ⟨[], #[]⟩ == none &&
  containmentDigitsAttemptPortable (2 ^ 64) 0 (fun a b => a * b) id 2 #[] #[] ⟨[], #[]⟩ == none &&
  combinationDigitsAttempt 2 0 (fun a b => a * b) id 2 #[] [] [] == some true &&
  containmentDigitsAttempt 2 0 (fun a b => a * b) id 2 #[] #[] ⟨[], #[]⟩ == some true

/-- Table products outside the field are unsupported, as closure products
are: `mul 3 3 = exp[2 log 3]` is set to the field size, then above the scalar
range; and tables past `Table.fits` are declined. -/
def tableProducts : Bool :=
  let TA := tablesOf A
  let three : Certificate.Polynomial := [([0, 0], 3)]
  let nine : Certificate.Polynomial := [([0, 0], TA.mul 3 3)]
  let bad (v : Nat) : Coefficients.Table := { TA with exp := TA.exp.set! (2 * TA.log[3]!) v }
  let comb (T : Coefficients.Table) :=
    let native := combinationLogsAttempt 5 4 T 2 #[three] [(0, three)] nine
    if native == combinationLogsAttemptPortable 5 4 T 2 #[three] [(0, three)] nine
    then native else some false
  let cont (T : Coefficients.Table) (node : Node) :=
    let c : Containment := ⟨[.generator 0, node], #[1]⟩
    let native := containmentLogsAttempt 5 4 T 2 #[three] #[nine] c
    if native == containmentLogsAttemptPortable 5 4 T 2 #[three] #[nine] c
    then native else some false
  comb TA == some true && comb (bad 625) == none && comb (bad (2 ^ 70)) == none &&
  cont TA (.scale 3 0) == some true && cont TA (.multiply three 0) == some true &&
  cont (bad 625) (.scale 3 0) == none && cont (bad (2 ^ 70)) (.multiply three 0) == none &&
  -- `T.mul 3 3 = 0` when the doubled logarithm leaves the exponential table.
  comb { TA with exp := TA.exp.extract 0 (2 * TA.log[3]!) } == some false

def native : Bool :=
  covered (corpus combinationCase 60) && covered (corpus containmentCase 60) && edges && products &&
    tableProducts

#guard native

end Replay

-- Native S-pair replay (`pairsDigitsAttempt`) agrees with its Lean model on
-- the certified pair lists of every fixture system, field and order, on their
-- corruptions (dropped, reordered and permuted entries, changed and
-- out-of-field codes, invalid indices, self-citing chains, nonmonic and
-- noncanonical members, exponents at `2^31`), on block orders and on random
-- lists over the closures of `Replay.fields`. Each corpus reaches all three
-- answers.
namespace Pairs

open Certificate
open Replay (next pick poly polys)

/-- The model's answer computed without native providers: its quotient rows
are checked over `.ops` code arithmetic, so the reference shares no product
lookup with the replay it checks. -/
def reference (p k : Nat) (mul : Nat → Nat → Nat) (neg : Nat → Nat) (fits : Bool) (n : Nat)
    (order : TermOrder) (basis : Array Certificate.Polynomial) (pairs : List Pair) :
    Option Bool :=
  if fits && pairsDigitsFits p k n order basis pairs &&
      pairsDigitsClosed (p ^ k) mul neg basis pairs then
    some (checkPairs (.ops (p ^ k) (digitAddPortable p k) mul neg) n order basis pairs)
  else none

/-- The native answer, or `none` at a disagreement with the model or the
reference. -/
def agree (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Certificate.Polynomial)
    (pairs : List Pair) : Option (Option Bool) :=
  match C with
  | .digits p k mul neg =>
    let native := pairsDigitsAttempt p k mul neg n order basis pairs
    if native == pairsDigitsAttemptPortable p k mul neg n order basis pairs &&
        native == reference p k mul neg true n order basis pairs then some native
    else none
  | .logs p k T =>
    let native := pairsLogsAttempt p k T n order basis pairs
    if native == pairsLogsAttemptPortable p k T n order basis pairs &&
        native == reference p k T.mul T.neg T.fits n order basis pairs then some native
    else none
  | _ => some none

def mapQuotients (f : Nat × Certificate.Polynomial → Nat × Certificate.Polynomial) : List Pair → List Pair :=
  List.map fun
    | .reduce i j qs => .reduce i j (qs.map f)
    | pair => pair

/-- A certified pair list and its corruptions. -/
def variants (q : Nat) (basis : Array Certificate.Polynomial) (pairs : List Pair) :
    List (Array Certificate.Polynomial × List Pair) :=
  let scaled := basis.modify 0 fun f => f.map fun t => (t.1, if t.2 == 1 then 2 else t.2)
  let unsorted := basis.modify 0 List.reverse
  let wide := basis.modify 0 fun f => f.map fun t => (t.1.map (· + 2147483648), t.2)
  [(basis, pairs), (basis, pairs.dropLast), (basis, pairs.reverse), (basis, pairs.drop 1),
   (basis, mapQuotients (fun e => (e.1, e.2.map fun t => (t.1, (t.2 + 1) % q))) pairs),
   (basis, mapQuotients (fun e => (e.1, e.2.map fun t => (t.1, q))) pairs),
   (basis, mapQuotients (fun e => (e.1 + basis.size, e.2)) pairs),
   (basis, mapQuotients (fun e => (e.1, e.2.drop 1)) pairs),
   (basis, mapQuotients (fun e => (e.1, e.2.map fun t => (t.1.map (· + 2147483648), t.2))) pairs),
   (basis, pairs.map fun | .reduce i j qs => .reduce i j qs.reverse | pair => pair),
   (basis, pairs.map fun | .reduce i j _ => .chain i j i | pair => pair),
   (basis, pairs.map fun | .chain i j _ => .chain i j basis.size | pair => pair),
   (basis, pairs.map fun | .reduce i j qs => .reduce j i qs | pair => pair),
   (scaled, pairs), (unsorted, pairs), (wide, pairs), (basis.push [], pairs)]

/-- Every certified fixture basis and its variants, also under a block order. -/
def certified : Option (Nat × Nat × Nat) :=
  fields.foldl (fun acc (_, F) => orders.foldl (fun acc (_, order) => systems.foldl
    (fun acc system => acc.bind fun (t, f, u) =>
      match basis? F system.variables order (system.generators.map (realize F)).toArray with
      | none => none
      | some b =>
        let block : TermOrder := .block [(.grevlex, 1)] .grevlex
        let cases := (variants F.size b.polynomials b.certificate.pairs).map fun (g, ps) =>
            (order, g, ps)
        let cases := cases ++ [(block, b.polynomials, b.certificate.pairs)]
        cases.foldl (fun acc (order, g, ps) => acc.bind fun (t, f, u) =>
          match agree F.coefficients system.variables order g ps with
          | none => none
          | some (some true) => some (t + 1, f, u)
          | some (some false) => some (t, f + 1, u)
          | some none => some (t, f, u + 1)) (some (t, f, u))) acc) acc)
    (some (0, 0, 0))

/-- Random pair lists over random members, with the closures of `Replay.fields`
and a negation that is the identity or maps out of the field. -/
def randomCase (F : Replay.Field) (s : Nat) : Option Bool × Option Bool × Nat :=
  let q := F.p ^ F.k
  let n := 2
  let (basis, s) := polys q n (pick s 4) s
  let basis := basis.toArray.map fun f => match f with
    | t :: ts => if pick s 4 == 0 then f else (t.1, 1) :: ts
    | [] => f
  let s := next s
  let neg : Nat → Nat := if pick s 8 == 0 then fun _ => q else id
  let s := next s
  let rec entries : Nat → Nat → List Pair × Nat
    | 0, s => ([], s)
    | i + 1, s =>
      let (l, r) := (pick s 4, pick (next s) 4)
      let s := next (next s)
      let (pair, s) := if pick s 3 == 0 then (Pair.chain l r (pick (next s) 4), next (next s)) else
        let (f, s) := poly q n (next s)
        (.reduce l r [(pick s 5, f)], next s)
      let (rest, s) := entries i s
      (pair :: rest, s)
  let (pairs, s) := entries (pick s 4) (next s)
  let C : Coefficients := match F.table with
    | some T => .logs F.p F.k T
    | none => .digits F.p F.k F.mul neg
  match agree C n .grevlex basis pairs with
  | some answer => (answer, answer, s)
  | none => (some true, some false, s)

/-- Live rows past the provider's cap on accumulated bytes: `2100 * 2100`
products in one variable, alone, before an entry outside the closure, and with
products outside the closure of `bad` (where `mul 2 _ = 3`); and `130 * 130`
products in 4096 variables, alone and before an entry outside the closure.
Every row's identity fails. -/
def capped : Bool :=
  let big : Certificate.Polynomial := (List.range 2100).reverse.map fun e => ([e], 1)
  let basis := #[big, [([5000], 1)]]
  let row (c : Nat) : Pair := .reduce 0 1 [(0, big.map fun t => (t.1, c))]
  let bad : Nat → Nat → Nat := fun a b => if a == 2 then 3 else a * b % 3
  pairsDigitsAttempt 2 1 (fun a b => a * b) id 1 .lex basis [row 1] == some false &&
  pairsDigitsAttempt 2 1 (fun a b => a * b) id 1 .lex basis
    [row 1, .reduce 0 1 [(0, [([0], 2)])]] == none &&
  pairsDigitsAttempt 3 1 bad id 1 .lex basis [row 2] == none &&
  pairsDigitsAttempt 3 1 bad id 1 .lex basis [row 1, row 2] == none &&
  pairsDigitsAttempt 3 1 bad id 1 .lex basis [row 1] == some false &&
  -- At 4096 variables a row of `130 * 130` records passes the cap on bytes.
  let x (v : Nat) (d : Nat := 1) : List Nat := (List.replicate 4096 0).set v d
  let linear (vs : List Nat) : Certificate.Polynomial := vs.map fun v => (x v, 1)
  let basis := #[[(x 0 1000, 1)], [(x 1 1000, 1)], linear (List.range' 3966 130)]
  let row : Pair := .reduce 0 1 [(2, linear (List.range' 2 130))]
  pairsDigitsAttempt 2 1 (fun a b => a * b) id 4096 .grlex basis [row] == some false &&
  pairsDigitsAttempt 2 1 (fun a b => a * b) id 4096 .grlex basis
    [row, .reduce 0 1 [(2, [(x 2, 2)])]] == none

/-- Range edges: `p^k = 2^32`, `p < 2`, more than 4096 variables, `2^24`
exponents in all terms. -/
def edges : Bool :=
  capped &&
  let wide (terms : Nat) : Certificate.Polynomial := List.replicate terms (List.replicate 4096 0, 1)
  pairsDigitsAttempt 2 1 (fun a b => a * b) id 4096 .lex #[wide 4096] [] == none &&
  pairsDigitsAttempt 2 1 (fun a b => a * b) id 4096 .lex #[wide 4095] [] == some false &&
  pairsDigitsAttempt 2 1 (fun a b => a * b) id 4096 .lex #[wide 1]
    [.reduce 0 0 [(0, wide 4095)]] == none &&
  pairsDigitsAttempt 2 32 (fun a b => a * b) id 2 .grevlex #[] [] == none &&
  pairsDigitsAttempt 2 31 (fun a b => a * b) id 2 .grevlex #[] [] == some true &&
  pairsDigitsAttempt 1 3 (fun a b => a * b) id 2 .grevlex #[] [] == none &&
  pairsDigitsAttempt 2 1 (fun a b => a * b) id 4097 .grevlex #[] [] == none &&
  pairsDigitsAttempt 2 1 (fun a b => a * b) id 4096 .lex #[] [] == some true

/-- Table lookups inside replay: over `F_25` with `T.mul 2 1 = 25` a constant
quotient `2` against the member `1` reads an exponential entry outside the
field, in one variable (packed exponents) and in 65 (exponent vectors); and a
replay in no variables over the `F_2` table. -/
def tables : Bool :=
  let x (n : Nat) : List Nat := (List.replicate n 0).set 0 1
  let lookup (v n : Nat) :=
    let basis : Array Certificate.Polynomial := #[[(x n, 1)], [(List.replicate n 0, 1)]]
    agree (.logs 5 2 ⟨25, #[1, v], #[0, 0, 1], #[], 0⟩) n .grevlex basis
      [.reduce 0 0 [(1, [(List.replicate n 0, 2)])]]
  let two : Coefficients.Table := ⟨2, #[1], #[0, 0], #[0], 0⟩
  -- With the entry `3` inside the field the same row is replayed and fails.
  lookup 25 1 == some none && lookup 25 65 == some none &&
    lookup 3 1 == some (some false) && lookup 3 65 == some (some false) &&
    agree (.logs 2 1 two) 0 .grevlex #[[([], 1)]] [.reduce 0 0 []] == some (some true)

def native : Bool :=
  Replay.covered certified && Replay.covered (Replay.corpus randomCase 60) && edges && tables

#guard native

end Pairs

namespace Matrix

open Extension
open Replay (next pick)

/-- `GF(2^32) = F₂[x]/(x^32 + x^7 + x^3 + x^2 + 1)`. -/
def wide := binary 32 0x8D

#guard (Adapter.binary? 32 0x8D).isSome

/-- The kernel arithmetic of an adapter is its producer arithmetic, on all
codes of small fields and on `64` spread codes otherwise. -/
def kernelAgree (F : Adapter) : Bool :=
  match F.kernel with
  | none => true
  | some K =>
    let q := F.fast.size
    let codes := if q ≤ 64 then List.range q else 0 :: (List.range 63).map fun i => (i * 2654435761 + 1) % q
    K.valid && K.size == q &&
      codes.all (fun a => codes.all fun b => K.mul a b == F.fast.mul a b && K.add a b == F.fast.add a b) &&
      codes.all (fun a => K.neg a == F.fast.neg a && (a == 0 || F.fast.mul a (K.inv a) == 1))

/-- Every test field with a kernel agrees, and the kernels are the expected
kinds: tables up to `Coefficients.Table.limit` codes, carry-less products
for `GF(2^16)` and `GF(2^32)`, none for `GF(2^63)`. -/
def kernels : Bool :=
  (fields.all fun (_, F) => kernelAgree F) && kernelAgree wide &&
  (match (binary 16 0x2D).kernel with | some (.binary 16 0x2D) => true | _ => false) &&
  (match wide.kernel with | some (Extension.Field.binary 32 0x8D) => true | _ => false) &&
  (match (binary 8 0x1B).kernel with | some (.table _ true) => true | _ => false) &&
  (match gf625.kernel with | some (.table _ false) => true | _ => false) &&
  (match (binary 63 0b11).kernel with | some (.binary 63 3) => true | _ => false)

#guard kernels

/-- Entries of a random row over the columns from `start` on, each kept with
probability `1/3`, with nonzero codes below `q`. -/
def entries (q : Nat) : Nat → Nat → Nat → Extension.Row → Extension.Row × Nat
  | 0, _, s, row => (row, s)
  | fuel + 1, col, s, row =>
    let row := if pick s 3 == 0 then
      ⟨row.columns.push col, row.coefficients.push (1 + pick (next s) (q - 1))⟩ else row
    entries q fuel (col + 1) (next (next s)) row

/-- A random matrix: up to `columns / 2` monic reducers with distinct leading
columns, and up to six targets. -/
def matrix (q columns s : Nat) : Array Extension.Row × Array Extension.Row × Nat := Id.run do
  let mut s := s
  let mut reducers : Array Extension.Row := #[]
  let mut used : List Nat := []
  for _ in [:pick s (columns / 2 + 1)] do
    s := next s
    let lead := pick s columns
    if used.contains lead then continue
    used := lead :: used
    let (tail, s') := entries q (columns - lead - 1) (lead + 1) (next s) {}
    s := s'
    reducers := reducers.push ⟨#[lead] ++ tail.columns, #[1] ++ tail.coefficients⟩
  let mut targets : Array Extension.Row := #[]
  for _ in [:pick (next s) 7] do
    s := next (next s)
    let start := pick s columns
    let (row, s') := entries q (columns - start) start (next s) {}
    s := s'
    targets := targets.push row
  return (reducers, targets, next s)

/-- With probability `1/4`, one malformation outside the native range. -/
def malform (q columns : Nat) (reducers targets : Array Extension.Row) (s : Nat) :
    Array Extension.Row × Array Extension.Row :=
  let fix (rows : Array Extension.Row) (f : Extension.Row → Extension.Row) := if rows.size == 0 then rows else rows.modify 0 f
  match pick s 32 with
  | 0 => (fix reducers fun r => { r with coefficients := r.coefficients.set! 0 (q - 1) }, targets)
  | 1 => (reducers ++ reducers.extract 0 1, targets)
  | 2 => (reducers, fix targets fun r => { r with columns := r.columns.push columns })
  | 3 => (reducers, fix targets fun r => { r with columns := r.columns.reverse })
  | 4 => (reducers, fix targets fun r => { r with coefficients := r.coefficients.map fun _ => 0 })
  | 5 => (reducers, fix targets fun r => { r with coefficients := r.coefficients.map fun _ => q })
  | 6 => (reducers.push {}, targets)
  | 7 => (reducers, targets.push ⟨#[0], #[]⟩)
  | _ => (reducers, targets)

/-- One case: the native and portable results, with a large allowance or one
of at most `40` units. -/
def eliminationCase (F : Extension.Field) (s : Nat) : Option Extension.Echelon × Option Extension.Echelon × Nat :=
  let columns := 1 + pick s 24
  let (reducers, targets, s) := matrix F.size columns (next s)
  let (reducers, targets) := malform F.size columns reducers targets s
  let s := next s
  let provenance := pick s 2 == 0
  let budget := if pick (next s) 4 == 0 then pick (next (next s)) 40 else 10 ^ 9
  let s := next (next (next s))
  let independent := pick s 3 == 0
  (Extension.Elimination.attempt F columns reducers targets provenance budget independent,
   Extension.Elimination.attemptPortable F columns reducers targets provenance budget independent,
   next s)

/-- Native kernels under test: tables in odd and even characteristic, one of a
quotient field above `Table.binaryLimit` elements,
binary tables and carry-less `GF(2^n)` at both ends of its 64-bit and 128-bit
ranges. -/
def kernelFields : List Extension.Field :=
  [gf625.kernel, (conway 7 3).kernel, (conway 2 4).kernel, (conway 3 8).kernel,
    (binary 3 0b011).kernel, (binary 8 0x1B).kernel, (binary 16 0x2D).kernel,
    wide.kernel, (binary 33 0x2001).kernel, (binary 40 0x39).kernel,
    (binary 63 0b11).kernel].filterMap id ++
  [Extension.Field.binary 1 1, Extension.Field.binary 3 0b011]

/-- Residue kernels: the least primes above `2^31` and `2^32`, the Mersenne
prime `2^61 - 1` and the largest prime below `2^62`, and the small primes `2`,
`3` and `65537`. -/
def primeFields : List Extension.Field :=
  [2, 3, 65537, 2147483659, 4294967311, 2305843009213693951, 4611686018427387847].map
    Extension.Field.prime

/-- Agreement over `cases` cases per field: the counts of complete and
exhausted eliminations, of eliminations with a scaling and of declined
inputs, or `none` at the first disagreement. -/
def corpus (cases : Nat) : Option (Nat × Nat × Nat × Nat) :=
  (kernelFields ++ primeFields).foldl (fun acc F => acc.bind fun counts =>
    ((List.range cases).foldl (fun (acc : Option (Nat × Nat × Nat × Nat) × Nat) _ =>
      match acc with
      | (none, s) => (none, s)
      | (some (c, x, k, d), s) =>
        let (native, model, s) := eliminationCase F s
        if native != model then (none, s) else
        match native with
        | some e =>
          let scaled := e.trace.any fun | .scale .. => true | _ => false
          if e.complete then (some (c + 1, x, k + (if scaled then 1 else 0), d), s)
          else (some (c, x + 1, k, d), s)
        | none => (some (c, x, k, d + 1), s)) (some counts, F.size * 7919 + 1)).1)
    (some (0, 0, 0, 0))

/-- Fields outside the native range are declined: degrees outside `[1, 63]`,
`irr ≥ 2^n`, tables with out-of-range or zero entries, and exclusive-or tables
whose size is not a power of two. So are `2^31` columns, and targets whose
work bound reaches `2^63`; `2^31 - 1` columns are in range.
Empty matrices and allowances above `2^64` agree with the model. -/
def range : Bool :=
  let row : Extension.Row := ⟨#[0], #[1]⟩
  let T := match gf625.kernel with | some (.table T _) => T | _ => default
  let T3 := match (conway 3 2).kernel with | some (.table T _) => T | _ => default
  let none? (F : Extension.Field) := Extension.Elimination.attempt F 1 #[] #[row] false 100 == none &&
    Extension.Elimination.attemptPortable F 1 #[] #[row] false 100 == none
  let agree (F : Extension.Field) (columns : Nat) (targets : Array Extension.Row) (budget : Nat) :=
    let e := Extension.Elimination.attempt F columns #[] targets true budget
    e.isSome && e == Extension.Elimination.attemptPortable F columns #[] targets true budget
  none? (Extension.Field.binary 64 1) && none? (Extension.Field.binary 4 16) &&
  none? (Extension.Field.binary 40 (2 ^ 40)) &&
  agree (Extension.Field.binary 63 3) 2 #[⟨#[0, 1], #[2 ^ 62, 2 ^ 63 - 1]⟩] (2 ^ 70) &&
  agree (Extension.Field.binary 33 0x2001) 2 #[⟨#[0, 1], #[2 ^ 32, 2 ^ 33 - 1]⟩] (2 ^ 70) &&
  none? (Extension.Field.binary 0 0) &&
  none? (Extension.Field.table { T with negOne := 624 } false) &&
  none? (Extension.Field.table { T with zech := T.zech.set! 0 625 } false) &&
  none? (Extension.Field.table { T with exp := T.exp.set! 3 0 } false) &&
  none? (Extension.Field.table T3 true) &&
  (Extension.Elimination.attempt (.table T3 false) 1 #[] #[row] false 100).isSome &&
  Extension.Elimination.attempt (Extension.Field.binary 32 0x8D) (2 ^ 31) #[] #[] false 100 == none &&
  Extension.Elimination.fits (Extension.Field.binary 32 0x8D) (2 ^ 31 - 1) #[] #[] &&
  !Extension.Elimination.fits (Extension.Field.binary 32 0x8D) (2 ^ 31) #[] #[] &&
  agree (Extension.Field.binary 32 0x8D) 0 #[] 100 && agree (Extension.Field.binary 32 0x8D) 0 #[{}] 0 &&
  agree (Extension.Field.binary 32 0x8D) 1 #[row] (2 ^ 70) &&
  agree (Extension.Field.binary 32 0x8D) 2 #[⟨#[0, 1], #[2 ^ 31, 2 ^ 32 - 1]⟩] (2 ^ 70) &&
  agree (Extension.Field.binary 32 0x8D) 2 #[⟨#[0, 1], #[1, 2 ^ 31]⟩] (2 ^ 70) &&
  Extension.Elimination.fits (Extension.Field.binary 32 0x8D) 2 #[] (Array.replicate 9 {}) &&
  !Extension.Elimination.fits (Extension.Field.binary 32 0x8D) (2 ^ 31 - 1) #[]
    (Array.replicate 2 {}) &&
  Extension.Elimination.attempt (Extension.Field.binary 32 0x8D) (2 ^ 31 - 1) #[]
    (Array.replicate 2 {}) false 100 == none &&
  none? (.prime 0) && none? (.prime 1) && none? (.prime (2 ^ 62)) &&
  Extension.Elimination.fits (.prime (2 ^ 62 - 57)) 1 #[] #[row] &&
  !Extension.Elimination.fits (.prime (2 ^ 62)) 1 #[] #[row] &&
  agree (.prime (2 ^ 62 - 57)) 2 #[⟨#[0, 1], #[2 ^ 62 - 58, 2 ^ 62 - 58]⟩] (2 ^ 70) &&
  -- Packed residue elimination needs every code to fit the width.
  (Extension.Elimination.attemptPacked (.prime 4294967311) .u32 1 #[] #[] 100 false).isNone &&
  (Extension.Elimination.attemptPackedPortable (.prime 4294967311) .u32 1 #[] #[] 100 false).isNone &&
  (Extension.Elimination.attemptPacked (.prime 4294967291) .u32 1 #[] #[] 100 false).isSome

def native : Bool :=
  (match corpus 80 with
   | some (c, x, k, d) => c > 0 && x > 0 && k > 0 && d > 0
   | none => false) && range

#guard native

/-- Packed storage of a row whose codes fit `w`, or `bad` buffers: a truncated
column word, or one coefficient byte short. -/
def packRow (w : Width) (bad : Nat) (r : Extension.Row) : SparseRow :=
  let p := r.toPacked w
  match bad with
  | 1 => { p with columns := p.columns.push 0 }
  | 2 => if p.coefficients.size == 0 then p else
      { p with coefficients := p.coefficients.extract 0 (p.coefficients.size - 1) }
  | _ => p

/-- The narrowest width holding the codes of `F`. -/
def widthOf (F : Extension.Field) : Width :=
  if F.size ≤ 256 then .u8 else if F.size ≤ 65536 then .u16 else .u32

/-- Packed elimination agrees with its model, and with `attempt` read through
`Row.ofPacked`, on random matrices with and without independent reduction,
malformed buffers and too narrow widths; returns the counts of complete
results and of declined inputs. -/
def packedCorpus (cases : Nat) : Option (Nat × Nat) :=
  (kernelFields ++ primeFields.filter (·.size ≤ 2 ^ 32)).foldl (fun acc F => acc.bind fun counts =>
    ((List.range cases).foldl (fun (acc : Option (Nat × Nat) × Nat) _ =>
      match acc with
      | (none, s) => (none, s)
      | (some (c, d), s) =>
        let columns := 1 + pick s 24
        let (reducers, targets, s) := matrix F.size columns (next s)
        let bad := if pick s 16 == 0 then 1 + pick (next s) 2 else 0
        let narrow := pick (next (next s)) 16 == 0
        let w := if narrow then .u8 else widthOf F
        let independent := pick (next (next (next s))) 3 == 0
        let budget := if pick (next (next (next (next s)))) 4 == 0 then pick s 40 else 10 ^ 9
        let pr := reducers.map (packRow w 0)
        let pt := targets.mapIdx fun i r => packRow w (if i == 0 then bad else 0) r
        let native := Extension.Elimination.attemptPacked F w columns pr pt budget independent
        let model := Extension.Elimination.attemptPackedPortable F w columns pr pt budget independent
        let rows := (Extension.Elimination.attempt F columns reducers targets false budget
          independent).map (·.toPacked w)
        let agree := match native, model with
          | some a, some b =>
            a.work == b.work && a.complete == b.complete && a.rows.size == b.rows.size &&
              (a.rows.zip b.rows).all fun (x, y) => x.target == y.target &&
                x.row.columns.data == y.row.columns.data &&
                x.row.coefficients.data == y.row.coefficients.data
          | none, none => true
          | _, _ => false
        -- Codes above 32 bits have no packed width.
        let expected := bad == 0 && !(narrow && F.size > 256) && F.size ≤ 2 ^ 32
        let consistent := !expected || match native, rows with
          | some a, some b => a.complete == b.complete &&
              (!a.complete || a.work == b.work && a.rows.size == b.rows.size)
          | none, none => true
          | _, _ => false
        if !agree || !consistent then (none, s) else
        match native with
        | some e => (some (if e.complete then c + 1 else c, d), next (next (next (next (next s)))))
        | none => (some (c, d + 1), next (next (next (next (next s))))))
      (some counts, F.size * 7919 + 3)).1)
    (some (0, 0))

#guard match packedCorpus 60 with
  | some (c, d) => c > 0 && d > 0
  | none => false

/-- A matrix with `count` targets over `columns` columns, each with entries
from a random column on, and monic reducers at about half of the columns. -/
def wideMatrix (q columns count s : Nat) : Array Extension.Row × Array Extension.Row := Id.run do
  let mut s := s
  let mut reducers : Array Extension.Row := #[]
  for lead in [:columns] do
    s := next s
    if pick s 2 == 0 then continue
    let (tail, s') := entries q (columns - lead - 1) (lead + 1) (next s) {}
    s := s'
    reducers := reducers.push ⟨#[lead] ++ tail.columns, #[1] ++ tail.coefficients⟩
  let mut targets : Array Extension.Row := #[]
  for _ in [:count] do
    s := next (next s)
    let start := pick s columns
    let (row, s') := entries q (columns - start) start (next s) {}
    s := s'
    targets := targets.push row
  return (reducers, targets)

/-- Packed elimination agrees with its model on matrices of several groups of
targets (the native code reduces up to 64 targets at once), in both modes,
with budgets at, just below and far below the work. -/
def groups : Bool :=
  [(binary 8 0x1B).kernel, (conway 2 4).kernel, (binary 3 0b011).kernel,
    (binary 16 0x2D).kernel, wide.kernel].filterMap id |>.all fun F =>
    [(150, 1), (70, 2)].all fun (count, seed) => [false, true].all fun independent =>
      let columns := 40
      let w := widthOf F
      let (reducers, targets) := wideMatrix F.size columns count (F.size * 31 + seed)
      let pr := reducers.map (·.toPacked w)
      let pt := targets.map (·.toPacked w)
      let same (budget : Nat) :=
        match Extension.Elimination.attemptPacked F w columns pr pt budget independent,
            Extension.Elimination.attemptPackedPortable F w columns pr pt budget independent with
        | some a, some b =>
          a.work == b.work && a.complete == b.complete && a.rows.size == b.rows.size &&
            (a.rows.zip b.rows).all fun (x, y) => x.target == y.target &&
              x.row.columns.data == y.row.columns.data &&
              x.row.coefficients.data == y.row.coefficients.data
        | _, _ => false
      match Extension.Elimination.attemptPackedPortable F w columns pr pt (10 ^ 9) independent with
      | some e => e.complete && e.rows.size > 0 && same (10 ^ 9) && same e.work &&
          same (e.work - 1) && same (e.work / 3)
      | none => false

#guard groups

/-- Residue elimination agrees with its model, with and without provenance and
independent reduction, on matrices of several targets whose codes are mostly
the extremes `1`, `p - 1` and `p - 2` and otherwise spread over the residues,
so that the lazy accumulator cells reach the top of `[0, 2p)`; and at each
prime the native work and rows are those of the model under budgets at, just
below and far below the work. -/
def primeEdges : Bool :=
  primeFields.all fun F => [(60, 1), (25, 2)].all fun (count, seed) =>
    let p := F.size
    let code (c : Nat) := match c % 4 with
      | 0 => 1 | 1 => p - 1 | 2 => if p > 2 then p - 2 else 1 | _ => (c * 6364136223846793005 + c) % (p - 1) + 1
    let spread (r : Extension.Row) (monic : Bool) : Extension.Row :=
      ⟨r.columns, r.coefficients.mapIdx fun i c => if monic && i == 0 then 1 else code c⟩
    let (reducers, targets) := wideMatrix (min p 1000) 30 count (p % 9973 * 31 + seed)
    let reducers := reducers.map (spread · true)
    let targets := targets.map (spread · false)
    [false, true].all fun provenance => [false, true].all fun independent =>
      let same (budget : Nat) :=
        Extension.Elimination.attempt F 30 reducers targets provenance budget independent ==
          Extension.Elimination.attemptPortable F 30 reducers targets provenance budget independent
      match Extension.Elimination.attemptPortable F 30 reducers targets provenance (10 ^ 9)
          independent with
      | some e => e.complete && e.rows.size > 0 && same (10 ^ 9) && same e.work &&
          same (e.work - 1) && same (e.work / 3)
      | none => false

#guard primeEdges

/-- Both producers certify every fixture case, over every field and order,
with the same reduced basis, and report the producer that ran. -/
def routes : Bool :=
  fields.all fun (_, F) => orders.all fun (_, order) => systems.all fun s =>
    let g := (s.generators.map (realize F)).toArray
    match F.basisWith s.variables order { route := some .f4 } g,
        F.basisWith s.variables order { route := some .buchberger } g with
    | .success a _, .success b _ =>
      a.polynomials == b.polynomials && a.route == .f4 && b.route == .buchberger
    | _, _ => false

#guard routes

/-- The unchecked F4 candidate is the certified basis on every fixture case,
over every field and order; packed characteristic-two fields and tabulated
quotient fields with a native kernel compute it on the prime route's machinery
(`CodeF4`). -/
def candidates : Bool :=
  fields.all fun (_, F) => orders.all fun (_, order) => systems.all fun s =>
    let g := (s.generators.map (realize F)).toArray
    match F.computeWith s.variables order { route := some .f4 } g,
        F.basisWith s.variables order {} g with
    | .ok c, .success b _ => c == b.polynomials
    | _, _ => false

#guard candidates

/-- Over the same modulus, the arbitrary-degree packed field and the
single-word field compute the same candidate, which is the certified basis, on
every fixture case and order: their codes coincide, both use the same kernel,
tables or carry-less, and both take `CodeF4`'s packed path up to 32 bits. -/
def packedBases : Bool :=
  [([8, 4, 3, 1, 0], binary 8 0x1B), ([12, 3, 0], binary 12 0b1001),
    ([16, 5, 3, 2, 0], binary 16 0x2D), ([40, 5, 4, 3, 0], binary 40 0x39),
    ([63, 1, 0], binary 63 0b11)].all fun (e, F) =>
    let P := packed e
    orders.all fun (_, order) => systems.all fun s =>
      let g := (s.generators.map (realize F)).toArray
      match P.computeWith s.variables order { route := some .f4 } g,
          F.computeWith s.variables order { route := some .f4 } g,
          P.basisWith s.variables order {} g with
      | .ok c, .ok d, .success b _ => c == d && c == b.polynomials
      | _, _, _ => false

#guard packedBases

#guard [binary 3 0b011, binary 8 0x1B, binary 16 0x2D, wide, gf625, conway 2 4, conway 3 2,
  conway 7 3].all CodeF4.admits
#guard ![binary 63 0b11, Adapter.prime ⟨7, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩].any
  CodeF4.admits
#guard [2, 3, 7, 65521, 2 ^ 31 - 1].all fun p => (CodeF4.subfield p).modulus.toNat == p
#guard [0, 1, 4, 65535, 2 ^ 31, 2147483659, 2 ^ 61 - 1].all fun p => (CodeF4.subfield p).modulus == 2

/-- An exponent beyond the shared monomial table's 32 bits falls back to the
packed layouts with the same basis, as does a unit, and the zero ideal is
empty. -/
def fallback : Bool :=
  let B := binary 8 0x1B
  let big : Certificate.Polynomial := [([2 ^ 33, 0], 3), ([0, 1], 1)]
  let other : Certificate.Polynomial := [([0, 2], 5), ([0, 0], 1)]
  (match B.computeWith 2 .grevlex { route := some .f4 } #[big, other],
      B.basisWith 2 .grevlex {} #[big, other] with
    | .ok c, .success b _ => c == b.polynomials
    | _, _ => false) &&
  (match B.computeWith 2 .grevlex { route := some .f4 }
      #[[([1, 0], 1), ([0, 0], 1)], [([1, 0], 1)]] with
    | .ok c => c == #[[([0, 0], 1)]]
    | .error _ => false) &&
  (match B.computeWith 2 .grevlex { route := some .f4 } #[[], []] with
    | .ok c => c.isEmpty
    | .error _ => false)

#guard fallback

-- A small allowance exhausts the shared producer as it does the generic one.
#guard match (ExtensionFixtures.systems.find? fun (s : System) => s.name == "cyclic3") with
  | some s => match (binary 8 0x1B).computeWith 3 .grevlex { work := 50, route := some .f4 }
      (s.generators.map (realize (binary 8 0x1B))).toArray with
    | .error .exhausted => true
    | _ => false
  | none => false

end Matrix

end Hex.Groebner.ExtensionConformance
