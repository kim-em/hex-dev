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
`HexGFqField` quotient fields and packed `HexGF2` fields.
Covered properties: presentation identity, field arithmetic through codes,
independent certificate acceptance, normal forms and membership answers.
Covered edge cases: constant, oversized and reducible packed moduli, codes
outside the field, wrong candidates, corrupted forward and backward
derivations, missing, zeroed, self-citing and out-of-range sparse S-pair
witnesses, the unbounded representation of the missing-S-pair example,
cross-field replay, zero, duplicate and empty generators, the
unit ideal and work exhaustion.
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
    (basis.map (Certificate.leading .grevlex)) (Array.replicate (basis.size * basis.size) false)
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
#guard withBasis fun b => match A.memberWith 2 .grevlex {} b [([1, 0], 4), ([0, 2], 1)] with
  | .ok (.member ..) => true | _ => false
#guard withBasis fun b => match A.memberWith 2 .grevlex {} b [([1, 0], 5)] with
  | .ok (.nonmember ..) => true | _ => false
#guard withBasis fun b => match A.memberWith 2 .grevlex {} b [([1, 0], 625)] with
  | .error (.invalid 0) => true | _ => false
#guard withBasis fun b => !Certificate.checkDivision A.coefficients 2 .grevlex b.polynomials
  [([1, 0], 1)] ⟨#[[], [], []], []⟩

end Hex.Groebner.ExtensionConformance
