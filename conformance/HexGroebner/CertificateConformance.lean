/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CertificateBasis
public meta import HexGroebner.Certificate
public meta import HexGroebner.CertificateBasis
public meta import HexGroebner.CertificateNode
public meta import HexGroebner.CertificateOrder
public meta import HexGroebner.CertificateReduction
public meta import HexGroebner.Coefficients
public meta import HexGroebner.Monomial
public meta import HexGroebner.Packed

public section

/-!
Oracle: none (core); complete polynomial identities are replayed independently.
Mode: always.
Covered operations: shared membership derivations over natural-residue term lists.
Covered properties: acyclic references, canonical forms, exact arithmetic.
Covered edge cases: malformed factors/indices, wrong ideal, wrong target,
zero generators, noncanonical coefficients, zero scalar and zero polynomial.
-/

namespace Hex.Groebner.CertificateConformance

def context : Context :=
  ⟨⟨7, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩, 2, .grevlex⟩

def generators : Array Certificate.Polynomial := #[
  [([2, 0], 1), ([0, 1], 6)], [([1, 1], 1), ([0, 0], 6)]]

def target : Certificate.Polynomial := [([1, 0], 6), ([0, 2], 1)]

-- x*(xy-1) - y*(x²-y) = y²-x, serialized in descending lex order.
def witness : Certificate.Derivation := ⟨[
  .generator 0, .generator 1,
  .multiply [([1, 0], 1)] 1, .multiply [([0, 1], 1)] 0,
  .scale 6 3, .add 2 4], 5⟩

#guard checkDerivation context generators target witness
#guard !checkDerivation context #[] target witness
#guard !checkDerivation context generators [] witness
#guard !checkDerivation context generators (target.reverse) witness
#guard !checkDerivation context generators target { witness with root := 6 }
#guard !checkDerivation context generators target ⟨[], 0⟩
#guard !checkDerivation context generators target ⟨[.add 0 0], 0⟩
#guard !checkDerivation context generators target ⟨[.generator 0, .scale 7 0], 1⟩
#guard !checkDerivation context generators target ⟨[.generator 0, .multiply [([1], 1)] 0], 1⟩
#guard !checkDerivation context generators target ⟨[.generator 0, .multiply [([1, 0], 7)] 0], 1⟩
#guard !checkDerivation context generators target ⟨[.generator 0, .multiply [([1, 0], 0)] 0], 1⟩
#guard !checkDerivation context generators target ⟨[.generator 0, .multiply [([1, 0], 1), ([1, 0], 1)] 0], 1⟩
#guard !checkDerivation context #[[([1], 1)]] [] ⟨[.zero], 0⟩
#guard checkDerivation context #[] [] ⟨[.zero], 0⟩
#guard checkDerivation context generators [] ⟨[.generator 0, .scale 0 0], 1⟩
#guard checkDerivation context generators [([1, 0], 5), ([0, 2], 2)]
  ⟨witness.nodes ++ [.add 5 5], 6⟩

#guard Certificate.leading .lex target = some ([1, 0], 6)
#guard Certificate.leading .grlex target = some ([0, 2], 1)
#guard Certificate.leading .grevlex target = some ([0, 2], 1)
#guard Certificate.leading .lex [] = none
#guard Certificate.divides [2, 0] [3, 4]
#guard !Certificate.divides [2, 1] [3, 0]
#guard !Certificate.divides [0] [0, 0]
#guard Certificate.lcm [2, 0] [1, 3] = some [2, 3]
#guard Certificate.lcm [0] [0, 0] = none

theorem ordered_leading : Certificate.leading .grevlex target = some ([0, 2], 1) := by
  decide +kernel

-- The checker body, including shared lookup, reduces in the ordinary kernel.
theorem accepted : checkDerivation context generators target witness = true := by
  decide +kernel

/-- info: 'Hex.Groebner.CertificateConformance.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accepted

-- Nonmonic leading coefficients must be crossed, even though production bases
-- are monic. Both zero inputs and ordinary characteristic two remain exact.
#guard Certificate.sPolynomial (.prime 7) .grevlex
  [([2, 0], 3), ([0, 1], 4)] [([1, 1], 2), ([0, 0], 5)] =
    [([1, 0], 6), ([0, 2], 1)]
#guard Certificate.sPolynomial (.prime 7) .grevlex [] generators[0]! = []
#guard Certificate.sPolynomial (.prime 7) .grevlex generators[0]! [] = []
#guard Certificate.sPolynomial (.prime 2) .grevlex
  [([2, 0], 1), ([0, 1], 1)] [([1, 1], 1), ([0, 0], 1)] =
    [([1, 0], 1), ([0, 2], 1)]

-- The correct identity -y*(x²-y) + x*(xy-1) has degree-three products.
-- Its degree-two result is an ideal member but this is not a bounded reduction.
#guard !Certificate.checkReduction (.prime 7) 2 .grevlex generators
  #[[([0, 1], 6)], [([1, 0], 1)]] target
#guard Certificate.checkReduction (.prime 7) 2 .grevlex (generators.push target)
  #[[], [], [([0, 0], 1)]] target
#guard !Certificate.checkReduction (.prime 7) 2 .grevlex (generators.push target)
  #[[], [], [([0, 0], 7)]] target
#guard !Certificate.checkReduction (.prime 7) 2 .grevlex (generators.push target)
  #[[], []] target
#guard !Certificate.checkReduction (.prime 7) 2 .grevlex #[[([1], 1)]] #[[]] []
#guard Certificate.checkReduction (.prime 7) 2 .grevlex #[] #[] []
#guard !Certificate.checkReduction (.prime 7) 2 .grevlex #[] #[] target

def basis : Array Certificate.Polynomial := generators.push target

def basisWitness : Certificate.Basis := {
  forward := ⟨witness.nodes, #[0, 1, 5]⟩
  backward := ⟨[.generator 0, .generator 1], #[0, 1]⟩
  pairs := [.reduce 0 1 [(2, [([0, 0], 6)])], .reduce 1 2 [(0, [([0, 0], 1)])]] }

#guard checkBasis context generators basis basisWitness
#guard !checkBasis { context with order := .lex } generators basis basisWitness
#guard !checkBasis { context with
  field := ⟨11, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩ } generators basis basisWitness
#guard !checkBasis context #[] basis basisWitness
#guard !checkBasis context generators basis { basisWitness with
  forward := { basisWitness.forward with roots := #[0, 1] } }
#guard !checkBasis context generators basis { basisWitness with
  backward := { basisWitness.backward with roots := #[0, 0] } }
#guard !checkBasis context generators basis { basisWitness with
  forward := { basisWitness.forward with roots := #[0, 1, 99] } }
#guard !checkBasis context generators basis { basisWitness with
  forward := ⟨[.generator 7], #[0, 0, 0]⟩ }

-- Malformed sparse S-pair witnesses. Missing pairs, out-of-range pair or
-- quotient indices, noncanonical or wrong quotients and products reaching the
-- pair LCM are all rejected; repeated and diagonal entries are harmless.
#guard !checkBasis context generators basis { basisWitness with pairs := [] }
#guard !checkBasis context generators basis { basisWitness with
  pairs := basisWitness.pairs.take 1 }
#guard checkBasis context generators basis { basisWitness with
  pairs := basisWitness.pairs ++ basisWitness.pairs }
#guard checkBasis context generators basis { basisWitness with
  pairs := .reduce 1 1 [] :: basisWitness.pairs }
#guard !checkBasis context generators basis { basisWitness with
  pairs := .reduce 1 3 [] :: basisWitness.pairs }
#guard !checkBasis context generators basis { basisWitness with
  pairs := [.reduce 0 1 [(3, [([0, 0], 6)])], .reduce 1 2 [(0, [([0, 0], 1)])]] }
#guard !checkBasis context generators basis { basisWitness with
  pairs := [.reduce 0 1 [(2, [([0, 0], 13)])], .reduce 1 2 [(0, [([0, 0], 1)])]] }
#guard !checkBasis context generators basis { basisWitness with
  pairs := [.reduce 0 1 [(2, [([0, 0], 5)])], .reduce 1 2 [(0, [([0, 0], 1)])]] }
#guard !checkBasis context generators basis { basisWitness with
  pairs := [.reduce 0 1 [(2, [([0, 0], 6), ([0, 0], 0)])], .reduce 1 2 [(0, [([0, 0], 1)])]] }
-- `S(g₀, g₁) = y·g₀ - x·g₁` is exact, but both products reach the LCM x²y.
#guard Certificate.checkQuotients (.prime 7) 2 .grevlex basis (basis.map (Certificate.leading .grevlex))
  [(0, [([0, 1], 1)]), (1, [([1, 0], 6)])] [2, 2] (Certificate.sPolynomial (.prime 7) .grevlex basis[0]! basis[1]!)
#guard !Certificate.checkQuotients (.prime 7) 2 .grevlex basis (basis.map (Certificate.leading .grevlex))
  [(0, [([0, 1], 1)]), (1, [([1, 0], 6)])] [2, 1] (Certificate.sPolynomial (.prime 7) .grevlex basis[0]! basis[1]!)
#guard !checkBasis context generators basis { basisWitness with
  pairs := [.reduce 0 1 [(0, [([0, 1], 1)]), (1, [([1, 0], 6)])], .reduce 1 2 [(0, [([0, 0], 1)])]] }
-- The chain middle must divide the pair LCM: lm g₀ = x² does not divide xy².
#guard !checkBasis context generators basis { basisWitness with
  pairs := [.reduce 0 1 [(2, [([0, 0], 6)])], .chain 1 2 0] }
#guard !checkBasis context generators basis { basisWitness with
  pairs := [.reduce 0 1 [(2, [([0, 0], 6)])], .chain 1 2 9] }

-- Chain references must already be justified, so a chain cannot justify itself.
def chained : Array Certificate.Polynomial := #[[([1, 0], 1)], [([0, 1], 1)], [([1, 1], 1)]]
#guard Certificate.checkPairs (.prime 7) 2 .grevlex chained [.reduce 1 2 [], .chain 0 2 1]
#guard !Certificate.checkPairs (.prime 7) 2 .grevlex chained [.chain 0 2 1, .reduce 1 2 []]
#guard !Certificate.checkPairs (.prime 7) 2 .grevlex chained [.chain 0 2 2, .reduce 1 2 []]
#guard !Certificate.checkPairs (.prime 7) 2 .grevlex chained [.reduce 1 2 []]
#guard Certificate.checkPairs (.prime 7) 2 .grevlex chained [.reduce 1 2 [], .reduce 0 2 []]
-- Two chain entries citing each other form a cycle and are rejected.
#guard !Certificate.checkPairs (.prime 7) 2 .grevlex chained [.chain 0 2 1, .chain 1 2 0, .chain 0 2 1]
-- A quotient row lists at most one entry per basis member.
#guard Certificate.checkPairs (.prime 7) 2 .grevlex chained [.reduce 1 2 [(0, []), (0, []), (0, [])], .chain 0 2 1]
#guard !Certificate.checkPairs (.prime 7) 2 .grevlex chained [.reduce 1 2 [(0, []), (0, []), (0, []), (0, [])], .chain 0 2 1]
-- Coprimality and LCMs require exponent lists of equal length.
#guard !Certificate.coprime [1] [0, 1]
#guard !Certificate.coprime [0, 1] [1]
#guard Certificate.coprime [1, 0] [0, 1]
-- Nonmonic and zero basis members are rejected by the pair checker itself.
#guard !Certificate.checkPairs (.prime 7) 2 .grevlex #[[([1, 0], 2)]] []
#guard !Certificate.checkPairs (.prime 7) 2 .grevlex #[[]] []
#guard Certificate.checkPairs (.prime 7) 2 .grevlex #[[([1, 0], 1)], [([0, 1], 1)]] []

#guard !Certificate.checkShape .grevlex (basis.reverse)
#guard !Certificate.checkShape .grevlex (basis.push [])
#guard !Certificate.checkShape .grevlex #[[([1, 0], 2)]]
#guard !Certificate.checkShape .grevlex #[[([2, 0], 1)], [([1, 0], 1)]]

-- Replacing g₀ by g₀+g₁ preserves the ideal and Gröbner property, with valid
-- containment and bounded pair witnesses. Its xy tail is reducible by g₁.
def nonreduced : Array Certificate.Polynomial := basis.set! 0
  [([2, 0], 1), ([1, 1], 1), ([0, 1], 6), ([0, 0], 6)]

def nonreducedWitness : Certificate.Basis := {
  forward := ⟨witness.nodes ++ [.add 0 1], #[6, 1, 5]⟩
  backward := ⟨[.generator 0, .generator 1, .scale 6 1, .add 0 2], #[3, 1]⟩
  pairs := [.reduce 0 1 [(1, [([0, 1], 1)]), (2, [([0, 0], 6)])],
    .reduce 1 2 [(0, [([0, 0], 1)]), (1, [([0, 0], 6)])]] }

#guard Certificate.checkContainment (.prime 7) 2 generators nonreduced nonreducedWitness.forward
#guard Certificate.checkContainment (.prime 7) 2 nonreduced generators nonreducedWitness.backward
#guard Certificate.checkPairs (.prime 7) 2 .grevlex nonreduced nonreducedWitness.pairs
#guard !checkBasis context generators nonreduced nonreducedWitness
#guard checkBasis context #[] #[] ⟨⟨[], #[]⟩, ⟨[], #[]⟩, []⟩
#guard checkBasis context #[[]] #[] ⟨⟨[], #[]⟩, ⟨[.zero], #[0]⟩, []⟩
#guard checkBasis context #[[([0, 0], 3)]] #[[([0, 0], 1)]] {
  forward := ⟨[.generator 0, .scale 5 0], #[1]⟩
  backward := ⟨[.generator 0, .scale 3 0], #[1]⟩
  pairs := [] }

-- Ordinary F₂[x] retains x²+x as a nonzero generator, with no field equations.
#guard checkBasis
  ⟨⟨2, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩, 1, .grevlex⟩
  #[[([2], 1), ([1], 1)]] #[[([2], 1), ([1], 1)]] {
    forward := ⟨[.generator 0], #[0]⟩
    backward := ⟨[.generator 0], #[0]⟩
    pairs := [] }

end Hex.Groebner.CertificateConformance
