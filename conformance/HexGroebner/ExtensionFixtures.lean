/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexGroebner
import HexGFqField.Example
import HexGFq

/-! Shared finite-extension fields and systems for the generic adapter route.

Fields cover odd and even characteristic through `HexGFqField` quotient fields
(the committed `GF(5^4)` example and Conway moduli) and packed
characteristic-two fields through `HexGF2.GF2n` and, at arbitrary degree,
`HexGF2.GF2nPoly`. Coefficients of the systems
are written in terms of the generator `a` of each presentation, so every case
exercises genuine extension arithmetic. -/

namespace Hex.Groebner.ExtensionFixtures

open Hex

/-- The quotient field of a committed Conway modulus. -/
def conway (p n : Nat) [ZMod64.Bounds p] [h : GFq.CommittedEntry p n] : Adapter :=
  Adapter.gfq (Conway.conwayPoly p n h.entry) (Conway.conwayPoly_nonconstant p n h.entry)
    h.entry.prime (Conway.conwayPoly_irreducible p n h.entry)

/-- `GF(5^4) = F_5[x]/(x^4 + 2)` with its committed irreducibility certificate. -/
def gf625 : Adapter :=
  Adapter.gfq GFqField.Example.modulus GFqField.Example.modulus_pos_degree
    GFqField.Example.prime_five GFqField.Example.modulus_irreducible

/-- A packed field from a modulus that passes the checked Rabin test. -/
def binary (n : Nat) (irr : UInt64) : Adapter :=
  (Adapter.binary? n irr).getD gf625

/-- The packed polynomial `Σ x^e` over the given exponents. -/
def modulus (exponents : List Nat) : GF2Poly :=
  exponents.foldl (fun g e => g + GF2Poly.monomial e) 0

/-- An arbitrary-degree packed field from a modulus that passes the checked
Rabin test. -/
def packed (exponents : List Nat) : Adapter :=
  (Adapter.gf2nPoly? (modulus exponents)).getD gf625

/-- Named test fields. -/
def fields : List (String × Adapter) := [
  ("gfq5^4", gf625),
  ("gfq3^2", conway 3 2),
  ("gfq7^3", conway 7 3),
  ("gfq2^4", conway 2 4),
  ("gf2^3", binary 3 0b011),
  ("gf2^8", binary 8 0x1B),
  ("gf2^16", binary 16 0x2D),
  ("gf2^63", binary 63 0b11),
  ("gf2poly^4", packed [4, 1, 0]),
  ("gf2poly^64", packed [64, 4, 3, 1, 0]),
  ("gf2poly^128", packed [128, 7, 2, 1, 0])]

/-- Code of the presentation generator `a`: the residue of `x` for an
extension, and `-2` for a prime field, where `x` would be the code `p ≡ 0`. -/
def gen (A : Adapter) : Nat := if A.degree == 1 then A.characteristic - 2 else A.characteristic

/-- Code of `a ^ k`. -/
def pow (A : Adapter) : Nat → Nat
  | 0 => 1
  | k + 1 => A.coefficients.mul (pow A k) (gen A)

/-- Coefficient expressions over the presentation. -/
inductive Coeff where
  | one
  | a (k : Nat)
  | neg (c : Coeff)
  | add (c d : Coeff)

/-- Code of a coefficient expression. -/
def Coeff.code (A : Adapter) : Coeff → Nat
  | .one => 1
  | .a k => pow A k
  | .neg c => A.coefficients.neg (c.code A)
  | .add c d => A.coefficients.add (c.code A) (d.code A)

/-- A system with symbolic coefficients and a normal-form target. -/
structure System where
  name : String
  variables : Nat
  generators : List (List (List Nat × Coeff))
  target : List (List Nat × Coeff)

/-- Canonical descending-lex code list, merging repeated monomials. -/
def realize (A : Adapter) (terms : List (List Nat × Coeff)) : Certificate.Polynomial :=
  terms.foldl (fun f t =>
    let c := t.2.code A
    if c == 0 then f else A.coefficients.addPoly f [(t.1, c)]) []

/-- The test systems. -/
def systems : List System := [
  ⟨"pair", 2, [[([2, 0], .one), ([0, 1], .neg .one)], [([1, 1], .one), ([0, 0], .neg .one)]],
    [([1, 0], .one), ([0, 2], .a 1)]⟩,
  ⟨"twisted", 2, [[([2, 0], .one), ([0, 1], .a 1)], [([1, 1], .a 2), ([0, 0], .one)]],
    [([3, 0], .one), ([0, 3], .a 3)]⟩,
  ⟨"cyclic3", 3, [[([1, 0, 0], .one), ([0, 1, 0], .one), ([0, 0, 1], .one)],
      [([1, 1, 0], .one), ([0, 1, 1], .one), ([1, 0, 1], .one)],
      [([1, 1, 1], .one), ([0, 0, 0], .neg (.a 1))]],
    [([0, 0, 4], .one), ([1, 0, 0], .a 2)]⟩,
  ⟨"line", 2, [[([2, 0], .a 1), ([0, 2], .one), ([0, 0], .neg .one)],
      [([1, 0], .one), ([0, 1], .neg (.a 1))]],
    [([1, 1], .one), ([0, 0], .add .one (.a 1))]⟩,
  ⟨"positive", 3, [[([1, 1, 0], .one), ([0, 0, 1], .neg (.a 1))],
      [([0, 1, 1], .one), ([1, 0, 0], .neg .one)]],
    [([2, 1, 0], .one), ([0, 0, 2], .a 1)]⟩,
  ⟨"unit", 1, [[([1], .a 1), ([0], .one)], [([1], .one)]], [([2], .one)]⟩,
  ⟨"empty", 2, [], [([1, 0], .a 1)]⟩,
  ⟨"duplicates", 2, [[], [([1, 0], .a 1)], [], [([1, 0], .a 1)], [([0, 1], .one), ([0, 1], .a 1)]],
    [([1, 1], .one), ([0, 0], .one)]⟩]

/-- Orders exercised for every field and system. -/
def orders : List (String × TermOrder) := [("lex", .lex), ("grlex", .grlex), ("grevlex", .grevlex)]

end Hex.Groebner.ExtensionFixtures
