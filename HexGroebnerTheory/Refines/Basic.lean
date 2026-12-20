/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Polynomial
public import HexGroebnerTheory.Certificate
public import HexGroebnerTheory.Order

@[expose] public section

/-! Shared denotations for the refinement proof of `computeWith`.

Raw interchange polynomials are denoted through the certificate term lists and
the existing residue presentation (`HexGroebnerTheory.denote`), so the
denotation is the sum of the terms' monomials and agrees with the certificate
checker's interpretation of the same data.

A packed `Polynomial` stores stable monomial identifiers of a `MonomialTable`
and canonical residues. Its denotation is that of its interchange decoding
`Polynomial.toRaw`, the same decoding the executable applies to its final
basis, so the candidate's denotation is the denotation of the final packed
basis with no further bridge. Identifiers keep their exponent vectors when the
table grows (`Extends`), so denotations of existing polynomials are stable
across every later computation. -/

noncomputable section

namespace HexGroebnerTheory.Refines
open Hex.Groebner

/-- The certificate term list of a raw interchange polynomial. -/
def terms (r : RawPolynomial) : Certificate.Polynomial :=
  r.toList.map fun t => (t.exponents.toList, t.coefficient.toNat)

/-- Mathlib denotation `⟦r⟧` of a raw polynomial: the sum of its terms. -/
def denoteRaw (context : Context) (r : RawPolynomial) :
    MvPolynomial (Fin context.variables) (ZMod context.field.modulus.toNat) :=
  denote context (terms r)

/-- Valid raw input for `context`: every term has the context's arity and a
canonical residue. Exponents are unrestricted; exponents above the packed cap
are a representation error, not invalid input. -/
def RawValid (context : Context) (r : RawPolynomial) : Prop :=
  ∀ t ∈ r, t.exponents.size = context.variables ∧ t.coefficient < context.field.modulus

/-- Exponent vector of an arena identifier, read at arity `n`. -/
def vec (T : MonomialTable) (n : Nat) (id : Nat) : Hex.Mono n :=
  Hex.Vector.ofFn' fun i => (T.exponent id i).toNat

/-- Mathlib exponent vector of an arena identifier. -/
def mono (T : MonomialTable) (n : Nat) (id : Nat) : Fin n →₀ ℕ :=
  HexMvPolyTheory.monoEquiv (vec T n id)

/-- Support mask of an exponent vector: bit `i % 64` for every nonzero
coordinate `i`, as cached by `MonomialTable.internOwned`. -/
def maskOf {n : Nat} (v : Hex.Mono n) : UInt64 :=
  (List.finRange n).foldl
    (fun mask i => if v[i] ≠ 0 then mask ||| ((1 : UInt64) <<< (i.val % 64).toUInt64) else mask) 0

/-- The arena facts every consumer of a monomial table relies on: arity, arena
sizes, identifiers below `2^32`, cached degrees and support masks agreeing with
the exponents, and distinct identifiers for distinct exponent vectors
(hash-consing). The monomial-table proof establishes a stronger invariant,
including the hash index, that implies this one. -/
structure Coherent (T : MonomialTable) (n : Nat) : Prop where
  arity : T.arity = n
  exponents : T.exponents.size = T.count * n * T.width.bytes
  metadata : T.metadata.size = T.count * 24
  count : T.count ≤ 4294967295
  degree : ∀ id < T.count, T.degree id = ∑ i : Fin n, (vec T n id)[i]
  mask : ∀ id < T.count, T.mask id = maskOf (vec T n id)
  injective : ∀ a < T.count, ∀ b < T.count, vec T n a = vec T n b → a = b

/-- A table extends another: same arity, at least as many identifiers, and
every existing identifier keeps every exponent. Widening the packed exponent
width is an extension. -/
structure Extends (T T' : MonomialTable) : Prop where
  arity : T'.arity = T.arity
  count : T.count ≤ T'.count
  exponent : ∀ id < T.count, ∀ i < T.arity, T'.exponent id i = T.exponent id i

theorem Extends.refl (T : MonomialTable) : Extends T T :=
  ⟨rfl, Nat.le_refl _, fun _ _ _ _ => rfl⟩

theorem Extends.trans {T T' T'' : MonomialTable} (h : Extends T T') (h' : Extends T' T'') :
    Extends T T'' :=
  ⟨h'.arity.trans h.arity, Nat.le_trans h.count h'.count, fun id hid i hi => by
    rw [h'.exponent id (Nat.lt_of_lt_of_le hid h.count) i (h.arity ▸ hi), h.exponent id hid i hi]⟩

/-- The monomial order of a context, transported to Mathlib. -/
abbrev order (context : Context) : MonomialOrder (Fin context.variables) :=
  toMonomialOrder (context.order.cmp context.variables)

/-- Denotation of a packed polynomial over its arena: the denotation of its
interchange decoding. -/
def denotePoly (context : Context) (T : MonomialTable) (p : Hex.Groebner.Polynomial) :
    MvPolynomial (Fin context.variables) (ZMod context.field.modulus.toNat) :=
  denoteRaw context (p.toRaw context.field T)

/-- Canonical packed polynomial of an arena: consistent payload sizes, valid
identifiers, nonzero canonical residues, and strictly decreasing monomials in
the context order. -/
structure Canonical (context : Context) (T : MonomialTable) (p : Hex.Groebner.Polynomial) :
    Prop where
  support : p.support.size = 4 * p.size
  coefficients : p.coefficients.size = context.field.width.bytes * p.size
  ids : ∀ i < p.size, p.monomial i < T.count
  nonzero : ∀ i < p.size, p.coefficient context.field i ≠ 0
  residue : ∀ i < p.size, p.coefficient context.field i < context.field.modulus
  decreasing : ∀ i j, i < j → j < p.size →
    (order context).toSyn (mono T context.variables (p.monomial j)) <
      (order context).toSyn (mono T context.variables (p.monomial i))

end HexGroebnerTheory.Refines
