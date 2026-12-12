/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Coefficients

@[expose] public section

/-! Shared exact ideal-membership derivations. Certificate polynomials use the
existing descending-lex kernel term lists, independently of the computation's
selected monomial order. Only the leading-term obligations of a complete basis
certificate depend on that order. These identities alone make no Gröbner claim.
-/

namespace Hex.Groebner
namespace Certificate

abbrev Polynomial := Hex.MvPoly.Kernel.PolyList Nat

/-- Acyclic arithmetic node. References address earlier evaluated nodes;
`generator` addresses the original generator array. Factors use the same
canonical natural-residue encoding as all certificate polynomials. -/
inductive Node where
  | zero
  | generator (index : Nat)
  | add (left right : Nat)
  | scale (coefficient source : Nat)
  | multiply (factor : Polynomial) (source : Nat)
  deriving Repr, BEq, Inhabited

/-- Shared derivation with an explicit result reference. An empty derivation
has no result, including for zero; use the `zero` node to prove zero membership. -/
structure Derivation where
  nodes : List Node
  root : Nat
  deriving Repr, BEq, Inhabited

/-- Evaluate one node against previously evaluated nodes. Invalid indices,
noncanonical scalar residues or noncanonical factors are rejected. -/
def evaluate (C : Coefficients) (n : Nat) (generators values : Array Polynomial) :
    Node → Option Polynomial
  | .zero => some []
  | .generator index => generators[index]?
  | .add left right => do
    let a ← values[left]?
    let b ← values[right]?
    return C.addPoly a b
  | .scale coefficient source => do
    if coefficient ≥ C.size then none else
      let a ← values[source]?
      return C.smulPoly coefficient a
  | .multiply factor source => do
    if !C.isCanonical n factor then none else
      let a ← values[source]?
      return C.mulPoly factor a

/-- Evaluate a derivation in order, sharing every previously computed polynomial.
A reference to the current or a later node is out of bounds and rejected. -/
def replay (C : Coefficients) (n : Nat) (generators : Array Polynomial) :
    List Node → Array Polynomial → Option (Array Polynomial)
  | [], values => some values
  | node :: nodes, values => do
    let value ← evaluate C n generators values node
    replay C n generators nodes (values.push value)

end Certificate
end Hex.Groebner
