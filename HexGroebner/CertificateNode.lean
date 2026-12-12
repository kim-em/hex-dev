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

/-! Kernel replay. `checkBasis` and `checkDerivation` are decided by kernel
reduction, where every `Array.push` is a `List.concat` that each later lookup
has to reduce through again, so a replay of `m` nodes costs time quadratic in
`m` before any arithmetic. The kernel specifications therefore keep the values
newest first in a `List`, with their count: a new value is one cons, and the
value of node `i` is at position `size - 1 - i`. `replayList_reverse` relates it
to `replay`, which compiled checks use. -/

/-- The value of node `i` among `size` values stored newest first. -/
def fetch (values : List Polynomial) (size i : Nat) : Option Polynomial :=
  if i < size then values[size - 1 - i]? else none

/-- `evaluate` against values stored newest first. -/
def evaluateList (C : Coefficients) (n : Nat) (generators : Array Polynomial)
    (values : List Polynomial) (size : Nat) : Node → Option Polynomial
  | .zero => some []
  | .generator index => generators[index]?
  | .add left right => do
    let a ← fetch values size left
    let b ← fetch values size right
    return C.addPoly a b
  | .scale coefficient source => do
    if coefficient ≥ C.size then none else
      let a ← fetch values size source
      return C.smulPoly coefficient a
  | .multiply factor source => do
    if !C.isCanonical n factor then none else
      let a ← fetch values size source
      return C.mulPoly factor a

/-- `replay` with values stored newest first, returning them with their count. -/
def replayList (C : Coefficients) (n : Nat) (generators : Array Polynomial) :
    List Node → List Polynomial → Nat → Option (List Polynomial × Nat)
  | [], values, size => some (values, size)
  | node :: nodes, values, size => do
    let value ← evaluateList C n generators values size node
    replayList C n generators nodes (value :: values) (size + 1)

theorem fetch_reverse (values : Array Polynomial) (i : Nat) :
    fetch values.toList.reverse values.size i = values[i]? := by
  unfold fetch
  split
  · rename_i h
    rw [List.getElem?_reverse (by simp; omega)]
    simp only [Array.length_toList, Array.getElem?_toList]
    congr 1
    omega
  · rename_i h
    exact (Array.getElem?_eq_none (by omega)).symm

theorem evaluateList_reverse (C : Coefficients) (n : Nat) (generators values : Array Polynomial)
    (node : Node) :
    evaluateList C n generators values.toList.reverse values.size node =
      evaluate C n generators values node := by
  cases node <;> simp only [evaluateList, evaluate, fetch_reverse]

theorem replayList_reverse (C : Coefficients) (n : Nat) (generators : Array Polynomial) :
    ∀ (nodes : List Node) (values : Array Polynomial),
      replayList C n generators nodes values.toList.reverse values.size =
        (replay C n generators nodes values).map fun r => (r.toList.reverse, r.size)
  | [], values => rfl
  | node :: nodes, values => by
    simp only [replayList, replay, evaluateList_reverse]
    cases evaluate C n generators values node with
    | none => rfl
    | some value =>
      have h := replayList_reverse C n generators nodes (values.push value)
      simp only [Array.toList_push, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, Array.size_push] at h
      simpa only [Option.bind_eq_bind, Option.bind_some] using h

/-- Kernel replay from no values is `replay` from the empty array. -/
theorem replayList_nil (C : Coefficients) (n : Nat) (generators : Array Polynomial)
    (nodes : List Node) :
    replayList C n generators nodes [] 0 =
      (replay C n generators nodes #[]).map fun r => (r.toList.reverse, r.size) :=
  replayList_reverse C n generators nodes #[]

end Certificate
end Hex.Groebner
