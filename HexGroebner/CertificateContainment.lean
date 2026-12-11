/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Certificate

@[expose] public section

namespace Hex.Groebner.Certificate

/-- One shared derivation for an entire ideal containment. Roots correspond
exactly to the target array; every node is evaluated once. -/
structure Containment where
  nodes : List Node
  roots : Array Nat
  deriving Repr, BEq, Inhabited

/-- Replay a shared derivation and compare every target with its explicit root.
Malformed references, noncanonical polynomials and mismatched root counts fail. -/
def checkContainment (p n : Nat) (generators targets : Array Polynomial)
    (certificate : Containment) : Bool :=
  if !generators.toList.all (Hex.MvPoly.Kernel.isCanonicalMod p n) ||
      !targets.toList.all (Hex.MvPoly.Kernel.isCanonicalMod p n) ||
      certificate.roots.size != targets.size then false else
    match replay p n generators certificate.nodes #[] with
    | none => false
    | some values => (List.finRange targets.size).all fun i =>
      match values[certificate.roots[i.val]?.getD values.size]? with
      | none => false
      | some value => Hex.MvPoly.Kernel.beq value targets[i]

/-- Compare every target with its root in already replayed node values. -/
def checkRoots (targets : Array Polynomial) (roots : Array Nat) (values : Array Polynomial) : Bool :=
  (List.finRange targets.size).all fun i =>
    match values[roots[i.val]?.getD values.size]? with
    | none => false
    | some value => Hex.MvPoly.Kernel.beq value targets[i]

/-- `checkContainment` with the shared derivation already replayed. -/
def checkContainmentFrom (p n : Nat) (generators targets : Array Polynomial) (roots : Array Nat)
    (values : Array Polynomial) : Bool :=
  if !generators.toList.all (Hex.MvPoly.Kernel.isCanonicalMod p n) ||
      !targets.toList.all (Hex.MvPoly.Kernel.isCanonicalMod p n) ||
      roots.size != targets.size then false else checkRoots targets roots values

/-- Replaying once and checking the roots is the containment check. -/
theorem checkContainment_eq_from {p n : Nat} {generators targets : Array Polynomial}
    {certificate : Containment} {values : Array Polynomial}
    (h : replay p n generators certificate.nodes #[] = some values) :
    checkContainment p n generators targets certificate =
      checkContainmentFrom p n generators targets certificate.roots values := by
  simp only [checkContainment, checkContainmentFrom, checkRoots, h]

end Hex.Groebner.Certificate
