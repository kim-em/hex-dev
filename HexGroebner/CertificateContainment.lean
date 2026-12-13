/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CertificateNode

@[expose] public section

namespace Hex.Groebner.Certificate

/-- One shared derivation for an entire ideal containment. Roots correspond
exactly to the target array; every node is evaluated once. -/
structure Containment where
  nodes : List Node
  roots : Array Nat
  deriving Repr, BEq, Inhabited

/-- Replay a shared derivation and compare every target with its explicit root.
Malformed references, noncanonical polynomials and mismatched root counts fail.
The values are kept newest first (`replayList`) for kernel reduction;
`checkContainment_eq_from` restates the check through `replay`. -/
def checkContainment (C : Coefficients) (n : Nat) (generators targets : Array Polynomial)
    (certificate : Containment) : Bool :=
  if !generators.toList.all (C.isCanonical n) ||
      !targets.toList.all (C.isCanonical n) ||
      certificate.roots.size != targets.size then false else
    match replayList C n generators certificate.nodes [] 0 with
    | none => false
    | some (values, size) => (List.finRange targets.size).all fun i =>
      match fetch values size (certificate.roots[i.val]?.getD size) with
      | none => false
      | some value => Hex.MvPoly.Kernel.beq value targets[i]

/-- Compare every target with its root in already replayed node values. -/
def checkRoots (targets : Array Polynomial) (roots : Array Nat) (values : Array Polynomial) : Bool :=
  (List.finRange targets.size).all fun i =>
    match values[roots[i.val]?.getD values.size]? with
    | none => false
    | some value => Hex.MvPoly.Kernel.beq value targets[i]

/-- `checkContainment` with the shared derivation already replayed. -/
def checkContainmentFrom (C : Coefficients) (n : Nat) (generators targets : Array Polynomial)
    (roots : Array Nat) (values : Array Polynomial) : Bool :=
  if !generators.toList.all (C.isCanonical n) ||
      !targets.toList.all (C.isCanonical n) ||
      roots.size != targets.size then false else checkRoots targets roots values

/-- Replaying once and checking the roots is the containment check. -/
theorem checkContainment_eq_from {C : Coefficients} {n : Nat}
    {generators targets : Array Polynomial}
    {certificate : Containment} {values : Array Polynomial}
    (h : replay C n generators certificate.nodes #[] = some values) :
    checkContainment C n generators targets certificate =
      checkContainmentFrom C n generators targets certificate.roots values := by
  simp only [checkContainment, checkContainmentFrom, checkRoots, replayList_nil, h, Option.map_some,
    fetch_reverse]

end Hex.Groebner.Certificate
