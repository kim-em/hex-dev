/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import KernelReplay.FiniteData
public import HexRealClosureTheory.FiniteDependencies

public section

/-!
# Natural-number casts in `Level.lower`

`FiniteData.Level.lower` lowers a cast only through the owner's own `Element` instance. A
`Nat.cast`, `NatCast.natCast` or `OfNat.ofNat` through a different dictionary on the stored
carrier, including a local or higher-priority global instance, stays unresolved, also from an
ordinary file.
`LoweredCastModule` checks that the owner's own cast still lowers.
-/

namespace Hex.RealClosure.Algebraic.KernelReplay.LoweredCast
open Hex.SignDet FiniteDataProbe

def noEntries : List (Packing FiniteTower.first) := []
def noRecords : List (ValueSign FiniteTower.first) := []
def noFacts : List (InverseFact FiniteTower.first) := []

/-- A `NatCast` dictionary on the stored carrier other than the owner's. -/
@[instance_reducible] def foreignCast : NatCast (Element FiniteTower.first) := ⟨fun _ => 0⟩

/-- An `OfNat` dictionary for `2` on the stored carrier, through `foreignCast`. -/
@[instance_reducible] def foreignOfNat : OfNat (Element FiniteTower.first) 2 :=
  ⟨foreignCast.natCast 2⟩

open Lean Meta in
run_meta do
  let owner := mkConst ``FiniteTower.first
  let carrier ← inferType (mkConst ``FiniteTower.generator)
  withLocalDeclD `reader (← mkArrow carrier (mkConst ``Real)) fun reader => do
    let level : FiniteData.Level := {
      context := owner, entries := mkConst ``noEntries, records := mkConst ``noRecords,
      facts := mkConst ``noFacts, read := mkConst ``FiniteDataProbe.read, reader }
    let two := mkNatLit 2
    let real ← mkAppOptM ``Nat.cast #[some (mkConst ``Real), none, some two]
    let lower (value : Expr) : MetaM Bool := do
      let type ← mkEq (mkApp reader value) real
      let leaf : FiniteData.Leaf := ⟨type, ← getLCtx, ← getLocalInstances⟩
      return (← level.lower leaf).isSome
    let foreign := mkConst ``foreignCast
    let rejected := [
      ("Nat.cast", ← mkAppOptM ``Nat.cast #[some carrier, some foreign, some two]),
      ("NatCast.natCast", ← mkAppOptM ``NatCast.natCast #[some carrier, some foreign, some two]),
      ("OfNat.ofNat",
        ← mkAppOptM ``OfNat.ofNat #[some carrier, some two, some (mkConst ``foreignOfNat)])]
    for (label, value) in rejected do
      if ← lower value then throwError "foreign {label} was lowered"
    withLetDecl `shadow (← mkAppM ``NatCast #[carrier]) foreign fun shadow =>
      withNewLocalInstances #[shadow] 0 do
        if ← lower (← mkAppOptM ``Nat.cast #[some carrier, some shadow, some two]) then
          throwError "cast through a local foreign instance was lowered"

section
attribute [local instance high] foreignCast

open Lean Meta in
run_meta do
  let owner := mkConst ``FiniteTower.first
  let carrier ← inferType (mkConst ``FiniteTower.generator)
  withLocalDeclD `reader (← mkArrow carrier (mkConst ``Real)) fun reader => do
    let level : FiniteData.Level := {
      context := owner, entries := mkConst ``noEntries, records := mkConst ``noRecords,
      facts := mkConst ``noFacts, read := mkConst ``FiniteDataProbe.read, reader }
    let two := mkNatLit 2
    let real ← mkAppOptM ``Nat.cast #[some (mkConst ``Real), none, some two]
    let lower (value : Expr) : MetaM Bool := do
      let type ← mkEq (mkApp reader value) real
      let leaf : FiniteData.Leaf := ⟨type, ← getLCtx, ← getLocalInstances⟩
      return (← level.lower leaf).isSome
    if ← lower (← mkAppOptM ``Nat.cast #[some carrier, some (mkConst ``foreignCast), some two])
    then throwError "cast through a global foreign instance was lowered"

end

end Hex.RealClosure.Algebraic.KernelReplay.LoweredCast
