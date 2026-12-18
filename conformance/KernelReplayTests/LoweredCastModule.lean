/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import KernelReplay.FiniteData
public meta import KernelReplay.FiniteData
public meta import HexRealClosureTheory.FiniteDependencies

/-!
# Natural-number casts in `Level.lower`, from a module

`FiniteData.Level.lower` lowers a cast only through the owner's own `Element` instance, also while
a foreign local or higher-priority global instance is in scope, and its premises use the
predecessor cast stored in the owner even under a local `NatCast Rat`; a canonical cast of a
leaf-local natural number also lowers. A `Nat.cast`,
`NatCast.natCast` or `OfNat.ofNat` through a different dictionary on the stored carrier stays
unresolved.

The canonical case runs from a module because lowering a canonical cast from an ordinary file
exceeds two million heartbeats (https://github.com/kim-em/hex-dev/issues/11889); `LoweredCast`
checks the rejection from an ordinary file.
-/

public section
namespace Hex.RealClosure.Algebraic.KernelReplay.LoweredCastModule
open Hex.SignDet FiniteDataProbe

@[expose] def noEntries : List (Packing FiniteTower.first) := []
@[expose] def noRecords : List (ValueSign FiniteTower.first) := []
@[expose] def noFacts : List (InverseFact FiniteTower.first) := []

/-- A `NatCast` dictionary on the stored carrier other than the owner's. -/
@[expose, instance_reducible] def foreignCast : NatCast (Element FiniteTower.first) := ⟨fun _ => 0⟩

/-- An `OfNat` dictionary for `2` on the stored carrier, through `foreignCast`. -/
@[expose, instance_reducible] def foreignOfNat : OfNat (Element FiniteTower.first) 2 :=
  ⟨foreignCast.natCast 2⟩

/-- A `NatCast` dictionary on the predecessor `Rat` other than its own. -/
@[expose, instance_reducible] def zeroRatCast : NatCast Rat := ⟨fun _ => 0⟩

/-- The owner's cast, fixed before `foreignCast` becomes a global instance below. -/
@[expose, reducible] def ownerCast : NatCast (Element FiniteTower.first) := inferInstance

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
    unless ← lower (← mkAppOptM ``Nat.cast #[some carrier, none, some two]) do
      throwError "canonical cast was not lowered"
    let foreign := mkConst ``foreignCast
    let rejected := [
      ("Nat.cast", ← mkAppOptM ``Nat.cast #[some carrier, some foreign, some two]),
      ("NatCast.natCast", ← mkAppOptM ``NatCast.natCast #[some carrier, some foreign, some two]),
      ("OfNat.ofNat",
        ← mkAppOptM ``OfNat.ofNat #[some carrier, some two, some (mkConst ``foreignOfNat)])]
    for (label, value) in rejected do
      if ← lower value then throwError "foreign {label} was lowered"
    let canonical ← synthInstance (← mkAppM ``NatCast #[carrier])
    withLetDecl `shadow (← mkAppM ``NatCast #[carrier]) foreign fun shadow =>
      withNewLocalInstances #[shadow] 0 do
        if ← lower (← mkAppOptM ``Nat.cast #[some carrier, some shadow, some two]) then
          throwError "cast through a local foreign instance was lowered"
        unless ← lower (← mkAppOptM ``Nat.cast #[some carrier, some canonical, some two]) do
          throwError "canonical cast under a local foreign instance was not lowered"
    -- The premises use the predecessor cast stored in the owner, not a local one.
    let lowered (value : Expr) : MetaM (Option (Array Expr)) := do
      level.lower ⟨← mkEq (mkApp reader value) real, ← getLCtx, ← getLocalInstances⟩
    let value ← mkAppOptM ``Nat.cast #[some carrier, some canonical, some two]
    let premises ← lowered value
    unless premises.isSome do throwError "canonical cast was not lowered"
    withLetDecl `rational (← mkAppM ``NatCast #[mkConst ``Rat]) (mkConst ``zeroRatCast)
      fun rational => withNewLocalInstances #[rational] 0 do
        unless (← lowered value) == premises do
          throwError "a local predecessor cast changed the lowered premises"
    -- A canonical cast of a leaf-local natural number lowers.
    withLocalDeclD `n (mkConst ``Nat) fun n => do
      let value ← mkAppOptM ``Nat.cast #[some carrier, some canonical, some n]
      let target ← mkAppOptM ``Nat.cast #[some (mkConst ``Real), none, some n]
      let leaf : FiniteData.Leaf := ⟨← mkEq (mkApp reader value) target, ← getLCtx,
        ← getLocalInstances⟩
      unless (← level.lower leaf).isSome do
        throwError "canonical cast of a local natural number was not lowered"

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
    unless ← lower (← mkAppOptM ``Nat.cast #[some carrier, some (mkConst ``ownerCast), some two])
    do throwError "owner cast under a global foreign instance was not lowered"

end

end Hex.RealClosure.Algebraic.KernelReplay.LoweredCastModule
