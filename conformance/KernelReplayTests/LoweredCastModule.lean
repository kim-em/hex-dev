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

`FiniteData.Level.lower` lowers a cast only when its `NatCast` instance is the owner's own. The
same cast through a different `NatCast` dictionary on the stored carrier stays unresolved.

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
    if ← lower (← mkAppOptM ``Nat.cast #[some carrier, some (mkConst ``foreignCast), some two])
    then throwError "foreign cast was lowered"

end Hex.RealClosure.Algebraic.KernelReplay.LoweredCastModule
