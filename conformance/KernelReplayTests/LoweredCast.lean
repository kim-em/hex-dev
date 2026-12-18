/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import KernelReplay.FiniteData
import HexRealClosureTheory.FiniteDependencies

/-!
# Natural-number casts in `Level.lower`

`FiniteData.Level.lower` lowers a cast only when its `NatCast` instance is the owner's own. The
same cast through a different `NatCast` dictionary on the stored carrier stays unresolved, also
from an ordinary file. `LoweredCastModule` checks that the owner's own cast still lowers.
-/

namespace Hex.RealClosure.Algebraic.KernelReplay.LoweredCast
open Hex.SignDet FiniteDataProbe

def noEntries : List (Packing FiniteTower.first) := []
def noRecords : List (ValueSign FiniteTower.first) := []
def noFacts : List (InverseFact FiniteTower.first) := []

/-- A `NatCast` dictionary on the stored carrier other than the owner's. -/
@[instance_reducible] def foreignCast : NatCast (Element FiniteTower.first) := ⟨fun _ => 0⟩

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
    then throwError "foreign cast was lowered"

end Hex.RealClosure.Algebraic.KernelReplay.LoweredCast
