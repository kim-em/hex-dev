/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import KernelReplay.FiniteTowerPackets
-- `collectMany` reduces `program` through these modules' definitions.
import all HexRealClosure.Packing
import all HexRealClosure.Algebraic
import all HexRealRoots.TarskiShared

public section

/-!
# Scalar and packing requests in one owner

`program` reaches a scalar-sign lookup through `Element.pack` and an original-packing lookup
through `Element.replayPack`, both over the base field `first`. `KernelReplay.collectMany` must
report the two misses as different request kinds, route each supplied record into its own
inventory, and refuse a record whose kind differs from the request even when the owner has an
inventory of that kind.
-/

namespace Hex.RealClosure.Algebraic.KernelReplay.KindRouting
open Hex.SignDet FiniteTower

/-- A scalar-sign lookup followed by an original-packing lookup, over the same owner. -/
def program (facts : List (SignFact first)) (entries : List (Packing first)) : Bool :=
  (Element.pack reduction reduction_eq facts variablePoly).sign == 1 &&
    (Element.replayPack entries (DensePoly.ofCoeffs #[1, 1])).sign == 1

public meta section
open Lean Meta Elab Command FiniteTowerPackets

/-- Answer each request by its kind; with `wrong`, answer a scalar request with a packing. -/
private unsafe def supply (wrong : Bool) (needed : Request) (_ : Array Inventory) :
    MetaM (Option Expr) := do
  match needed.kind with
  | .scalar =>
    if wrong then return some (← packing needed.polynomial)
    return some (← RationalRoot.produceFact (mkConst ``first)
      (mkApp (mkConst ``reduction) needed.polynomial))
  | .coefficient => return some (← packing needed.polynomial)
  | _ => throwError "unexpected request kind"

private partial def length (list : Expr) : Nat :=
  if list.isAppOfArity ``List.cons 3 then length list.appArg! + 1 else 0

private unsafe def run : TermElabM Unit := withExporting (isExporting := false) do
  let owner := mkConst ``first
  let initial : Array Inventory := #[⟨← mkListLit (← mkAppM ``SignFact #[owner]) []⟩,
    ⟨← mkListLit (← mkAppM ``Packing #[owner]) []⟩]
  let context ← Simp.mkContext (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let collected ← collectMany 4 (mkConst ``program) initial context (supply false)
  let .checked true .. := collected.outcome | throwError "mixed inventories did not check"
  let kinds := collected.requests.toList.map fun request => match request.kind with
    | .scalar => "scalar" | .coefficient => "packing" | .valueSign => "sign" | .inverse => "inverse"
  let sizes := collected.inventories.toList.map fun inventory => length inventory.facts
  logInfo m!"routed requests {kinds} into inventories of sizes {sizes}"
  let refused ← try
      let _ ← collectMany 4 (mkConst ``program) initial context (supply true)
      pure none
    catch error => pure (some (← error.toMessageData.toString))
  let some message := refused | throwError "a packing record answered a scalar request"
  logInfo m!"refused: {message}"

syntax (name := kindRouting) "#kind_routing" : command
@[command_elab kindRouting]
unsafe def elaborateRouting : CommandElab := fun _ => liftTermElabM run

end

/--
info: routed requests [scalar, packing] into inventories of sizes [1, 1]
---
info: refused: supplied record has kind Packing; the request needs SignFact
-/
#guard_msgs in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
#kind_routing

end Hex.RealClosure.Algebraic.KernelReplay.KindRouting
