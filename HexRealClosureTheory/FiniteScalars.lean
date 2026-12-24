/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.FiniteLift
public meta import HexRealClosureTheory.FiniteLift

public meta section

/-!
# Scalar suppliers for verified finite-data prefixes

Metaprograms extending a verified `Prefix` level of the finite-data assembly. `Prefix.scalar`
proves the reader equations for zero, one and reached natural casts at the level's point, the
latter from their retained constant-polynomial key and the predecessor cast proof.
`Prefix.supplyAll` combines these with the level's arithmetic and replay suppliers, and
`Prefix.supplyFrom` first tries earlier readers' suppliers. `Prefix.extend` builds the successor
level's `Packing.Inventory.Data` with this supplier and retains its selected point and reader; it
adds no records after the predecessor point was chosen.
-/

namespace Hex.RealClosure.Algebraic.KernelReplay.FiniteData
open Lean Meta

/-- Whether the inferred type of `proof` is definitionally equal to `type`, tested at full
transparency at the caller's metavariable depth. -/
private def proofMatches (proof type : Expr) : MetaM Bool := do
  withTransparency .all (isDefEq (← inferType proof) type)

/-- Search the literal list `entries`: for each entry `value`, apply each projection in `fields` to
`data value member`, where `member` proves `value ∈ entries`, and return the first result whose
type has the same head as `type` and is definitionally equal to it. Returns `none` if `fields` is
empty or nothing matches, and throws if a visited tail does not reduce to `List.cons` or
`List.nil`. -/
private def inventory (entries data : Expr) (fields : Array Name) (type : Expr) :
    MetaM (Option Expr) := do
  if fields.isEmpty then return none
  let mut rest := entries
  let mut earlier : Array Expr := #[]
  while true do
    let literal ← withTransparency .all (whnf rest)
    if literal.getAppFn.isConstOf ``List.nil then return none
    unless literal.getAppFn.isConstOf ``List.cons do
      throwError "finite prefix requires literal record inventories"
    let args := literal.getAppArgs
    let value := args[1]!
    rest := args[2]!
    let mut member ← mkAppOptM ``List.mem_cons_self #[some args[0]!, some value, some rest]
    for head in earlier.reverse do member ← mkAppM ``List.mem_cons_of_mem #[head, member]
    let retained := mkApp2 data value member
    for field in fields do
      let proof ← mkAppM field #[retained]
      let obtained ← inferType proof
      if obtained.getAppFn == type.getAppFn &&
          (← withTransparency .all (isDefEq obtained type)) then return some proof
    earlier := earlier.push value
  return none

/-- Supply zero without a record, and unit from its exact retained native key.
Reached natural casts retain a constant-polynomial key and use the predecessor
cast proof. Missing keys remain ordinary finite proof obligations. -/
def Prefix.scalar (level : Prefix) (previous : Supplier) (type : Expr) :
    MetaM (Option Expr) := do
  let args := type.getAppArgs
  unless type.getAppFn.isConstOf ``Eq && args.size == 3 do return none
  let .app reader value := args[1]! | return none
  if reader != level.reader && reader == level.read then return none
  unless ← withTransparency .all (isDefEq reader level.reader) do return none
  let realZero ← mkAppOptM ``Zero.zero #[some (mkConst ``Real), none]
  if ← withTransparency .instances (isDefEq args[2]! realZero) then
    let zero ← mkAppM ``Context.finiteRead_zero
      #[level.context, level.read, level.zero, level.unit, level.descriptor]
    if ← proofMatches zero type then return some zero
  let realUnit ← mkAppOptM ``One.one #[some (mkConst ``Real), none]
  if ← withTransparency .instances (isDefEq args[2]! realUnit) then
    let unit ← mkAppM ``Context.finiteRead_one
      #[level.context, level.read, level.zero, level.unit, level.descriptor,
        level.entries, level.packings]
    let unitType ← inferType unit
    let .forallE _ key _ _ := unitType | throwError "invalid finite unit premise"
    let unitResult ← forallTelescopeReducing unitType fun _ result => pure result
    if ← withTransparency .all (isDefEq unitResult type) then
      return some (mkApp unit (← build key previous))
  let arguments := value.getAppArgs
  let n ← if value.getAppFn.isConstOf ``Nat.cast ||
      value.getAppFn.isConstOf ``NatCast.natCast then
      pure arguments.back!
    else if value.getAppFn.isConstOf ``OfNat.ofNat && arguments.size ≥ 2 then
      pure arguments[1]!
    else return none
  unless ← isDefEq (← inferType n) (mkConst ``Nat) do return none
  let .forallE _ source _ _ ← whnf (← inferType level.read) |
    throwError "invalid finite predecessor reader"
  let sourceCast ← mkAppOptM ``Nat.cast #[some source, none, some n]
  let targetCast ← mkAppOptM ``Nat.cast #[some (mkConst ``Real), none, some n]
  let castType ← mkEq (mkApp level.read sourceCast) targetCast
  let cast ← build castType previous
  let castLemma ← mkAppM ``Context.finiteRead_natCast
    #[level.context, level.read, level.zero, level.unit, level.descriptor,
      level.entries, level.packings, n, cast]
  let .forallE _ key _ _ ← inferType castLemma | throwError "invalid finite cast premise"
  let proof := mkApp castLemma (← build key previous)
  unless ← proofMatches proof type do return none
  return some proof

/-- Compose scalar, reached arithmetic and replay laws at the same retained
point. This supplier can be the predecessor of the next verified level. -/
def Prefix.supplyAll (level : Prefix) (previous : Supplier) : Supplier := fun type => do
  -- The prefix's own descriptor was already proved at its predecessor reader.
  -- Reuse that exact premise when a discovered guard requests it again.
  let args := type.getAppArgs
  if type.getAppFn.isConstOf ``Transport.Finite.DescriptorData && args.size ≥ 5 &&
      args[args.size - 5]! == level.read then
    let retained ← inferType level.descriptor
    if ← withTransparency .all (isDefEq retained type) then
      return some level.descriptor
  let count := if type.getAppFn.isConstOf ``Transport.Finite.ReplayData then 8
    else if type.getAppFn.isConstOf ``Transport.Difference ||
        type.getAppFn.isConstOf ``Transport.Product then 3
    else 0
  if count > 0 && args.size ≥ count && args[args.size - count]! == level.read then
    -- These fields have distinct fixed proposition heads. Preserve inventory
    -- priority while omitting projections that cannot match this obligation.
    let replay := type.getAppFn.isConstOf ``Transport.Finite.ReplayData
    let difference := type.getAppFn.isConstOf ``Transport.Difference
    let packingFields := if replay then #[``Packing.Data.replay]
      else if difference then #[``Packing.Data.difference] else #[]
    let signFields := if replay then #[``ValueSign.Data.replay] else #[]
    let inverseFields := if replay then
        #[``Packing.Inverse.Data.packing, ``Packing.Inverse.Data.inverse]
      else if difference then
        #[``Packing.Inverse.Data.original, ``Packing.Inverse.Data.difference]
      else #[``Packing.Inverse.Data.product]
    if let some proof ← inventory level.entries level.packings packingFields type then
      return some proof
    if let some proof ← inventory level.records level.signs signFields type then
      return some proof
    let facts ← withTransparency .all (whnf level.facts)
    unless facts.getAppFn.isConstOf ``List.nil do
      let inverses ← mkAppM ``Packing.Inventory.Data.inverses #[level.data]
      if let some proof ← inventory facts inverses inverseFields type then return some proof
  if let some proof ← level.scalar previous type then return some proof
  level.supply previous type

/-- Try a retained predecessor reader's supplier before searching this prefix's
inventory. `earlier` includes its immediate predecessor and earlier readers.
If that supplier has no proof, keep the ordinary inventory and reader matching.
This changes search order only; every returned proof still passes the caller's
complete ordinary-kernel check. -/
def Prefix.supplyFrom (level : Prefix) (earlier : Array Expr)
    (previous : Supplier) : Supplier := fun type => do
  let args := type.getAppArgs
  let count := if #[``Transport.Sum, ``Transport.Product, ``Transport.Difference,
      ``Transport.Scaling, ``Transport.Evaluation, ``Transport.PowerData].any
        (type.getAppFn.isConstOf ·) then 3
    else if #[``Transport.Differentiation, ``Transport.Leading].any
        (type.getAppFn.isConstOf ·) then 2
    else 0
  if count > 0 && args.size ≥ count && earlier.contains args[args.size - count]! then
    if let some proof ← previous type then return some proof
  level.supplyAll previous type

/-- Construct a successor's actual finite data with the current supplier,
then retain its one selected point and reader. The supplied inventories must
already cover every reached key: this operation does not add records after
the predecessor point was chosen. Iteration composes the predecessor supplier
with `supplyAll`, without installing field laws on native expressions. -/
def Prefix.extend (level : Prefix) (previous : Supplier)
    (next entries records facts : Expr) : MetaM Prefix := do
  let zero ← mkAppM ``Context.finiteRead_zero
    #[level.context, level.read, level.zero, level.unit, level.descriptor]
  let unitLemma ← mkAppM ``Context.finiteRead_one
    #[level.context, level.read, level.zero, level.unit, level.descriptor,
      level.entries, level.packings]
  let .forallE _ key _ _ ← inferType unitLemma | throwError "invalid finite unit premise"
  let unit := mkApp unitLemma (← build key previous)
  let required ← mkAppM ``Packing.Inventory.Data
    #[next, entries, records, facts, level.reader]
  let data ← build required (level.supplyAll previous)
  Prefix.ofData data zero unit

end Hex.RealClosure.Algebraic.KernelReplay.FiniteData
