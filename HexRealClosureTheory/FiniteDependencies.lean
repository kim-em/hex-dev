/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.FiniteOperands
public meta import HexRealClosureTheory.FiniteOperands
public import HexRealClosureTheory.FiniteSupport
public meta import HexRealClosureTheory.FiniteSupport

public meta section

/-!
# Predecessor dependency discovery for finite replay

Metaprograms that collect, before any interpretation or point is chosen, the native records needed
by the finite premises of a chain of algebraic levels. A `Level` holds one owner's packing, sign
and inverse inventories and local reader variables. `Level.lower` maps a reached operation,
literal replay, leading guard or scalar cast to its exact predecessor premises, stopping at
`dependencyBoundary`, and `descend` follows these dependencies through all levels.

`collectDependencies` repeatedly discovers missing lookups, inserts the corresponding checked
records and rebuilds discovery, returning a `Discovery` of updated levels, remaining base
operations and guards, and known closed lookups. Saturation means only that no lookup is missing;
it proves no theorem, and the remaining obligations go to the base and prefix suppliers.
-/

namespace Hex.RealClosure.Algebraic.KernelReplay.FiniteData
open Lean Meta

/-- The native owner and inventories of one level, with local reader variables
for dependency discovery. No point or interpretation proof has been chosen. -/
structure Level where
  /-- The level's algebraic owner, an expression of `Context` type. -/
  context : Expr
  /-- The owner's packing inventory, a list expression of `Packing` records. -/
  entries : Expr
  /-- The owner's sign inventory, a list expression of `ValueSign` records. -/
  records : Expr
  /-- The owner's inverse inventory, a list expression of `InverseFact` records. -/
  facts : Expr
  /-- The reader of the predecessor carrier into `Real`: the base reader for the first level,
  otherwise the previous level's `reader` variable. -/
  read : Expr
  /-- The local variable of type `Element context → Real` that stands for this level's reader;
  lowering a supported leaf form at this level checks that the leaf's reader is definitionally
  equal to it. -/
  reader : Expr

/-- Whether `reader` is definitionally equal to this level's reader variable `level.reader`, tested
at full transparency at the caller's metavariable depth. -/
private def Level.usesReader (level : Level) (reader : Expr) : MetaM Bool :=
  withTransparency .all (isDefEq reader level.reader)

/-- Lower an arithmetic operation leaf (`Transport.Sum`, `Product`, `Difference`, `Scaling`,
`Differentiation`, `Evaluation` or `PowerData`) to its single `Packing` premise over this level's
inventory and predecessor reader. Returns `none` if `type` is no such operation or its reader is not
this level's, and throws if the application has too few arguments. -/
private def Level.operations (level : Level) (type : Expr) : MetaM (Option (Array Expr)) := do
  let args := type.getAppArgs
  for (target, premise, count) in #[
      (``Transport.Sum, ``Packing.SumData, 2),
      (``Transport.Product, ``Packing.ProductData, 2),
      (``Transport.Difference, ``Packing.DifferenceData, 2),
      (``Transport.Scaling, ``Packing.ScalingData, 2),
      (``Transport.Differentiation, ``Packing.DifferentiationData, 1),
      (``Transport.Evaluation, ``Packing.EvaluationData, 2),
      (``Transport.PowerData, ``Packing.PowerData, 2)] do
    if type.getAppFn.isConstOf target then
      unless args.size ≥ count + 1 do throwError "invalid dependency operation"
      unless ← level.usesReader args[args.size - count - 1]! do return none
      let operands := args.extract (args.size - count) args.size
      return some #[← mkAppM premise (#[level.entries, level.read] ++ operands)]
  return none

/-- Lower a finite replay leaf (`DescriptorData`, `ReplayData` or `NodeData`) to its single
`Packing` premise over this level's packing and sign inventories and predecessor reader. Returns
`none` if `type` is no such leaf or its reader is not this level's, and throws on too few
arguments. -/
private def Level.replays (level : Level) (type : Expr) : MetaM (Option (Array Expr)) := do
  let args := type.getAppArgs
  for (target, premise, count) in #[
      (``Transport.Finite.DescriptorData, ``Packing.DescriptorData, 2),
      (``Transport.Finite.ReplayData, ``Packing.ReplayData, 5),
      (``Transport.Finite.NodeData, ``Packing.NodeData, 5)] do
    if type.getAppFn.isConstOf target then
      unless args.size ≥ count + 3 do throwError "invalid dependency replay"
      unless ← level.usesReader args[args.size - count - 3]! do return none
      let operands := args.extract (args.size - count) args.size
      return some #[← mkAppM premise (#[level.entries, level.records, level.read] ++ operands)]
  return none

/-- The proposition `(Packing.find entries p).isSome = true` that the polynomial `p` has a record in
this level's packing inventory, using the implicit arguments of the inventory's `Packing` type.
Throws if the reduced type of the inventory is not an application whose argument reduces to a
`Packing` application. -/
private def Level.key (level : Level) (p : Expr) : MetaM Expr := do
  -- `find`'s implicit arguments are those of the inventory's `Packing` type, not dictionaries
  -- synthesized in the leaf's local scope.
  let packing ← whnf (← inferType level.entries)
  unless packing.isApp do throwError "invalid packing inventory"
  let packing := packing.appArg!
  let packing ← whnf packing
  unless packing.getAppFn.isConstOf ``Packing do throwError "invalid packing inventory"
  let found := mkAppN (mkConst ``Packing.find packing.getAppFn.constLevels!)
    (packing.getAppArgs ++ #[level.entries, p])
  mkEq (← mkAppM ``Option.isSome #[found]) (mkConst ``Bool.true)

/-- Lower a scalar equation `reader value = r` for this level's reader. The owner's zero (with
`r = 0`) needs no premise and its unit (with `r = 1`) needs a packing record for the constant `1`.
A cast of `n`, or a literal `n ≥ 2`, through the owner's own instance, with `r` definitionally equal
to the real cast of `n`, needs a record for the constant `n` cast into the predecessor and the
predecessor equation `read n = r`. Returns `none` on any other input. -/
private def Level.scalars (level : Level) (type : Expr) : MetaM (Option (Array Expr)) := do
  let args := type.getAppArgs
  unless type.getAppFn.isConstOf ``Eq && args.size == 3 do return none
  let .app reader value := args[1]! | return none
  unless ← level.usesReader reader do return none
  let contextType ← withTransparency .all (whnf (← inferType level.context))
  let parameters := contextType.getAppArgs
  let levels := contextType.getAppFn.constLevels!
  let nativeZero := mkAppN (mkConst ``Element.zero levels) (parameters.push level.context)
  let coefficientOne := mkAppN (mkConst ``One.one [levels[0]!])
    #[parameters[0]!, parameters[4]!]
  let constantOne := mkAppN (mkConst ``DensePoly.C [levels[0]!])
    #[parameters[0]!, parameters[2]!, parameters[3]!, coefficientOne]
  let nativeUnit := mkAppN (mkConst ``Element.ofPoly levels)
    (parameters.push level.context |>.push constantOne)
  -- The real-side constants are the global ones, never the leaf's local instances.
  let (realZero, realUnit) ← withLCtx {} {} do
    return (← mkAppOptM ``Zero.zero #[some (mkConst ``Real), none],
      ← mkAppOptM ``One.one #[some (mkConst ``Real), none])
  if value == nativeZero && (← isDefEq args[2]! realZero) then return some #[]
  if value == nativeUnit && (← isDefEq args[2]! realUnit) then
    return some #[← level.key constantOne]
  if (← withTransparency .all (isDefEq value nativeZero)) &&
      (← withTransparency .all (isDefEq args[2]! realZero)) then return some #[]
  if (← withTransparency .all (isDefEq value nativeUnit)) &&
      (← withTransparency .all (isDefEq args[2]! realUnit)) then
    return some #[← level.key constantOne]
  -- `Context.finiteRead_natCast` reads a cast through the owner's `Element` instance and the
  -- predecessor `NatCast` stored in the context type; any other dictionary is unresolved.
  let cast := value.getAppArgs
  let ownerCast := mkAppN (mkConst ``Element.instNatCast levels) (parameters.push level.context)
  let accepts (inst expected : Expr) : MetaM Bool := do
    return inst == expected || (← withReducibleAndInstances (isDefEq inst expected))
  let some n ← (do
      if value.getAppFn.isConstOf ``Nat.cast || value.getAppFn.isConstOf ``NatCast.natCast then
        let some inst := cast[1]? | return none
        let some n := cast[2]? | return none
        return if ← accepts inst ownerCast then some n else none
      if value.getAppFn.isConstOf ``OfNat.ofNat then
        let some k := cast[1]? >>= Expr.rawNatLit? | return none
        let some inst := cast[2]? | return none
        if k < 2 then return none
        let ownerLiteral := mkAppN (mkConst ``Element.instOfNatHAddNatOfNat levels)
          (parameters.push level.context |>.push (mkRawNatLit (k - 2)))
        return if ← accepts inst ownerLiteral then some (mkRawNatLit k) else none
      return none : MetaM (Option Expr)) | return none
  let native := mkApp3 (mkConst ``Nat.cast [levels[0]!]) parameters[0]! parameters[11]! n
  -- The real cast's dictionary is the global one; `n` may be a leaf local.
  let realCast ← withLCtx {} {} do
    synthInstance (mkApp (mkConst ``NatCast [Level.zero]) (mkConst ``Real))
  let real := mkApp3 (mkConst ``Nat.cast [Level.zero]) (mkConst ``Real) realCast n
  unless ← withTransparency .all (isDefEq args[2]! real) do return none
  let constant := mkAppN (mkConst ``DensePoly.C [levels[0]!])
    #[parameters[0]!, parameters[2]!, parameters[3]!, native]
  return some #[← level.key constant, ← mkEq (mkApp level.read native) args[2]!]

/-- Lower a reached operation, replay or scalar law to its exact predecessor
premises. The result is dependency data only: it asserts no arithmetic or
sign equation for either local reader and supplies no proof. A value
definitionally equal to the owner's zero or unit lowers as that constant first.
Otherwise a scalar cast is lowered only through the owner's `Element` cast or
literal instance, compared at instance transparency; its premises use the
predecessor `NatCast`, `Zero` and `DecidableEq` stored in the context type. A
cast through any other dictionary, local or global, is unresolved. -/
def Level.lower (level : Level) (leaf : Leaf) : MetaM (Option (Array Expr)) := leaf.withContext do
  if let some result ← level.operations leaf.type then return some result
  if let some result ← level.replays leaf.type then return some result
  if leaf.type.getAppFn.isConstOf ``Transport.Leading then
    let args := leaf.type.getAppArgs
    if ← level.usesReader args[args.size - 2]! then
      return some #[← mkAppM ``ValueSign.LeadingData #[level.records, args.back!]]
  level.scalars leaf.type

/-- Stop at real scalar equations and operation/replay boundaries before
the original operands disappear. Container equalities remain available to
structural traversal. Lookups and guards retain their original hypotheses. -/
def dependencyBoundary (type : Expr) : MetaM Bool := do
  if type.getAppFn.isConstOf ``Eq && type.getAppArgs.size == 3 &&
      type.getAppArgs[0]!.isConstOf ``Real then return true
  return #[``Transport.Sum, ``Transport.Product, ``Transport.Difference,
    ``Transport.Scaling, ``Transport.Differentiation, ``Transport.Evaluation,
    ``Transport.Leading, ``Transport.PowerData,
    ``Transport.Finite.DescriptorData, ``Transport.Finite.ReplayData,
    ``Transport.Finite.NodeData].any (fun name => type.getAppFn.isConstOf name)

/-- Follow predecessor dependencies without choosing any interpretation.
Each returned leaf retains its own local hypotheses. Exact lookup decisions
may discharge existing records; remaining lookups, base operations and unknown
guards are returned for support collection. Fuel limits lowering depth and
cannot turn an unresolved obligation into a proof. -/
def descend (fuel : Nat) (levels : Array Level) (roots : Array Leaf)
    (decisions : Supplier := fun _ => pure none) : MetaM (Array Leaf) := do
  let mut result := #[]
  for leaf in roots do result := result ++ (← go fuel leaf)
  return result
where
  go (remaining : Nat) (leaf : Leaf) : MetaM (Array Leaf) := leaf.withContext do
    for level in levels do
      if let some required ← level.lower leaf then
        if required.isEmpty then return #[]
        let n + 1 := remaining | throwError "finite dependency lowering exhausted its depth bound"
        let mut result := #[]
        for type in required do
          let children ← frontier type dependencyBoundary decisions
          for child in children do result := result ++ (← go n child)
        return result
    return #[leaf]

/-- Dependency discovery retains the updated native records and every
remaining base operation or guard. Saturation means only that no missing
lookup remains; it is not a proof of realization or arithmetic agreement. -/
structure Discovery where
  /-- The levels with their inventories updated by the inserted records. -/
  levels : Array Level
  /-- The obligations left by dependency discovery, including any unresolved record lookups. -/
  leaves : Array Leaf
  /-- Whether the final discovery pass found no missing lookup. -/
  saturated : Bool
  /-- Closed lookup terms, including projections of checked batches and
  compositions of checked key bindings. Consumers must kernel-check the terms
  and keep the producing environment intact. -/
  known : Array KnownLookup

/-- Flatten `levels` into three inventories per level, in the order packing (`entries`), sign
(`records`), inverse (`facts`). Level `i` occupies offsets `3 * i`, `3 * i + 1` and `3 * i + 2`,
which `replaceInventories` reads back. -/
private def levelInventories (levels : Array Level) : Array Inventory :=
  levels.flatMap (fun level => #[⟨level.entries⟩, ⟨level.records⟩, ⟨level.facts⟩])

/-- Rebuild `levels` from a flat array of three inventories per level (packing, sign, inverse), in
the order produced by `levelInventories`. Throws if the array's size does not match. -/
private def replaceInventories (levels : Array Level) (inventories : Array Inventory) :
    MetaM (Array Level) := do
  unless inventories.size == 3 * levels.size do throwError "dependency inventory arity changed"
  let mut result := #[]
  for i in [:levels.size] do
    let some level := levels[i]? | throwError "dependency level index changed"
    let some entries := inventories[3 * i]? | throwError "dependency packing inventory missing"
    let some records := inventories[3 * i + 1]? | throwError "dependency sign inventory missing"
    let some facts := inventories[3 * i + 2]? | throwError "dependency inverse inventory missing"
    result := result.push { level with
      entries := entries.facts, records := records.facts, facts := facts.facts }
  return result

/-- Bind a reached lookup to the current version of its original inventory.
Keys and owners are unchanged; the next discovery pass checks the resulting
inventory against every requested premise. -/
private def refreshLookup (lookup : Lookup) (before after : Array Inventory) :
    MetaM (Option (Lookup × Nat)) := lookup.leaf.withContext do
  unless before.size == after.size do throwError "dependency inventory arity changed"
  let some index ← lookup.inventoryIndex? before | return none
  let some current := after[index]? | throwError "dependency current inventory missing"
  return some (lookup.withInventory current.facts, index)

/-- Prepare checked closed lookups reached by a preliminary discovery pass.
The ordinary pass still calls its original decision supplier for every request
not covered by the returned exact proofs. After an insertion, preparation also
checks the remaining lookups against the updated inventories. Preparation
consumes no record fuel; only native record insertion consumes that budget. -/
abbrev LookupPreparation := Array Leaf → MetaM (Array KnownLookup)

/-- Run `prepare` on the `pending` leaves and append each returned closed lookup proof to `known`,
returning the number of entries. Throws if an entry's statement was not requested, is not a lookup,
or has evidence that is not closed or does not match its statement. -/
private def prepareKnown (known : IO.Ref (Array KnownLookup)) (prepare : LookupPreparation)
    (pending : Array Leaf) : MetaM Nat := do
  let mut allowed : ExprSet := {}
  for leaf in pending do allowed := allowed.insert (← instantiateMVars leaf.type)
  let entries ← prepare pending
  for entry in entries do
    unless allowed.contains entry.lookup.leaf.type do
      throwError "lookup preparation returned an unrequested predicate"
    let some lookup ← entry.lookup.leaf.lookup? |
      throwError "lookup preparation returned a non-lookup predicate"
    let some retained ← lookup.remember entry.proof |
      throwError "lookup preparation returned incomplete or mismatched evidence"
    known.modify (·.push retained)
  return entries.size

/-- The leaves reached from the propositions `types`: take the `frontier` of each at
`dependencyBoundary` and follow predecessor dependencies through `levels` with `descend`. Throws if
a statement has metavariables or `sorry`, or is not a proposition. -/
private def dependencyLeaves (levels : Array Level) (types : Array Expr)
    (decisions : Supplier) : MetaM (Array Leaf) := do
  let mut roots := #[]
  for type in types do
    if type.hasMVar || type.hasSorry then throwError "incomplete dependency statement"
    unless ← isProp type do throwError "dependency statement must be a proposition"
    roots := roots ++ (← frontier type dependencyBoundary decisions)
  descend (levels.size + 1) levels roots decisions

/-- Close the reached native lookup dependencies across all retained levels
before interpreting coefficients. Insert the missing records from one frontier
before rebuilding the requested premises. Only exact lookup checks can be discharged during this
pass, so supplied proofs cannot hide arithmetic inputs. The returned base
operations and guards still need the staged bootstrap and verified prefix
suppliers; this discovery pass chooses no real points and proves no theorem. -/
def collectDependencies (fuel : Nat) (initial : Array Level)
    (types : Array Level → MetaM (Array Expr)) (decisions : Supplier)
    (record : Lookup → Array Level → MetaM (Option Expr))
    (prepare : Option LookupPreparation := none) : MetaM Discovery := do
  let _ ← collectSupport 0 (levelInventories initial) (fun _ => pure (mkConst ``True))
    (fun _ => pure none) (fun _ _ => throwError "inventory validation invoked a producer")
  let known ← IO.mkRef (#[] : Array KnownLookup)
  go known fuel initial #[]
where
  go (known : IO.Ref (Array KnownLookup)) (remaining : Nat) (levels : Array Level)
      (requests : Array Request) : MetaM Discovery := do
    let required ← types levels
    let began ← IO.getNumHeartbeats
    let mut preliminary := 0
    let mut preparation := 0
    let fallbacks ← IO.mkRef (0 : Nat)
    let mut refreshedChecks := 0
    let mut insertedPreparation := 0
    if remaining > 0 then
      if let some prepare := prepare then
        let pending ← dependencyLeaves levels required (lookupSupplier known (fun _ => pure none))
        let inspected ← IO.getNumHeartbeats
        preliminary := inspected - began
        let _ ← prepareKnown known prepare pending
        preparation := (← IO.getNumHeartbeats) - inspected
    let lookupDecisions := lookupSupplier known (fun type => do
      fallbacks.modify (· + 1)
      decisions type)
    let finalBegan ← IO.getNumHeartbeats
    let leaves ← dependencyLeaves levels required lookupDecisions
    let finalCost := (← IO.getNumHeartbeats) - finalBegan
    let original := levelInventories levels
    let mut current := levels
    let mut requests := requests
    let mut budget := remaining
    let mut inserted := false
    let mut missing := false
    for position in [:leaves.size] do
      let some leaf := leaves[position]? | throwError "dependency frontier lost a leaf"
      if let some lookup ← leaf.lookup? then
        if budget == 0 then
          missing := true
          continue
        let inventories := levelInventories current
        let some (refreshed, index) ← refreshLookup lookup original inventories | do
          missing := true
          continue
        let some previousInventory := original[index]? |
          throwError "dependency original inventory missing"
        let some currentInventory := inventories[index]? |
          throwError "dependency current inventory missing"
        -- A changed slot forces a new pass. An unchanged alias remains an
        -- unresolved original statement, even if the canonical lookup is known.
        let changed := currentInventory.facts != previousInventory.facts
        if changed || refreshed.inventory != lookup.inventory then
          refreshedChecks := refreshedChecks + 1
          let pending ← refreshed.leaf.withContext do
            frontier refreshed.leaf.type dependencyBoundary lookupDecisions
          if pending.isEmpty then
            if !changed then missing := true
            continue
        let lookup := refreshed
        missing := true
        let n + 1 := budget | continue
        let some fact ← lookup.leaf.withContext (record lookup current) | continue
        let (inventories, entry) ← lookup.insertKnown fact (levelInventories current)
        if let some entry := entry then known.modify (·.push entry)
        current ← replaceInventories current inventories
        requests := requests.push lookup.request
        budget := n
        inserted := true
        if let some prepare := prepare then
          let preparing ← IO.getNumHeartbeats
          let retained := lookupSupplier known (fun _ => pure none)
          let mut pending := #[]
          let updated := levelInventories current
          for leaf in leaves.extract (position + 1) leaves.size do
            let type ← instantiateMVars leaf.type
            if type.hasFVar || type.hasMVar || type.hasSorry then continue
            if let some lookup ← ({ leaf with type } : Leaf).lookup? then
              if let some (refreshed, _) ← refreshLookup lookup original updated then
                let supplied ← refreshed.leaf.withContext (retained refreshed.leaf.type)
                if supplied.isNone then pending := pending.push refreshed.leaf
          let prepared ← if pending.isEmpty then pure 0 else prepareKnown known prepare pending
          let cost := (← IO.getNumHeartbeats) - preparing
          insertedPreparation := insertedPreparation + cost
          if let some path ← IO.getEnv "HEX_NATIVE_ASSEMBLY_TRACE" then
            IO.FS.withFile path .append fun handle => do
              handle.putStrLn s!"dependency insertion: position={position} pending={pending.size} prepared={prepared} preparationHB={cost/1000}"
              handle.flush
    if let some path ← IO.getEnv "HEX_NATIVE_ASSEMBLY_TRACE" then
      IO.FS.withFile path .append fun handle => do
        handle.putStrLn s!"dependency pass: preliminaryHB={preliminary/1000} preparationHB={preparation/1000} finalHB={finalCost/1000} insertionPreparationHB={insertedPreparation/1000} fallbacks={(← fallbacks.get)} refreshed={refreshedChecks} leaves={leaves.size} inserted={requests.size}"
        handle.flush
    if inserted then
      if _decreased : budget < remaining then return ← go known budget current requests
      throwError "dependency insertion did not consume its record budget"
    return ⟨levels, leaves, !missing, ← known.get⟩
  termination_by remaining

end Hex.RealClosure.Algebraic.KernelReplay.FiniteData
