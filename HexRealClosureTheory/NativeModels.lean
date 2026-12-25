/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.FiniteChain
public meta import HexRealClosureTheory.FiniteChain
public import HexRealClosureTheory.BaseFactory
public import HexRealClosureTheory.TowerModel
public import HexRealClosureTheory.SignFacts

public meta section

/-!
# Reference models of retained tower prefixes

`NativeModels` holds models of every retained prefix of a native chain in one ordered real
closed reference field. `NativeChain.models` builds them from the validated base history and
propagates the model through each root constructor, kernel-checking every model and owner
binding. `NativeModels.withInstances` scopes the reference field instances while a term is
built, and `NativeModels.signReader` instantiates the scalar packet reader with a predecessor
model's sign and arithmetic laws. No ordinary-real specialization point is chosen here.
-/

namespace Hex.RealClosure.Algebraic.KernelReplay.FiniteData
open Lean Meta

/-- When the environment variable `HEX_NATIVE_ASSEMBLY_TRACE` is set, append `message` as one line
to the file it names and flush; otherwise do nothing. -/
private def diagnostic (message : String) : MetaM Unit := do
  if let some path ← IO.getEnv "HEX_NATIVE_ASSEMBLY_TRACE" then
    IO.FS.withFile path .append fun handle => do
      handle.putStrLn message
      handle.flush

/-- Models of the actual retained prefixes in one ordered real-closed reference
field. The base history supplies the reference; no ordinary-real specialization
point or interpretation of raw expressions as a field is asserted here. -/
structure NativeModels where
  /-- The reference field `BaseContext.PackedContext.Realization.reference` of the validated base
history. -/
  reference : Expr
  /-- The carrier type `reference.Carrier` of the reference field. -/
  carrier : Expr
  /-- The packed contexts of the retained prefixes, from the base context to the full chain. -/
  prefixes : Array Expr
  /-- For each entry of `prefixes`, its `Tower.Model` in `carrier`, with the reference field
instances bound by `let`. -/
  models : Array Expr

/-- Check that `value` has type `expected`. If the two types are not definitionally equal at full
transparency, throw, naming the first differing argument or else the owner mismatch. Otherwise audit
and kernel-check the proof `Eq.refl value` of `value = value`, with `value` taken at type `expected`
and the locals it uses abstracted. -/
private def check (value expected : Expr) : MetaM Unit := withExporting (isExporting := false) do
  let actualType ← withTransparency .all (whnf (← inferType value))
  let requestedType ← withTransparency .all (whnf expected)
  unless ← withTransparency .all (isDefEq actualType requestedType) do
    let actual := actualType.getAppArgs
    let requested := requestedType.getAppArgs
    for i in [:min actual.size requested.size] do
      unless ← withTransparency .all (isDefEq actual[i]! requested[i]!) do
        throwError "native model argument {i} differs: actual {actual[i]!}, expected {requested[i]!}"
    throwError "native prefix model has a different owner: actual {← inferType value}, expected {expected}"
  let locals := (← getLCtx).getFVarIds.map mkFVar
  let binding ← mkAppOptM ``Eq.refl #[some expected, some value]
  let equation ← inferType binding
  let proof ← mkLambdaFVars locals binding (usedOnly := true)
  let type ← mkForallFVars locals equation (usedOnly := true)
  let _ ← auditProof proof type
  kernelCheck `__nativePrefixModel type proof

/-- Run `action` with `let`-bound local declarations of the `field`, `order`, `ordered` and
`closed` instances of `reference` and of `Classical.decEq` on `carrier`, passing these five local
variables in that order. -/
private def withReferenceInstances (reference : Expr) (carrier : Expr)
    (action : Array Expr → MetaM α) : MetaM α :=
  go [``BaseContext.PackedContext.Reference.field, ``BaseContext.PackedContext.Reference.order,
    ``BaseContext.PackedContext.Reference.ordered, ``BaseContext.PackedContext.Reference.closed] #[]
where
  go (names : List Name) (instances : Array Expr) : MetaM α := do
    if let name :: remaining := names then
      let value ← mkAppM name #[reference]
      withLetDecl `referenceInstance (← inferType value) value fun inst =>
        go remaining (instances.push inst)
    else
      let equality ← mkAppOptM ``Classical.decEq #[some carrier]
      withLetDecl `equality (← inferType equality) equality fun equality =>
        action (instances.push equality)

/-- Scope the reference field instances while constructing a term, then let
the caller close those local instance declarations into the returned term. -/
def NativeModels.withInstances (data : NativeModels)
    (action : Array Expr → MetaM α) : MetaM α :=
  withReferenceInstances data.reference data.carrier action

/-- Follow the original staged constructors, propagating the validated base
model through each actual descriptor, frame and encoding proof. All prefixes
retain their native owners and share the same reference field. -/
def NativeChain.models (native : NativeChain) (following : Expr)
    (fuel : Nat := 256) : MetaM NativeModels := do
  diagnostic "models: build reference"
  let packedBase ← mkAppM ``BaseContext.PackedContext.pack #[native.base]
  let reference ← mkAppOptM ``BaseContext.PackedContext.Realization.reference
    #[none, some packedBase, some following]
  let carrier ← mkAppM ``BaseContext.PackedContext.Reference.Carrier #[reference]
  diagnostic "models: reduce original context"
  let packed ← whnfDecided native.context
  diagnostic "models: original context reduced"
  unless packed.getAppFn.isConstOf ``Tower.Context.pack do
    throwError "native models require the retained packed context"
  let chain := packed.getAppArgs.back!
  withReferenceInstances reference carrier fun instances => do
    diagnostic "models: begin actual prefixes"
    let (prefixes, models) ← go reference carrier fuel chain
    diagnostic "models: actual prefixes returned"
    unless models.size == native.owners.size + 1 do
      throwError "native models lost a retained prefix"
    for i in [:native.owners.size] do
      let actual ← mkAppM ``Tower.Context.Value #[prefixes[i + 1]!]
      let original ← mkAppM ``Element #[native.owners[i]!]
      check (← mkEqRefl actual) (← mkEq actual original)
    let mut closed := #[]
    for model in models do
      closed := closed.push (← mkLetFVars instances model)
    return ⟨reference, carrier, prefixes, closed⟩
where
  go (reference carrier : Expr) (remaining : Nat) (chain : Expr) :
      MetaM (Array Expr × Array Expr) := do
    let remaining + 1 := remaining |
      throwError "native model construction exhausted its depth bound"
    diagnostic s!"models: inspect prefix, fuel {remaining}"
    let constructor ← whnfDecided chain
    let context ← mkAppM ``Tower.Context.pack #[chain]
    diagnostic "models: build expected type"
    let expected ← mkAppOptM ``Tower.Model #[none, some context, some carrier, none, none]
    if constructor.getAppFn.isConstOf ``Tower.Chain.base then
      let model ← mkAppM ``BaseContext.PackedContext.Reference.model #[reference]
      diagnostic "models: check base model"
      check model expected
      diagnostic "models: base model checked"
      return (#[context], #[model])
    unless constructor.getAppFn.isConstOf ``Tower.Chain.root do
      throwError "native model prefix is not a retained base/root constructor"
    let args := constructor.getAppArgs
    let parent := args[args.size - 4]!
    let descriptor := args[args.size - 3]!
    let frame := args[args.size - 2]!
    let encoded := args.back!
    let (prefixes, models) ← go reference carrier remaining parent
    diagnostic "models: build actual root model"
    let model ← mkAppM ``Tower.Model.root #[parent, models.back!, descriptor, frame, encoded]
    diagnostic "models: check actual root model"
    check model expected
    diagnostic "models: actual root model checked"
    return (prefixes.push context, models.push model)

/-- Instantiate the checked scalar packet reader with the actual predecessor
model's correspondence laws. The caller supplies literal packet data and the
original request; the model never produces evidence or a claimed sign. -/
def NativeModels.signReader (data : NativeModels) (predecessor : Nat)
    (owner value ctx polynomial claimed packet : Expr) : MetaM Expr := do
  let some model := data.models[predecessor]? |
    throwError "native scalar reader has no predecessor model"
  withReferenceInstances data.reference data.carrier fun instances => do
    let mut arguments := #[]
    for name in #[``Tower.Model.value, ``Tower.Model.zero_iff, ``Tower.Model.one,
        ``Tower.Model.add, ``Tower.Model.sub, ``Tower.Model.mul, ``Tower.Model.nat,
        ``Tower.Model.sign, ``Tower.Model.neg, ``Tower.Model.inv] do
      arguments := arguments.push (← mkAppM name #[model])
    let reader ← mkAppM ``Context.readSignPacket?
      (arguments ++ #[owner, value, ctx, polynomial, claimed, packet])
    return ← mkLetFVars instances reader

end Hex.RealClosure.Algebraic.KernelReplay.FiniteData
