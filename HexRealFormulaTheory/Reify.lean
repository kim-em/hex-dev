/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexRealFormulaTheory.Reify.Assemble

public meta section

/-! Shared polynomial-formula reification with a valuation-parametric equivalence. -/

namespace Hex.RealFormula.Reify

open Lean Meta Qq

/-- `Core.checkSystem name` as an `EIO` action at the current context: the `tick` passed to a
compiled solver's `EIO` entry point (see `SPEC/benchmarking.md`, "Compiled solvers called from
tactics"). The action runs `checkSystem` directly at the captured context and state
reference, as the `MetaM` tick did, without `CoreM.run`'s setup. -/
def tickEIO (name : String) : CoreM (EIO Exception Unit) :=
  fun ctx s => pure (Core.checkSystem name ctx s)

/-- The dense coefficient limit derived from the `maxHeartbeats` option, in Core's units. An
option value of zero uses the finite default in `Hex.Reflect.denseLimit`. A stage can set a
separate heartbeat limit in `Core.Context`. -/
def denseLimit : CoreM Nat := do
  return Hex.Reflect.denseLimit (maxHeartbeats.get (← getOptions) * 1000)

/-- The remaining heartbeat allowance in the current Core context, saturated at zero, or `none`
for an unlimited context. The `nra` and `cad` frontends use this count as an additional dense
coefficient limit before starting their solver. -/
def heartbeatsLeft : CoreM (Option Nat) := do
  let ctx ← read
  if ctx.maxHeartbeats == 0 then return none
  return some (ctx.maxHeartbeats - ((← IO.getNumHeartbeats) - ctx.initHeartbeats))

/-- Source identities distinguish binders even when their user names coincide. -/
structure Binder where
  /-- The binder's index in the order in which `collect` opened binders. `Result.prefixMap`
  refers to the binder by this index, and `Result.sealedMap` by `parameters.size + id`. -/
  id : Nat
  /-- The binder's user name, which other binders may share. -/
  name : Name

/-- The result of `reify`: closed formula syntax with its equivalence to the source at every
valuation of the free parameters, and the same equivalence stated at the parameter local
constants (`localProof`). Binder metadata contains stable indices, never escaped local
constants. -/
structure Result where
  /-- The declared real parameters, as local constants: parameter `i` is free
  coordinate `i`. -/
  parameters : Array Expr
  /-- Every source binder opened during collection, indexed by `Binder.id`. -/
  binders : Array Binder
  /-- Each entry names a source binder and its normalized kind. Its output
  coordinate is `parameters.size + index`, including copies from iff expansion. -/
  prefixMap : Array (Nat × Quantifier)
  /-- Ring-atom order mapped to parameters followed by source-binder identities. -/
  sealedMap : Array Nat
  /-- The closed `Scoped parameters.size` term before prenex conversion. -/
  scopedFormula : Expr
  /-- The closed `Prenex parameters.size` term `Scoped.toPrenex scopedFormula`. -/
  formula : Expr
  /-- The executable formula that `scopedFormula` denotes, built alongside it
  from the same atom conversions and connectives. Consumers compute with this
  value rather than evaluating `scopedFormula`. A proof whose statement mentions
  `scopedFormula` is checked against the term by the kernel; a verdict that is
  reported without a proof rests on the value being built from the same parts. -/
  scopedValue : Scoped parameters.size
  /-- A function from `Fin parameters.size → ℝ` to the source proposition. -/
  source : Expr
  /-- `∀ ρ, Prenex.toProp formula ρ ↔ source ρ`. -/
  proof : Expr
  /-- The closed `QF parameters.size` term, available when the collected formula has no
  binder. -/
  qf? : Option Expr
  /-- The universal equivalence with `QF` semantics, available when `qf?` is present. -/
  qfProof? : Option Expr
  /-- The valuation of the parameter locals: `append` over `parameters` in order. -/
  valuation : Expr
  /-- `Prenex.toProp formula valuation ↔ P` over the parameter locals, where `P` is the
  source with the selected assumptions as antecedents. The right side of `proof` applied to
  `valuation` expresses `P` through valuation lookups, whose reduction can unfold the `append`
  chain. -/
  localProof : Expr
  /-- The equivalence over the parameter locals with `QF` semantics, available when `qf?` is
  present. -/
  localQfProof? : Option Expr
  /-- The ring budget consumed by the reification. -/
  usage : Reflect.BudgetUsage

/-- The executable prenex formula that `formula` denotes. -/
def Result.formulaValue (r : Result) : Prenex r.parameters.size := r.scopedValue.toPrenex

/-- Structured declines carry the caller's source location. -/
structure Diagnostic where
  /-- The syntax at which the decline is reported (`Config.reference`). -/
  reference : Syntax
  /-- The structured reason for the decline. -/
  reason : Error

/-- The diagnostic text of a decline. -/
def Error.toMessageData : Error → MessageData
  | .unsupported source reason => m!"{reason}{indentExpr source}"
  | .budget reason => reason.toMessageData
  | .exceeded name limit consumed requested =>
      m!"{name} exceeded: limit {limit}, consumed {consumed}, requested {requested}"
  | .providerDeclined reason _ _ => reason.toMessageData
  | .providerFailure reason _ => reason.toMessageData
  | .providerConditions cs => m!"ring provider returned {cs.size} undischarged conditions"
  | .internal reason => m!"proof reconstruction failed: {reason}"

/-- The equivalences of a reification abstracted over an arbitrary free valuation. -/
private structure Universal where
  /-- The source as a function of the valuation, `fun ρ => source ρ`. -/
  source : Expr
  /-- `∀ ρ, Prenex.toProp formula ρ ↔ source ρ`. -/
  proof : Expr
  /-- `∀ ρ, QF.toProp qf ρ ↔ source ρ`, available when the collected formula has no
  binder. -/
  qfProof? : Option Expr

/-- The equivalences of `Universal` at the valuation local `ρ`, abstracted over `ρ`.
The source and the proof over the parameter locals are instantiated at the
coordinates `ρ i`, transported to `ρ` by `Scoped.transport` with the valuation
equality `valuationEqAt`, and composed with `Scoped.toPrenex_correct`, or with
`Scoped.toQF?_correct` for the quantifier-free contract. -/
private def universalAt (params : Array Expr) (source : Expr) (r : ScopedResult)
    (ρ : Expr) : ReifyM Universal := do
  let n := params.size
  let values ← (Array.range n).mapM fun i => do pure (mkApp ρ (← quoteFin n i))
  let sourceSchema ← mkLambdaFVars params source
  let proofSchema ← mkLambdaFVars params r.proof
  let valuationSchema ← mkLambdaFVars params (← valuation params)
  let sourceAt := mkAppN sourceSchema values
  let proofAt := mkAppN proofSchema values
  let valuationAt := mkAppN valuationSchema values
  -- The append chain of the coordinates `ρ i` unfolds to `ρ` coordinatewise; the kernel
  -- checks that, and no tactic case-splits over the `n` coordinates.
  let hv := valuationEqAt (mkNatLit n) valuationAt ρ
  let h := mkAppN (mkConst ``Scoped.transport)
    #[mkNatLit n, r.expr, valuationAt, ρ, sourceAt, hv, proofAt]
  let hn ← mkAppM ``Scoped.toPrenex_correct #[r.expr, ρ]
  let proof ← mkLambdaFVars #[ρ] (← mkAppM ``Iff.trans #[hn, h])
  let qfProof? ← r.qfEq?.mapM fun hqf => do
    -- Relate the two interpretations by `Scoped.toQF?_correct`, from the
    -- equation assembly built alongside the QF syntax.
    let hq ← mkAppM ``Scoped.toQF?_correct #[hqf, ρ]
    mkLambdaFVars #[ρ] (← mkAppM ``Iff.trans #[hq, h])
  return ⟨← mkLambdaFVars #[ρ] sourceAt, proof, qfProof?⟩

/-- `universalAt` at a fresh valuation `ρ : Fin n → ℝ`, with the reifier state threaded
through it; `universalAt` abstracts its equivalences over `ρ`. -/
private def universal (params : Array Expr) (source : Expr) (r : ScopedResult) : ReifyM Universal := do
  let state ← get
  let n : Q(ℕ) := toExpr params.size
  let outcome ← liftM <| withLocalDeclD `ρ q(Fin $n → ℝ) fun ρ =>
    ((universalAt params source r ρ).run state).run
  match outcome with
  | .error e => abort e
  | .ok (u, state) => set state; return u

/-- Check the collected tree's formula-node count, reflect its distinct cleared numerators in
one ring batch, and assemble the formula and its equivalences with the source. -/
private def finish (params : Array Expr) (source : Expr) (tree : Tree) : ReifyM Result := do
  checkNodes tree.nodeCount
  let state ← get
  let allCoords := params ++ state.binders
  let budget := state.budget.initial
  let ringConfig := { state.config.ring with budget }
  let (outcome, conditions) ← Reflect.run (do
    let outcome ← Reflect.ringBatch state.inputs .lex ringConfig
    pure (outcome, ← Reflect.conditions)) ringConfig
  let batch ← match outcome with
    | .success b _ => pure b
    | .declined reason usage => abort (.providerDeclined reason usage conditions)
    | .failure reason => abort (.providerFailure reason conditions)
    | .notApplicable => abort (.unsupported source "no ring provider applies")
  unless conditions.isEmpty do abort (.providerConditions conditions)
  for dimension in Reflect.BudgetDimension.all do
    charge dimension (batch.usage.get dimension)
  let coordIndex := indexMap allCoords
  let sealedMap ← batch.sealed.atoms.mapM fun atom => do
    unless atom.isFVar do
      abort (.unsupported atom "opaque ring atoms are not declared real coordinates")
    match coordIndex[atom]? with
    | some i => pure i
    | none => abort (.unsupported atom "ring atom belongs to a different binder scope")
  let r ← assemble batch params tree
  if r.expr.hasFVar || r.expr.hasMVar then
    abort (.internal "reified syntax contains an escaped local constant or metavariable")
  let ⟨k, value⟩ := r.value
  let value : Scoped params.size ← if h : k = params.size then pure (h ▸ value) else
    abort (.internal "the reified formula's scope differs from the parameters")
  let u ← universal params source r
  let nE := mkNatLit params.size
  let V ← valuation params
  -- Build the stated sides directly so this composition needs no elaborator unification. A
  -- kernel check of the assembled term checks that `r.proof` has the stated sides up to
  -- definitional equality.
  let stated := mkApp3 (mkConst ``Scoped.toProp) nE r.expr V
  let prenex := mkApp3 (mkConst ``Prenex.toProp) nE (mkApp2 (mkConst ``Scoped.toPrenex) nE r.expr) V
  let rProof ← instantiateMVars r.proof
  let localProof := mkApp5 (mkConst ``Iff.trans) prenex stated source
    (mkApp3 (mkConst ``Scoped.toPrenex_correct) nE r.expr V) rProof
  let localQfProof? ← match r.qf?, r.qfEq? with
    | some qf, some hqf => do
      let hq := mkApp5 (mkConst ``Scoped.toQF?_correct) nE r.expr qf (← instantiateMVars hqf) V
      pure <| some <| mkApp5 (mkConst ``Iff.trans) (mkApp3 (mkConst ``QF.toProp) nE qf V) stated
        source hq rProof
    | _, _ => pure none
  let u : Universal := {
    source := ← instantiateMVars u.source
    proof := ← instantiateMVars u.proof
    qfProof? := ← u.qfProof?.mapM instantiateMVars }
  if u.proof.hasFVar || u.source.hasFVar then
    abort (.unsupported source "equivalence depends on an undeclared parameter or local hypothesis")
  if u.proof.hasMVar || u.source.hasMVar || u.qfProof?.any (·.hasMVar) then
    abort (.internal "the returned equivalence contains a metavariable")
  let binders ← state.binders.mapIdxM fun id x => do
    pure { id, name := (← x.fvarId!.getDecl).userName : Binder }
  return {
    parameters := params, binders, prefixMap := tree.prefix false, sealedMap
    scopedFormula := r.expr, scopedValue := value, formula := ← mkAppM ``Scoped.toPrenex #[r.expr]
    source := u.source, proof := u.proof, qf? := r.qf?, qfProof? := u.qfProof?
    valuation := V, localProof, localQfProof?
    usage := (← get).budget.consumed }

/-- The initial fuel for charged steps in `unfoldLets` and `elimLets`. -/
def unfoldNodes : Nat := 262144

/-- The name reported when unfolding fuel is exhausted. Repeated composition, with
`fᵢ₊₁ x := fᵢ (fᵢ x)`, can make the depth of the unfolded term grow exponentially. -/
def unfoldNodesName : String := "nodes visited by unfolding local definitions \
  (uninterruptible-evaluation guard)"

/-- The polling interval, measured in charged unfolding steps. -/
def unfoldPoll : Nat := 1024

/-- An unfolding computation carrying its remaining fuel. -/
abbrev UnfoldM := StateT Nat CoreM

/-- Consume one unit of fuel. Throw `unfoldNodesName` at zero, and poll for heartbeats and
cancellation before consuming a positive multiple of `unfoldPoll`. -/
def UnfoldM.tick : UnfoldM Unit := do
  let n ← get
  if n == 0 then throwError "{unfoldNodesName} exceeded: limit {unfoldNodes}"
  if n % unfoldPoll == 0 then Core.checkSystem "unfolding local definitions"
  set (n - 1)

/-- Substitute `values` in reverse for loose indices `0` through `values.size - 1`, and lower
higher indices by `values.size`. With an empty substitution, return `e`. Each nonempty invocation
skips subterms with no loose index at or above the current binder depth and charges each
remaining pointer-and-depth pair once (`UnfoldM.tick`). Applications in this walk are processed
one argument at a time, with shared spine nodes reusing the cache at the same depth. An
application whose processed function is a lambda after stripping metadata starts a fresh
substitution into the lambda body. -/
partial def instantiateBeta (values : Array Expr) (e : Expr) : UnfoldM Expr :=
  if values.isEmpty then pure e else (go e 0).run' {}
where
  /-- Under `offset` binders, replace indices `offset` through `offset + values.size - 1` in
  reverse order, lifting each replacement over those binders, and lower higher indices by
  `values.size`. Skip a subterm with no loose index at or above `offset`. Cache each processed
  result by pointer and `offset`. At a processed application whose rewritten function is a
  lambda after stripping metadata, substitute the rewritten argument into its body with
  `instantiateBeta`. -/
  go (e : Expr) (offset : Nat) : StateT (Std.HashMap (Sym.ExprPtr × Nat) Expr) UnfoldM Expr := do
    if offset ≥ e.looseBVarRange then return e
    if let some r := (← get)[((⟨e⟩ : Sym.ExprPtr), offset)]? then return r
    UnfoldM.tick
    let n := values.size
    let r ← match e with
      | .bvar i =>
          pure <| if i < offset + n then values[n - 1 - (i - offset)]!.liftLooseBVars 0 offset
            else .bvar (i - n)
      | .app f a => do
          let f ← go f offset
          let a ← go a offset
          if let .lam _ _ b _ := f.consumeMData then instantiateBeta #[a] b else pure (mkApp f a)
      | .lam _ d b _ => pure (e.updateLambdaE! (← go d offset) (← go b (offset + 1)))
      | .forallE _ d b _ => pure (e.updateForallE! (← go d offset) (← go b (offset + 1)))
      | .letE _ t v b _ =>
          pure (e.updateLetE! (← go t offset) (← go v offset) (← go b (offset + 1)))
      | .mdata _ b => pure (e.updateMData! (← go b offset))
      | .proj _ _ b => pure (e.updateProj! (← go b offset))
      | _ => pure e
    modify (·.insert ((⟨e⟩ : Sym.ExprPtr), offset) r)
    return r

/-- Collect the loose bound-variable indices of `e`. A subterm with a loose index at or above
the current binder depth is traversed and charged (`UnfoldM.tick`) at most once per pointer and
depth. -/
partial def looseBVars (e : Expr) : UnfoldM (Std.HashSet Nat) :=
  return (← (go e 0).run ({}, {})).2.2
where
  /-- Adds to the second set each loose bound variable of `e`, under `offset` binders of the
  input, lowered by `offset`. The first set records the pointer-and-offset pairs whose
  traversal has started after the loose-variable-range check. -/
  go (e : Expr) (offset : Nat) :
      StateT (Std.HashSet (Sym.ExprPtr × Nat) × Std.HashSet Nat) UnfoldM Unit := do
    if offset ≥ e.looseBVarRange then return
    if (← get).1.contains ((⟨e⟩ : Sym.ExprPtr), offset) then return
    UnfoldM.tick
    modify fun (seen, found) => (seen.insert ((⟨e⟩ : Sym.ExprPtr), offset), found)
    match e with
    | .bvar i => modify fun (seen, found) => (seen, found.insert (i - offset))
    | .app f a => go f offset; go a offset
    | .lam _ d b _ | .forallE _ d b _ => go d offset; go b (offset + 1)
    | .letE _ t v b _ => go t offset; go v offset; go b (offset + 1)
    | .mdata _ b | .proj _ _ b => go b offset
    | _ => pure ()

/-- Unfold expression `let`s in `e`. At a run of nested `let`s, unfold its values and its final
body, stopping at an already cached body. The run is cached at its entry. Find the values used by
the body or by another used value, instantiate those values from outermost to innermost, and
substitute them into the body. Each substitution uses `instantiateBeta` with its own cache.
Unused values are skipped during instantiation. -/
partial def elimLetsM (e : Expr) : UnfoldM Expr := (go e).run' {}
where
  /-- `e` with its `let`s removed. Results are cached by subterm pointer alone, since the
  unfolding of a subterm does not depend on its binder depth. A run of nested `let`s is read
  up to a body already in the cache, and only the run's entry is cached, so a `let` suffix
  shared by two runs is read again unless it was itself unfolded first. -/
  go (e : Expr) : StateT (Std.HashMap Sym.ExprPtr Expr) UnfoldM Expr := do
    if let some r := (← get)[(⟨e⟩ : Sym.ExprPtr)]? then return r
    let r ← match e with
      | .letE .. => do
        -- The run of nested `let`s at `e`, each value and the body with their own `let`s removed.
        -- The run stops at a body already unfolded, so a suffix already unfolded is not read
        -- again.
        let mut vs := #[]
        let mut b := e
        repeat
          if (← get).contains (⟨b⟩ : Sym.ExprPtr) then break
          let .letE _ _ v body _ := b | break
          UnfoldM.tick
          vs := vs.push (← go v)
          b := body
        let body ← go b
        let k := vs.size
        -- The `let`s used, by level, from the inside out: the body's, then those of each used
        -- value. Under `j` binders, the bound variable `m < j` is the `let` at level `j - 1 - m`.
        let mut used : Std.HashSet Nat := {}
        for m in ← looseBVars body do
          if m < k then used := used.insert (k - 1 - m)
        for i in [0:k] do
          let j := k - 1 - i
          unless used.contains j do continue
          for m in ← looseBVars vs[j]! do
            if m < j then used := used.insert (j - 1 - m)
        let mut values := #[]
        for j in [0:k] do
          let v ← if used.contains j then instantiateBeta values vs[j]! else pure (mkSort .zero)
          values := values.push v
        instantiateBeta values body
      | .app f a => do pure (e.updateApp! (← go f) (← go a))
      | .lam _ d b _ => do pure (e.updateLambdaE! (← go d) (← go b))
      | .forallE _ d b _ => do pure (e.updateForallE! (← go d) (← go b))
      | .mdata _ b => do pure (e.updateMData! (← go b))
      | .proj _ _ b => do pure (e.updateProj! (← go b))
      | _ => pure e
    modify (·.insert ⟨e⟩ r)
    return r

/-- Replace the free variables listed in `ids` by loose bound variables, as `e.abstract xs` does
when `ids[xs[i]] = i` and `n = xs.size`. Free variables are looked up by id. Subterms without
free variables are skipped, and other results are cached by pointer and binder depth. -/
partial def abstractIds (ids : Std.HashMap FVarId Nat) (n : Nat) (e : Expr) : Expr :=
  if ids.isEmpty then e else (go e 0).run' {}
where
  /-- `e`, under `offset` binders of the input, with the local definition of index `i` replaced
  by the loose bound variable `offset + n - i - 1`. A subterm without free variables is
  returned unchanged, and results are cached by subterm pointer and `offset`. -/
  go (e : Expr) (offset : Nat) : StateM (Std.HashMap (Sym.ExprPtr × Nat) Expr) Expr := do
    unless e.hasFVar do return e
    if let some r := (← get)[((⟨e⟩ : Sym.ExprPtr), offset)]? then return r
    let r ← match e with
      | .fvar id => pure (if let some i := ids[id]? then .bvar (offset + n - i - 1) else e)
      | .app f a => do pure (e.updateApp! (← go f offset) (← go a offset))
      | .lam _ d b _ => do pure (e.updateLambdaE! (← go d offset) (← go b (offset + 1)))
      | .forallE _ d b _ => do pure (e.updateForallE! (← go d offset) (← go b (offset + 1)))
      | .letE _ t v b _ =>
          do pure (e.updateLetE! (← go t offset) (← go v offset) (← go b (offset + 1)))
      | .mdata _ b => do pure (e.updateMData! (← go b offset))
      | .proj _ _ b => do pure (e.updateProj! (← go b offset))
      | _ => pure e
    modify (·.insert ((⟨e⟩ : Sym.ExprPtr), offset) r)
    return r

/-- Unfold expression `let`s and the local definitions reached by free-variable references in
`e` or their values. Collect the local definitions and look for a `let` or an occurrence of one
of their ids in `e`. If the search finds neither, return `e`. Otherwise scan the definitions in
reverse context order to find dependencies, then unfold the reached values in context order and
substitute them into `e`. Each value and the final expression use separate abstraction,
`let`-elimination and substitution walks. The fuel `unfoldNodes` bounds calls to `UnfoldM.tick`,
including one per definition in the reverse scan. The initial context scan, expression search,
free-variable collection and `abstractIds` are outside that fuel count. -/
def unfoldLets (e : Expr) : MetaM Expr := do
  let lets := (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.value?.isSome then acc.push d else acc
  let ids : Std.HashSet FVarId := lets.foldl (·.insert ·.fvarId) {}
  if (e.find? fun t => t.isLet || (t.isFVar && ids.contains t.fvarId!)).isNone then return e
  -- Start from the free variables of `e`. A reached definition's instantiated value can refer
  -- only to earlier definitions, so the reverse scan finds its dependencies before reaching
  -- them.
  let mut reached : Std.HashSet FVarId := (collectFVars {} e).fvarIds.foldl (·.insert ·) {}
  let mut used := #[]
  -- Charge one unit per entry in the reverse scan, using the same polling schedule as the
  -- unfolding walks.
  let mut fuel := unfoldNodes
  for d in lets.reverse do
    fuel := (← UnfoldM.tick.run fuel).2
    unless reached.contains d.fvarId do continue
    let v ← instantiateMVars d.value
    reached := (collectFVars {} v).fvarIds.foldl (·.insert ·) reached
    used := used.push (d.fvarId, v)
  let x : UnfoldM Expr := do
    let mut index : Std.HashMap FVarId Nat := {}
    let mut values := #[]
    for (id, v) in used.reverse do
      let n := values.size
      values := values.push (← instantiateBeta values (← elimLetsM (abstractIds index n v)))
      index := index.insert id n
    instantiateBeta values (← elimLetsM (abstractIds index values.size e))
  x.run' fuel

/-- `e` with its own `let`s unfolded as by `unfoldLets`, keeping the local definitions of the
context. A term without `let`s is returned after one search. -/
def elimLets (e : Expr) : MetaM Expr := do
  if (e.find? (·.isLet)).isNone then return e
  (elimLetsM e).run' unfoldNodes

/-- Return `proof` when its inferred type equals `target` by `Expr` equality. Otherwise unfold
the target's `let`s and local definitions with `unfoldLets`, using a type hint if the unfolded
target equals the inferred type. If that comparison fails, try definitional equality with the
original target and return `none` if it fails. Errors from unfolding propagate. A type hint is
checked when the returned term is kernel-checked. -/
def statedAs? (proof target : Expr) : MetaM (Option Expr) := do
  let type ← inferType proof
  if type == target then return some proof
  if type == (← unfoldLets target) then
    return some (mkExpectedPropHint proof target)
  if ← isDefEq type target then return some proof
  return none

/-- Reify a real proposition over the explicitly ordered real parameters.
Selected local hypotheses become visible antecedents; no other hypothesis is used.
All atom differences are reflected together after scope-aware collection. The
returned equivalences are not kernel-checked here: a consumer checks the one it
uses as part of the theorem it builds. -/
def reify (source : Expr) (parameters : Array Expr := #[]) (assumptions : Array Expr := #[])
    (config : Config := {}) : MetaM (Except Diagnostic Result) := do
  let action : ReifyM Result := do
    let source ← instantiateMVars source
    if source.hasMVar then abort (.unsupported source "unresolved source metavariable")
    unless ← isProp source do abort (.unsupported source "expected a proposition")
    let mut seen : Std.HashSet Expr := {}
    for p in parameters do
      unless p.isFVar && !seen.contains p do
        abort (.unsupported p "parameters must be distinct declared real local constants")
      seen := seen.insert p
      if (← p.fvarId!.getDecl).isLet then
        abort (.unsupported p "parameters must be local constants, not local definitions")
      unless ← isDefEq (← inferType p) (mkConst ``Real) do
        abort (.unsupported p "parameters must have type Real")
    let mut proposition := source
    for h in assumptions.reverse do
      let type ← instantiateMVars (← inferType h)
      if type.hasMVar then abort (.unsupported h "unresolved metavariable in a selected assumption")
      unless ← isProp type do abort (.unsupported h "selected assumption is not a proof")
      proposition ← mkArrow type proposition
    for h : i in [:parameters.size] do place parameters[i] i
    collect proposition parameters (finish parameters proposition)
  let outcome ← (action.run { config, budget := .ofBudget config.ring.budget }).run
  return match outcome with
    | .ok (result, _) => .ok result
    | .error reason => .error ⟨config.reference, reason⟩

/-- Elaborator-facing entry point, reporting a structured decline at the supplied source location. -/
def reify! (source : Expr) (parameters : Array Expr := #[]) (assumptions : Array Expr := #[])
    (config : Config := {}) : MetaM Result := do
  match ← reify source parameters assumptions config with
  | .ok result => return result
  | .error diagnostic =>
    throwErrorAt diagnostic.reference "real-formula: {diagnostic.reason.toMessageData}"

/-- A propositional hypothesis of the local context that a decision procedure did not use, and
why. A false verdict reached without it does not refute the goal. -/
structure Dropped where
  /-- The hypothesis, as a local constant. -/
  hyp : Expr
  /-- Why the hypothesis was not used. -/
  reason : MessageData

/-- The propositional hypotheses of the local context other than `skip`, split into those that
reify quantifier-free over `params`, in context order, and the dropped rest. A local definition
or an implementation detail is dropped; auxiliary declarations, such as the declaration being
elaborated, are not hypotheses. -/
def contextHyps (params : Array Expr) (skip : Array FVarId := #[]) :
    MetaM (Array Expr × Array Dropped) := do
  let mut used := #[]
  let skip : FVarIdSet := skip.foldl (·.insert ·) {}
  let mut dropped := #[]
  for d in ← getLCtx do
    if d.isAuxDecl || skip.contains d.fvarId || !(← isProp d.type) then continue
    if d.isLet then
      dropped := dropped.push ⟨d.toExpr, m!"local definitions are not used"⟩
      continue
    if d.isImplementationDetail then
      dropped := dropped.push ⟨d.toExpr, m!"implementation details are not used"⟩
      continue
    match ← reify (← instantiateMVars d.type) params with
    | .ok r =>
        if r.qf?.isSome then used := used.push d.toExpr
        else dropped := dropped.push ⟨d.toExpr, m!"it is not quantifier-free"⟩
    | .error e => dropped := dropped.push ⟨d.toExpr, ← addMessageContext e.reason.toMessageData⟩
  return (used, dropped)

/-- Every propositional hypothesis of the local context other than `skip`, local definitions and
implementation details included, dropped for `reason`. -/
def dropAll (reason : MessageData) (skip : Array FVarId := #[]) : MetaM (Array Dropped) := do
  let skip : FVarIdSet := skip.foldl (·.insert ·) {}
  let mut dropped := #[]
  for d in ← getLCtx do
    if d.isAuxDecl || skip.contains d.fvarId || !(← isProp d.type) then continue
    dropped := dropped.push ⟨d.toExpr, reason⟩
  return dropped

/-- The error of `tactic` for a false verdict `verdict` reached without the hypotheses
`dropped`, if any were dropped: the goal is undecided, and each dropped hypothesis is named with
why it was not used. With nothing dropped the verdict is final and the caller reports it. -/
def undecided? (tactic : String) (verdict : MessageData) (dropped : Array Dropped) :
    MetaM (Option MessageData) := do
  if dropped.isEmpty then return none
  let lines ← dropped.mapM fun d => do
    addMessageContext m!"\n{d.hyp} : {← inferType d.hyp}{indentD d.reason}"
  return some m!"{tactic}: could not decide the goal: without the hypotheses it did not use, \
    {verdict}. The goal may hold under them. Not used:{MessageData.joinSep lines.toList ""}"

end Hex.RealFormula.Reify
