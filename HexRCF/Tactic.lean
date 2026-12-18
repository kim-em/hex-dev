/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRCF.Reify
public meta import HexRCF.DecisionCheck
public meta import HexRCF.Tick

public section

/-!
# The `rcf` tactic

The tactic runs certificate construction as compiled meta code, embeds the
result as literal data, and closes true goals only through the kernel-facing
Boolean checker and its soundness theorem. False verdicts are diagnostics.
-/

namespace Hex.RCF

open Lean Elab Tactic Meta

/-- An optional handler either declines the source syntax, reports a terminal
failure (including false verdicts and exhausted/rejected replay), or proposes
an ordinary proof of the original goal. -/
meta inductive HandlerResult where
  /-- This handler does not recognize the source syntax. -/
  | declined
  /-- Recognized syntax failed; no subsequent handler may run. -/
  | failed (message : MessageData)
  /-- A candidate proof, checked by the base before goal assignment. -/
  | proved (proof : Expr)

/-- Optional coefficient solvers receive the unchanged source target. -/
meta abbrev Handler := Expr → MetaM HandlerResult

private meta initialize handlerExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.flatten
    addEntryFn := fun entries name => entries.push name
  }

meta initialize registerBuiltinAttribute {
  name := `rcf_handler
  descr := "register an optional closed-coefficient handler for rcf"
  applicationTime := .afterCompilation
  add := fun decl stx kind => do
    ensureAttrDeclIsMeta `rcf_handler decl kind
    Attribute.Builtin.ensureNoArgs stx
    unless kind == AttributeKind.global do
      throwAttrMustBeGlobal `rcf_handler kind
    let info ← getConstInfo decl
    unless info.levelParams.isEmpty do
      throwError "rcf_handler: {decl} must be monomorphic"
    unless ← MetaM.run' <| isDefEq info.type (mkConst ``Handler) do
      throwAttrDeclNotOfExpectedType `rcf_handler decl info.type (mkConst ``Handler)
    modifyEnv fun env => handlerExt.addEntry env decl
}

/-- Registered declaration names, deduplicated and sorted by `Name.lt`.
Lookup order is independent of attribute and import order. -/
meta def handlerNames : CoreM (Array Name) := do
  return (handlerExt.getState (← getEnv)).qsort Name.lt |>.eraseReps

private meta unsafe def evalHandlerUnsafe (name : Name) : MetaM Handler :=
  evalConst Handler name

@[implemented_by evalHandlerUnsafe]
private meta opaque evalHandler (name : Name) : MetaM Handler

private meta def ordinaryAxiom (name : Name) : Bool :=
  [``propext, ``Classical.choice, ``Quot.sound].contains name

/-- Local declarations whose whole dependency closure passed `checkAxioms`.
The state lives in the environment, so a rolled-back declaration takes its
entry with it and a name added again later is checked again. -/
private meta initialize admittedExt : EnvExtension NameSet ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- Visit each local dependency once within one admission check. Imported
closures use Lean's authoritative module inventories, including hidden bodies.
Local declarations admitted by an earlier check in this environment are not
visited again. -/
private meta partial def checkConstant (handler : Name) (environment : Environment)
    (root current : Name) : StateRefT NameSet MetaM Unit := do
  let seen : NameSet ← get
  if seen.contains current || (admittedExt.getState environment).contains current then return
  modify fun (seen : NameSet) => seen.insert current
  if (environment.getModuleIdxFor? current).isSome then
    for dependency in ← collectAxioms current do
      unless ordinaryAxiom dependency do
        throwError "rcf: handler {handler} proposed a proof using forbidden axiom {dependency} (through {root})"
    return
  let visit (expression : Expr) := expression.getUsedConstants.forM fun dependency =>
    checkConstant handler environment root dependency
  match environment.checked.get.find? current with
  | some (.axiomInfo info) =>
      unless ordinaryAxiom current do
        throwError "rcf: handler {handler} proposed a proof using forbidden axiom {current} (through {root})"
      visit info.type
  | some (.defnInfo info) => visit info.type; visit info.value
  | some (.thmInfo info) => visit info.type; visit info.value
  | some (.opaqueInfo info) => visit info.type; visit info.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo info) => visit info.type
  | some (.recInfo info) => visit info.type
  | some (.inductInfo info) =>
      visit info.type
      info.ctors.forM (checkConstant handler environment root)
  | none => pure ()

/-- Optional solvers may depend only on Lean's standard logical axioms.
Imported dependency inventories also cover theorem bodies hidden by modules. -/
meta def checkAxioms (name : Name) (proof : Expr) : MetaM Unit := do
  profileitM Exception "rcf axiom dependency check" (← getOptions) do
    let proof ← instantiateMVars proof
    -- Universe metavariables do not hide declarations in an inventory probe.
    -- Expression metavariables can hide arbitrary proof dependencies.
    if proof.hasExprMVar then throwError "rcf: handler {name} returned an unresolved proof"
    let environment ← getEnv
    let ((), seen) ← (proof.getUsedConstants.forM fun constant =>
      checkConstant name environment constant constant).run ({} : NameSet)
    -- Admit only after the whole check succeeds: a visit that reached a
    -- declaration still in progress is clean only once that one is. A walk
    -- that met an absent name admits nothing, since a declaration added under
    -- that name later is part of every visited closure that reached it.
    let isLocal (constant : Name) := (environment.getModuleIdxFor? constant).isNone
    let admitted := admittedExt.getState environment
    unless seen.any fun constant => isLocal constant && (environment.checked.get.find? constant).isNone do
      let fresh := seen.foldl (init := #[]) fun fresh constant =>
        if isLocal constant && !admitted.contains constant then fresh.push constant else fresh
      -- Changing the environment resets Lean's caches; do it only to add entries.
      unless fresh.isEmpty do
        modifyEnv (admittedExt.setState · (fresh.foldl NameSet.insert admitted))

/-- Screen closed expression data before native evaluation or proof acceptance.
Local hypotheses remain permitted; unresolved and nonstandard dependencies do not. -/
meta def checkExpr (name : Name) (expression : Expr) : MetaM Expr := do
  let expression ← instantiateMVars expression
  if expression.hasMVar then throwError "rcf: {name} contains unresolved metavariables"
  checkAxioms name expression
  let usesUnsafe ← profileitM Exception "rcf unsafe dependency check" (← getOptions) do
    pure ((← getEnv).hasUnsafe expression)
  if usesUnsafe then
    throwError "rcf: {name} uses an unsafe declaration"
  return expression

/-- Accept only a closed ordinary proof of the exact target. Agreement cannot
assign caller metavariables; a fresh uncached theorem checks the candidate
against its target in the kernel and exposes all transitive dependencies. -/
meta def checkProof (name : Name) (target proof : Expr)
    (category : String := "rcf proof") : MetaM Expr := withNewMCtxDepth do
  let proof ← instantiateMVars proof
  if proof.hasMVar then
    throwError "rcf: handler {name} returned an unresolved proof"
  let proof := ShareCommon.shareCommon' proof
  let agrees ← profileitM Exception (category ++ " goal agreement") (← getOptions) do
    withNewMCtxDepth <| isDefEq (← inferType proof) target
  unless agrees do
    throwError "rcf: handler {name} proposed a proof of a different goal"
  checkAxioms name proof
  let usesUnsafe ← profileitM Exception "rcf unsafe dependency check" (← getOptions) do
    pure ((← getEnv).hasUnsafe proof)
  if usesUnsafe then
    throwError "rcf: handler {name} proposed a proof using an unsafe declaration"
  let proof ← profileitM Exception (category ++ " candidate check") (← getOptions) do
    withOptions (fun opts => debug.skipKernelTC.set (Elab.async.set opts false) false) do
      mkAuxTheorem target proof (zetaDelta := true) (cache := false)
  let .thmInfo _ ← withoutExporting <| getConstInfo proof.getAppFn.constName!
    | throwError "rcf: handler {name} proposed a candidate that did not close as a theorem"
  checkAxioms name proof
  return proof

/-- Try handlers transactionally. Successful handlers retain auxiliary
proof declarations but cannot export assignments to the target's metavariables.
Exceptions and structured failures are terminal; only `declined` continues. -/
private meta def dispatchHandlers (target : Expr)
    (reason : Reify.UnsupportedCoefficient) : MetaM Expr := do
  for name in ← handlerNames do
    let saved ← saveState
    let (result, _) ← tryFinally' (do
        let info ← getConstInfo name
        unless info.levelParams.isEmpty && (← isDefEq info.type (mkConst ``Handler)) do
          throwError "rcf: invalid handler signature for {name}"
        let handler ← evalHandler name
        match ← withOptions (debug.skipKernelTC.set · false) <| handler target with
        | .proved proof => pure (HandlerResult.proved (← instantiateMVars proof))
        | .failed message => pure (.failed (← addMessageContext message))
        | .declined => pure .declined)
      (fun result => do
        match result with
        | some (.proved _) =>
            modify fun state => { state with
              mctx := saved.meta.mctx
              postponed := saved.meta.postponed
              zetaDeltaFVarIds := saved.meta.zetaDeltaFVarIds }
        | _ => saved.restore)
    match result with
    | .declined => pure ()
    | .failed message => throwError message
    | .proved proof => return ← checkProof name target proof "rcf handler"
  throwError reason.message

/-- Whether a cell participates in the sentence's quantifier fold. -/
private meta def relevantCell (sentence : Sentence) (data : CellsCert)
    (cell : Cell data.isolations.intervals.size) : Bool :=
  match sentence, data.iocCmps with
  | .forallReal _, _ | .existsReal _, _ => true
  | .forallIoc a b _, some cmps | .existsIoc a b _, some cmps =>
      Cell.meetsIocOn a b cmps cell
  | _, none => false

/-- Locate the first checked universal counterexample cell. -/
private meta def failingCell? (sentence : Sentence) (data : CellsCert) :
    Option (Cell data.isolations.intervals.size) :=
  let commonPolys := dedupPolys sentence.polys
  let formulaPolys := dedupPolys sentence.formula.polys
  (Cell.all data.isolations.intervals.size).find? fun cell =>
    relevantCell sentence data cell &&
      data.signs.evalCellWith? commonPolys formulaPolys sentence data.isolations cell ==
        some false

/-- Bit length above which a diagnostic shows a rational by its leading digits:
decimal conversion is quadratic in the bit length and does not poll heartbeats or
cancellation. -/
private meta def renderBits : Nat := 4096

/-- The five leading decimal digits of `n / d` at decimal exponent `e`, that is
`⌊n / (d * 10 ^ (e - 4))⌋`. -/
private meta def leadDigits (n d : Nat) (e : Int) : Nat :=
  if e ≥ 4 then n / (d * 10 ^ (e - 4).toNat) else n * 10 ^ (4 - e).toNat / d

/-- The decimal exponent `e` of a positive `n / d`, with `10 ^ e ≤ n / d < 10 ^ (e + 1)`:
the bit lengths give it to within one, and `leadDigits` corrects it. -/
private meta def decimalExponent (n d : Nat) : Int := Id.run do
  -- `1292913986 / 2 ^ 32` is `log₁₀ 2` to within `10⁻⁹`.
  let mut e := ((n.log2 : Int) - d.log2) * 1292913986 / 2 ^ 32
  for _ in [0:4] do
    let lead := leadDigits n d e
    if lead ≥ 100000 then e := e + 1
    else if lead < 10000 then e := e - 1
    else break
  return e

/-- `q` in a diagnostic: exact below `renderBits` bits; otherwise its sign, five
truncated leading digits, decimal exponent and bit lengths, computed by
multiplication and division only. -/
private meta def renderRat (q : Rat) : MessageData :=
  let n := q.num.natAbs
  if n.log2 < renderBits && q.den.log2 < renderBits then m!"{q}" else
  let e := decimalExponent n q.den
  let lead := leadDigits n q.den e
  let sign := if q.num < 0 then "-" else ""
  let size := if q.den == 1 then s!"{n.log2 + 1}-bit integer"
    else s!"{n.log2 + 1}-bit numerator, {q.den.log2 + 1}-bit denominator"
  m!"{sign}{lead / 10000}.{lead / 1000 % 10}{lead / 100 % 10}{lead / 10 % 10}{lead % 10}…\
    e{e} ({size})"

/-- Render the sample or isolating interval attached to a cell (`renderRat`). -/
private meta def describeCell (data : CellsCert)
    (cell : Cell data.isolations.intervals.size) : MessageData :=
  match cell with
  | .open cut =>
      m!"open cell at dyadic sample {renderRat (data.isolations.openPoint cut |>.toRat)}"
  | .root i =>
      let interval := data.isolations.intervals[i]
      m!"root cell isolated in ({renderRat interval.lower.toRat}, \
        {renderRat interval.upper.toRat}]"

/-- Diagnostic for a checked false verdict. False results never enter the
proof-producing path. -/
private meta def falseMessage (sentence : Sentence)
    (certificate : Certificate) : MessageData :=
  match sentence with
  | .existsReal _ | .existsIoc _ _ _ =>
      "rcf: the existential sentence is false. Every relevant decomposition\n\
        cell was checked and found false, so there is no witness"
  | .forallReal _ | .forallIoc _ _ _ =>
      match certificate with
      | .cells data =>
          match failingCell? sentence data with
          | some cell => m!"rcf: the universal sentence is false on the {describeCell data cell}"
          | none => "rcf: the universal sentence is false on a checked decomposition cell"
      | .noRoots _ | .constants =>
          "rcf: the universal sentence is false on the sole open cell at dyadic sample 0"
      | .emptyIoc =>
          "rcf: internal error: an empty-domain universal produced false"

/-- Construct the proof for a supported true sentence. The compiled builder
selects evidence, while `Certificate.check` and `check_sound` are the only
certificate trust boundary. -/
private meta def proveRational (target : Expr) (reflected : Reify.SentenceResult) : MetaM Expr := do
  -- The reifier's own literal, not a rebuild by `sentenceExpr`: a parsed atom
  -- keeps the `ofCoeffs` form `rcf_ring` needs, so a rebuilt sentence would
  -- differ there, and checking the two defeq unfolds the trimming in Meta, past
  -- the default `maxRecDepth` from degree 40. The check below is syntactic.
  let sentence := reflected.expr
  unless ← Reify.sentenceMatches reflected.sentence sentence do
    throwError "rcf: internal reification mismatch"
  let tick ← Reify.tickEIO
  let some result ← (build?EIO tick reflected.sentence : EIO Exception _)
    | throwError "rcf: certificate construction failed"
  -- `verdict` comes from the builder's `Certificate.replay?` call on
  -- `certificate`; the kernel check below is the only trust boundary.
  unless result.verdict do
    throwError (falseMessage reflected.sentence result.certificate)
  let certificate ← Reify.certificateExpr result.certificate
  -- The kernel evaluates `Certificate.check sentence certificate` when it
  -- checks `Eq.refl true` against `check … = true`. Assigning
  -- `Lean.reflBoolTrue` directly avoids the `Decidable` wrapper of
  -- `mkDecideProof` (reports/hexrcf-kernel-replay.md).
  let sound := mkApp3 (mkConst ``check_sound) sentence certificate reflBoolTrue
  let proof ← mkAppM ``Iff.mp #[reflected.proof, sound]
  unless ← isDefEq (← inferType proof) target do
    throwError "rcf: internal final proof mismatch"
  return proof

/-- Prove a rational goal without dispatching coefficient handlers. Unsupported
syntax and unsuccessful proof attempts restore the metavariable state. -/
meta def proveRationalGoal (target : Expr) : MetaM Expr := do
  let saved ← saveState
  let (proof, _) ← tryFinally' (do
    proveRational target (← Reify.reifySentence target))
    (fun result => unless result.isSome do saved.restore)
  return proof

/-- Prove a rational goal, or dispatch only a typed closed-coefficient decline.
Every unsuccessful attempt restores its metavariable state, including runtime
exceptions. Existing rational search and replay remain terminal. -/
meta def proveGoal (target : Expr) : MetaM Expr := do
  let saved ← saveState
  let (proof, _) ← tryFinally' (do
    match ← (Reify.recognizeSentence target).run with
    | .ok reflected => proveRational target reflected
    | .error reason => do
        saved.restore
        dispatchHandlers target reason)
    (fun result => unless result.isSome do saved.restore)
  return proof

/-- Decide a supported singly quantified univariate real polynomial goal by
building and replaying a literal certificate. -/
syntax (name := rcfTac) "rcf" : tactic

/-- Elaborate `rcf` by constructing and replaying a checked certificate. -/
@[tactic rcfTac] meta def evalRCFTac : Tactic := fun stx => do
  match stx with
  | `(tactic| rcf) =>
      let saved ← saveState
      let _ ← tryFinally' (do
        let goal ← getMainGoal
        goal.withContext do
          let target ← instantiateMVars (← goal.getType)
          let proof ← proveGoal target
          goal.assign proof
        replaceMainGoal [])
        (fun result => unless result.isSome do saved.restore)
  | _ => throwUnsupportedSyntax

end Hex.RCF
