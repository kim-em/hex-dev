/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Lean.Elab.Command
public import Lean.Meta.Reduce
public meta import Lean.Meta.Reduce
public meta import Lean.Meta.Check
public import Lean.Meta.Tactic.Simp
public meta import Lean.Meta.Tactic.Simp.Main
public import Lean.Util.CollectAxioms
public import HexRealClosure.Packing
public import HexRealClosure.ValueSigns
public import HexRealClosure.InverseReplay

public meta section

/-!
# Kernel-checked evaluation of algebraic-number computations

Metaprograms that evaluate a Boolean computation over `Element` values by kernel reduction,
discovering and supplying the facts it needs. `assemble` reduces an expression and returns either a
kernel-checked Boolean equation or the stuck `Element.missing`, `Element.missingPacking`,
`Element.missingSign` or `Element.missingInverse` application that blocks it (`Outcome`), and
throws on incomplete input or any other reduction result; `missingRedex` and `kernelMissing?`
locate that application, and `request` turns it into a `Request` naming the context, polynomial and `EvidenceKind`. `collect` and
`collectMany` repeat this, asking a supplier for each requested fact (`collectMany` first records a
request whose context matches no inventory and stops with a missing outcome); `collect` returns a
`Collection` holding the facts used, and `collectMany` returns `Collections`, holding the typed
`Inventory` array, the outcome and the requests. Both stop with a missing outcome when fuel runs out
or the supplier returns `none`. Every proof is audited for `sorry` and axioms (`auditProof`) and
checked by the kernel (`kernelCheck`, `registerFact`) before use.
-/

namespace Hex.RealClosure.Algebraic.KernelReplay
open Lean Meta

/-- An actual checked Boolean equation, or the demanded missing-fact
application that prevented checking either Boolean value. -/
inductive Outcome where
  | checked (value : Bool) (proof : Expr) (axioms : Array Name)
  | missing (application : Expr)

/-- The demanded boundary: a scalar sign fact (`Element.missing`, from `Element.pack`), an
original packing record (`Element.missingPacking`, from `Element.replayPack`), or an input's
cached sign or inverse equation. Suppliers retain the actual operand. -/
inductive EvidenceKind where
  | scalar
  | coefficient
  | valueSign
  | inverse
  deriving BEq

/-- The record type that answers a request of this kind. -/
def EvidenceKind.record : EvidenceKind → Name
  | .scalar => ``SignFact
  | .coefficient => ``Packing
  | .valueSign => ``ValueSign
  | .inverse => ``InverseFact

/-- The literal polynomial and immutable owner of a demanded record. Input
sign and inverse requests retain the exact value, without repacking it. -/
structure Request where
  context : Expr
  polynomial : Expr
  kind : EvidenceKind := .coefficient
  value : Option Expr := none

def request (application : Expr) : MetaM Request := do
  if application.getAppFn.isConstOf ``Element.missingSign ||
      application.getAppFn.isConstOf ``Element.missingInverse then
    let value := application.getAppArgs.back!
    let element ← withTransparency .all (whnf (← inferType value))
    unless element.getAppFn.isConstOf ``Element do
      throwError "unexpected cached-sign value type {element} for {value}"
    let inverse := application.getAppFn.isConstOf ``Element.missingInverse
    let polynomial ← mkAppM (if inverse then ``Element.inverseCandidate else ``Element.polynomial)
      #[value]
    let kind : EvidenceKind := if inverse then .inverse else .valueSign
    return { context := element.getAppArgs.back!, polynomial, kind, value := some value }
  let packing := application.getAppFn.isConstOf ``Element.missingPacking
  unless packing || application.getAppFn.isConstOf ``Element.missing do
    throwError "expected a missing coefficient fact"
  let type ← inferType application
  unless type.getAppFn.isConstOf ``Subtype && type.getAppArgs.size == 2 do
    throwError "unexpected missing coefficient type"
  let element := type.getAppArgs[0]!
  unless element.getAppFn.isConstOf ``Element do
    throwError "unexpected algebraic element type"
  let kind : EvidenceKind := if packing then .coefficient else .scalar
  return { context := element.getAppArgs.back!, polynomial := application.getAppArgs.back!, kind }

private initialize auditedConstants : EnvExtension (PHashMap Name (Array Name)) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- Loaded-closure axioms of imported constants, keyed by the imported constant's name
only. Imported declarations are immutable, so an entry stays valid in every descendant
environment. No constant of the current file is ever entered, so axioms local to the file
are always re-checked by `auditedAxioms`. -/
private initialize importedAxiomsExt : EnvExtension (NameMap (Array Name)) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- State of one walk over imported declarations, following `Lean.CollectAxioms.collect`
(Tarjan's strongly connected components for dependency cycles). -/
private structure ImportedWalk where
  seen : NameMap (Array Name)
  axioms : NameSet := {}
  index : NameMap Nat := {}
  stack : Array Name := #[]
  lowlink : Nat := 0

/-- Collect the axioms in the loaded part of an imported constant's closure, as
`Lean.collectAxiomsCore` does, but sharing one cache across calls: separate
`collectAxiomsCore` calls re-walk the shared imported closure each time (lean4#17198). An
imported axiom whose original kind is not `axiom` is a declaration whose body is not loaded;
it is skipped. Only imported constants are recorded in the cache. -/
private partial def walkImported (environment : Environment) (c : Name) :
    StateM ImportedWalk Unit := do
  let s ← get
  if let some r := s.seen.find? c then
    modify fun s => { s with axioms := r.foldl (·.insert ·) s.axioms }
    return
  if let some i := s.index.find? c then
    modify fun s => { s with lowlink := min s.lowlink i }
    return
  let savedAxioms := s.axioms
  let savedLowlink := s.lowlink
  let idx := s.stack.size
  modify fun s => { s with
    axioms := {}, lowlink := idx, index := s.index.insert c idx, stack := s.stack.push c }
  let visit (e : Expr) : StateM ImportedWalk Unit :=
    e.getUsedConstants.forM (walkImported environment)
  match environment.checked.get.find? c with
  | some (.axiomInfo v) =>
      -- A theorem, definition or opaque declaration whose body is not loaded is hidden.
      unless (getOriginalConstKind? environment c).any (· matches .thm | .defn | .opaque) do
        modify fun s => { s with axioms := s.axioms.insert c }
      visit v.type
  | some (.defnInfo v) => visit v.type *> visit v.value
  | some (.thmInfo v) => visit v.type *> visit v.value
  | some (.opaqueInfo v) => visit v.type *> visit v.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo v) => visit v.type
  | some (.recInfo v) => visit v.type
  | some (.inductInfo v) => visit v.type *> v.ctors.forM (walkImported environment)
  | none => pure ()
  let s ← get
  let result := s.axioms.toArray.qsort Name.lt
  if s.lowlink == idx then
    let members := s.stack.extract idx
    modify fun s => { s with
      seen := members.foldl (init := s.seen) fun seen member =>
        if environment.isImportedConst member then seen.insert member result else seen
      index := members.foldl (init := s.index) (·.erase ·)
      stack := s.stack.shrink idx }
  modify fun s => { s with
    axioms := result.foldl (·.insert ·) savedAxioms
    lowlink := min savedLowlink s.lowlink }

/-- The loaded-closure axioms of an imported constant (see `walkImported`). -/
private def importedAxioms (name : Name) : MetaM (Array Name) := do
  let environment ← getEnv
  unless environment.isImportedConst name do
    return (← collectAxiomsCore name).axioms
  let cache := importedAxiomsExt.getState environment
  if let some axioms := cache.find? name then return axioms
  let ((), walk) := (walkImported environment name).run { seen := cache }
  modifyEnv (importedAxiomsExt.setState · walk.seen)
  return walk.seen.find? name |>.getD (walk.axioms.toArray.qsort Name.lt)

-- Environment scoping is essential: a declaration and all its dependencies
-- are immutable in descendants of the environment that checked them. Rollback
-- discards entries even when an unchanged declaration later refers to a reused
-- dependency name.
--
-- Imported declarations go through `importedAxioms`, which reports the axioms of
-- the loaded part of their closure as `collectAxiomsCore` does (with one cache
-- shared across calls; per-call `collectAxiomsCore` re-walks the shared imported
-- closure each time, lean4#17198); every such axiom must be ordinary. Under
-- the module system imported theorem bodies and non-exposed definitions are not
-- loaded, and those `unresolved` names are accepted without rejection: each
-- hidden body is the responsibility of the upstream module that checked it, and
-- `#print axioms`, the kernel check and `lake check` still cover the final
-- theorem transitively. Cached entries therefore hold the loaded-part closure.
private partial def auditedAxioms (name : Name) (active : NameSet := {}) : MetaM (Array Name) := do
  let environment ← getEnv
  if let some axioms := auditedConstants.getState environment |>.find? name then return axioms
  -- Imported declarations use `importedAxioms` (see above). A recursive local
  -- dependency uses `collectAxiomsCore`, never a provisional empty cache entry:
  -- every retained entry must contain its whole loaded axiom closure.
  let axioms ← if environment.isImportedConst name then importedAxioms name
    else if active.contains name then
      (·.axioms) <$> collectAxiomsCore name
    else do
      let dependencies ← match environment.checked.get.find? name with
        | some (.defnInfo info) => pure (some (info.type.getUsedConstants ++ info.value.getUsedConstants))
        | some (.thmInfo info) => pure (some (info.type.getUsedConstants ++ info.value.getUsedConstants))
        | some (.opaqueInfo info) => pure (some (info.type.getUsedConstants ++ info.value.getUsedConstants))
        | some (.ctorInfo info) => pure (some info.type.getUsedConstants)
        | some (.recInfo info) => pure (some info.type.getUsedConstants)
        | some (.inductInfo info) => pure (some (info.type.getUsedConstants ++ info.ctors.toArray))
        | _ => pure none
      let some dependencies := dependencies | (·.axioms) <$> collectAxiomsCore name
      let mut result := #[]
      let active := active.insert name
      for dependency in dependencies do
        for axiomName in ← auditedAxioms dependency active do
          unless result.contains axiomName do result := result.push axiomName
      pure (result.qsort Name.lt)
  for axiomName in axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
      throwError "unexpected axiom {axiomName} through {name}"
  if !environment.isImportedConst name && (environment.checked.get.find? name).isSome then
    modifyEnv fun environment => auditedConstants.modifyState environment (·.insert name axioms)
  return axioms

/-- The ordinary axioms of a complete proof and its statement, rejecting any other axiom
found in the loaded environment. Hidden imported proof bodies are accepted without
inspection (see `auditedAxioms`); `#print axioms`, the kernel check and `lake check`
still cover the final theorem. -/
def auditProof (proof type : Expr) : MetaM (Array Name) := do
  let began ← IO.getNumHeartbeats
  if proof.hasSorry || proof.hasMVar || type.hasSorry || type.hasMVar then
    throwError "incomplete proof"
  let mut axioms : Array Name := #[]
  -- This application only joins the trees for constant traversal; the
  -- original proof and type still go to the kernel. One fold preserves their
  -- first occurrence order while visiting shared nodes and names once.
  let constants := (mkApp proof type).getUsedConstants
  for decl in constants do
    for axiomName in (← auditedAxioms decl) do
      if !axioms.contains axiomName then axioms := axioms.push axiomName
  if let some path ← IO.getEnv "HEX_NATIVE_ASSEMBLY_TRACE" then
    IO.FS.withFile path .append fun handle => do
      handle.putStrLn s!"proof audit: constants={constants.size} heartbeats={((← IO.getNumHeartbeats) - began) / 1000}"
      handle.flush
  return axioms

/-- The universe parameters of a theorem's statement and proof, in order of occurrence. -/
def levelParamsOf (type proof : Expr) : List Name :=
  collectLevelParams (collectLevelParams {} type) proof |>.params.toList

/-- Check a closed theorem with the ordinary kernel, over the universe parameters of its
statement and proof, without adding it to the environment. -/
def kernelCheck (name : Name) (type proof : Expr) : MetaM Unit := do
  let options := (← getOptions).setBool `debug.skipKernelTC false
  let levelParams := levelParamsOf type proof
  ofExceptKernelException <| ((← getEnv).toKernelEnv.addDecl options
    (.thmDecl { name, levelParams, type, value := proof })).map (fun _ => ())

/-- Whether `e` is a literal or a constructor application. -/
def isConstructorForm (e : Expr) : MetaM Bool := do
  if e.isLit then return true
  let some name := e.getAppFn.constName? | return false
  return (← getEnv).find? name matches some (.ctorInfo _)

/-- Kernel weak-head normal form in the current local context. -/
def kernelWhnf (e : Expr) : MetaM Expr := do
  ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)

/-- Weak-head normal form at `.all` transparency, finished by the kernel where
`Meta.whnf` stops at a recursor application. `Meta.whnf` does not apply the
auxiliary recursor of a nested inductive (such as `BaseContext.Syntax.rec_1`)
to a `List` constructor, and leaves some major premises undecided. The kernel
reduces both; each step it takes is one iota reduction or one major premise. -/
partial def whnfDecided (e : Expr) : MetaM Expr := do
  let w ← withTransparency .all (whnf e)
  let some name := w.getAppFn.constName? | return w
  let some (.recInfo info) := (← getEnv).find? name | return w
  let index := info.getMajorIdx
  unless index < w.getAppNumArgs do return w
  let major := w.getArg! index
  let mut reduced ← whnfDecided major
  unless ← isConstructorForm reduced do
    reduced ← kernelWhnf major
  unless ← isConstructorForm reduced do return w
  let applied := mkAppN w.getAppFn (w.getAppArgs.set! index reduced)
  let next ← kernelWhnf applied
  if next == applied then return applied
  whnfDecided next

/-- `Meta.reduce` with `whnfDecided` as its weak-head step. A head that only
becomes a lambda or a constructor projection after `whnfDecided` is reduced
again, so retained descriptor data is fully normalized. -/
partial def reduceDecided (e : Expr) : MetaM Expr :=
  let rec visit (e : Expr) : MonadCacheT Expr Expr MetaM Expr :=
    checkCache e fun _ => Core.withIncRecDepth do
      if ← isType e then return e
      if ← isProof e then return e
      let e ← whnfDecided e
      match e with
      | .app .. =>
        let f ← visit e.getAppFn
        if f.isLambda then return ← visit (f.betaRev e.getAppRevArgs)
        let info ← getFunInfoNArgs f e.getAppNumArgs
        let mut args := e.getAppArgs
        for i in [:args.size] do
          if h : i < info.paramInfo.size then
            if info.paramInfo[i].isExplicit then args ← args.modifyM i visit
          else
            args ← args.modifyM i visit
        return mkAppN f args
      | .lam .. => lambdaTelescope e fun xs body => do mkLambdaFVars xs (← visit body)
      | .forallE .. => forallTelescope e fun xs body => do mkForallFVars xs (← visit body)
      | .proj n i struct =>
        let struct ← visit struct
        if ← isConstructorForm struct then
          if let some field ← projectCore? struct i then return ← visit field
        return mkProj n i struct
      | _ => return e
  visit e |>.run

/-- Store exact data bindings and a scalar-sign proof in one checked theorem.
The restored fact uses its semantic conjunct. Kernel failures are returned with
their actual exception constructor; callers must propagate resource errors.
The environment is committed only after the restored fact is also checked. -/
def registerFact (fact : Expr) : MetaM (Except Kernel.Exception Expr) := do
  if fact.hasSorry || fact.hasMVar || fact.hasFVar then
    throwError "incomplete fact"
  let factType ← inferType fact
  unless factType.getAppFn.isConstOf ``SignFact do
    throwError "expected a scalar sign fact"
  let context := factType.getAppArgs.back!
  let originalPolynomial ← mkAppM ``SignFact.polynomial #[fact]
  let polynomial ← reduceDecided originalPolynomial
  let originalSign ← mkAppM ``SignFact.sign #[fact]
  let claimed ← reduceDecided originalSign
  let semantic ← mkEq (← mkAppM ``Context.signPoly #[context, polynomial]) claimed
  let type ← mkAppM ``And #[← mkEq polynomial originalPolynomial,
    ← mkAppM ``And #[← mkEq claimed originalSign, semantic]]
  let proof ← mkAppM ``And.intro #[← mkEqRefl polynomial,
    ← mkAppM ``And.intro #[← mkEqRefl claimed, ← mkAppM ``SignFact.checked #[fact]]]
  let _ ← auditProof proof type
  let name ← mkAuxDeclName `__kernelReplaySign
  let options := (← getOptions).setBool `debug.skipKernelTC false
  let levelParams := levelParamsOf type proof
  let env ← match (← getEnv).addDeclCore
      (Core.getMaxHeartbeats options).toUSize (maxRecDepth.get options).toUSize
      (.thmDecl { name, levelParams, type, value := proof }) none (doCheck := true) with
    | .error exception => return .error exception
    | .ok env => pure env
  let restored : Except Kernel.Exception Expr ← withEnv env do
    -- Projections reuse the checked semantic conjunct without supplying
    -- proposition arguments that require the original data to reduce again.
    let semanticProof :=
      Expr.proj ``And 1 (Expr.proj ``And 1 (mkConst name (levelParams.map mkLevelParam)))
    let restored ← mkAppM ``SignFact.mk #[polynomial, claimed, semanticProof]
    let equationType ← mkEq restored restored
    let equation ← mkEqRefl restored
    let _ ← auditProof equation equationType
    match (← getEnv).toKernelEnv.addDecl options
        (.thmDecl {
          name := `__kernelReplayRegisteredFact
          levelParams := levelParamsOf equationType equation
          type := equationType
          value := equation }) with
    | .error exception => return .error exception
    | .ok _ => return .ok restored
  match restored with
  | .error exception => return .error exception
  | .ok restored =>
    setEnv env
    return .ok restored

/-- Only a declaration type mismatch permits trying the other Boolean value.
Timeouts and other kernel failures remain errors. -/
def acceptKernel {α : Type} (checked : Except Kernel.Exception α) : MetaM Bool :=
  match checked with
  | .ok _ => pure true
  | .error (.declTypeMismatch _ _ _) => pure false
  | .error exception => throwKernelException exception

/-- Follow demanded projections and recursor scrutinees, never lambda bodies.
The returned application retains its exact context and polynomial arguments. -/
partial def missingRedex (expression : Expr) : MetaM (Option Expr) :=
  withIncRecDepth do
    let expression ← withOptions (fun options => smartUnfolding.set options false) do
      withTransparency .all (whnf expression)
    if expression.getAppFn.isConstOf ``Element.missing ||
        expression.getAppFn.isConstOf ``Element.missingPacking ||
        expression.getAppFn.isConstOf ``Element.missingSign ||
        expression.getAppFn.isConstOf ``Element.missingInverse then
      -- Authenticate the actual polynomial key or stored operand only after
      -- its coefficient packings are known. An outer missing operation can
      -- otherwise conceal an unrecorded inverse in that key or operand.
      -- Equality forces the finite literal input
      -- without following unused branches or lambda bodies.
      let polynomial := expression.getAppArgs.back!
      let equality ← mkEq polynomial polynomial
      -- A carrier without an available decision dictionary retains the old
      -- outer missing request; dependency reduction failures still propagate.
      let decisionInstance ← try
        synthInstance (mkApp (mkConst ``Decidable) equality)
      catch _ => return some expression
      let decision := mkAppN (mkConst ``decide) #[equality, decisionInstance]
      if let some prerequisite ← missingRedex decision then return some prerequisite
      return some expression
    match expression with
    | .proj _ _ value => missingRedex value
    | .mdata _ value => missingRedex value
    | .app .. =>
      if let .proj .. := expression.getAppFn then return ← missingRedex expression.getAppFn
      if let .const name levels := expression.getAppFn then
        let args := expression.getAppArgs
        if let .recInfo recursor ← getConstInfo name then
          if let some major := args[recursor.getMajorIdx]? then
            -- `Meta.whnf` leaves a nested-inductive auxiliary recursor stuck
            -- on a constructor; the kernel takes that iota step.
            let head ← withOptions (fun options => smartUnfolding.set options false) do
              withTransparency .all (whnf major)
            if ← isConstructorForm head then
              let reduced ← kernelWhnf expression
              if reduced != expression then return ← missingRedex reduced
            return ← missingRedex major
        if let .defnInfo definition ← getConstInfo name then
          let body := definition.value.instantiateLevelParams definition.levelParams levels
          return ← missingRedex (body.beta args)
      return none
    | _ =>
      return none

/-- Follow the kernel's own reduction of projections and recursor major
premises to a stuck missing operation. `Meta.whnf` can evaluate a different
path from the kernel's, for example around decidable equality, so a missing
operation that blocks the kernel check may be invisible to `missingRedex`. -/
partial def kernelMissing? (expression : Expr) : MetaM (Option Expr) := withIncRecDepth do
  let expression ← kernelWhnf expression
  match expression with
  | .proj _ _ value => kernelMissing? value
  | _ =>
    match expression.getAppFn with
    | .proj _ _ value => kernelMissing? value
    | .const name _ =>
      if name == ``Element.missing || name == ``Element.missingPacking ||
          name == ``Element.missingSign || name == ``Element.missingInverse then
        return some expression
      let .recInfo recursor ← getConstInfo name | return none
      let some major := expression.getAppArgs[recursor.getMajorIdx]? | return none
      kernelMissing? major
    | _ => return none

/-- The demanded missing operation, found by `missingRedex`, or else on the
kernel's reduction path and then processed by `missingRedex`. -/
def missingBoundary (expression : Expr) : MetaM (Option Expr) := do
  if let some redex ← missingRedex expression then return some redex
  let some stuck ← kernelMissing? expression | return none
  missingRedex stuck

/-- Discover a demanded missing record before checking a Boolean result.
Missing outcomes assert no equation, so their simplification equation is
never used or checked. Complete expressions are checked with the ordinary
kernel: the simplification equation is audited and kernel checked once, as
part of the returned proof. This function uses no native coefficient
evaluation. The caller must retain the supplied-fact packing boundary to
prevent sign production during reduction. -/
def assemble (expression : Expr) (context : Simp.Context) :
    MetaM (Outcome × Simp.Stats) := do
  if expression.hasSorry || expression.hasMVar || expression.hasFVar then
    throwError "incomplete input"
  let (simplified, stats) ← Meta.simp expression context
  if let some redex ← missingRedex simplified.expr then
    return (.missing redex, stats)
  let options := (← getOptions).setBool `debug.skipKernelTC false
  let env := (← getEnv).toKernelEnv
  for candidate in [true, false] do
    let result := mkConst (if candidate then ``Bool.true else ``Bool.false)
    let proposition ← mkEq simplified.expr result
    let decisionInstance ← synthInstance (mkApp (mkConst ``Decidable) proposition)
    let decision := mkAppN (mkConst ``decide) #[proposition, decisionInstance]
    let comparisonType ← mkEq decision (mkConst ``Bool.true)
    let reflexivity ← mkEqRefl (mkConst ``Bool.true)
    let checked := env.addDecl options
      (.thmDecl {
        name := `__kernelReplayReduction
        levelParams := levelParamsOf comparisonType reflexivity
        type := comparisonType
        value := reflexivity })
    if ← acceptKernel checked then
      let equation ← simplified.getProof' expression
      let resultProof := mkAppN (mkConst ``of_decide_eq_true)
        #[proposition, decisionInstance, reflexivity]
      let proof := mkAppN (mkConst ``Eq.trans [.succ .zero])
        #[mkConst ``Bool, expression, simplified.expr, result, equation, resultProof]
      let type ← mkEq expression result
      let axioms ← auditProof proof type
      kernelCheck `__kernelReplayProof type proof
      return (.checked candidate proof axioms, stats)
  let some redex ← missingBoundary simplified.expr
    | throwError "unproved result without a demanded missing-fact boundary: {simplified.expr}"
  return (.missing redex, stats)

/-- Collection retains the actual finite fact list used in the final check.
Missing outcomes include the unresolved request; they establish no Boolean
result and make no completeness claim. -/
structure Collection where
  facts : Expr
  outcome : Outcome
  requests : Array Request

/-- Audit and kernel check a collection program applied to its initial
evidence once, before discovery. `assemble` checks a simplification equation
only inside a returned proof, so this keeps a missing outcome from carrying
an unchecked program or initial inventory. -/
private def checkInput (input : Expr) : MetaM Unit := do
  let equation ← mkEq input input
  let proof ← mkEqRefl input
  let _ ← auditProof proof equation
  kernelCheck `__kernelReplayCollectionInput equation proof

/-- Producer-side collection follows the demanded computations of the actual
checker. The supplier may produce evidence; `assemble` itself never does.
The program and initial facts, and each supplied fact, are closed, audited
and kernel checked before use. Fuel bounds a faulty supplier that repeatedly
supplies irrelevant facts. -/
def collect (fuel : Nat) (program initial : Expr) (context : Simp.Context)
    (supply : Request → MetaM (Option Expr)) : MetaM Collection := do
  if program.hasSorry || program.hasMVar || program.hasFVar ||
      initial.hasSorry || initial.hasMVar || initial.hasFVar then
    throwError "incomplete collection input"
  checkInput (mkApp program initial)
  go fuel initial #[]
where
  go (remaining : Nat) (facts : Expr) (requests : Array Request) : MetaM Collection := do
    let (outcome, _) ← assemble (mkApp program facts) context
    match outcome with
    | .checked .. => return ⟨facts, outcome, requests⟩
    | .missing application =>
      let needed ← request application
      let requests := requests.push needed
      match remaining with
      | 0 => return ⟨facts, outcome, requests⟩
      | n + 1 =>
        let some fact ← supply needed | return ⟨facts, outcome, requests⟩
        if fact.hasSorry || fact.hasMVar || fact.hasFVar then
          throwError "incomplete supplied fact"
        let type ← mkEq fact fact
        let proof ← mkEqRefl fact
        let _ ← auditProof proof type
        kernelCheck `__kernelReplayCollectedFact type proof
        let facts ← mkAppM ``List.cons #[fact, facts]
        go n facts requests

/-- One typed finite evidence list. Scalar signs, original packings, stored-value
signs and inverse equations have distinct types. Entries may have different coefficient
carriers; their expressions are never cast to a common mathematical carrier. -/
structure Inventory where
  facts : Expr

/-- Check closed fact data, including its semantic proof, with the ordinary
kernel before adding it to the appropriate typed inventory. -/
private def checkFact (fact : Expr) : MetaM Expr := do
  if fact.hasSorry || fact.hasMVar || fact.hasFVar then
    throwError "incomplete supplied fact"
  let type ← inferType fact
  unless type.getAppFn.isConstOf ``SignFact || type.getAppFn.isConstOf ``Packing ||
      type.getAppFn.isConstOf ``ValueSign || type.getAppFn.isConstOf ``InverseFact do
    throwError "expected a scalar sign fact, packing, stored-value sign or inverse record"
  let equation ← mkEq fact fact
  let proof ← mkEqRefl fact
  let _ ← auditProof proof equation
  kernelCheck `__kernelReplayInventoryFact equation proof
  return type

private def inventoryType (inventory : Inventory) : MetaM Expr := do
  let facts := inventory.facts
  if facts.hasSorry || facts.hasMVar || facts.hasFVar then
    throwError "incomplete fact inventory"
  let type ← withTransparency .all (whnf (← inferType facts))
  unless type.getAppFn.isConstOf ``List && type.getAppArgs.size == 1 do
    throwError "expected a typed fact list"
  let element := type.getAppArgs[0]!
  unless element.getAppFn.isConstOf ``SignFact || element.getAppFn.isConstOf ``Packing ||
      element.getAppFn.isConstOf ``ValueSign || element.getAppFn.isConstOf ``InverseFact do
    throwError "expected a scalar sign, packing, stored-value sign or inverse list"
  let equation ← mkEq facts facts
  let proof ← mkEqRefl facts
  let _ ← auditProof proof equation
  kernelCheck `__kernelReplayInventory equation proof
  return element

/-- Preserve the inventories actually used by a multi-field check. Each request
retains its exact context, even when another field has the same label. -/
structure Collections where
  inventories : Array Inventory
  outcome : Outcome
  requests : Array Request

/-- Collect demanded intermediate facts in several coefficient fields. The
program takes one typed list argument per inventory. The supplier may produce
certificates; replay instead supplies only recorded certificates. Every returned
fact is kernel checked and can enter only a list with its exact evidence type. Original-packing programs use `Element.replayPack` throughout
the recorded operations; the returned inventories retain initial records as
well as every collected raw request, including constant and zero packing.
Scalar-sign and original-packing misses stop at different opaque boundaries and
are requested with different kinds, each retaining its original polynomial key.
Stored-value and inverse requests retain their boundary kind and operand. A
supplied record enters an inventory only when its kind and owner match the request.
Fuel bounds irrelevant evidence. This function does not reconstruct contexts. -/
def collectMany (fuel : Nat) (program : Expr) (initial : Array Inventory)
    (context : Simp.Context) (supply : Request → Array Inventory → MetaM (Option Expr)) :
    MetaM Collections := do
  if program.hasSorry || program.hasMVar || program.hasFVar then
    throwError "incomplete collection program"
  let mut types := #[]
  for inventory in initial do
    let type ← inventoryType inventory
    for previous in types do
      if ← isDefEq previous type then throwError "duplicate coefficient inventory"
    types := types.push type
  let expression := mkAppN program (initial.map Inventory.facts)
  check expression
  unless ← isDefEq (← inferType expression) (mkConst ``Bool) do
    throwError "collection program must return Bool with these inventories"
  checkInput expression
  go fuel initial types #[]
where
  go (remaining : Nat) (inventories : Array Inventory) (types : Array Expr)
      (requests : Array Request) : MetaM Collections := do
    let expression := mkAppN program (inventories.map Inventory.facts)
    let (outcome, _) ← assemble expression context
    match outcome with
    | .checked .. => return ⟨inventories, outcome, requests⟩
    | .missing application =>
      let needed ← request application
      let requests := requests.push needed
      let mut candidates : Array Nat := #[]
      for i in [:types.size] do
        let declared := types[i]!.getAppArgs.back!
        if declared == needed.context || (← isDefEq declared needed.context) then
          candidates := candidates.push i
      if candidates.isEmpty then return ⟨inventories, outcome, requests⟩
      match remaining with
      | 0 => return ⟨inventories, outcome, requests⟩
      | n + 1 =>
        let some fact ← supply needed inventories
          | return ⟨inventories, outcome, requests⟩
        let type ← checkFact fact
        let expected := needed.kind.record
        unless type.getAppFn.isConstOf expected do
          let short (name : Name) : String := match name with
            | .str _ last => last
            | _ => name.toString
          throwError "supplied record has kind {short type.getAppFn.constName!}; \
            the request needs {short expected}"
        unless ← isDefEq type.getAppArgs.back! needed.context do
          throwError "supplied record belongs to a different owner"
        let mut selected := none
        for i in candidates do
          if ← isDefEq type types[i]! then
            selected := some i
            break
        let some slot := selected
          | throwError "no inventory of the requested kind for this owner"
        let some inventory := inventories[slot]?
          | throwError "coefficient inventory index mismatch"
        let facts ← mkAppM ``List.cons #[fact, inventory.facts]
        go n (inventories.set! slot ⟨facts⟩) types requests

end Hex.RealClosure.Algebraic.KernelReplay
