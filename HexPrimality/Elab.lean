/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexPrimality.Construction
public import HexPrimality.Construction
public import Lean

public section

/-!
The `primality` term elaborator and tactic.

`primality n` elaborates to a proof of `Hex.Nat.Prime n` for a literal `n`:
the certificate search runs at elaboration time, in Lean's interpreter, as untrusted code,
and the emitted term applies `prime_of_checkPrimeAt` to the reified
certificate with an `Eq.refl true` slot, so the kernel replays only
`checkPrime` — `O(K log n)` modular and bounded ordinary multiplications,
plus `O(K)` factor-subject comparisons, on the certificate data, never the
search.

Tactic forms: bare `primality` closes a `Hex.Nat.Prime e` goal for a
numeral `e`; `primality n` adds `this : Hex.Nat.Prime n`;
`primality h : n` names it `h`.

For reproducible syntax with no seed argument, the elaborator uses
`Rand.ofSeed n` and `primalityFuel n`, the measured policy cap over
`defaultPrimeFuel n`; the lower `primeCert?` API remains explicitly seeded,
and diagnostics report the seed and fuel if certificate search exhausts its
budget. The companion library may register an
additional `@[tactic primalityTac]` handler for `Nat.Prime` goal shapes;
handlers registered later run first and defer here by throwing
`unsupportedSyntax`.
-/

namespace Hex.PrimalityTactic

open Lean Meta Elab

/-- ABI version of the downstream factor-search registration boundary. -/
meta def searchExtensionVersion : Nat := 3

/-- One downstream partial-factor producer available to elaboration-time
certificate search. The version is checked before the function is used. -/
meta structure SearchExtension where
  /-- Version of the extension ABI implemented by this registration. -/
  version : Nat
  /-- Fully qualified name of the registered partial-factor producer. -/
  factorName : Name

/-- Well-known search-extension constants, checked in deterministic order.
Adding or reordering an entry requires a HexPrimality release. -/
meta def searchExtensionNames : List Name :=
  [`HexIntFactor.PrimalityTactic.extension]

private meta unsafe def evalSearchExtensionUnsafe (n : Name) :
    MetaM SearchExtension :=
  evalConst SearchExtension n

@[implemented_by evalSearchExtensionUnsafe]
private meta opaque evalSearchExtensionCore (n : Name) : MetaM SearchExtension

private meta unsafe def evalFactorSearchUnsafe (n : Name) :
    MetaM Hex.Nat.FactorSearch :=
  evalConst Hex.Nat.FactorSearch n

@[implemented_by evalFactorSearchUnsafe]
private meta opaque evalFactorSearchCore (n : Name) :
    MetaM Hex.Nat.FactorSearch

/-- Registered factor-search extensions present in the environment. Each
declaration's type and ABI version are checked before deterministic dispatch. -/
meta def searchExtensions : MetaM (List SearchExtension) := do
  let env ← getEnv
  let mut found := []
  for n in searchExtensionNames do
    if let some info := env.find? n then
      unless info.type.isConstOf ``SearchExtension do
        throwError "primality: search extension {n} has unexpected type\
            {indentExpr info.type}"
      let ext ← evalSearchExtensionCore n
      unless ext.version = searchExtensionVersion do
        throwError "primality: search extension {n} uses ABI version \
            {ext.version}; expected {searchExtensionVersion}"
      let some factorInfo := env.find? ext.factorName
        | throwError "primality: search extension {n} names missing factor \
            declaration {ext.factorName}"
      unless ← isDefEq factorInfo.type (mkConst ``Hex.Nat.FactorSearch) do
        throwError "primality: factor declaration {ext.factorName} from \
            extension {n} has unexpected type{indentExpr factorInfo.type}"
      found := found ++ [ext]
  return found

/-- ABI version of providers selected before bounded certificate construction. -/
meta def constructionExtensionVersion : Nat := 2

/-- A downstream default construction provider, separate from ordinary search. -/
meta structure ConstructionExtension where
  /-- Version of the bounded-construction registration ABI. -/
  version : Nat
  /-- An ordinary definition at `Hex.Nat.FactorSearch`. -/
  factorName : Name

/-- Fixed discovery order. The first present registration supplies the factor
provider for the entire construction. Changes require a HexPrimality release. -/
meta def constructionExtensionNames : List Name :=
  [`HexIntFactor.PrimalityTactic.constructionExtension]

private meta unsafe def evalConstructionExtensionUnsafe (n : Name) :
    MetaM ConstructionExtension :=
  evalConst ConstructionExtension n

@[implemented_by evalConstructionExtensionUnsafe]
private meta opaque evalConstructionExtension (n : Name) : MetaM ConstructionExtension

/-- Validate a present registration before evaluating its factor provider.
Absence is allowed; malformed registrations are errors, not silent skips. -/
meta def constructionExtension? (n : Name) : MetaM (Option ConstructionExtension) := do
  let env ← getEnv
  let some info := env.find? n | return none
  unless info.type.isConstOf ``ConstructionExtension do
    throwError "primality?: construction extension {n} has unexpected type{indentExpr info.type}"
  let ext ← evalConstructionExtension n
  unless ext.version == constructionExtensionVersion do
    throwError "primality?: construction extension {n} uses ABI version \
      {ext.version}; expected {constructionExtensionVersion}"
  let some factor := env.find? ext.factorName
    | throwError "primality?: construction extension {n} names missing factor declaration {ext.factorName}"
  unless ← isDefEq factor.type (mkConst ``Hex.Nat.FactorSearch) do
    throwError "primality?: factor declaration {ext.factorName} from construction extension \
      {n} has unexpected type{indentExpr factor.type}"
  return some ext

/-- Phase heartbeats and times of optional proof-producing extensions. -/
meta initialize registerTraceClass `hex.primality.suggestion

/-- ABI version of the optional proof-producing suggestion boundary. -/
meta def suggestionVersion : Nat := 1

/-- The goal and Pocklington ledger offered to a proof-producing extension. -/
meta structure SuggestionRequest where
  /-- The numeral whose primality is requested. -/
  subject : Nat
  /-- The goal's original subject expression. -/
  expression : Expr
  /-- The goal predicate, `Nat.Prime` or `Hex.Nat.Prime`. -/
  predicate : Name
  /-- The caller's total Pocklington construction allowance. -/
  constructionLimit : Nat
  /-- Construction attempts already spent; zero before construction. -/
  constructionAttempts : Nat
  /-- The unresolved construction obligation; the subject before construction. -/
  unresolved : Nat
  /-- Whether the producer is consulted before construction runs. -/
  early : Bool

/-- A producer's answer. Neither `declined` nor `exhausted` establishes
compositeness; `proposed` carries a complete replacement tactic. -/
meta inductive SuggestionResult where
  | declined (diagnostic : String)
  | exhausted (diagnostic : String)
  | proposed (replacement : TSyntax `tactic)

/-- A bounded proof-producing extension. It only proposes syntax; the caller
elaborates it and checks the proof in the kernel. -/
meta abbrev SuggestionProducer := SuggestionRequest → MetaM SuggestionResult

/-- A downstream proof-producing registration. -/
meta structure SuggestionExtension where
  /-- Version of the suggestion ABI implemented by this registration. -/
  version : Nat
  /-- A public meta definition of type `SuggestionProducer`. -/
  producer : Name
  /-- Subjects with more bits than this are offered to the producer before
  construction rather than after construction exhausts. -/
  earlyBits : Nat

/-- Fixed discovery order of proof-producing extensions. Adding or reordering
an entry requires a HexPrimality release. -/
meta def suggestionExtensionNames : List Name :=
  [`Hex.ECPP.Auto.suggestionExtension]

private meta unsafe def evalSuggestionExtensionUnsafe (n : Name) :
    MetaM SuggestionExtension :=
  evalConst SuggestionExtension n

@[implemented_by evalSuggestionExtensionUnsafe]
private meta opaque evalSuggestionExtension (n : Name) : MetaM SuggestionExtension

private meta unsafe def evalSuggestionProducerUnsafe (n : Name) :
    MetaM SuggestionProducer :=
  evalConst SuggestionProducer n

@[implemented_by evalSuggestionProducerUnsafe]
private meta opaque evalSuggestionProducer (n : Name) : MetaM SuggestionProducer

/-- Validate a present proof-producing registration before invocation.
Absence is allowed; a malformed registration is an error naming it. -/
meta def suggestionExtension? (n : Name) : MetaM (Option SuggestionExtension) := do
  let env ← getEnv
  let some info := env.find? n | return none
  unless info.type.isConstOf ``SuggestionExtension do
    throwError "primality?: suggestion extension {n} has unexpected type{indentExpr info.type}"
  let ext ← evalSuggestionExtension n
  unless ext.version == suggestionVersion do
    throwError "primality?: suggestion extension {n} uses ABI version \
      {ext.version}; expected {suggestionVersion}"
  let some producer := env.find? ext.producer
    | throwError "primality?: suggestion extension {n} names missing producer {ext.producer}"
  unless ← isDefEq producer.type (mkConst ``SuggestionProducer) do
    throwError "primality?: producer {ext.producer} from suggestion extension {n} \
      has unexpected type{indentExpr producer.type}"
  return some ext

/-- Present proof-producing registrations, validated, in discovery order. -/
meta def suggestionExtensions : MetaM (List SuggestionExtension) :=
  suggestionExtensionNames.filterMapM suggestionExtension?

/-- Heartbeats spent by `act`, for phase evidence. -/
meta def spent {α : Type} (act : Tactic.TacticM α) : Tactic.TacticM (α × Nat) := do
  let beats ← IO.getNumHeartbeats
  let a ← act
  return (a, (← IO.getNumHeartbeats) - beats)

/-- Accept a proposed replacement: elaborate exactly that tactic against a fresh
goal of `target`, reject remaining goals, open terms and unfinished proofs, then
kernel-check one auxiliary theorem synchronously under the caller's limits.
Returns the checked constant. -/
meta def acceptProposal (target : Expr) (replacement : TSyntax `tactic) :
    Tactic.TacticM Expr := do
  let fresh ← mkFreshExprSyntheticOpaqueMVar target
  let (remaining, beats) ← spent do
    try
      Term.withoutErrToSorry <| Tactic.run fresh.mvarId! (Tactic.evalTactic replacement)
    catch e =>
      throwError "primality?: proposed replacement failed to elaborate: {e.toMessageData}"
  trace[hex.primality.suggestion] "elaboration: {beats} heartbeats"
  unless remaining.isEmpty do
    throwError "primality?: proposed replacement left {remaining.length} goals"
  let proof ← instantiateMVars fresh
  if proof.hasMVar || proof.hasFVar then
    throwError "primality?: proposed replacement produced an open proof"
  if proof.hasSorry then
    throwError "primality?: proposed replacement contains an unfinished proof"
  Core.checkSystem "primality? kernel acceptance"
  let (name, beats) ← spent do
    try
      withOptions (Elab.async.set · false) <| mkAuxLemma [] target proof
    catch e =>
      throwError "primality?: kernel rejected the proposed proof: {e.toMessageData}"
  trace[hex.primality.suggestion] "kernel acceptance: {beats} heartbeats"
  return mkConst name

/-- Offer the goal to one registration. State is restored on decline,
exhaustion and error; an accepted proposal returns its checked proof. -/
meta def offerSuggestion (ext : SuggestionExtension) (request : SuggestionRequest)
    (target : Expr) : Tactic.TacticM (Except String (Expr × TSyntax `tactic)) := do
  Core.checkSystem "primality? optional producer"
  let saved ← Tactic.saveState
  try
    let producer ← evalSuggestionProducer ext.producer
    let (result, beats) ← spent do
      try producer request
      catch e => throwError "primality?: producer {ext.producer} failed: {e.toMessageData}"
    let note := s!"{ext.producer} (early {request.early}): {beats} heartbeats"
    match result with
    | .declined d =>
        saved.restore
        trace[hex.primality.suggestion] "{note}, declined"
        return .error s!"{ext.producer} declined: {d}"
    | .exhausted d =>
        saved.restore
        trace[hex.primality.suggestion] "{note}, exhausted"
        return .error s!"{ext.producer} exhausted: {d}"
    | .proposed replacement =>
        trace[hex.primality.suggestion] "{note}, proposed"
        return .ok (← acceptProposal target replacement, replacement)
  catch e =>
    saved.restore
    throw e

/-- Offer the goal to registrations in order until one proposal is accepted,
collecting the others' diagnostics. -/
meta def offerAll (exts : List SuggestionExtension) (request : SuggestionRequest)
    (target : Expr) : Tactic.TacticM (Option (Expr × TSyntax `tactic) × Array String) := do
  let mut notes := #[]
  for ext in exts do
    match ← offerSuggestion ext request target with
    | .ok accepted => return (some accepted, notes)
    | .error note => notes := notes.push note
  return (none, notes)

/-- Select the first registered construction provider before searching, or the
core provider when none is imported. Table primes, composites, invalid sizes
and zero allowances return without inspecting registrations. A single run
shares its allocation across factoring, children and witnesses. -/
meta def construct (n : Nat) (budget : Hex.Nat.ConstructionBudget) :
    MetaM (Except Hex.Nat.Construction.Failure (Hex.Nat.Internal.PrimeCertSuccess n) ×
      List (Name × Nat)) := do
  if n.log2 + 1 ≤ budget.maxBits && !Hex.Nat.isTablePrime n &&
      Hex.Nat.isProbablePrime n && budget.maxAttempts > 0 && budget.maxDepth > 0 then
    for name in constructionExtensionNames do
      let some ext ← constructionExtension? name | continue
      let factor ← evalFactorSearchCore ext.factorName
      return (Hex.Nat.Construction.runTraced n (Hex.Rand.ofSeed n) budget factor,
        [(ext.factorName, budget.maxAttempts)])
  return (Hex.Nat.Construction.runTraced n (Hex.Rand.ofSeed n) budget, [])

/-- `Eq.refl true` as a raw proof slot: the kernel verifies the reified
Bool equation by reduction alone. -/
meta def reflTrue : Expr :=
  mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private meta def certTy : Expr := mkConst ``Hex.Nat.PrimeCert

private meta def natTy : Expr := mkConst ``Nat

private meta def pairTy : Expr :=
  mkApp2 (mkConst ``Prod [.zero, .zero]) natTy certTy

private meta def tripleTy : Expr :=
  mkApp2 (mkConst ``Prod [.zero, .zero]) natTy pairTy

mutual

/-- Reify a certificate as constructor applications over `Nat` literals.
Pure data with no proof slots, so the reifier is total and the kernel
obligations all live in the one `Eq.refl true` slot of the wrapper. -/
meta def reifyPrimeCert : Hex.Nat.PrimeCert → Expr
  | .small n => mkApp (mkConst ``Hex.Nat.PrimeCert.small) (mkNatLit n)
  | .pock n factors =>
      mkApp2 (mkConst ``Hex.Nat.PrimeCert.pock) (mkNatLit n)
        (reifyFactors factors)
  | .pock3 n r s w factors =>
      mkApp5 (mkConst ``Hex.Nat.PrimeCert.pock3) (mkNatLit n) (mkNatLit r)
        (mkNatLit s) (mkNatLit w) (reifyFactors factors)
  | .pock3Sieve n r s w m factors =>
      mkApp6 (mkConst ``Hex.Nat.PrimeCert.pock3Sieve) (mkNatLit n) (mkNatLit r)
        (mkNatLit s) (mkNatLit w) (mkNatLit m) (reifyFactors factors)

/-- Reify a factor list. -/
meta def reifyFactors : List (Nat × Nat × Hex.Nat.PrimeCert) → Expr
  | [] => mkApp (mkConst ``List.nil [.zero]) tripleTy
  | (a, e, c) :: rest =>
      mkApp3 (mkConst ``List.cons [.zero]) tripleTy
        (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) natTy pairTy
          (mkNatLit a)
          (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) natTy certTy
            (mkNatLit e) (reifyPrimeCert c)))
        (reifyFactors rest)

end

/-- Reject open terms: the search and the kernel replay both need a closed
numeral. -/
meta def checkClosed (tactic : String) (e : Expr) : MetaM Unit := do
  if e.hasFVar || e.hasExprMVar then
    throwError "{tactic}: the argument{indentExpr e}\
        \nmust not contain free or meta variables"

/-- Supported bit-length ceiling for every elaboration-time certificate route.
The 512-bit boundary is the largest measured fresh-module rung; changing it
requires new end-to-end search, reification, and kernel-replay evidence. -/
meta def primalityBitBudget : Nat := 512

/-- Maximum recursive fuel passed to elaboration-time certificate search.
The settled default is one unit per input bit, so this is deliberately the same
quantity as the supported input ceiling. Keeping the definitions linked prevents
one policy boundary from changing without the other. -/
meta def primalityFuelBudget : Nat := primalityBitBudget

/-- Maximum Brent restarts at one partial-factor worklist entry on every
elaboration-time certificate route. -/
meta def primalityRhoRestartBudget : Nat := 2

/-- Maximum Brent cycle steps per restart on every elaboration-time
certificate route. -/
meta def primalityRhoStepBudget : Nat := 1 <<< 15

/-- The explicit rho allocation shared by every elaboration-time route. -/
meta def primalitySearchBudget : Hex.Nat.PrimeCertBudget :=
  ⟨primalityRhoRestartBudget, primalityRhoStepBudget, .off⟩

/-- The fuel selected by every elaboration-time certificate route. -/
meta def primalityFuel (n : Nat) : Nat :=
  min (Hex.Nat.defaultPrimeFuel n) primalityFuelBudget

/-- Whether an input is admitted by the common elaboration policy. -/
meta def withinPrimalityBudget (n : Nat) : Bool :=
  decide (n.log2 + 1 ≤ primalityBitBudget)

/-- Enforce the common input-size policy before any certificate search. -/
meta def checkPrimalityPolicy (tactic : String) (n : Nat) : MetaM Unit := do
  let bits := n.log2 + 1
  unless withinPrimalityBudget n do
    throwError "{tactic}: input has {bits} bits; the enforced policy supports \
        at most {primalityBitBudget} bits; raising the ceiling requires new \
        end-to-end benchmark evidence"

/-- Report bounded-search exhaustion without inviting an unbounded fallback. -/
meta def throwPrimalityExhausted {α : Type} (tactic : String) (n attempts fuel : Nat) :
    MetaM α :=
  throwError "{tactic}: certificate search for {n} exhausted after {attempts} \
      attempts (seed {n}, recursive fuel {fuel}, root factor fuel \
      {2 * n.log2 + 8}; policy maximum \
      {primalityFuelBudget} fuel at {primalityBitBudget} bits, \
      {primalityRhoRestartBudget} rho restarts with \
      {primalityRhoStepBudget} steps each); no total primality decision was \
      attempted"

/-- Run the certificate search and emit the checked proof term with `head`
applied to the subject, the reified certificate, and the `Eq.refl true`
slot: `prime_of_checkPrimeAt` here, the companion's `Nat.Prime`-flavoured
wrapper there. The search result is self-checked with the same compiled
`checkPrime` the kernel will replay before anything is emitted. -/
meta def provePrimeWith (head : Name) (tactic : String) (n : Nat)
    (nE : Expr) : MetaM Expr := do
  unless ← isDefEq (mkNatLit n) nE do
    throwError "{tactic}: the argument{indentExpr nE}\
        \nevaluates to {n} but is not definitionally transparent to the \
        elaborator (an imported definition without `@[expose]`?); the kernel \
        could not check the emitted certificate against it"
  checkPrimalityPolicy tactic n
  let fuel := primalityFuel n
  let emit (success : Hex.Nat.Internal.PrimeCertSuccess n) : MetaM Expr := do
    let c := success.cert
    -- Untrusted-search self-check before emitting anything.
    unless c.raw.subject == n && Hex.Nat.checkPrime c.raw do
      throwError "{tactic}: internal error: the found certificate fails \
          its own check; please report this"
    return mkApp3 (mkConst head) nE (reifyPrimeCert c.raw) reflTrue
  let composite : MetaM Expr := do
    match Hex.Nat.defaultBases.find?
        (fun a => !(Hex.Nat.millerRabin n a)) with
    | some a =>
        throwError "{tactic}: {n} is not prime \
            (Miller-Rabin witness {a})"
    | none =>
        throwError "{tactic}: {n} is not prime"
  match Hex.Nat.Internal.primeCertCountedWith? primalitySearchBudget n
      (Hex.Rand.ofSeed n) fuel with
  | .error f =>
      match f.stop with
      | .composite => composite
      | .exhausted =>
          let mut attempts := f.attempts
          let mut r := f.rand
          for ext in (← searchExtensions) do
            let factor ← evalFactorSearchCore ext.factorName
            match Hex.Nat.Internal.primeCertCountedUsing? factor
                primalitySearchBudget n r fuel with
            | .ok success => return ← emit success
            | .error f =>
                attempts := attempts + f.attempts
                r := f.rand
                -- A producer cannot issue this verdict directly; retain this
                -- branch defensively for composites found while recursively
                -- certifying the factors it supplied.
                if f.stop = .composite then
                  return ← composite
          throwPrimalityExhausted tactic n attempts fuel
  | .ok success => emit success

/-- `provePrimeWith` at the Mathlib-free wrapper: the proof term for
`Hex.Nat.Prime n`. -/
meta def provePrime (tactic : String) (n : Nat) (nE : Expr) : MetaM Expr :=
  provePrimeWith ``Hex.Nat.prime_of_checkPrimeAt tactic n nE

/-- Elaborate a `primality` argument to its numeral and proof. -/
meta def elabPrimalityArgument (t : Syntax) : Term.TermElabM Expr := do
  let nE ← Term.elabTerm t (some (mkConst ``Nat))
  Term.synthesizeSyntheticMVarsNoPostponing
  let nE ← instantiateMVars nE
  checkClosed "primality" nE
  let some n ← getNatValue? nE
    | throwError "primality: the argument{indentExpr nE}\
        \nis not a natural-number numeral"
  provePrime "primality" n nE

/-- `primality n` elaborates to a proof of `Hex.Nat.Prime n` for a literal
`n`. -/
syntax (name := primalityTerm) "primality" term:max : term

/-- Elaborator for the Mathlib-free `primality n` term syntax. -/
@[term_elab primalityTerm] meta def elabPrimality : Term.TermElab :=
  fun stx expectedType? => do
    match stx with
    | `(primality $t) => do
        let e ← elabPrimalityArgument t
        Term.ensureHasType expectedType? e
    | _ => Elab.throwUnsupportedSyntax

/-- Try to close a goal of the form `Hex.Nat.Prime e`; return `false` when
the goal has a different shape. -/
meta def goalPrime (goal : MVarId) : Tactic.TacticM Bool := do
  goal.withContext do
    let tgt ← instantiateMVars (← goal.getType)
    unless tgt.getAppFn.isConstOf ``Hex.Nat.Prime && tgt.getAppNumArgs == 1 do
      return false
    let nE := tgt.appArg!
    checkClosed "primality" nE
    let some n ← getNatValue? nE
      | throwError "primality: the goal{indentExpr tgt}\
          \nis not about a natural-number numeral"
    let proof ← provePrime "primality" n nE
    goal.assign proof
    Tactic.replaceMainGoal []
    return true

/-- Tactic forms of `primality`: bare `primality` closes a
`Hex.Nat.Prime e` goal; `primality n` adds the proof as `this`;
`primality h : n` names it `h`. -/
syntax (name := primalityTac)
  "primality" (atomic(ident " : "))? (term:max)? : tactic

/-- Evaluator for the Mathlib-free `primality` tactic forms. -/
@[tactic primalityTac] meta def evalPrimalityTac : Tactic.Tactic :=
  fun stx => do
    match stx with
    | `(tactic| primality) => do
        let goal ← Tactic.getMainGoal
        if ← goalPrime goal then
          return
        -- Defer `Nat.Prime` goal shapes to the companion's handler on the
        -- same syntax kind rather than erroring here.
        let tgt ← instantiateMVars (← goal.getType)
        if tgt.getAppFn.isConstOf `Nat.Prime then
          Elab.throwUnsupportedSyntax
        throwError "primality: expected a goal of the form \
            `Hex.Nat.Prime n` for a numeral `n` (the companion library \
            extends this to `Nat.Prime`)"
    | `(tactic| primality $t:term) => do
        let proof ← Tactic.withMainContext do
          elabPrimalityArgument t
        Tactic.liftMetaTactic fun g => do
          let ty ← inferType proof
          let (_, g) ← (← g.assert `this ty proof).intro1P
          return [g]
    | `(tactic| primality $_h:ident :) =>
        throwError "primality: expected a natural-number term after the colon"
    | `(tactic| primality $h:ident : $t:term) => do
        let proof ← Tactic.withMainContext do
          elabPrimalityArgument t
        Tactic.liftMetaTactic fun g => do
          let ty ← inferType proof
          let (_, g) ← (← g.assert h.getId ty proof).intro1P
          return [g]
    | _ => Elab.throwUnsupportedSyntax

/-- Render a literal using the same expression reifier as ordinary proof
emission. Full names and fixed pretty-printing options make the suggestion
independent of namespace openings and display settings. -/
meta def certificateSyntax (cert : Hex.Nat.PrimeCert) : MetaM Term :=
  withOptions (fun _ =>
    Lean.Std.Format.format.width.set (pp.fullNames.set {} true) 100) do
    PrettyPrinter.delab (reifyPrimeCert cert)

/-- The complete finite construction resource description used in diagnostics. -/
meta def constructionDescription (b : Hex.Nat.ConstructionBudget)
    (provider : Option String := none) (registered : Bool := false) : String :=
  let factoring := match provider with
    | some name =>
        let kind := if registered then "registered" else "explicit"
        let continuation := if b.factor.pMinusOneStage2 then
          "; bounded p-minus-one stage 2 requested" else ""
        s!"{kind} factor provider {name} (its per-attempt bounds apply){continuation}"
    | none => s!"p-minus-one bounds {b.factor.smoothBounds} at bases \
        {b.factor.smoothBases}, {if b.factor.pMinusOneStage2 then "stage 2 at eight times bounds up to 4096, " else ""}{b.factor.primeBudget.rhoRestarts} rho restarts with \
        {b.factor.primeBudget.rhoSteps} steps, ECM bounds [] and 0 curves"
  s!"maximum {b.maxBits} bits, recursive depth {b.maxDepth}, total attempts {b.maxAttempts}, factor fuel \
    {b.factor.factorFuel}, {factoring}, witness \
    bases {b.witnessBases} then {b.randomWitnesses} random candidates, \
    at most {b.maxFactors} factors and {b.maxSubsets} subsets, sieve bound at most {b.maxSieveBound}"

private meta unsafe def evalCertificateUnsafe (e : Expr) : MetaM Hex.Nat.PrimeCert :=
  evalExpr Hex.Nat.PrimeCert (mkConst ``Hex.Nat.PrimeCert) e

@[implemented_by evalCertificateUnsafe]
private meta opaque evalCertificate (e : Expr) : MetaM Hex.Nat.PrimeCert

/-- Evaluate an explicitly supplied, closed producer as untrusted code. Only its
literal result reaches the proof; neither the producer nor its imports are
needed to replay the suggestion. -/
meta def suppliedCertificate (stx : Term) (n : Nat) : Term.TermElabM Hex.Nat.PrimeCert := do
  let e ← Term.withoutErrToSorry do
    Term.elabTermEnsuringType stx (mkConst ``Hex.Nat.PrimeCert)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  checkClosed "primality? using" e
  if e.hasSorry then
    throwError "primality? using: the supplied expression contains an unfinished proof"
  let cert ← evalCertificate e
  unless cert.subject == n do
    throwError "primality? using: certificate subject is {cert.subject}; expected {n}"
  unless Hex.Nat.checkPrime cert do
    throwError "primality? using: certificate for {n} failed checkPrime"
  return cert

private meta unsafe def evalProducerUnsafe (e : Expr) : MetaM Hex.Nat.FactorSearch :=
  evalExpr Hex.Nat.FactorSearch (mkConst ``Hex.Nat.FactorSearch) e

@[implemented_by evalProducerUnsafe]
private meta opaque evalProducer (e : Expr) : MetaM Hex.Nat.FactorSearch

private meta def suppliedFactor (stx : Term) : Term.TermElabM Hex.Nat.FactorSearch := do
  let e ← Term.withoutErrToSorry do
    Term.elabTermEnsuringType stx (mkConst ``Hex.Nat.FactorSearch)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  checkClosed "primality? factor" e
  if e.hasSorry then
    throwError "primality? factor: the supplied expression contains an unfinished proof"
  evalProducer e

/-- Explicitly select an untrusted factor provider for bounded construction. -/
syntax (name := primalitySuggestFactorTac) "primality?"
  " (" &"factor" " := " term ")" (" (" &"maxAttempts" " := " num ")")? : tactic

/-- Construct a reusable certificate with an optional total attempt limit. -/
syntax (name := primalitySuggestTac) "primality?"
  (atomic(" (" &"maxAttempts" " := ") num ")")?
  (" (" &"pMinusOneStage2" " := " ident ")")? : tactic

/-- Check and render an explicitly selected closed certificate producer. -/
syntax (name := primalitySuggestUsingTac) "primality?" " using " term : tactic

set_option hygiene false in
/-- Shared goal handler for core and companion `primality?` registrations. -/
meta def suggestPrime (predicate head : Name) (stx : Syntax) : Tactic.TacticM Unit := do
  let goal ← Tactic.getMainGoal
  goal.withContext do
    let tgt ← instantiateMVars (← goal.getType)
    unless tgt.getAppFn.isConstOf predicate && tgt.getAppNumArgs == 1 do
      Elab.throwUnsupportedSyntax
    let nE := tgt.appArg!
    checkClosed "primality?" nE
    let n? ← (evalNat nE).run
    -- Imported arithmetic instances may hide the operations from `evalNat`.
    -- Normalize only that fallback; keep the original expression in the proof.
    let n? ← match n? with
      | some n => pure (some n)
      | none => (evalNat (← whnf nE)).run
    let some n := n?
      | throwError "primality?: the goal{indentExpr tgt}\n\
          is not about a natural-number numeral"
    unless ← isDefEq nE (mkNatLit n) do
      throwError "primality?: the input must be definitionally transparent"
    let mut budget := Hex.Nat.constructionBudget
    match stx with
    | `(tactic| primality? $[(maxAttempts := $limit:num)]?
        $[(pMinusOneStage2 := $flag:ident)]?) =>
      if let some limit := limit then
        budget := { budget with maxAttempts := limit.getNat }
      if let some flag := flag then
        unless flag.getId == `true || flag.getId == `false do
          throwErrorAt flag "expected true or false"
        budget := { budget with factor := { budget.factor with
          pMinusOneStage2 := flag.getId == `true } }
    | `(tactic| primality? (factor := $_:term) $[(maxAttempts := $limit:num)]?) =>
      if let some limit := limit then
        budget := { budget with maxAttempts := limit.getNat }
    | `(tactic| primality? using $_:term) => pure ()
    | _ => Elab.throwUnsupportedSyntax
    if n.log2 + 1 > budget.maxBits then
      throwError "primality?: input has {n.log2 + 1} bits; construction limit is {budget.maxBits} bits"
    -- Only ordinary `primality?` with a nonzero allowance may consult the
    -- optional proof-producing extensions; absent registrations cost nothing.
    let ordinary := match stx with
      | `(tactic| primality? $[(maxAttempts := $_:num)]? $[(pMinusOneStage2 := $_:ident)]?) => true
      | _ => false
    let extensions ← if ordinary && budget.maxAttempts > 0 then suggestionExtensions else pure []
    let request (early : Bool) (attempts unresolved : Nat) : SuggestionRequest :=
      { subject := n, expression := nE, predicate, constructionLimit := budget.maxAttempts,
        constructionAttempts := attempts, unresolved, early }
    -- A registration may ask for large subjects before construction runs.
    -- Each registration is consulted at most once.
    let (early, late) := if Hex.Nat.isProbablePrime n then
        extensions.partition (n.log2 + 1 > ·.earlyBits)
      else ([], extensions)
    let (offered, notes) ← offerAll early (request true 0 n) tgt
    let result ← match offered with
      | some accepted => pure (Sum.inr accepted)
      | none => match stx with
      | `(tactic| primality? using $source:term) => do pure (Sum.inl (← suppliedCertificate source n))
      | _ => do
        let factor ← match stx with
          | `(tactic| primality? (factor := $source:term)) => suppliedFactor source
          | `(tactic| primality? (factor := $source:term) (maxAttempts := $_:num)) =>
              suppliedFactor source
          | _ => pure Hex.Nat.Construction.factorSearch
        let provider := match stx with
          | `(tactic| primality? (factor := $source:term)) => some source.raw.prettyPrint.pretty
          | `(tactic| primality? (factor := $source:term) (maxAttempts := $_:num)) =>
              some source.raw.prettyPrint.pretty
          | _ => none
        let description := constructionDescription budget provider
        let (result, allocations) ← if provider.isSome then
          pure (Hex.Nat.Construction.runTraced n (Hex.Rand.ofSeed n) budget factor, [])
        else construct n budget
        let description := match allocations with
          | [] => description
          | (name, _) :: _ => constructionDescription budget (some name.toString) true
        let allocation := if allocations.isEmpty then "" else
          s!"; construction provider {allocations.map fun (name, allowance) => s!"{name} allocated {allowance} attempts"}"
        match result with
        | .error f =>
            if f.stop == .composite then
              throwError "primality?: {n} is not prime"
            let unresolved := f.obligation.getD n
            let (offered, misses) ← offerAll late (request false f.attempts unresolved) tgt
            match offered with
            | some accepted => pure (Sum.inr accepted)
            | none =>
              let extra := String.join ((notes ++ misses).toList.map (s!"; " ++ ·))
              throwError "primality?: certificate construction for {n} exhausted after \
                {f.attempts} attempts (seed {n}; {description}{allocation}); unresolved \
                obligation {unresolved}{extra}"
        | .ok success =>
            let cert := success.cert.raw
            unless cert.subject == n && Hex.Nat.checkPrime cert do
              throwError "primality?: the constructed certificate failed its check"
            pure (Sum.inl cert)
    let (proof, replacement) ← match result with
      | .inr accepted => pure accepted
      | .inl cert => do
        let literal ← certificateSyntax cert
        let name := mkIdent ((← unresolveNameGlobalAvoidingLocals? head
          (fullNames := true)).getD head)
        pure (mkApp3 (mkConst head) nE (reifyPrimeCert cert) reflTrue,
          ← `(tactic| exact $name (c := $literal) (by decide +kernel)))
    goal.assign proof
    Tactic.replaceMainGoal []
    withOptions (fun _ =>
        Lean.Std.Format.format.width.set (pp.fullNames.set {} true) 100) do
      Meta.Tactic.TryThis.addSuggestion stx replacement

/-- Core certificate-literal suggestion handler. -/
@[tactic primalitySuggestTac, tactic primalitySuggestUsingTac, tactic primalitySuggestFactorTac] meta def evalPrimalitySuggest : Tactic.Tactic :=
  suggestPrime ``Hex.Nat.Prime ``Hex.Nat.prime_of_checkPrimeAt

end Hex.PrimalityTactic
