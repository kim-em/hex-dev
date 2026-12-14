/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexRCF.RealCoefficients.AlgebraicRoot
public meta import Lean.Meta.Sym.ExprPtr
public meta import HexRCF.RealCoefficients.Tactic
public meta import HexRCF.RealCoefficients.SquareRoot
public meta import HexRCF.RealCoefficients.RationalRoot
public meta import HexRCF.RealCoefficients.CommonPresentation
public meta import HexBerlekampZassenhaus.QuadraticNormRecover
public meta import HexBerlekampZassenhausTheory.FactorTactic

public meta import HexRCF.RealCoefficients.FieldCompile
public meta import HexRCF.RealCoefficients.Preparation

public meta section

/-! Authenticate algebraic source leaves, then replay closed arithmetic and
original guards in their checked common field before goal certificate search. -/

namespace Hex.RCF.RealCoefficients.CommonTactic

open Hex Lean Meta Qq

register_option rcf.algebraic.commonDegree : Nat := {
  defValue := 64
  descr := "upper bound on the product of distinct selected-generator degrees before common-field search"
}

/-- Reuse an existing instance for the exact quoted polynomial, or quote finite
irreducibility evidence. A supplied proof is bound to the runtime polynomial
and checked by the ordinary kernel before use; failure is terminal. The caller
restores state on failure, as the tactic's transactional handlers do. -/
meta def certify (p : ZPoly) (pExpr : Q(ZPoly)) (degree : Expr) : MetaM Expr := do
  let target ← mkAppM ``ZPoly.CheckedIrreducible #[pExpr]
  unless (← FieldRuntime.evalZPoly pExpr) == p do
    throwError "rcf: irreducibility proof has a different runtime polynomial"
  if let some proof ← withNewMCtxDepth (synthInstance? target) then
    return ← Core.prependError
      m!"rcf: supplied CheckedIrreducible instance for {target} was rejected:\n"
      (Hex.RCF.checkProof `Hex.RCF.RealCoefficients.CommonTactic.certify target proof)
  let candidate ← match QuadraticNormCertificate.certify? p with
    | some cert => do
        let certExpr : Q(QuadraticNormCertificate) ←
          FieldLiteral.quadraticCertExpr cert
        let hcert ← mkDecideProof
          (q(($certExpr).check $pExpr = true) : Q(Prop))
        mkAppM ``Field.checkedIrreducibleQuadraticNorm
          #[pExpr, certExpr, hcert, degree]
    | none => do
        match HexBerlekampZassenhaus.FactorTactic.searchWitness p with
        | some witness =>
            let witnessExpr : Q(ZPoly.IrredWitness) :=
              HexBerlekampZassenhaus.FactorTactic.reifyWitness witness
            unless ZPoly.checkIrredWitness p witness do
              throwError "rcf: computed irreducibility witness failed its check"
            let hwitness ← mkDecideProof
              (q(ZPoly.checkIrredWitness $pExpr $witnessExpr = true) : Q(Prop))
            mkAppM ``Field.checkedIrreducible
              #[pExpr, witnessExpr, hwitness, degree]
        | none =>
            let some certificate := certifyIrreducible? p |
              throwError "rcf: no checked irreducibility witness for this common field\n\
                Supply an instance for the exact quoted DensePoly.ofCoeffs literal:\n{target}"
            unless HexBerlekampZassenhausTheory.checkMultiPrimeCert p certificate do
              throwError "rcf: computed multi-prime certificate failed its check"
            let proof ← HexBerlekampZassenhausTheory.FactorTactic.zpolyIrredProof
              pExpr (.multi certificate)
            let equivalence ← mkAppM ``ZPoly.isIrreducible_iff #[pExpr]
            let checked ← mkAppM ``Iff.mpr #[equivalence, proof]
            mkAppM ``ZPoly.CheckedIrreducible.mk #[checked, degree]
  mkAuxTheorem target candidate (zetaDelta := true) (cache := false)

private meta def kernelDecide (goal : Expr) : MetaM Expr := do
  let candidate ← mkFreshExprMVar goal
  let remaining ← Lean.Elab.runTactic' candidate.mvarId!
    (← `(tactic|
      (simp only [CommonPresentation.checkPresentation, Field.checkSignTable,
        LiteralSign.Table.check, LiteralSign.Entry.check, Sturm.check, TarskiCertificate.check_eq, SignedRemainderChain.check,
        ← Array.all_toList, Array.toList_range, Bool.and_eq_true];
       repeat' (any_goals (apply And.intro)); all_goals decide +kernel)))
  unless remaining.isEmpty do
    let goals ← remaining.mapM fun goal => goal.withContext do
      return ← ppExpr (← goal.getType)
    throwError "rcf: literal source replay did not close: {MessageData.joinSep goals m!"\n"}"
  return ← instantiateMVars candidate

private meta def naturalSquareRoot? (source : Expr) : MetaM (Option Nat) := do
  unless source.isAppOfArity ``Real.sqrt 1 do return none
  let base : Q(ℝ) ← Reify.lowerSources #[] source.appArg!
  let result ← observing? do
    let ⟨value, _, _, _⟩ ← Mathlib.Meta.NormNum.deriveRat base
      (_inst := q(inferInstance))
    pure value
  let some value := result | return none
  unless value.den == 1 && 0 < value.num do return none
  return some value.num.toNat

/-- Prove the original radicand equality before using the selected positive root. -/
private meta def rootAlias (source : Expr) (radicand : Nat) : MetaM Expr := do
  let (base, equality) ← Reify.lowerWithProof #[] source.appArg!
  let base : Q(ℝ) := base
  let n : Q(ℕ) := mkNatLit radicand
  let candidate ← mkFreshExprMVar q($base = ($n : ℝ))
  let remaining ← Lean.Elab.runTactic' candidate.mvarId!
    (← `(tactic| norm_num [RealAlgebraicNumber.ofRat_toReal]))
  unless remaining.isEmpty do
    throwError "rcf: square-root radicand has no checked natural value"
  let proof ← mkEqTrans equality (← instantiateMVars candidate)
  return ← mkEqSymm (← mkAppM ``congrArg #[mkConst ``Real.sqrt, proof])

private inductive SourceKind where
  | radical (radicand : Nat) (aliasProof : Expr)
  | root (parameters : RationalRoot.Parameters) (aliasProof : Expr)
  | selected (args : Array Expr) (checked : Expr)
  | normalized (selected : Expr) (checked : Option Expr)
  deriving Inhabited

private structure SourcePlan where
  anchorReal : Expr
  anchorValue : RealAlgebraicNumber
  sourcePolynomial : ZPoly
  sourceSquare : DyadicSquare
  field : DensePoly Rat
  fieldExpr : Expr
  /-- `realPoly field` at the selected anchor equals the original scalar. -/
  sourceProof : Expr
  kind : SourceKind

private instance : Inhabited SourcePlan where
  default := ⟨default, RealAlgebraicNumber.ofRat 0,
    DensePoly.ofList [], ⟨0, 0, 0⟩,
    DensePoly.ofList [], default, default, .radical 1 default⟩

private meta def unfoldHead? (e : Expr) (predicate : Expr → Bool) : MetaM (Option Expr) := do
  let mut current := e
  for _ in [:8] do
    if predicate current then return some current
    let some next ← withTransparency .default (unfoldDefinition? current) |
      return none
    current := next
  return none

private meta def selectedArgs? (e : Expr) : MetaM (Option (Array Expr)) := do
  let some selected ← unfoldHead? e (·.isAppOfArity ``Selected.real 10) |
    return none
  return some selected.getAppArgs

private meta def fieldArgs? (e : Expr) : MetaM (Option (Bool × Expr × Expr)) := do
  let some field ← unfoldHead? e (fun x =>
      x.isAppOfArity ``Selected.field 11 ||
        x.isAppOfArity ``Coefficients.ofField 2 ||
        x.isAppOfArity ``RealAlgebraicNumber.ofAlgebraic 2) | return none
  if field.isAppOfArity ``Selected.field 11 then
    let args := field.getAppArgs
    let generator ← mkAppM ``Selected.real (args.extract 0 10)
    return some (true, generator, args[10]!)
  let args := field.getAppArgs
  if field.isAppOfArity ``Coefficients.ofField 2 then
    return some (false, args[0]!, args[1]!)
  let some converted ← unfoldHead? args[0]!
      (·.isAppOfArity ``QAdjoin.toAlgebraicNumber 2) | return none
  let convertedArgs := converted.getAppArgs
  let some generator ← unfoldHead? convertedArgs[0]!
      (·.isAppOfArity ``RealAlgebraicNumber.toAlgebraic 1) | return none
  -- Proof irrelevance identifies the caller's reality proof with `ofField`'s
  -- proof, while its algebraic value and selected generator remain unchanged.
  return some (false, generator.appArg!, convertedArgs[1]!)

private meta def coefficientProof (value expression : Expr) : MetaM Expr := do
  let goal ← mkAppM ``Eq #[value, expression]
  let candidate ← mkFreshExprMVar goal
  let remaining ← Lean.Elab.runTactic' candidate.mvarId! (← `(tactic| decide +kernel))
  unless remaining.isEmpty do
    throwError "rcf: source field coefficients differ from their literal encoding"
  return ← instantiateMVars candidate

private meta def normalizedArgs? (argument : Expr) :
    MetaM (Option (Array Expr × Expr)) := do
  if (← selectedArgs? argument).isSome then return none
  let some real ← unfoldHead? argument
      (·.isAppOfArity ``RealAlgebraicNumber.ofAlgebraic 2) | return none
  let realArgs := real.getAppArgs
  let some algebraic ← unfoldHead? realArgs[0]!
      (·.isAppOfArity ``AlgebraicNumber.ofNormalized 8) | return none
  return some (algebraic.getAppArgs, realArgs[1]!)

/-- Whether `source` mentions a root or real power, walking applications,
binder types and bodies, `let` parts and projections. Binder bodies are not
instantiated, so their loose bound variables stay in place. Answers are cached
by pointer, so the walk follows the term's DAG size. -/
private partial def hasRoot (source : Expr) : MetaM Bool := do
  let rec visit (source : Expr) : StateRefT (Std.HashMap Sym.ExprPtr Bool) MetaM Bool := do
    if let some found := (← get)[({ expr := source } : Sym.ExprPtr)]? then return found
    let found ← do
      let e := source.consumeMData
      if RationalRoot.isNotation e || e.isAppOfArity ``RealAlgebraicNumber.toReal 1 then
        pure true
      else if ← RationalRoot.isRealPower e then pure true
      else match e with
        | .app fn arg =>
            if ← visit fn then pure true else visit arg
        | .forallE _ type body _ | .lam _ type body _ =>
            if ← visit type then pure true else visit body
        | .letE _ type value body _ =>
            if ← visit type then pure true
            else if ← visit value then pure true
            else visit body
        | .proj _ _ body => visit body
        | _ => pure false
    modify (·.insert { expr := source } found)
    return found
  (visit source).run' {}

private meta def candidate (target : Expr) : MetaM Bool := do
  -- Local aliases are resolved by the shared frontend, with their proofs.
  if target.hasFVar then return true
  hasRoot target

/-- Preserve single-coefficient priority only when every original divisor
is rational. Rational normalization restores its temporary metavariable state. -/
private meta def rationalGuards (divisors : Array Expr) : MetaM Bool := do
  let saved ← saveState
  try
    let lowered ← divisors.mapM (Reify.lowerSources #[])
    let config : Hex.RealFormula.Reify.Config := {}
    let admitted ← match ← ((Coefficients.admitGuards lowered).run
        {config, budget := .ofBudget config.ring.budget}).run with
      | .error error => throwError "rcf: {error.toMessageData}"
      | .ok (admitted, _) => pure admitted
    unless admitted.all id do return false
    for divisor in lowered do
      let value : Q(ℝ) := divisor
      let ⟨_, _, _, _⟩ ← Mathlib.Meta.NormNum.deriveRat value (_inst := q(inferInstance))
      pure ()
    return true
  finally saved.restore

private meta def rootParameters? (source : Expr) :
    MetaM (Except Hex.RealFormula.Reify.Error (Option RationalRoot.Parameters)) := do
  match ← RationalRoot.parameters? source with
  | .error (.unsupported _ _) => pure (.ok none)
  | result => pure result

private meta def rootArguments (parameters : RationalRoot.Parameters) :
    MetaM (Q(ℚ) × Q(ℕ)) := do
  let base : Q(ℚ) ← mkAppM ``mkRat
    #[mkIntLit parameters.base.num, mkNatLit parameters.base.den]
  let degree : Q(ℕ) ← pure (mkNatLit parameters.degree)
  return (base, degree)

/-- Classify the entire source before executing any algebraic construction.
Unsupported siblings cause a decline before deferred recognition exhaustion.
Root recognition bounds the computed rational base size. Other structured
provider failures remain terminal and are returned to preparation callers. -/
private meta def eligible (source : Expr) :
    MetaM (Except Hex.RealFormula.Reify.Error (Bool × Option RationalRoot.Parameters)) := do
  match ← rootParameters? source with
  | .error error => return .error error
  | .ok (some parameters) => return .ok (true, some parameters)
  | .ok none => pure ()
  unless source.isAppOfArity ``RealAlgebraicNumber.toReal 1 do return .ok (false, none)
  let argument := source.appArg!
  let anchor ← match ← fieldArgs? argument with
    | some (_, anchor, _) => pure anchor
    | none => pure argument
  return .ok ((← selectedArgs? anchor).isSome || (← normalizedArgs? anchor).isSome, none)

/-- Bind source data by kernel reduction; authentication and resource failures
remain terminal, rather than becoming solver declines. -/
private meta def bindLiteral (goal : Expr) (literal : Expr)
    (kind label : String) : MetaM Expr := do
  try
    withOptions (fun opts =>
        debug.skipKernelTC.set (Elab.async.set opts false) false) do
      mkAuxTheorem goal (← mkEqRefl literal) (zetaDelta := true) (cache := false)
  catch error =>
    -- Core rethrows interrupt/runtime exceptions; retain kernel error details,
    -- including deterministic timeout and deep-recursion failures.
    throwError "rcf: {kind} source {label} must reduce to its literal encoding in the kernel\n{error.toMessageData}"

private meta def transportChecked (checked equality : Expr) : MetaM Expr := do
  let types ← mkAppM ``congrArg #[mkConst ``ZPoly.CheckedIrreducible, equality]
  mkAppM ``Eq.mp #[types, checked]

/-- A recognized root's arguments are evaluated by compiled code that cannot be
interrupted, and a shared argument can denote a value whose size grows with its
tree, so the tree must fit the default `reflectedNodes` budget. -/
private meta def rootTreeFits (argument : Expr) : MetaM Unit := do
  let limit := ({} : Hex.RealFormula.Reify.Config).ring.budget.reflectedNodes
  let nodes := Coefficients.treeSize argument
  if nodes > limit then
    throwError "rcf: {Hex.RealFormula.Reify.Error.toMessageData (.budget
      { dimension := .reflectedNodes, limit, consumed := 0, requested := nodes })}"

private meta def sourceRoot? (argument : Expr) :
    MetaM (Option (RealAlgebraicNumber × ZPoly × DyadicSquare × SourceKind)) := do
  if let some args ← selectedArgs? argument then
    rootTreeFits argument
    let p ← FieldRuntime.evalZPoly args[0]!
    let sourceP : Q(ZPoly) ← pure args[0]!
    let literalP : Q(ZPoly) ← FieldLiteral.zpolyExpr p
    let equality ← bindLiteral q($sourceP = $literalP) literalP "selected" "polynomial"
    let checked ← transportChecked args[7]! equality
    return some (← FieldRuntime.evalReal argument, p,
      ← FieldRuntime.evalSquare args[1]!, .selected args checked)
  let some (args, hreal) ← normalizedArgs? argument | return none
  rootTreeFits argument
  let p ← FieldRuntime.evalZPoly args[0]!
  let sourceP : Q(ZPoly) ← pure args[0]!
  let rep : Q(RefinedIsolation $sourceP) ← pure args[6]!
  let square := q(($rep).1.square)
  let s ← FieldRuntime.evalSquare square
  unless Decidable.decide (atomWitness p s) do
    throwError "rcf: normalized source square needs a directly checkable root witness"
  unless Decidable.decide ((mahlerPrec p : Int) ≤ s.prec) do
    throwError "rcf: normalized source square has insufficient precision"
  let literalP : Q(ZPoly) ← FieldLiteral.zpolyExpr p
  let literalSquare : Q(DyadicSquare) ← FieldLiteral.squareExpr s
  -- Authenticate executable data before canonicalization or common-field search.
  -- The kernel checks literal identities without reducing the constructor result.
  let hpoly ← bindLiteral q($sourceP = $literalP) literalP "normalized" "polynomial"
  let hs ← bindLiteral q(($rep).1.square = $literalSquare) literalSquare "normalized" "square"
  let checked ← transportChecked args[4]! hpoly
  let hw ← mkDecideProof (q(atomWitness $literalP $literalSquare) : Q(Prop))
  let hp ← mkDecideProof
    (q((mahlerPrec $literalP : Int) ≤ ($literalSquare).prec) : Q(Prop))
  let selected ← mkAppM ``Selected.normalized_toReal
    (args ++ #[hreal, literalP, hpoly, literalSquare, hw, hp, hs])
  return some (← FieldRuntime.evalReal argument, p, s, .normalized selected (some checked))

private meta def sourcePlan? (source : Expr) (root : Option RationalRoot.Parameters)
    (general : Option (Expr × Nat))
    (prepareBase : Expr → MetaM (Except Hex.RealFormula.Reify.Error Coefficients.Coordinates))
    (baseCache : IO.Ref (ExprMap AlgebraicRoot.Identity)) :
    ExceptT Hex.RealFormula.Reify.Error MetaM (Option SourcePlan) := do
  let identity : DensePoly Rat := DensePoly.ofList [0, 1]
  if let some (base, degree) := general then
    let authenticated ← AlgebraicRoot.identifyCoordinates source base degree prepareBase
      (rcf.algebraic.commonDegree.get (← getOptions)) (some baseCache)
    let p := authenticated.value.toAlgebraic.p
    let square := authenticated.value.toAlgebraic.rep.1.square
    let fieldExpr ← FieldLiteral.ratPolyExpr identity
    let sourceProof ← mkAppM ``CommonPresentation.generator_eval #[source]
    return some ⟨source, authenticated.value, p, square, identity, fieldExpr,
      sourceProof, .normalized authenticated.proof none⟩
  if let some radicand ← naturalSquareRoot? source then
    let (_, _, anchorValue) ← FieldRuntime.coefficient source
    let sourceP := SquareRoot.polynomial radicand
    let sourceSquare := if anchorValue.toAlgebraic.p == sourceP then
        anchorValue.toAlgebraic.rep.1.square
      else
        -- A perfect-square radicand has a linear minimal polynomial. Its
        -- source alias is still authenticated with `X² - n`, independently
        -- of the canonical generator's defining polynomial.
        let precision := mahlerPrec sourceP + 4
        let ball := anchorValue.approxBall precision
        { re := ball.re, im := 0, prec := precision }
    unless Decidable.decide (atomWitness sourceP sourceSquare) &&
        Decidable.decide ((mahlerPrec sourceP : Int) ≤ sourceSquare.prec) do
      throwError "rcf: square-root source has no checked selected-root witness"
    let fieldExpr ← FieldLiteral.ratPolyExpr identity
    let sourceProof ← mkAppM ``CommonPresentation.generator_eval #[source]
    return some ⟨source, anchorValue, sourceP, sourceSquare,
      identity, fieldExpr, sourceProof,
      .radical radicand (← rootAlias source radicand)⟩
  if let some parameters := root then
    let (_, _, anchorValue) ← FieldRuntime.coefficient source
    let sourceP := RationalRoot.polynomial parameters.base parameters.degree
    let sourceSquare := if anchorValue.toAlgebraic.p == sourceP then
        anchorValue.toAlgebraic.rep.1.square
      else
        let precision := mahlerPrec sourceP + 4
        let ball := anchorValue.approxBall precision
        { re := ball.re, im := 0, prec := precision }
    unless Decidable.decide (atomWitness sourceP sourceSquare) &&
        Decidable.decide ((mahlerPrec sourceP : Int) ≤ sourceSquare.prec) do
      throwError "rcf: rational-root source has no checked selected-root witness"
    let fieldExpr ← FieldLiteral.ratPolyExpr identity
    let sourceProof ← mkAppM ``CommonPresentation.generator_eval #[source]
    return some ⟨source, anchorValue, sourceP, sourceSquare,
      identity, fieldExpr, sourceProof,
      .root parameters (← RationalRoot.identify source parameters)⟩
  unless source.isAppOfArity ``RealAlgebraicNumber.toReal 1 do return none
  let argument := source.appArg!
  let field? ← fieldArgs? argument
  if field?.isNone then
    let some (anchorValue, sourceP, sourceSquare, kind) ← sourceRoot? argument |
      return none
    let anchorReal ← mkAppM ``RealAlgebraicNumber.toReal #[argument]
    let fieldExpr ← FieldLiteral.ratPolyExpr identity
    let sourceProof ← mkAppM ``CommonPresentation.generator_eval #[anchorReal]
    return some ⟨anchorReal, anchorValue, sourceP, sourceSquare,
      identity, fieldExpr, sourceProof,
      kind⟩
  let some (isSelectedField, anchorExpr, fieldValue) := field? | return none
  let some (anchorValue, sourceP, sourceSquare, kind) ← sourceRoot? anchorExpr |
    return none
  let anchorReal ← mkAppM ``RealAlgebraicNumber.toReal #[anchorExpr]
  let coeffs ← mkAppM ``PolyQuot.coeffs #[fieldValue]
  let field ← FieldRuntime.evalRatPoly coeffs
  let fieldExpr ← FieldLiteral.ratPolyExpr field
  -- `ofNormalized_p` exposes the generator polynomial as constructor data,
  -- so this reduces field arithmetic without replaying root isolation.
  let hcoeff ← coefficientProof coeffs fieldExpr
  let sourceProof ← if isSelectedField then
    let .selected args _ := kind |
      throwError "rcf: selected field has no selected generator"
    mkAppM ``Selected.field_eval
      #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!,
        args[5]!, args[6]!, args[7]!, args[8]!, args[9]!,
        fieldValue, fieldExpr, hcoeff]
  else do
    let sourceValue ← mkAppM ``CommonPresentation.ofField_eval
      #[anchorExpr, fieldValue, fieldExpr, hcoeff]
    mkAppM ``Eq.symm #[sourceValue]
  return some ⟨anchorReal, anchorValue, sourceP, sourceSquare,
    field, fieldExpr, sourceProof,
    kind⟩

private def oneQuantifier {n : Nat} (formula : RealFormula.Prenex n) :
    Option (RealFormula.Quantifier × RealFormula.QF (n + 1)) :=
  match formula with
  | .quant q (.matrix qf) => some (q, qf)
  | _ => none

private meta def coordinates (source : Reify.Source) (leafSources : Array Expr)
    (plans : Array SourcePlan) : MetaM Coefficients.Coordinates := do
  let anchors := plans.map (·.anchorValue)
  -- Several source coordinates may use the same selected generator. Search
  -- once for each generator, then restore the original source order. Every
  -- resulting coordinate still passes the polynomial and enclosure checks.
  let distinct := anchors.foldl (fun seen anchor =>
    if seen.contains anchor then seen else seen.push anchor) #[]
  let common := profileit "rcf common field" (← getOptions) fun _ =>
    (if distinct.size = 1 then
      let generator := distinct[0]!.toAlgebraic
      ⟨generator, #[generator.toQAdjoin]⟩
    else QAdjoin.common (distinct.map RealAlgebraicNumber.toAlgebraic) : QAdjoin.Presentation)
  unless common.entries.size == distinct.size do
    throwError "rcf: common-field presentation failed"
  unless common.generator.isReal do
    throwError "rcf: common-field generator is not real"
  let p := common.generator.p
  let s := common.generator.rep.1.square
  if hw : atomWitness p s then
    if hp : (mahlerPrec p : Int) ≤ s.prec then
      let pExpr : Q(ZPoly) ← FieldLiteral.zpolyExpr p
      let sExpr : Q(DyadicSquare) ← FieldLiteral.squareExpr s
      let hwExpr ← mkDecideProof (q(atomWitness $pExpr $sExpr) : Q(Prop))
      let hpExpr ← mkDecideProof
        (q((mahlerPrec $pExpr : Int) ≤ ($sExpr).prec) : Q(Prop))
      let rootExpr ← mkAppM ``SimpleRoot.ofSquare #[pExpr, sExpr, hwExpr, hpExpr]
      let mut coordinates : Array (PolyQuot p (SimpleRoot.ofSquare p s hw hp)) := #[]
      for anchor in anchors do
        let some index := distinct.idxOf? anchor |
          throwError "rcf: source generator is missing from the common field"
        let some entry := common.entries[index]? |
          throwError "rcf: common-field coordinate count differs from its generators"
        coordinates := coordinates.push (PolyQuot.ofSquare p s entry.coeffs hw hp)
      let n := coordinates.size
      let anchorCoordinates : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp) :=
        fun i => coordinates[i.val]
      let anchorExpr ← FieldLiteral.valuesExpr pExpr rootExpr anchorCoordinates
      let fields : Fin n → DensePoly Rat := fun i => plans[i.val]!.field
      let values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp) :=
        fun i => CommonPresentation.evalAt (fields i) (anchorCoordinates i)
      let fieldEntries := plans.map (·.fieldExpr)
      let fieldTy ← inferType fieldEntries[0]!
      let fieldFn ← FieldLiteral.finiteExpr fieldTy fieldEntries fieldEntries[0]!
      let valuesExpr ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit n))
        fun i => do
          let body ← mkAppM ``CommonPresentation.evalAt
            #[mkApp fieldFn i, mkApp anchorExpr i]
          mkLambdaFVars #[i] body
      let sourcePolys := plans.map fun plan => ZPoly.toRatPoly plan.sourcePolynomial
      let sourceSquares := plans.map (·.sourceSquare)
      let mut sourcePExprs : Array Expr := #[]
      let mut sourceSquareExprs : Array Expr := #[]
      let mut sourceWitnesses : Array Expr := #[]
      let mut sourcePrecisions : Array Expr := #[]
      let mut selectedProofs : Array Expr := #[]
      for i in [:n] do
        let sourceP := plans[i]!.sourcePolynomial
        let some sourceSquare := sourceSquares[i]? |
          throwError "rcf: source square count differs from the coordinates"
        let sourceSquareExpr : Q(DyadicSquare) ← FieldLiteral.squareExpr sourceSquare
        let sourcePExpr : Q(ZPoly) ← match plans[i]!.kind with
          | .radical radicand _ => do
              unless sourceP == SquareRoot.polynomial radicand do
                throwError "rcf: source radical has a different defining polynomial"
              let nExpr : Q(ℕ) := mkNatLit radicand
              pure q(SquareRoot.polynomial $nExpr)
          | .root parameters _ => do
              unless sourceP == RationalRoot.polynomial parameters.base parameters.degree do
                throwError "rcf: source rational root has a different defining polynomial"
              let (base, degree) ← rootArguments parameters
              pure q(RationalRoot.polynomial $base $degree)
          | .selected _ _ | .normalized _ _ => FieldLiteral.zpolyExpr sourceP
        let sourceWitness ← mkDecideProof
          (q(atomWitness $sourcePExpr $sourceSquareExpr) : Q(Prop))
        let sourcePrecision ← mkDecideProof
          (q((mahlerPrec $sourcePExpr : Int) ≤ ($sourceSquareExpr).prec) : Q(Prop))
        let selected ← match plans[i]!.kind with
          | .radical radicand aliasProof => do
              let nExpr : Q(ℕ) := mkNatLit radicand
              let hreal ← mkDecideProof
                (q(($sourceSquareExpr).meetsRealAxis = true) : Q(Prop))
              let hpositive ← Tactic.positiveLowerBound sourceSquareExpr
              let selected ← mkAppM ``SquareRoot.selected
                #[nExpr, sourceSquareExpr, sourceWitness, sourcePrecision,
                  hreal, hpositive]
              mkEqTrans selected aliasProof
          | .root parameters aliasProof => do
              let (base, degree) ← rootArguments parameters
              let hn ← mkDecideProof (q($degree ≠ 0) : Q(Prop))
              let hreal ← mkDecideProof
                (q(($sourceSquareExpr).meetsRealAxis = true) : Q(Prop))
              let hpositive ← Tactic.positiveLowerBound sourceSquareExpr
              let selected ← mkAppM ``RationalRoot.selected
                #[base, degree, hn, sourceSquareExpr,
                  sourceWitness, sourcePrecision, hreal, hpositive]
              mkEqTrans selected aliasProof
          | .selected args _ => do
              let sourceValue ← mkAppM ``Selected.real_toReal args
              mkAppM ``Eq.symm #[sourceValue]
          | .normalized selected _ => pure selected
        sourcePExprs := sourcePExprs.push sourcePExpr
        sourceSquareExprs := sourceSquareExprs.push sourceSquareExpr
        sourceWitnesses := sourceWitnesses.push sourceWitness
        sourcePrecisions := sourcePrecisions.push sourcePrecision
        selectedProofs := selectedProofs.push selected
      let sourcePFn ← FieldLiteral.finiteExpr (mkConst ``ZPoly) sourcePExprs sourcePExprs[0]!
      let sourceSquareFn ← FieldLiteral.finiteExpr (mkConst ``DyadicSquare)
        sourceSquareExprs sourceSquareExprs[0]!
      let sourcePolyFn ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit n))
        fun i => do
          let body ← mkAppM ``ZPoly.toRatPoly #[mkApp sourcePFn i]
          mkLambdaFVars #[i] body
      let mut extras := []
      for i in List.finRange n do
        let some square := sourceSquares[i.val]? |
          throwError "rcf: source square count differs from the coordinates"
        extras := extras ++ [CommonPresentation.discSlack square (anchorCoordinates i)]
      -- The actual native generator supplies field operations for search.
      -- Source identities and finite guards do not quote this instance.
      let _ : ZPoly.CheckedIrreducible p := common.generator.checked
      let sourcePolyRuntime : Fin n → DensePoly Rat := fun i =>
        (sourcePolys[i.val]?).getD (DensePoly.ofList [])
      let sourceSquareRuntime : Fin n → DyadicSquare := fun i =>
        (sourceSquares[i.val]?).getD s
      let some table := FieldBuild.buildTable p s hw hp extras |
        throwError "rcf: common-field source sign search failed"
      unless CommonPresentation.checkPresentation hw hp table
          sourcePolyRuntime sourceSquareRuntime anchorCoordinates do
        throwError "rcf: common-field source presentation rejected"
      let table ← FieldLiteral.prepareSigns table
      let signTable ← FieldLiteral.signTableExpr pExpr rootExpr table
      let checked ← mkAppM ``CommonPresentation.checkPresentation
        #[hwExpr, hpExpr, signTable, sourcePolyFn, sourceSquareFn, anchorExpr]
      let checkedGoal ← mkAppM ``Eq #[checked, mkConst ``Bool.true]
      let checkedProof ← kernelDecide checkedGoal
      let sourceValues ← FieldLiteral.finiteExpr (mkConst ``Real) leafSources leafSources[0]!
      let finType := mkApp (mkConst ``Fin) (mkNatLit n)
      let anchorReals := plans.map (·.anchorReal)
      let anchorValues ← FieldLiteral.finiteExpr (mkConst ``Real)
        anchorReals anchorReals[0]!
      let hwGoal ← withLocalDeclD `i finType fun i => do
        let pAt := mkApp sourcePFn i
        let sAt := mkApp sourceSquareFn i
        mkForallFVars #[i] (← mkAppM ``atomWitness #[pAt, sAt])
      let hpGoal ← withLocalDeclD `i finType fun i => do
        let pAt : Q(ZPoly) := mkApp sourcePFn i
        let sAt : Q(DyadicSquare) := mkApp sourceSquareFn i
        let body : Q(Prop) := q((mahlerPrec $pAt : Int) ≤ ($sAt).prec)
        mkForallFVars #[i] body
      let hwProof ← FieldLiteral.proveFinCases hwGoal sourceWitnesses
      let hpProof ← FieldLiteral.proveFinCases hpGoal sourcePrecisions
      let hpolyProof ← withLocalDeclD `i finType fun i => do
        let pAt := mkApp sourcePFn i
        let body ← mkAppM ``ZPoly.toRatPoly #[pAt]
        let eq ← mkEqRefl body
        mkLambdaFVars #[i] eq
      let hselectedGoal ← withLocalDeclD `i finType fun i => do
        let pAt := mkApp sourcePFn i
        let sAt := mkApp sourceSquareFn i
        let hwAt := mkApp hwProof i
        let hpAt := mkApp hpProof i
        let rep ← mkAppM ``Field.literalRep #[pAt, sAt, hwAt, hpAt]
        let root ← mkAppM ``HexRootsTheory.RefinedIsolation.root #[rep]
        let realPart ← mkAppM ``Complex.re #[root]
        let valueAt := mkApp anchorValues i
        let body ← mkAppM ``Eq #[realPart, valueAt]
        mkForallFVars #[i] body
      let hselectedProof ← FieldLiteral.proveFinCases hselectedGoal selectedProofs
      let hvalueGoal ← withLocalDeclD `i finType fun i => do
        let fieldAt := mkApp fieldFn i
        let anchorAt := mkApp anchorValues i
        let polynomial ← mkAppM ``LiteralSign.realPoly #[fieldAt]
        let evaluated ← mkAppM ``Polynomial.eval #[anchorAt, polynomial]
        let body ← mkAppM ``Eq #[evaluated, mkApp sourceValues i]
        mkForallFVars #[i] body
      let hvalueProof ← FieldLiteral.proveFinCases hvalueGoal
        (plans.map (·.sourceProof))
      let eqVal ← mkAppM ``CommonPresentation.checkPolynomials_sound
        #[hwExpr, hpExpr, signTable, sourcePolyFn, sourceSquareFn, anchorExpr,
          sourcePFn, hwProof, hpProof, hpolyProof, anchorValues,
          hselectedProof, fieldFn, sourceValues, hvalueProof, checkedProof]
      let leaf (e : Expr) : MetaM (Option (FieldCompile.Result p
          (SimpleRoot.ofSquare p s hw hp))) := do
        let some index := leafSources.idxOf? e | return none
        if hindex : index < n then
          let indexExpr ← mkAppM ``Fin.mk #[mkNatLit index,
            ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit index, mkNatLit n])]
          let proof ← mkAppM ``congrFun #[eqVal, indexExpr]
          return some ⟨values ⟨index, hindex⟩, mkApp valuesExpr indexExpr, proof⟩
        else throwError "rcf: source leaf index exceeds common coordinates"
      let repExpr ← mkAppM ``Field.literalRep #[pExpr, sExpr, hwExpr, hpExpr]
      let hrepExpr ← mkAppM ``Field.literalRep_mk #[pExpr, sExpr, hwExpr, hpExpr]
      let hrealExpr ← mkDecideProof (q(($sExpr).meetsRealAxis = true) : Q(Prop))
      let hrExpr ← mkAppM ``Field.literalRep_real
        #[pExpr, sExpr, hwExpr, hpExpr, hrealExpr]
      let nonzero (value : FieldCompile.Result p (SimpleRoot.ofSquare p s hw hp)) :
          MetaM Expr := do
        let some table := FieldBuild.buildTable p s hw hp [value.value] |
          throwError "rcf: original divisor sign production failed"
        let some observed := table.lookup? value.value |
          throwError "rcf: original divisor sign is missing"
        if observed == 0 then throwError "rcf: original closed divisor is zero"
        let table ← FieldLiteral.prepareSigns table
        let tableExpr ← FieldLiteral.signTableExpr pExpr rootExpr table
        let check ← mkAppM ``Field.checkSignTable
          #[pExpr, sExpr, hwExpr, hpExpr, tableExpr]
        let checked ← kernelDecide (← mkEq check q(true))
        let lookup ← mkAppM ``LiteralSign.Table.lookup? #[tableExpr, value.expression]
        let hit ← mkDecideProof (← mkEq lookup (← mkAppM ``Option.some #[mkIntLit observed]))
        let hn ← mkDecideProof (← mkAppM ``Ne #[mkIntLit observed, mkIntLit 0])
        mkAppM ``FieldTransport.nonzero
          #[tableExpr, checked, value.expression, mkIntLit observed, hit, hn]
      let nonzero ← FieldCompile.memoNonzero repExpr nonzero
      let mut divisorProofs : Array Expr := #[]
      let mut divisorValues := []
      let mut divisorExpressions : Array Expr := #[]
      let mut divisorIdentities : Array Expr := #[]
      for divisor in source.divisors do
        let (lowered, equality) ← Reify.lowerWithProof #[] divisor
        let compiled ← FieldCompile.compileGuarded pExpr rootExpr repExpr hrepExpr hrExpr leaf nonzero lowered
        let originalProof ← mkEqTrans compiled.proof (← mkEqSymm equality)
        let coordinateValue : Q(ℝ) ← mkAppM ``Field.value #[repExpr, compiled.expression]
        let divisorQ : Q(ℝ) ← pure divisor
        let equality : Q($coordinateValue = $divisorQ) ← pure originalProof
        let nonvanishing : Q($coordinateValue ≠ 0) ← nonzero compiled
        let proof := q(fun h : $divisorQ = 0 => $nonvanishing (Eq.trans $equality h))
        divisorProofs := divisorProofs.push proof
        divisorValues := divisorValues ++ [compiled.value]
        divisorExpressions := divisorExpressions.push compiled.expression
        divisorIdentities := divisorIdentities.push originalProof
      let mut compiled : Array (FieldCompile.Result p
          (SimpleRoot.ofSquare p s hw hp)) := #[]
      for coefficient in source.coefficients do
        compiled := compiled.push (← FieldCompile.compileGuarded pExpr rootExpr repExpr hrepExpr hrExpr
          leaf nonzero coefficient)
      let m := compiled.size
      let targetValues : Fin m → PolyQuot p (SimpleRoot.ofSquare p s hw hp) :=
        fun i => compiled[i.val].value
      let targetEntries := compiled.map (·.expression)
      let fieldType ← mkAppM ``PolyQuot #[pExpr, rootExpr]
      let zeroExpr := mkApp3 (mkConst ``PolyQuot.ofRat) pExpr rootExpr q((0 : Rat))
      let targetExpr ← FieldLiteral.finiteExpr fieldType targetEntries zeroExpr
      let formula ← FieldRuntime.evalFormula m source.formula
      let some (quantifier, qf) := oneQuantifier formula |
        throwError "rcf: expected one real quantifier over a matrix"
      let formulaWhnf ← whnf source.formula
      let matrixExpr ← whnf formulaWhnf.getAppArgs.back!
      let qfExpr := matrixExpr.getAppArgs.back!
      let targetFin := mkApp (mkConst ``Fin) (mkNatLit m)
      let targetEqGoal ← withLocalDeclD `i targetFin fun i => do
        let interpreted ← mkAppM ``Field.value #[repExpr, mkApp targetExpr i]
        mkForallFVars #[i] (← mkEq interpreted (mkApp source.valuation i))
      let pointwise ← FieldLiteral.proveFinCases targetEqGoal (compiled.map (·.proof))
      let eqVal ← mkAppM ``funext #[pointwise]
      let close (expression : Expr) : MetaM Expr := do
        instantiateMVars expression
      return {
        source, polynomial := p, square := s, witness := hw, precision := hp,
        checked := common.generator.checked, arity := m, values := targetValues,
        formula := qf, quantifier, polynomialExpr := pExpr, rootExpr,
        valuesExpr := ← close targetExpr, formulaExpr := qfExpr,
        valuationProof := ← close eqVal, divisorProofs,
        divisors := divisorValues, divisorExpressions, divisorIdentities
      }
    else throwError "rcf: common square has insufficient precision"
  else throwError "rcf: common square failed its root witness"

private meta def prepareField (source : Reify.Source) (leafSources : Array Expr)
    (plans : Array SourcePlan) : MetaM Coefficients.Environment := do
  let prepared ← coordinates source leafSources plans
  let p := prepared.polynomial
  let pExpr := prepared.polynomialExpr
  let instType ← mkAppM ``ZPoly.CheckedIrreducible #[pExpr]
  let mut sourceIrred : Option Expr := none
  for plan in plans do
    if plan.sourcePolynomial != p then continue
    let checked ← match plan.kind with
      | .radical _ _ | .root _ _ => pure none
      | .selected _ checked => pure (some checked)
      | .normalized _ checked => pure checked
    if let some checked := checked then
      unless (← inferType checked) == instType do
        throwError "rcf: internal: transported source irreducibility has a different literal polynomial"
      sourceIrred := some checked
      break
  let irred ← match sourceIrred with
    | some checked => pure checked
    | none =>
      let pExpr : Q(ZPoly) := pExpr
      let degree ← mkDecideProof q(0 < ($pExpr).natDegree)
      certify p pExpr degree
  return {
    toCoordinates := prepared
    irreducibleExpr := irred
  }

-- Retain full fresh-record validation as a matched proof-cost control. The
-- editable public preparation API always validates independently of this option.
register_option rcf.algebraic.validateFresh : Bool := {
  defValue := false
  descr := "diagnostic comparison: repeat prepared-input validation for fresh tactic data"
}

/-- Assemble only factory-produced data. No editable environment is accepted
at this private boundary; the dispatcher checks the complete original proof. -/
private meta def proveFresh (prepared : Coefficients.Coordinates) : MetaM Expr :=
    withNewMCtxDepth <| withOptions (fun options =>
      debug.skipKernelTC.set (Elab.async.set options false) false) do
    for proof in [prepared.source.proof, prepared.valuationProof] do
      let _ ← Hex.RCF.checkExpr `Hex.RCF.RealCoefficients.CommonTactic.proveFresh proof
    for i in [:prepared.source.divisors.size] do
      let divisor : Q(ℝ) := prepared.source.divisors[i]!
      let _ ← withoutModifyingEnv <| Hex.RCF.checkProof
        `Hex.RCF.RealCoefficients.CommonTactic.guard q($divisor ≠ 0) prepared.divisorProofs[i]!
    let _ : ZPoly.CheckedIrreducible prepared.polynomial := prepared.checked
    let fixed ← FiniteLiteral.prove prepared.polynomialExpr prepared.rootExpr
      prepared.valuesExpr prepared.formulaExpr prepared.values prepared.formula
      prepared.quantifier
    let congr ← withLocalDeclD `ρ (← inferType prepared.source.valuation) fun ρ => do
      let body ← mkAppM ``RealFormula.Prenex.toProp #[prepared.source.formula, ρ]
      mkAppM ``congrArg #[← mkLambdaFVars #[ρ] body, prepared.valuationProof]
    let specialized ← mkAppM ``Eq.mp #[congr, fixed]
    mkAppM ``Iff.mp #[prepared.source.proof, specialized]

private meta def prove (source : Reify.Source) (leafSources : Array Expr)
    (plans : Array SourcePlan) : MetaM Expr :=
    withOptions (fun options =>
      debug.skipKernelTC.set (Elab.async.set options false) false) do
  profileitM Exception "rcf algebraic frontend" (← getOptions)
    (do
      let prepared ← coordinates source leafSources plans
      if rcf.algebraic.validateFresh.get (← getOptions) then prepared.prove
      else proveFresh prepared)

private meta def proveRational (source : Reify.Source) : MetaM Expr := do
  Tactic.checkGuards source
  let proof ← Hex.RCF.proveRationalGoal source.sentence
  mkAppM ``Iff.mp #[source.sentenceProof, proof]

private structure Leaves where
  sources : Array Expr := #[]
  roots : ExprMap RationalRoot.Parameters := {}
  general : ExprMap (Expr × Nat) := {}
  error : Option Hex.RealFormula.Reify.Error := none
  /-- Subterms already gathered into these leaves, by pointer and boundedness.
  Gathering a subterm again would add nothing, so a shared subterm is gathered
  once and the walk follows the size of the source as a DAG. -/
  visited : Std.HashSet (Sym.ExprPtr × Bool) := {}
  /-- Radical bases already gathered on their own, by pointer: whether the base
  has radical leaves, and its deferred error. A base shared by several radicals
  is gathered once. -/
  bases : Std.HashMap Sym.ExprPtr (Bool × Option Hex.RealFormula.Reify.Error) := {}

private meta def rootParts? (source : Expr) : MetaM (Option (Expr × Expr)) := do
  let e := source.consumeMData
  if e.isAppOfArity ``Real.sqrt 1 then return some (e.appArg!, q(1 / 2 : ℝ))
  if e.isAppOfArity ``Real.rpow 2 then return some (e.getAppArgs[0]!, e.getAppArgs[1]!)
  if ← RationalRoot.isRealPower e then
    let a : Q(ℝ) := e.getAppArgs[4]!
    let b : Q(ℝ) := e.getAppArgs[5]!
    unless ← isDefEq e q($a ^ $b) do return none
    return some (a, b)
  return none

mutual

private meta partial def gatherCore (source : Expr) (leaves : Leaves)
    (bounded : Bool := false) :
    MetaM (Except Hex.RealFormula.Reify.Error (Option Leaves)) := do
  let key : Sym.ExprPtr × Bool := ({ expr := source }, bounded)
  if leaves.visited.contains key then return .ok (some leaves)
  match ← gatherStep source leaves bounded with
  | .ok (some result) => return .ok (some {result with visited := result.visited.insert key})
  | other => return other

private meta partial def gatherStep (source : Expr) (leaves : Leaves)
    (bounded : Bool) :
    MetaM (Except Hex.RealFormula.Reify.Error (Option Leaves)) := do
  let mut leaves := leaves
  if leaves.sources.contains source then return .ok (some leaves)
  if bounded && !(← hasRoot source) then
    let config : Hex.RealFormula.Reify.Config := {}
    match ← ((Coefficients.admitRational source).run
        {config, budget := .ofBudget config.ring.budget}).run with
    | .ok _ => return .ok (some leaves)
    | .error (.budget exhausted) =>
        return .ok (some {leaves with error := leaves.error.or (some (.budget exhausted))})
    | .error (.unsupported _ _) => pure ()
    | .error error => return .error error
  if let some (base, exponent) ← rootParts? source then
    if ← hasRoot base then
      let baseKey : Sym.ExprPtr := { expr := base }
      let (radical, baseError, bases) ← match leaves.bases[baseKey]? with
        | some (radical, baseError) => pure (radical, baseError, leaves.bases)
        | none => match ← gatherCore base { bases := leaves.bases } true with
          | .error error => return .error error
          | .ok none => return .ok none
          | .ok (some result) =>
            let radical := !result.sources.isEmpty
            pure (radical, result.error, result.bases.insert baseKey (radical, result.error))
      leaves := { leaves with bases }
      if radical then
        let config : Hex.RealFormula.Reify.Config := {}
        let outcome ← ((Coefficients.rootDegree exponent).run
          {config, budget := .ofBudget config.ring.budget}).run
        let (degree, error) ← match outcome with
          | .ok (degree, _) => pure (degree, baseError)
          | .error (.unsupported _ _) => return .ok none
          | .error (.budget exhausted) => pure (2, some (.budget exhausted))
          | .error error => return .error error
        let updated : Leaves := {leaves with
          sources := (leaves.sources.push source)
          general := (leaves.general.insert source (base, degree))
          error := (leaves.error.or error)}
        return .ok (some updated)

  let (accepted, root, deferred) ← match ← eligible source with
    | .ok (accepted, root) => pure (accepted, root, none)
    | .error (.budget exhausted) =>
        pure (true, none, some (Hex.RealFormula.Reify.Error.budget exhausted))
    | .error error => return .error error
  if accepted then
    let roots := match root with
      | some parameters => leaves.roots.insert source parameters
      | none => leaves.roots
    let error := match leaves.error with
      | some error => some error
      | none => deferred
    let updated : Leaves := {leaves with sources := (leaves.sources.push source), roots, error}
    return .ok (some updated)
  let e := source.consumeMData
  let args := e.getAppArgs
  let op := e.getAppFn.constName?
  if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv].any (op == some ·) &&
      args.size == 6 then
    let left ← match ← gatherCore args[4]! leaves bounded with
      | .error error => return .error error
      | .ok none => return .ok none
      | .ok (some left) => pure left
    return ← gatherCore args[5]! left bounded
  if [``Neg.neg, ``Inv.inv].any (op == some ·) && args.size == 3 then
    return ← gatherCore args[2]! leaves bounded
  if e.isAppOfArity ``HPow.hPow 6 then
    if (← inferType args[5]!).isConstOf ``Nat then
      return ← gatherCore args[4]! leaves bounded
  if RationalRoot.isNotation e || (← RationalRoot.isRealPower e) then
    unless ← RationalRoot.hasSyntax e do return .ok none
    -- A nonpositive rational base may normalize to a rational whole root.
    -- It reaches this fallback only after bounded parameter recognition.
    match ← RationalRoot.parameters? e with
    | .error (.unsupported _ _) => return .ok none
    | .error error => return .error error
    | .ok _ => pure ()
  let rational ← observing? do
    let q : Q(ℝ) := e
    let _ ← Mathlib.Meta.NormNum.deriveRat q (_inst := q(inferInstance))
    pure ()
  if rational.isSome then return .ok (some leaves)
  return .ok none

end

-- Registered subjects are handled before this frontend. Lower the entire
-- scalar once, rather than lowering each suffix again during its traversal.
private meta def gather (source : Expr) (leaves : Leaves) :
    MetaM (Except Hex.RealFormula.Reify.Error (Option Leaves)) := do
  gatherCore (← Reify.lowerSources #[] source) leaves

/-- Preserve the admission origin without classifying diagnostic strings. -/
private inductive PlanError where
  | recognition (error : Hex.RealFormula.Reify.Error)
  | commonDegree (exhausted : Hex.Reflect.BudgetExhausted)

private def PlanError.toError : PlanError → Hex.RealFormula.Reify.Error
  | .recognition error => error
  | .commonDegree exhausted => .budget exhausted

private def PlanError.toMessageData : PlanError → MessageData
  | .recognition error => error.toMessageData
  | .commonDegree exhausted =>
      m!"rcf: {(Hex.RealFormula.Reify.Error.budget exhausted).toMessageData} (common-field degree; see rcf.algebraic.commonDegree)"

private meta def sourcePlans (source : Reify.Source)
    (prepareBase : Expr → MetaM (Except Hex.RealFormula.Reify.Error Coefficients.Coordinates))
    (baseCache : IO.Ref (ExprMap AlgebraicRoot.Identity)) :
    MetaM (Except PlanError (Option (Array Expr × Array SourcePlan))) := do
  for expression in #[source.proof, source.sentenceProof] ++
      source.coefficients ++ source.divisors do
    let _ ← Hex.RCF.checkExpr `Hex.RCF.RealCoefficients.CommonTactic.sourcePlans expression
  let mut leaves : Leaves := {}
  for scalar in source.coefficients ++ source.divisors do
    let next ← match ← gather scalar leaves with
      | .error error => return .error (.recognition error)
      | .ok none => return .ok none
      | .ok (some next) => pure next
    leaves := next
  if let some error := leaves.error then
    return .error (.recognition error)
  let limit := rcf.algebraic.commonDegree.get (← getOptions)
  let result : Except PlanError (Array SourcePlan) ←
      profileitM Exception "rcf source authentication" (← getOptions) do
    let mut plans : Array SourcePlan := #[]
    let mut distinct : Array RealAlgebraicNumber := #[]
    let mut degree := 1
    for scalar in leaves.sources do
      let plan ← match ← (sourcePlan? scalar (leaves.roots[scalar]?)
          (leaves.general[scalar]?) prepareBase baseCache).run with
        | .error error => return .error (.recognition error)
        | .ok none => throwError "rcf: internal: eligible leaf has no plan"
        | .ok (some plan) => pure plan
      unless distinct.contains plan.anchorValue do
        distinct := distinct.push plan.anchorValue
        let requested := degree * plan.anchorValue.toAlgebraic.p.natDegree
        if requested > limit then
          -- Stop before authenticating later leaves or common-field search.
          return .error (.commonDegree
            {dimension := .exponent, limit, consumed := degree, requested})
        degree := requested
      plans := plans.push plan
    return .ok plans
  match result with
  | .error error => return .error error
  | .ok plans => return .ok (some (leaves.sources, plans))

/-- Prepare an exact selected-field environment without root/cell production.
The rational-only input remains with the existing rational solver. -/
private meta def prepareSourceWith {α : Type}
    (finish : Reify.Source → Array Expr → Array SourcePlan → MetaM α)
    (source : Reify.Source)
    (prepareBase : Expr → MetaM (Except Hex.RealFormula.Reify.Error Coefficients.Coordinates))
    (baseCache : IO.Ref (ExprMap AlgebraicRoot.Identity)) :
    MetaM (Except Hex.RealFormula.Reify.Error (Option α)) := do
  let (leaves, plans) ← match ← sourcePlans source prepareBase baseCache with
    | .error error => return .error error.toError
    | .ok none => return .ok none
    | .ok (some result) => pure result
  if leaves.isEmpty then return .ok none
  return .ok (some (← finish source leaves plans))

private meta def prepareWith {α : Type}
    (finish : Reify.Source → Array Expr → Array SourcePlan → MetaM α)
    (prepareBase : Expr → MetaM (Except Hex.RealFormula.Reify.Error Coefficients.Coordinates))
    (baseCache : IO.Ref (ExprMap AlgebraicRoot.Identity)) (target : Expr) :
    MetaM (Except Hex.RealFormula.Reify.Error α) := do
  let saved ← saveState
  let (result, _) ← tryFinally' (withNewMCtxDepth <| withOptions (fun options =>
      debug.skipKernelTC.set (Elab.async.set options false) false) do
    let source ← match ← Reify.prepare target with
      | .ok source => pure source
      | .error error => return .error error
    let prepared ← match ← prepareSourceWith finish source prepareBase baseCache with
      | .error error => return .error error
      | .ok none => return .error (.unsupported target "no selected-field environment")
      | .ok (some prepared) => pure prepared
    return .ok prepared)
    (fun result => do
      match result with
      | some (.ok _) => modify fun state => {state with
          mctx := saved.meta.mctx, postponed := saved.meta.postponed,
          zetaDeltaFVarIds := saved.meta.zetaDeltaFVarIds}
      | _ => saved.restore)
  return result

private meta partial def prepareCached (baseCache : IO.Ref (ExprMap AlgebraicRoot.Identity))
    (target : Expr) : MetaM (Except Hex.RealFormula.Reify.Error Coefficients.Coordinates) :=
  prepareWith (fun source leaves plans => do
    (← coordinates source leaves plans).authenticate) (prepareCached baseCache) baseCache target

/-- Authenticate ordered source coordinates and all original guards without
quoting irreducibility of a new common presentation, including recursive
algebraic-base aliases. No root/cell verdict is computed. -/
meta def prepareCoordinates (target : Expr) :
    MetaM (Except Hex.RealFormula.Reify.Error Coefficients.Coordinates) := do
  let baseCache ← IO.mkRef ({} : ExprMap AlgebraicRoot.Identity)
  prepareCached baseCache target

/-- Authenticate sources with one cache for the entire recursive preparation.
Every nested failure is terminal for this call. The cache is discarded when
the top-level call returns, including after a nested environment rollback. -/
meta def prepare (target : Expr) :
    MetaM (Except Hex.RealFormula.Reify.Error Coefficients.Environment) := do
  let baseCache ← IO.mkRef ({} : ExprMap AlgebraicRoot.Identity)
  prepareWith (fun source leaves plans => do
    (← prepareField source leaves plans).authenticate) (prepareCached baseCache) baseCache target

/-- How the common-field frontend ended. A decline after preparation carries
the prepared target and the state just after preparation. -/
private inductive Outcome where
  | result (result : HandlerResult)
  | declined
  | prepared (prepared : Except Hex.RealFormula.Reify.Error Reify.Source)
      (state : Meta.SavedState)

private meta def attempt (target : Expr) : MetaM Outcome := do
  unless ← candidate target do return .declined
  if ← Registration.deferExact target then return .declined
  let prepared ← Reify.prepare target
  let state ← saveState
  let source ← match prepared with
    | .ok source => pure source
    | .error (.unsupported _ _) => return .prepared prepared state
    | .error error => return .result (.failed (Hex.RealFormula.Reify.Error.toMessageData error))
  if source.coefficients.isEmpty && (← rationalGuards source.divisors) then
    -- Checked constructor lowering retains all original guards.
    -- False, replay and resource failures from the base remain terminal.
    return .result (.proved (← proveRational source))
  if source.coefficients.size == 1 then
    if (← Tactic.handlesCoefficient source.coefficients[0]!) &&
        (← rationalGuards source.divisors) then return .prepared prepared state
  let baseCache ← IO.mkRef ({} : ExprMap AlgebraicRoot.Identity)
  let (leaves, plans) ← match ← sourcePlans source (prepareCached baseCache) baseCache with
    | .error (.recognition (.unsupported _ _)) => return .prepared prepared state
    | .error error => return .result (.failed (error.toMessageData))
    | .ok none => return .prepared prepared state
    | .ok (some result) => pure result
  if leaves.isEmpty then return .result (.proved (← proveRational source))
  return .result (.proved (← prove source leaves plans))

/-- The common-field frontend alone. A decline leaves the caller to restore
its state, as the dispatcher does. -/
meta def handle : Handler := fun target => do
  match ← attempt target with
  | .result result => return result
  | .declined | .prepared _ _ => return .declined

/-- The registered handler for both exact frontends: this one, then
`Tactic.handle`, which keeps priority for single coefficients with rational
guards. When this frontend declines after preparing the target, the state
just after preparation is restored and the prepared source is passed to
`Tactic.proveSource`, so the target is prepared once. The outcome is the one
`Tactic.handle` reaches from the restored state. -/
@[rcf_handler] meta def dispatch : Handler := fun target => do
  let saved ← saveState
  match ← attempt target with
  | .result result => return result
  | .declined =>
      saved.restore
      Tactic.handle target
  | .prepared (.ok source) state =>
      state.restore
      Tactic.proveSource source
  | .prepared (.error _) state =>
      -- `Tactic.handle` declines the same unsupported preparation.
      state.restore
      return .declined

end Hex.RCF.RealCoefficients.CommonTactic

namespace Hex.RCF.RealCoefficients.Coefficients
open Lean Meta

/-- Explicit legacy preparation with a quoted common-field irreducibility
certificate. Its editable Environment retains independent validation. -/
meta def prepareField (target : Expr) :
    MetaM (Except Hex.RealFormula.Reify.Error Environment) :=
  CommonTactic.prepare target

/-- Authenticate the exact algebraic fragment in source coefficient order,
before root/cell production, without quoting common-field irreducibility.
Every original divisor remains required. Rational-only sources use the base
solver; registered constants use their finite-certificate frontend. A decline
or exception restores caller state and never starts a different solver. -/
meta def prepare (target : Expr) :
    MetaM (Except Hex.RealFormula.Reify.Error Coordinates) :=
  CommonTactic.prepareCoordinates target

/-- Compatibility spelling for authenticated finite source preparation. -/
meta def prepareCoordinates (target : Expr) :
    MetaM (Except Hex.RealFormula.Reify.Error Coordinates) := prepare target

end Hex.RCF.RealCoefficients.Coefficients
