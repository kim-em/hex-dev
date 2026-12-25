/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexRealCoefficients.AlgebraicRoot
public meta import Lean.Meta.Sym.ExprPtr
public meta import HexRealCoefficients.Tactic
public meta import HexRealCoefficients.SquareRoot
public meta import HexRealCoefficients.RationalRoot
public meta import HexRealCoefficients.CommonPresentation
public meta import HexBerlekampZassenhaus.QuadraticNormRecover
public meta import HexBerlekampZassenhausTheory.FactorTactic

public meta import HexRealCoefficients.FieldCompile
public meta import HexRealCoefficients.CommonPrepare
public meta import HexRealCoefficients.Preparation
public meta import HexRealCoefficients.Retry

public meta section

/-! Authenticate algebraic source leaves, then replay closed arithmetic and
original guards in their checked common field before goal certificate search. -/

namespace Hex.RCF.RealCoefficients.CommonTactic

open Hex Lean Meta Qq

/-- Upper bound on the product of the degrees of the distinct selected generators before
`rcf` searches for a common field. For a general algebraic root it also bounds the root
degree times the degree of the field used to prepare the base. -/
register_option rcf.algebraic.commonDegree : Nat := {
  defValue := 64
  descr := "upper bound on the product of the degrees of the distinct selected generators before common-field search"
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
            mkAppM ``ZPoly.CheckedIrreducible.ofIsIrreducible #[checked, degree]
  mkAuxTheorem target candidate (zetaDelta := true) (cache := false)

/-- Close `goal` by unfolding the presentation, sign-table and Sturm checks into
their conjuncts and deciding each conjunct in the kernel (`decide +kernel`).
Any conjunct left open is reported as an error. -/
private meta def kernelDecide (goal : Expr) : MetaM Expr := do
  let candidate ← mkFreshExprMVar goal
  let remaining ← Lean.Elab.runTactic' candidate.mvarId!
    (← `(tactic|
      (simp only [CommonPresentation.checkPresentation, Field.checkSignTable,
        LiteralSign.Table.check, LiteralSign.Entry.check, Sturm.check, TarskiCertificate.check_eq,
        ← SignedRemainderChain.checkList_eq_check, SignedRemainderChain.checkList,
        ← Array.all_toList, Array.toList_range, Bool.and_eq_true];
       repeat' (any_goals (apply And.intro)); all_goals decide +kernel)))
  unless remaining.isEmpty do
    let goals ← remaining.mapM fun goal => goal.withContext do
      return ← ppExpr (← goal.getType)
    throwError "rcf: literal source replay did not close: {MessageData.joinSep goals m!"\n"}"
  return ← instantiateMVars candidate

/-- For a direct `Real.sqrt r`, lower `r` and recognise a positive integer value by
`norm_num`, returning it as a natural number. `none` for another head, a failed
rational recognition, or a nonpositive or non-integral value; lowering errors
propagate. -/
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

/-- How a source leaf names its anchor root, with the evidence tying the source
syntax to that root: a natural square root or a rational root with its alias
proof, a `Selected.real` application with its transported irreducibility
instance, or a normalized algebraic number with its selection proof and, when
the source carries one, its irreducibility instance. -/
private inductive SourceKind where
  | radical (radicand : Nat) (aliasProof : Expr)
  | root (parameters : RationalRoot.Parameters) (aliasProof : Expr)
  | selected (args : Array Expr) (checked : Expr)
  | normalized (selected : Expr) (checked : Option Expr)

/-- The default source kind: a radical with default arguments, the value
`deriving Inhabited` chose. -/
private instance : Inhabited SourceKind := ⟨.radical default default⟩

/-- The authenticated plan for one source leaf: its anchor root as a real
expression and as a value, the defining polynomial and isolating square that the
source syntax authenticates, the leaf's coordinates `field` over the anchor with
their literal, the proof `sourceProof`, and how the leaf was recognised. -/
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

/-- A placeholder inhabitant of `SourcePlan`. Its fields are not authenticated
evidence; an authenticated plan comes only from source recognition. -/
private instance : Inhabited SourcePlan where
  default := ⟨default, RealAlgebraicNumber.ofRat 0,
    DensePoly.ofList [], ⟨0, 0, 0⟩,
    DensePoly.ofList [], default, default, .radical 1 default⟩

/-- The ten arguments of `Selected.real` when it is the head of `e` after the
bounded unfolding of `FieldRuntime.unfoldHead?`; `none` otherwise. -/
private meta def selectedArgs? (e : Expr) : MetaM (Option (Array Expr)) := do
  let some selected ← FieldRuntime.unfoldHead? e (·.isAppOfArity ``Selected.real 10) |
    return none
  return some selected.getAppArgs

/-- Prove `value = expression` by `decide +kernel`. This checks that a field
element's coordinates are exactly their quoted literal; a residual goal is an
error. -/
private meta def coefficientProof (value expression : Expr) : MetaM Expr := do
  let goal ← mkAppM ``Eq #[value, expression]
  let candidate ← mkFreshExprMVar goal
  let remaining ← Lean.Elab.runTactic' candidate.mvarId! (← `(tactic| decide +kernel))
  unless remaining.isEmpty do
    throwError "rcf: source field coefficients differ from their literal encoding"
  return ← instantiateMVars candidate

/-- Decline an argument that `selectedArgs?` recognises. Otherwise recognise
`RealAlgebraicNumber.ofAlgebraic` and then `AlgebraicNumber.ofNormalized` in its
first argument, each by a separate bounded `FieldRuntime.unfoldHead?` search, and
return the normalized constructor's arguments and the proof that its value is
real; `none` if either search fails. -/
private meta def normalizedArgs? (argument : Expr) :
    MetaM (Option (Array Expr × Expr)) := do
  if (← selectedArgs? argument).isSome then return none
  let some real ← FieldRuntime.unfoldHead? argument
      (·.isAppOfArity ``RealAlgebraicNumber.ofAlgebraic 2) | return none
  let realArgs := real.getAppArgs
  let some algebraic ← FieldRuntime.unfoldHead? realArgs[0]!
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
      if (← RationalRoot.isNotation e) || e.isAppOfArity ``RealAlgebraicNumber.toReal 1 then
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

/-- The first eligibility check of the common-field frontend: `target` has free
variables, so that preparation can resolve checked aliases, or `hasRoot` finds
root notation, a real power or a `RealAlgebraicNumber.toReal` application.
`attempt` checks `Registration.deferExact` separately. -/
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

/-- `RationalRoot.parameters?`, with an `unsupported` error turned into `none`, so
that a source that is not a rational root falls through to the other
recognisers. Other errors, such as resource limits, are kept. -/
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
  let anchor ← match ← FieldRuntime.fieldArgs? argument with
    | some (_, anchor, _) => pure anchor
    | none => pure argument
  return .ok ((← selectedArgs? anchor).isSome || (← normalizedArgs? anchor).isSome, none)

/-- Bind source data by kernel reduction. An authentication failure is terminal
(`Hex.RCF.invariantTag`), rather than a solver decline or a retried request; a
resource limit keeps Lean's own error (`Retry.limit?`). -/
private meta def bindLiteral (goal : Expr) (literal : Expr)
    (kind label : String) : MetaM Expr := do
  try
    withOptions (fun opts =>
        debug.skipKernelTC.set (Elab.async.set opts false) false) do
      mkAuxTheorem goal (← mkEqRefl literal) (zetaDelta := true) (cache := false)
  catch error =>
    -- Core rethrows interrupt/runtime exceptions; a kernel timeout or deep recursion is
    -- not an authentication failure.
    if (← Retry.limit? error).isSome then throw error
    Hex.RCF.throwInvariant
      m!"rcf: {kind} source {label} must reduce to its literal encoding in the kernel\n{error.toMessageData}"

/-- Transport a `ZPoly.CheckedIrreducible` instance along an equality between a
source polynomial and its literal. -/
private meta def transportChecked (checked equality : Expr) : MetaM Expr := do
  let types ← mkAppM ``congrArg #[mkConst ``ZPoly.CheckedIrreducible, equality]
  mkAppM ``Eq.mp #[types, checked]

/-- A recognized root's arguments are evaluated by compiled code that cannot be
interrupted, and a shared argument can denote a value whose size grows with its
tree, so the tree must fit the node guard of `EvalGuard`. -/
private meta def rootTreeFits (argument : Expr) : MetaM Unit := do
  let limit := EvalGuard.maxNodes
  let nodes := Coefficients.treeSize argument
  if nodes > limit then
    throwError "rcf: {Hex.RealFormula.Reify.Error.toMessageData
      (.exceeded EvalGuard.nodesName limit 0 nodes)}"

/-- Recognise `argument` as a `Selected.real` application or, failing that, a
normalized real algebraic number, and return its value, polynomial, square and
source evidence. The argument tree must fit the node guard, and the polynomial is
bound to its literal in the kernel. A normalized number must also have a root
witness and enough precision, and its square is bound to its literal. A failed
check is an error; an unrecognised argument gives `none`. -/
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

/-- Build the `SourcePlan` of one source leaf. When `general` is present, the
supplied algebraic base and root degree are authenticated first. Otherwise the
leaf is recognised as a positive natural square root, by the supplied
rational-root parameters `root`, or as a selected or normalized generator,
possibly with a field element over it. `none` when no form is recognised; once a
form is chosen, its degree, witness, alias and coordinate errors propagate. -/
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
  let field? ← FieldRuntime.fieldArgs? argument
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
  let generator := anchorValue.toAlgebraic
  let field := (← FieldCompile.payload (p := generator.p) (root := generator.x)
    (← mkAppM ``RealAlgebraicNumber.toAlgebraic #[anchorExpr])
    (fun e => do FieldRuntime.evalRatPoly (← mkAppM ``PolyQuot.coeffs #[e]))
    fieldValue).coeffs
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

/-- The quantifier and matrix of a formula with exactly one quantifier; `none` for a
bare matrix or nested quantifiers. -/
private def oneQuantifier {n : Nat} (formula : RealFormula.Prenex n) :
    Option (RealFormula.Quantifier × RealFormula.QF (n + 1)) :=
  match formula with
  | .quant q (.matrix qf) => some (q, qf)
  | _ => none

/-- The source data of each leaf, for `CommonPrepare`. -/
private def SourcePlan.leaf (plan : SourcePlan) : CommonPrepare.Leaf :=
  ⟨plan.anchorValue, plan.field, ZPoly.toRatPoly plan.sourcePolynomial, plan.sourceSquare⟩

/-- Run `CommonPrepare` on the authenticated leaves, compile the source
arithmetic into its recorded program, and quote the checked coordinates. The
common field, its coordinates, the presentation table, the program values,
the divisor checks and the fixed-field sentence are the core's; this function
adds their quotations and proofs. -/
private meta def coordinates (source : Reify.Source) (leafSources : Array Expr)
    (plans : Array SourcePlan) : MetaM Coefficients.Coordinates := do
  let leafData := plans.map (·.leaf)
  let prepared := profileit "rcf common field" (← getOptions) fun _ =>
    CommonPrepare.prepare leafData
  let .ok c := prepared |
    throwError "rcf: common-field source presentation rejected"
  let p := c.p
  let s := c.s
  let hw := c.hw
  let hp := c.hp
  let _ : ZPoly.CheckedIrreducible p := c.checked
  let pExpr : Q(ZPoly) ← FieldLiteral.zpolyExpr p
  let sExpr : Q(DyadicSquare) ← FieldLiteral.squareExpr s
  let hwExpr ← mkDecideProof (q(atomWitness $pExpr $sExpr) : Q(Prop))
  let hpExpr ← mkDecideProof
    (q((mahlerPrec $pExpr : Int) ≤ ($sExpr).prec) : Q(Prop))
  let rootExpr ← mkAppM ``SimpleRoot.ofSquare #[pExpr, sExpr, hwExpr, hpExpr]
  let n := plans.size
  let anchorCoordinates : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp) :=
    fun i => FieldProgram.get c.coordinates i
  let anchorExpr ← FieldLiteral.valuesExpr pExpr rootExpr anchorCoordinates
  let leafValues := c.values leafData
  let fieldEntries := plans.map (·.fieldExpr)
  let fieldTy ← inferType fieldEntries[0]!
  let fieldFn ← FieldLiteral.finiteExpr fieldTy fieldEntries fieldEntries[0]!
  let valuesExpr ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit n))
    fun i => do
      let body ← mkAppM ``CommonPresentation.evalAt
        #[mkApp fieldFn i, mkApp anchorExpr i]
      mkLambdaFVars #[i] body
  let mut sourcePExprs : Array Expr := #[]
  let mut sourceSquareExprs : Array Expr := #[]
  let mut sourceWitnesses : Array Expr := #[]
  let mut sourcePrecisions : Array Expr := #[]
  let mut selectedProofs : Array Expr := #[]
  for plan in plans do
    let sourceP := plan.sourcePolynomial
    let sourceSquareExpr : Q(DyadicSquare) ← FieldLiteral.squareExpr plan.sourceSquare
    let sourcePExpr : Q(ZPoly) ← match plan.kind with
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
    let selected ← match plan.kind with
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
  let signTable ← FieldLiteral.signTableExpr pExpr rootExpr c.table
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
  let leaf (e : Expr) : MetaM (Option (Nat × FieldCompile.Result p
      (SimpleRoot.ofSquare p s hw hp))) := do
    let some index := leafSources.idxOf? e | return none
    let indexExpr ← mkAppM ``Fin.mk #[mkNatLit index,
      ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit index, mkNatLit n])]
    let proof ← mkAppM ``congrFun #[eqVal, indexExpr]
    return some (index, ⟨FieldProgram.get leafValues index, mkApp valuesExpr indexExpr, proof⟩)
  let repExpr ← mkAppM ``Field.literalRep #[pExpr, sExpr, hwExpr, hpExpr]
  let hrepExpr ← mkAppM ``Field.literalRep_mk #[pExpr, sExpr, hwExpr, hpExpr]
  let hrealExpr ← mkDecideProof (q(($sExpr).meetsRealAxis = true) : Q(Prop))
  let hrExpr ← mkAppM ``Field.literalRep_real
    #[pExpr, sExpr, hwExpr, hpExpr, hrealExpr]
  -- The core has checked that the value is nonzero; the singleton sign table
  -- always exists on a real field and records it.
  let nonzero (value : FieldCompile.Result p (SimpleRoot.ofSquare p s hw hp)) :
      MetaM Expr := do
    let (table, observed) := c.signEntry value.value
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
  let mut lowered : Array (Expr × Expr) := #[]
  for divisor in source.divisors do
    lowered := lowered.push (← Reify.lowerWithProof #[] divisor)
  -- Original divisors are compiled first and checked as soon as each is
  -- compiled, so a zero divisor is reported before any coefficient's guards.
  let (results, _, programValues) ← FieldCompile.compileProgram pExpr rootExpr repExpr
    hrepExpr hrExpr leafValues leaf nonzero (lowered.map (·.1) ++ source.coefficients)
    fun i result => do
      if i < lowered.size && Decidable.decide (result.value = 0) then
        throwError Hex.RCF.Reify.zeroDivisor
  let divisorResults := results.extract 0 lowered.size
  let coefficientResults := results.extract lowered.size results.size
  let coefficientNodes := coefficientResults.map (·.2)
  let m := coefficientNodes.size
  let formula ← FieldRuntime.evalFormula m source.formula
  let some (quantifier, qf) := oneQuantifier formula |
    throwError "rcf: expected one real quantifier over a matrix"
  let .ok input := c.input programValues coefficientNodes (divisorResults.map (·.2)).toList
      qf quantifier |
    throwError Hex.RCF.Reify.zeroDivisor
  let mut divisorProofs : Array Expr := #[]
  let mut divisorExpressions : Array Expr := #[]
  let mut divisorIdentities : Array Expr := #[]
  for ((compiled, _), divisor, equality) in divisorResults.zip (source.divisors.zip
      (lowered.map (·.2))) do
    let originalProof ← mkEqTrans compiled.proof (← mkEqSymm equality)
    let coordinateValue : Q(ℝ) ← mkAppM ``Field.value #[repExpr, compiled.expression]
    let divisorQ : Q(ℝ) ← pure divisor
    let equality : Q($coordinateValue = $divisorQ) ← pure originalProof
    let nonvanishing : Q($coordinateValue ≠ 0) ← nonzero compiled
    let proof := q(fun h : $divisorQ = 0 => $nonvanishing (Eq.trans $equality h))
    divisorProofs := divisorProofs.push proof
    divisorExpressions := divisorExpressions.push compiled.expression
    divisorIdentities := divisorIdentities.push originalProof
  let targetEntries := coefficientResults.map (·.1.expression)
  let fieldType ← mkAppM ``PolyQuot #[pExpr, rootExpr]
  let zeroExpr := mkApp3 (mkConst ``PolyQuot.ofRat) pExpr rootExpr q((0 : Rat))
  let targetExpr ← FieldLiteral.finiteExpr fieldType targetEntries zeroExpr
  let formulaWhnf ← whnf source.formula
  let matrixExpr ← whnf formulaWhnf.getAppArgs.back!
  -- State the matrix at the arity of its `.matrix` node, which is definitionally its
  -- own type: the replayed verdict is rewritten with lemmas over `QF (n + 1)`.
  let qfExpr ← mkExpectedTypeHint matrixExpr.getAppArgs.back!
    (mkApp (mkConst ``RealFormula.QF) matrixExpr.getAppArgs[0]!)
  let targetFin := mkApp (mkConst ``Fin) (mkNatLit m)
  let targetEqGoal ← withLocalDeclD `i targetFin fun i => do
    let interpreted ← mkAppM ``Field.value #[repExpr, mkApp targetExpr i]
    mkForallFVars #[i] (← mkEq interpreted (mkApp source.valuation i))
  let pointwise ← FieldLiteral.proveFinCases targetEqGoal (coefficientResults.map (·.1.proof))
  let eqVal ← mkAppM ``funext #[pointwise]
  let close (expression : Expr) : MetaM Expr := do
    instantiateMVars expression
  return {
    source, polynomial := p, square := s, witness := hw, precision := hp,
    checked := c.checked, arity := m, values := input.values,
    formula := qf, quantifier, polynomialExpr := pExpr, rootExpr,
    valuesExpr := ← close targetExpr, formulaExpr := qfExpr,
    valuationProof := ← close eqVal, divisorProofs,
    divisors := input.divisors, divisorExpressions, divisorIdentities
  }

/-- Compute the common-field coordinates of `source` and an irreducibility
instance for the common polynomial: the first source instance whose polynomial
is the common one, which must have the expected literal type, or else the
result of `certify`, which reuses a checked instance or constructs one.
Certification errors propagate. -/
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

/-- Prove `source` in its common field: compute and quote its coordinates and close
the goal with `proveFresh`, with kernel checking and synchronous elaboration
forced on. -/
private meta def prove (source : Reify.Source) (leafSources : Array Expr)
    (plans : Array SourcePlan) : MetaM Expr :=
    withOptions (fun options =>
      debug.skipKernelTC.set (Elab.async.set options false) false) do
  profileitM Exception "rcf algebraic frontend" (← getOptions)
    (do
      proveFresh (← coordinates source leafSources plans))

/-- Prove a source with no algebraic leaves by the base rational solver, after
checking its divisor guards, and transport the proof back along the source
equivalence. -/
private meta def proveRational (source : Reify.Source) : MetaM Expr := do
  Tactic.checkGuards source
  let proof ← Hex.RCF.proveRationalGoal source.sentence
  mkAppM ``Iff.mp #[source.sentenceProof, proof]

/-- The algebraic leaves from the coefficients and divisors, in first-seen order,
with their rational-root parameters or general-root bases and degrees where
available. `error` holds the first deferred error that gathering retains;
`sourcePlans` reports it once every scalar has been gathered. -/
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

/-- The radicand and exponent `1 / 2` of `Real.sqrt`, the operands of
`Real.rpow`, or the base and exponent of a generic power with a real exponent
that is definitionally the standard real power; `none` otherwise. -/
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

/-- Run `gatherStep` unless this expression pointer has already been gathered in
the same mode, inside a root base or outside one. The visit is recorded when
gathering returns leaves. -/
private meta partial def gatherCore (source : Expr) (leaves : Leaves)
    (bounded : Bool := false) :
    MetaM (Except Hex.RealFormula.Reify.Error (Option Leaves)) := do
  let key : Sym.ExprPtr × Bool := ({ expr := source }, bounded)
  if leaves.visited.contains key then return .ok (some leaves)
  match ← gatherStep source leaves bounded with
  | .ok (some result) => return .ok (some {result with visited := result.visited.insert key})
  | other => return other

/-- Collect the algebraic subterms that the common field needs. Inside a root base,
a subterm without roots is tried by bounded rational admission: success adds no
leaf, budget and limit errors are deferred, and an unsupported admission falls
through. When gathering a root's base finds algebraic leaves, the outer root is
recorded with its base and degree; an unsupported degree declines, and a degree
budget or limit error takes precedence over the base's deferred error. Otherwise
eligible leaves are recorded, deferring their budget and limit errors, or the
arithmetic operands are walked. Before whole-root rational normalization, root
notation must pass `RationalRoot.hasSyntax` and `RationalRoot.parameters?` is
called: either `.ok` result permits normalization, failed syntax admission or an
`unsupported` error declines, and other parameter errors propagate. -/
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
    | .error e@(.budget _) | .error e@(.exceeded ..) =>
        return .ok (some {leaves with error := leaves.error.or (some e)})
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
          | .error e@(.budget _) | .error e@(.exceeded ..) => pure (2, some e)
          | .error error => return .error error
        let updated : Leaves := {leaves with
          sources := (leaves.sources.push source)
          general := (leaves.general.insert source (base, degree))
          error := (leaves.error.or error)}
        return .ok (some updated)

  let (accepted, root, deferred) ← match ← eligible source with
    | .ok (accepted, root) => pure (accepted, root, none)
    | .error e@(.budget _) | .error e@(.exceeded ..) => pure (true, none, some e)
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
    if ← isNatExponent args[5]! then
      return ← gatherCore args[4]! leaves bounded
  if (← RationalRoot.isNotation e) || (← RationalRoot.isRealPower e) then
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

/-- Lower the entire scalar once, with no registered subjects, and collect its
algebraic subterms with `gatherCore`. -/
private meta def gather (source : Expr) (leaves : Leaves) :
    MetaM (Except Hex.RealFormula.Reify.Error (Option Leaves)) := do
  gatherCore (← Reify.lowerSources #[] source) leaves

/-- Preserve the admission origin without classifying diagnostic strings. -/
private inductive PlanError where
  | recognition (error : Hex.RealFormula.Reify.Error)
  | commonDegree (limit consumed requested : Nat)

private def PlanError.toError : PlanError → Hex.RealFormula.Reify.Error
  | .recognition error => error
  | .commonDegree limit consumed requested =>
    .exceeded AlgebraicRoot.commonDegreeName limit consumed requested

private def PlanError.toMessageData : PlanError → MessageData
  | .recognition error => error.toMessageData
  | e@(.commonDegree ..) => m!"rcf: {e.toError.toMessageData}"

/-- Screen the source proofs, coefficients and divisors with `checkExpr`. Gather the
coefficients and then the divisors, giving `none` on a decline and tagging
structured errors as `recognition`; a retained deferred error is reported after
gathering succeeds. Leaves are authenticated in first-seen order, a missing plan
being an internal error. For each distinct anchor value the degree product is
multiplied by the degree of its canonical polynomial, and `commonDegree` is
returned as soon as the product exceeds `rcf.algebraic.commonDegree`. -/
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
          return .error (.commonDegree limit degree requested)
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

/-- Prepare `target` and run `finish` on its leaves and plans, at a new
metavariable depth, with kernel checking on and asynchronous elaboration off.
The result is `unsupported` when leaf collection declines or finds no
algebraic leaves. On success the caller's metavariable state is restored and
auxiliary declarations are kept; on an error or exception the saved state is
restored. -/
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

/-- `prepareWith` producing authenticated coordinates. Algebraic bases are
prepared by the same function, sharing `baseCache` across the recursion. -/
private meta partial def prepareCached (baseCache : IO.Ref (ExprMap AlgebraicRoot.Identity))
    (target : Expr) : MetaM (Except Hex.RealFormula.Reify.Error Coefficients.Coordinates) :=
  prepareWith (fun source leaves plans => do
    (← coordinates source leaves plans).authenticate) (prepareCached baseCache) baseCache target

/-- How the common-field frontend ended. A decline after preparation carries
the prepared target and the state just after preparation. -/
private inductive Outcome where
  | result (result : HandlerResult)
  | declined
  | prepared (prepared : Except Hex.RealFormula.Reify.Error Reify.Source)
      (state : Meta.SavedState)

/-- Run the common-field frontend on `target`. It declines before preparation when
`target` is not a `candidate` or `Registration.deferExact` defers it. It returns
`.prepared` for an unsupported preparation, for a single coefficient that
`Tactic` handles with rational guards, and for a decline during leaf
recognition; `dispatch` passes only a successfully prepared source on to
`Tactic.proveSource`. The rational solver proves a source with no coefficients
and rational guards, or whose leaf collection finds no algebraic leaves; any
other source is proved in its common field. Other preparation and recognition
errors fail. -/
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

/-- Prepare `target` as an `Environment`: the authenticated source together with
a quoted common-field irreducibility certificate, which the `Environment`
methods validate independently of the finite source evidence. One cache serves
the entire recursive preparation, and every nested failure is terminal for this
call. The cache is discarded when the call returns, including after a nested
environment rollback. -/
meta def prepareField (target : Expr) :
    MetaM (Except Hex.RealFormula.Reify.Error Environment) := do
  let baseCache ← IO.mkRef ({} : ExprMap AlgebraicRoot.Identity)
  CommonTactic.prepareWith (fun source leaves plans => do
      (← CommonTactic.prepareField source leaves plans).authenticate)
    (CommonTactic.prepareCached baseCache) baseCache target

/-- Authenticate the exact algebraic fragment in source coefficient order,
before root/cell production, without quoting common-field irreducibility,
including recursive algebraic-base aliases. Every original divisor remains
required. Rational-only sources use the base solver; registered constants use
their finite-certificate frontend. No root/cell verdict is computed. A decline
or exception restores caller state and never starts a different solver. -/
meta def prepare (target : Expr) :
    MetaM (Except Hex.RealFormula.Reify.Error Coordinates) := do
  let baseCache ← IO.mkRef ({} : ExprMap AlgebraicRoot.Identity)
  CommonTactic.prepareCached baseCache target

end Hex.RCF.RealCoefficients.Coefficients
