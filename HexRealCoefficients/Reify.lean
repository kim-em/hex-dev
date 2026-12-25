/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexRealFormulaTheory.Reify
public meta import HexRCF.Reify
public meta import HexRCF.Tactic
public meta import HexRealCoefficients.Registration
public meta import HexRealCoefficients.Interpret
public import HexRealAlgebraicTheory.Basic
public import HexRealCoefficients.Conversion
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public meta section

/-!
# Closed-coefficient source schemas

This frontend produces an equivalence with a shared real formula at a fixed
valuation. It does not authenticate coefficient providers or discharge divisor
guards, and does not register a solver. Consumers must validate every retained
guard before using a coefficient environment or a decision certificate.
-/

namespace Hex.RCF.RealCoefficients.Reify

open Lean Meta Qq

/-- A shared schema specialized at the exact source coefficients. Guards are
original divisor expressions after checked alias substitution, interpreted in
ℝ for rational and supported real-algebraic carriers, before normalization.
This is pending frontend data, not an authenticated
coefficient environment or an accepted solver certificate. -/
structure Source where
  /-- Fully instantiated original goal, before division preprocessing or
  coefficient abstraction. -/
  original : Expr
  /-- Sentence after checked source lowering and division normalization. -/
  sentence : Expr
  /-- Ordinary-kernel equivalence between the lowered sentence and the source. -/
  sentenceProof : Expr
  /-- Closed real coefficient expressions in first-occurrence order. -/
  coefficients : Array Expr
  /-- Original divisors after checked alias substitution; each must separately
  be proved nonzero. Depth-first preorder visits the outer divisor before its
  operands, with the left operand first. Repeated source occurrences may share
  the same obligation. -/
  divisors : Array Expr
  /-- Shared `Prenex coefficients.size` syntax. -/
  formula : Expr
  /-- The fixed valuation assigning each coordinate its source coefficient. -/
  valuation : Expr
  /-- Ordinary-kernel proof of `Prenex.toProp formula valuation ↔ original`. -/
  proof : Expr
  /-- Shared reflection usage, including source admission and proof assembly. -/
  usage : Hex.Reflect.BudgetUsage

private abbrev FrontendM := Hex.RealFormula.Reify.ReifyM

/-- Report `e` with its diagnostic as a structured `unsupported` error, so that the
caller can recognise a syntax decline. -/
private def reject (e : Expr) (message : String) : FrontendM α :=
  throwThe Hex.RealFormula.Reify.Error (.unsupported e message)

private def isClosed (e : Expr) : Bool :=
  !e.hasFVar && !e.hasMVar && !e.hasLooseBVars

private def isReal (e : Expr) : MetaM Bool := do
  isDefEq (← inferType e) (mkConst ``Real)

/-- Source subterms already scanned, by pointer. A shared subterm is scanned
once, so the scan follows the size of the source as a DAG; its divisors are
recorded at the first visit. -/
private structure ScanSeen where
  scalar : Std.HashSet Sym.ExprPtr := {}
  casts : Std.HashSet Sym.ExprPtr := {}

/-- Mark `e` as visited by one scan, returning whether it was already visited. -/
private def seen (field : ScanSeen → Std.HashSet Sym.ExprPtr)
    (update : ScanSeen → Std.HashSet Sym.ExprPtr → ScanSeen) (e : Expr) :
    StateRefT ScanSeen FrontendM Bool := do
  let key : Sym.ExprPtr := { expr := e }
  let s ← get
  if (field s).contains key then return true
  set (update s ((field s).insert key))
  return false

/-- Closed scalar syntax is recognized independently of ring simplification.
In particular zero multiplication does not discard a divisor. -/
private abbrev ScanM := StateRefT (Array Expr) (StateRefT ScanSeen FrontendM)

/-- Casts do not hide rational division obligations. Non-field division
inside a cast is outside the coefficient grammar. Shared `cleared` validation
subsequently rejects lambdas/lets and other syntax this literal traversal does
not interpret; both checks are required before a cast can be admitted. -/
private partial def castGuards (e : Expr) : ScanM Unit := do
  if ← (seen (·.casts) (fun s c => { s with casts := c }) e : StateRefT ScanSeen FrontendM Bool) then
    return
  let (op, args) := e.getAppFnArgs
  let divisor := if op == ``HDiv.hDiv && args.size == 6 then some args[5]!
    else if op == ``Inv.inv && args.size == 3 then some args[2]! else none
  if let some d := divisor then
    unless isClosed d do reject e "division inside a literal cast must have a closed divisor"
    unless (← inferType d).isConstOf ``Rat do
      reject e "division inside a literal cast must be rational"
    let d : Q(ℚ) := d
    modify (·.push q(($d : ℝ)))
  for a in args do castGuards a

/-- Lowered results of converted values, shared by every nested lowering. -/
private abbrev LowerM := StateRefT (Array Expr) (StateRefT (Std.HashMap ExprStructEq Expr) MetaM)

/-- Whether `e` has a subterm that is one of the registered whole subjects. -/
private def mentionsRegistered (registered : Array Expr) (e : Expr) : MetaM Bool := do
  if registered.isEmpty then return false
  let found ← IO.mkRef false
  Meta.forEachExpr' e fun s => do
    if ← found.get then return false
    if ← registered.anyM (Registration.sameSubject s) then
      found.set true
      return false
    return true
  found.get

/-- Lower visible rational and checked algebraic constructors using their
proved interpretations, preserving exact registered whole subjects. A converted
value is lowered once: `Conversion.step?` rebuilds its operands as fresh nodes,
so the nested results are cached structurally rather than by pointer, and a
shared source subterm is lowered once however many conversions reach it. -/
private partial def lowerGo (registered : Array Expr) (source : Expr) : LowerM Expr := do
  let (lowered, _) ← Meta.transformWithCache source {} (pre := fun e => do
    if ← registered.anyM (fun value => liftM (Registration.sameSubject e value)) then
      return .done e
    if ← isProof e then return .done e
    -- `c ^ 0 = 1` whatever `c` is (`pow_zero`), so a closed base under a
    -- literal zero exponent is pruned before leaf collection and is never
    -- evaluated. Its original divisors were inventoried before lowering. A base
    -- with a registered subject is kept, so the handler that encloses that
    -- subject still sees its occurrence.
    if isClosed e && e.isAppOfArity ``HPow.hPow 6 then
      let args := e.getAppArgs
      if (← isReal args[4]!) && (← isNatExponent args[5]!) &&
          (← natExponent? args[5]!) == some 0 &&
          !(← liftM (mentionsRegistered registered args[4]!)) then
        let base : Q(ℝ) := args[4]!
        let exponent : Q(ℕ) := args[5]!
        if ← isDefEq e q($base ^ $exponent) then
          -- The general law, since the checked equality may rewrite inside
          -- the base before it reaches this power.
          modify (·.push q(@pow_zero ℝ _))
          return .done q((1 : ℝ))
    if let some (value, proof) ← Conversion.step? e then
      let expected ← mkAppM ``Eq #[e, value]
      unless ← isDefEq (← inferType proof) expected do
        throwError "rcf: source conversion has the wrong equality"
      let proof ← mkExpectedTypeHint proof expected
      modify (·.push proof)
      let key : ExprStructEq := { val := value }
      if let some r := (← getThe (Std.HashMap ExprStructEq Expr))[key]? then
        return .done r
      let r ← lowerGo registered value
      modifyThe (Std.HashMap ExprStructEq Expr) (·.insert key r)
      return .done r
    if isClosed e && e.isAppOfArity ``Hex.RealAlgebraicNumber.toReal 1 &&
        e.appArg!.isAppOfArity ``Hex.RealAlgebraicNumber.ofRat 1 then
      let value : Q(ℚ) := e.appArg!.appArg!
      return .done q(($value : ℝ))
    return .continue) (skipInstances := true)
  return lowered

/-- Run the lowering traversal with a fresh expression cache and the caller's
accumulated conversion equations, store the extended equations, and return the
lowered expression. -/
private def lowerCore (registered : Array Expr) (source : Expr) :
    StateRefT (Array Expr) MetaM Expr := do
  let proofs ← get
  let (r, proofs) ← ((lowerGo registered source).run proofs).run' {}
  set proofs
  return r

/-- Lower visible constructor syntax, keeping registered whole subjects exact. -/
def lowerSources (registered : Array Expr) (source : Expr) : MetaM Expr :=
  Prod.fst <$> (lowerCore registered source).run #[]

/-- Validate closed real coefficient syntax and collect its original divisor
obligations, once per subterm. A whole registered subject is admitted after its
divisors are checked to be closed and of a supported type. In real algebraic
payloads, the divisors recognised by `Conversion.divisor?` and supported
`HDiv.hDiv` and `Inv.inv` applications are collected, rational constructor
arguments go through `castGuards`, and the unsupported carrier divisions and
integer powers that the payload scan checks for are rejected. A real power needs
a bounded reciprocal exponent, and a natural power a bounded literal exponent;
arithmetic and numerals need the standard real instances where checked. -/
private partial def scalar (registered : Array Expr) (source : Expr) : ScanM Unit := do
  if ← (seen (·.scalar) (fun s c => { s with scalar := c }) source :
      StateRefT ScanSeen FrontendM Bool) then
    return
  let e := source.consumeMData
  unless isClosed e do reject e "coefficient must be closed"
  if ← registered.anyM (fun value => liftM (Registration.sameSubject e value)) then
    -- A registered whole subject is admitted first, but its original field
    -- divisions are still source obligations, even inside analytic syntax,
    -- and so are real-algebraic carrier divisions, as in a converted coefficient.
    let _ ← Meta.transformWithCache e {} (pre := fun part => do
      if ← isProof part then return .done part
      if let some divisor ← Conversion.divisor? part then
        unless isClosed divisor do
          reject part "division inside a registered subject must have a closed divisor"
        modify (·.push divisor)
        return .continue
      let (op, args) := part.getAppFnArgs
      let divisor := if op == ``HDiv.hDiv && args.size == 6 then some args[5]!
        else if op == ``Div.div && args.size == 4 then some args[3]!
        else if op == ``Inv.inv && args.size == 3 then some args[2]! else none
      if let some d := divisor then
        unless isClosed d do
          reject part "division inside a registered subject must have a closed divisor"
        if ← isReal d then modify (·.push d)
        else if (← inferType d).isConstOf ``Rat then
          let d : Q(ℚ) := d
          modify (·.push q(($d : ℝ)))
        else reject part "division inside a registered subject must be real or rational"
      return .continue) (skipInstances := true)
    return ()
  if e.isAppOfArity ``Hex.RealAlgebraicNumber.toReal 1 then
    -- Retain visible rational payload guards in both checked-constructor
    -- branches, including an unused fallback. Conversion does not erase them.
    let _ ← Meta.transformWithCache e.appArg! {} (pre := fun part => do
      if ← isProof part then return .done part
      if let some divisor ← Conversion.divisor? part then
        unless isClosed divisor do
          reject part "division in a converted coefficient must have a closed divisor"
        modify (·.push divisor)
      else
        let (op, args) := part.getAppFnArgs
        let divisor := if op == ``HDiv.hDiv && args.size == 6 then some args[5]!
          else if op == ``Inv.inv && args.size == 3 then some args[2]! else none
        if let some d := divisor then
          unless isClosed d do
            reject part "division in a converted coefficient must have a closed divisor"
          if (← inferType d).isConstOf ``Rat then
            let d : Q(ℚ) := d
            modify (·.push q(($d : ℝ)))
          else
            let ty ← inferType d
            if ty.isAppOfArity ``Hex.QAdjoin 1 then
              let generator := ty.appArg!
              if generator.isAppOfArity ``Hex.RealAlgebraicNumber.toAlgebraic 1 ||
                  generator.isAppOfArity ``Hex.AlgebraicNumber.ofReal 1 then
                let value ← mkAppM ``Coefficients.ofField #[generator.appArg!, d]
                modify (·.push (← mkAppM ``Hex.RealAlgebraicNumber.toReal #[value]))
              else reject part "division in a converted field requires a real generator"
            else reject part "division in a converted coefficient has an unsupported carrier"
        if op == ``HPow.hPow && args.size == 6 then
          if (← inferType args[5]!).isConstOf ``Int then
            reject part "integer powers in converted coefficients are unsupported"
        if [``Hex.RealAlgebraicNumber.intPow, ``Hex.AlgebraicNumber.intPow,
            ``Hex.PolyQuot.intPow].contains op then
          reject part "integer powers in converted coefficients are unsupported"
        if [``Hex.AlgebraicNumber.div, ``Hex.AlgebraicNumber.inv,
            ``Hex.PolyQuot.div, ``Hex.PolyQuot.inv].contains op then
          reject part "raw carrier division in converted coefficients is unsupported"
      if part.isAppOfArity ``Hex.RealAlgebraicNumber.ofRat 1 ||
          part.isAppOfArity ``Hex.AlgebraicNumber.ofRat 1 then
        let value : Q(ℚ) := part.appArg!
        castGuards value
        let _ ← Hex.RealFormula.Reify.cleared #[] q(($value : ℝ))
        return .done part
      return .continue) (skipInstances := true)
    return ()
  if e.isConstOf ``Real.pi then return ()
  if e.isAppOfArity ``Real.exp 1 then
    let argument := e.appArg!.consumeMData
    unless argument.isAppOfArity ``OfNat.ofNat 3 &&
        getRawNatValue? argument.getAppArgs[1]! == some 1 do
      reject e "only Real.exp 1 is a named exponential coefficient"
    unless ← isDefEq argument q((1 : ℝ)) do
      reject e "nonstandard numeral instance in exponential coefficient"
    return ()
  let args := e.getAppArgs
  let op := e.getAppFn.constName?
  if e.isAppOfArity ``Real.sqrt 1 then
    return ← scalar registered e.appArg!
  if e.isAppOfArity ``Real.rpow 2 then
    scalar registered args[0]!
    scalar registered args[1]!
    let _ ← Coefficients.rootDegree (← lowerSources registered args[1]!)
    return ()
  if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv].any (op == some ·) &&
      args.size == 6 then
    unless (← isReal args[4]!) && (← isReal args[5]!) do
      reject e "coefficient arithmetic operands must have type Real"
    let a : Q(ℝ) := args[4]!
    let b : Q(ℝ) := args[5]!
    let canonical := if op == some ``HAdd.hAdd then q($a + $b)
      else if op == some ``HSub.hSub then q($a - $b)
      else if op == some ``HMul.hMul then q($a * $b) else q($a / $b)
    unless ← isDefEq e canonical do reject e "nonstandard real arithmetic instance"
    if op == some ``HDiv.hDiv then modify (·.push args[5]!)
    scalar registered args[4]!
    scalar registered args[5]!
    return ()
  if [``Neg.neg, ``Inv.inv].any (op == some ·) && args.size == 3 then
    unless ← isReal args[2]! do reject e "coefficient operand must have type Real"
    let a : Q(ℝ) := args[2]!
    let canonical := if op == some ``Neg.neg then q(-$a) else q($a⁻¹)
    unless ← isDefEq e canonical do reject e "nonstandard real unary operation"
    if op == some ``Inv.inv then modify (·.push args[2]!)
    scalar registered args[2]!
    return ()
  if e.isAppOfArity ``HPow.hPow 6 then
    if ← isRealExponent args[5]! then
      unless ← isReal args[4]! do reject e "coefficient base must have type Real"
      let a : Q(ℝ) := args[4]!
      let p : Q(ℝ) := args[5]!
      unless ← isDefEq e q($a ^ $p) do reject e "nonstandard real power instance"
      scalar registered args[4]!
      scalar registered args[5]!
      let _ ← Coefficients.rootDegree (← lowerSources registered args[5]!)
      return ()
    unless ← isNatExponent args[5]! do
      reject e "coefficient exponent must be a natural literal or positive reciprocal root degree"
    let some exponent ← natExponent? args[5]!
      | reject e "coefficient exponents must be natural literals"
    EvalGuard.exponent exponent
    unless ← isReal args[4]! do reject e "coefficient base must have type Real"
    let a : Q(ℝ) := args[4]!
    let n : Q(ℕ) := args[5]!
    unless ← isDefEq e q($a ^ $n) do reject e "nonstandard real power instance"
    return ← scalar registered args[4]!
  if [``OfNat.ofNat, ``Nat.cast, ``Int.cast, ``Rat.cast, ``RatCast.ratCast,
      ``OfScientific.ofScientific].any (op == some ·) then
    castGuards e
    let _ ← Hex.RealFormula.Reify.cleared #[] e
    return ()
  reject e "unsupported closed coefficient syntax"

/-- Reject a set membership unless it is `x ∈ Set.Ioc a b` with closed dyadic
rational endpoints that pass the numerator bound. -/
private def checkInterval (source : Expr) : FrontendM Unit := do
  if let (``Membership.mem, #[_, _, _, set, _]) := source.getAppFnArgs then
    let (kind, args) := set.getAppFnArgs
    unless kind == ``Set.Ioc && args.size == 4 do
      reject source "only literal-dyadic Set.Ioc domains are supported"
    for endpoint in #[args[2]!, args[3]!] do
      unless isClosed endpoint do reject endpoint "interval endpoints must be literal dyadic rationals"
      let view ← Hex.RealFormula.Reify.cleared #[] endpoint
      Coefficients.boundNumerator view.numerator
      let eQ : Q(ℝ) := endpoint
      let ⟨q, _, _, _⟩ ← Mathlib.Meta.NormNum.deriveRat eQ (_inst := q(inferInstance))
      unless q.den == 2 ^ q.den.log2 do
        reject endpoint "interval endpoints must be literal dyadic rationals"

/-- Domain syntax is validated before substituting coefficient aliases. -/
private def checkDomains (source : Expr) : FrontendM Unit := do
  let _ ← Meta.transformWithCache source {} (pre := fun e => do
    checkInterval e
    return .continue) (skipInstances := true)

/-- Walk `source`, skipping instance arguments, and pass each outermost closed real
subterm to `scalar` for validation and divisor collection. An open real division
needs real operands, the standard division instance and a closed denominator,
which is recorded. An open inverse is rejected. -/
private def preflight (registered : Array Expr) (source : Expr) : FrontendM (Array Expr) := do
  let ((_, divisors), _) ← ((Meta.transformWithCache (m := ScanM) source {} (pre := fun e => do
    if ← isReal e then
      if isClosed e then
        scalar registered e
        return .done e
      let (op, args) := e.getAppFnArgs
      if op == ``HDiv.hDiv && args.size == 6 then
        unless (← isReal args[4]!) && (← isReal args[5]!) do
          reject e "division operands must have type Real"
        let a : Q(ℝ) := args[4]!
        let b : Q(ℝ) := args[5]!
        unless ← isDefEq e q($a / $b) do reject e "nonstandard real division instance"
        unless isClosed args[5]! do reject e "division depending on the quantified variable"
        modify (·.push args[5]!)
      if op == ``Inv.inv then reject e "inversion depending on the quantified variable"
    return .continue) (skipInstances := true)).run #[]).run {}
  return divisors

/-- Whether `e` is a named coefficient source: a registered subject, a
real-algebraic value, a square root, `Real.rpow`, `π`, `Real.exp`, or a power
with a real exponent. -/
private def isNamedSource (registered : Array Expr) (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if (← registered.anyM (Registration.sameSubject e)) ||
      e.isAppOfArity ``Hex.RealAlgebraicNumber.toReal 1 ||
      e.isAppOfArity ``Real.sqrt 1 || e.isAppOfArity ``Real.rpow 2 ||
      e.isConstOf ``Real.pi || e.isAppOfArity ``Real.exp 1 then return true
  if e.isAppOfArity ``HPow.hPow 6 then
    return ← isRealExponent e.getAppArgs[5]!
  return false

/-- Whether `source` is a named source or one occurs among its application
arguments, searched recursively, stopping at types and proofs and skipping
instance arguments. Answers are cached by the expression without its outer
metadata; a collection pass shares `cache` across all closed real subterms. -/
private partial def hasNamedSource (cache : IO.Ref (ExprMap Bool))
    (registered : Array Expr) (source : Expr) : MetaM Bool := do
  let e := source.consumeMData
  if let some result := (← cache.get)[e]? then return result
  let compute : MetaM Bool := do
    if (← isType e) || (← isProof e) then return false
    if ← isNamedSource registered e then return true
    let fn := e.getAppFn
    let args := e.getAppArgs
    if args.isEmpty then return false
    let infos := (← getFunInfoNArgs fn args.size).paramInfo
    for i in [:args.size] do
      if h : i < infos.size then
        if infos[i].isInstance then continue
      if ← hasNamedSource cache registered args[i]! then return true
    return false
  let result ← compute
  cache.modify (·.insert e result)
  return result

/-- The first named or registered whole subject, in source order. Closed inverses
and quotients retain their original whole-subject witness choice. -/
def firstNamed? (registered : Array Expr) (sources : Array Expr) : MetaM (Option Expr) := do
  let cache ← IO.mkRef ({} : ExprMap Bool)
  let mut found := none
  for source in sources do
    let (_, next) ← (Meta.transformWithCache (m := StateRefT (Option Expr) MetaM)
      source {} (pre := fun e => do
        if (← get).isSome then return .done e
        if (← isType e) || (← isProof e) then return .done e
        let wholeQuotient := e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``Inv.inv 3
        if (← isNamedSource registered e) ||
            (wholeQuotient && (← hasNamedSource cache registered e)) then
          set (some e.consumeMData)
          return .done e
        return .continue) (skipInstances := true)).run found
    found := next
    if found.isSome then break
  return found

/-- Extend the simp set with `Nat.cast_ofNat`, `Nat.cast_zero`, `Nat.cast_one` and
`Int.cast_ofNat`, for reconstructing source equalities. -/
private def addCasts (theorems : SimpTheorems := {}) : MetaM SimpTheorems := do
  let mut theorems := theorems
  for name in #[``Nat.cast_ofNat, ``Nat.cast_zero, ``Nat.cast_one, ``Int.cast_ofNat] do
    theorems ← theorems.addConst name
  return theorems

/-- Simplify each goal by the natural and integer cast lemmas (`addCasts`) and try
reducible `rfl`, returning the goals still open. -/
private def castGoals (goals : List MVarId) : MetaM (List MVarId) := do
  let context ← Simp.mkContext (simpTheorems := #[← addCasts])
    (congrTheorems := ← getSimpCongrTheorems)
  let mut remaining := []
  for id in goals do
    let (next, _) ← simpTarget id context
    if let some id := next then
      remaining := remaining ++
        (← Lean.Elab.runTactic' id (← `(tactic| try with_reducible rfl)))
  return remaining

/-- Prove `source = lowered` by simplifying with the lowering's conversion
equations, the cast lemmas and `RealAlgebraicNumber.ofRat_toReal`, then
reducible `rfl`. Any goal left open is an error. -/
private def lowerProof (source lowered : Expr) (proofs : Array Expr) : MetaM Expr := do
  if source == lowered then return ← mkEqRefl source
  let mut theorems : SimpTheorems := {}
  for proof in proofs do
    theorems ← theorems.add (.other (← mkFreshId)) #[] proof
  theorems ← addCasts (← theorems.addConst ``Hex.RealAlgebraicNumber.ofRat_toReal)
  let candidate ← mkFreshExprMVar (← mkEq source lowered)
  let context ← Simp.mkContext (simpTheorems := #[theorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let (remaining, _) ← simpTarget candidate.mvarId! context
  if let some id := remaining then
    let goals ← Lean.Elab.runTactic' id (← `(tactic| try with_reducible rfl))
    unless goals.isEmpty do throwError "rcf: source lowering has no checked equality"
  return ← instantiateMVars candidate

/-- Exact checked constructor lowering, for proofs of original guards and aliases. -/
def lowerWithProof (registered : Array Expr) (source : Expr) : MetaM (Expr × Expr) := do
  let (lowered, proofs) ← (lowerCore registered source).run #[]
  return (lowered, ← lowerProof source lowered proofs)

/-- Replace variable-dependent division by multiplication with a closed
reciprocal, and a closed inverse `c⁻¹` without named sources, which is not a
coordinate, by the rational division `1 / c` the shared reifier reads. Original
guards were collected before this conversion. -/
private def normalize (registered : Array Expr) (source : Expr) : MetaM Expr := do
  let cache ← IO.mkRef ({} : ExprMap Bool)
  Prod.fst <$> Meta.transformWithCache source {} (pre := fun e => do
    if isClosed e && (← isReal e) then
      if ← hasNamedSource cache registered e then return .done e
      if e.isAppOfArity ``Inv.inv 3 then
        let a : Q(ℝ) := e.appArg!
        unless ← isDefEq e q($a⁻¹) do return .done e
        return .continue (some q(1 / $a))
      return .continue
    if e.isAppOfArity ``HDiv.hDiv 6 && (← isReal e) then
      let args := e.getAppArgs
      let a : Q(ℝ) := args[4]!
      let b : Q(ℝ) := args[5]!
      if ← hasNamedSource cache registered b then
        return .continue (some q($a * $b⁻¹))
      return .continue (some q($a * ((1 : ℝ) / $b)))
    return .continue) (skipInstances := true)

/-- A closed ring operation the shared polynomial reifier interprets itself:
`+`, `-`, `*`, negation and a literal natural power within `exponent`. -/
private def ringNode (exponent : Nat) (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 ||
      e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``Neg.neg 3 then return true
  if e.isAppOfArity ``HPow.hPow 6 then
    let power := e.getAppArgs[5]!
    unless ← isNatExponent power do return false
    let some n ← natExponent? power | return false
    return n ≤ exponent
  return false

/-- The registered-subject occurrences reachable from `e` through ring
operations, stopping at each whole registered subject. Occurrences under any
other operation, such as a root or an inverse, are not reachable: splitting
cannot expose them as polynomial coordinates. Results are memoized in `memo`. -/
private partial def reachable (memo : IO.Ref (ExprMap (Array Expr))) (registered : Array Expr)
    (exponent : Nat) (e : Expr) : MetaM (Array Expr) := do
  let e := e.consumeMData
  if let some found := (← memo.get)[e]? then return found
  let found ← do
    if ← registered.anyM (fun subject => liftM (Registration.sameSubject e subject)) then
      pure #[e]
    else if !(← ringNode exponent e) then pure #[]
    else
      let args := e.getAppArgs
      let operands := if e.isAppOfArity ``Neg.neg 3 then #[args[2]!]
        else if e.isAppOfArity ``HPow.hPow 6 then #[args[4]!] else #[args[4]!, args[5]!]
      -- Distinct occurrences only, so each array is bounded by the subjects.
      operands.foldlM (fun found operand => do
        let more ← reachable memo registered exponent operand
        return more.foldl (fun acc o => if acc.contains o then acc else acc.push o) found) #[]
  memo.modify (·.insert e found)
  return found

/-- Abstract closed coefficients containing named or registered inputs. By
default each maximal such subterm is one coordinate. A registered-subject
occurrence reachable through ring operations from two or more of those
subterms is *shared*. Subterms reaching a shared occurrence are split through
ring operations, so the occurrence becomes one coordinate and `2 * π` and
`π ^ 2` are polynomials in it. A registered subject is never split. Sharing is
structural, matching coordinate substitution. Purely rational arithmetic
remains in the shared polynomial reifier; the coefficient interpreter retains
arithmetic within each abstracted subject. Splitting is opt-in (`split`):
`Finite.handle` uses it only after the maximal coordinates fail. -/
private def collect (registered : Array Expr) (exponent : Nat) (split : Bool)
    (source : Expr) : MetaM (Array Expr) := do
  let cache ← IO.mkRef ({} : ExprMap Bool)
  let pass (split : Expr → MetaM Bool) : MetaM (Array Expr) := do
    let (_, (values, _)) ← (Meta.transformWithCache
        (m := StateRefT (Array Expr × ExprSet) MetaM) source {} (pre := fun e => do
      if isClosed e && (← isReal e) && (← hasNamedSource cache registered e) then
        if ← split e then return .continue
        let (values, seen) ← get
        unless seen.contains e do set (values.push e, seen.insert e)
        return .done e
      return .continue) (skipInstances := true)).run (#[], ({} : ExprSet))
    return values
  let maximal ← pass fun _ => pure false
  unless split do return maximal
  let memo ← IO.mkRef ({} : ExprMap (Array Expr))
  let mut counts : ExprMap Nat := {}
  for value in maximal do
    for occurrence in ← reachable memo registered exponent value do
      counts := counts.insert occurrence (counts.getD occurrence 0 + 1)
  let shared := counts.toList.filterMap fun (e, k) => if 2 ≤ k then some e else none
  if shared.isEmpty then return maximal
  pass fun e => do
    unless ← ringNode exponent e do return false
    if ← registered.anyM (fun subject => liftM (Registration.sameSubject e.consumeMData subject)) then
      return false
    return (← reachable memo registered exponent e).any shared.contains

/-- Run `k` with fresh real local variables `c_i`, one for each value from index
`i` on, appended to `parameters`. -/
private def withParameters (values : Array Expr) (i : Nat) (parameters : Array Expr)
    (k : Array Expr → MetaM α) : MetaM α := do
  if h : i < values.size then
    withLocalDeclD (Name.mkSimple s!"c{i}") (mkConst ``Real) fun p =>
      withParameters values (i + 1) (parameters.push p) k
  else k parameters
termination_by values.size - i

/-- Substitute only explicit checked real aliases, retaining the exact syntax
of their closed values and a proof back to the original proposition. -/
private def closeSource (source : Expr) : FrontendM (Expr × Expr) := do
  if source.hasMVar || source.hasLooseBVars then
    reject source "source sentence has unresolved metavariables"
  let mut closed := source
  let mut proof ← mkEqRefl source
  for id in (collectFVars {} source).fvarIds do
    let symbol := mkFVar id
    let some binding ← Hex.RCF.Reify.closeCoefficient? symbol
      | reject symbol "source parameter needs an explicit equality to a closed real value"
    let abstraction := mkLambda `coefficient .default (mkConst ``Real) (closed.abstract #[symbol])
    proof ← mkEqTrans proof (← mkAppM ``congrArg #[abstraction, binding.proof])
    closed := closed.replaceFVar symbol binding.value
  unless isClosed closed do reject source "source sentence has free parameters"
  return (closed, proof)

/-- Prepare a source with one real quantifier. Domains are validated, checked
aliases substituted and original divisors collected before the sentence is
lowered with a proof. If lowering changes the sentence, a lowered divisor that
rational admission and normalization find to be zero is rejected. The sentence
is then normalized, its coefficients abstracted and reified, exactly one real
quantifier is required, and the equivalences to the original proposition are
constructed. -/
private def prepareCore (registered : Array Expr) (original : Expr) (config : Hex.RealFormula.Reify.Config)
    (split : Bool := false) : FrontendM Source := do
  checkDomains original
  let (source, aliasProof) ← closeSource original
  match source.consumeMData with
  | .forallE _ domain _ _ =>
      unless ← isDefEq domain (mkConst ``Real) do reject source "expected one real quantifier"
  | e =>
      unless e.isAppOfArity ``Exists 2 do reject source "expected one real quantifier"
  let divisors ← preflight registered source
  let (rationalized, conversions) ← liftM ((lowerCore registered source).run #[])
  let lowering ← liftM (lowerProof source rationalized conversions)
  if rationalized != source then
    -- A known zero guard is terminal before the shared reifier can turn its
    -- rational denominator into a syntax decline. Other guards remain for the
    -- consuming handler, including unresolved algebraic/registered signs.
    let lowered ← liftM (divisors.mapM (lowerSources registered))
    let admitted ← Coefficients.admitGuards lowered
    for i in [:lowered.size] do
      unless admitted[i]! do continue
      let divisor : Q(ℝ) := lowered[i]!
      let (value, _) ← liftM (do
        let saved ← saveState
        try
          let ⟨value, _, _, proof⟩ ← Mathlib.Meta.NormNum.deriveRat divisor
            (_inst := q(inferInstance))
          return (value, ← instantiateMVars proof)
        finally saved.restore : MetaM (Rat × Expr))
      if value == 0 then throwError Hex.RCF.Reify.zeroDivisor
  let normalized ← normalize registered rationalized
  -- Metadata is kernel-transparent. Erase it once before inventory and
  -- substitution, so equivalent annotations share the same coordinate.
  let normalized ← Core.transform normalized (pre := fun e =>
    return match e with
    | .mdata _ body => .visit body
    | _ => .continue)
  let coefficients ← collect registered EvalGuard.maxExponent split normalized
  let state ← get
  let outcome ← liftM <| withParameters coefficients 0 #[] fun parameters =>
    ((do
      let replacements := (coefficients.zip parameters).foldl
        (fun m (e, p) => m.insert e p) ({} : ExprMap Expr)
      let abstracted := normalized.replace fun e => replacements[e]?
      let budget := (← get).budget.initial
      let result ← Hex.RealFormula.Reify.reify abstracted parameters #[]
        { config with ring := { config.ring with budget } }
      let result ← match result with
        | .error diagnostic => throwThe Hex.RealFormula.Reify.Error diagnostic.reason
        | .ok result => pure result
      for dimension in Hex.Reflect.BudgetDimension.all do
        Hex.RealFormula.Reify.charge dimension (result.usage.get dimension)
      unless result.binders.size == 1 && result.prefixMap.size == 1 do
        reject source "expected exactly one real quantifier"
      let valuation ← Hex.RealFormula.Reify.valuation coefficients
      let specialized := mkApp result.proof valuation
      let normalizedProofType ← mkAppM ``Iff #[mkApp result.source valuation, rationalized]
      let goal ← mkFreshExprMVar normalizedProofType
      let goals ← Lean.Elab.runTactic' goal.mvarId!
        (← `(tactic| (dsimp [Hex.RealFormula.append]; simp only
          [div_eq_mul_inv, one_mul, Hex.RealAlgebraicNumber.ofRat_toReal])))
      let remaining ← castGoals goals
      unless remaining.isEmpty do
        throwThe Hex.RealFormula.Reify.Error (.internal
          s!"failed to reconstruct the original source: {← ppExpr (← remaining[0]!.getType)}")
      let aliasIff ← mkAppM ``Iff.of_eq #[← mkEqSymm aliasProof]
      let loweringIff ← mkAppM ``Iff.of_eq #[← mkEqSymm lowering]
      let sourceIff ← mkAppM ``Iff.trans #[loweringIff, aliasIff]
      let reflectedProof ← instantiateMVars
        (← mkAppM ``Iff.trans #[← instantiateMVars goal, sourceIff])
      let sentence := normalized
      let sentenceMatch ← mkFreshExprMVar
        (← mkAppM ``Iff #[sentence, mkApp result.source valuation])
      let sourceGoals ← Lean.Elab.runTactic' sentenceMatch.mvarId!
        (← `(tactic| try dsimp [Hex.RealFormula.append]))
      let sourceGoals ← castGoals sourceGoals
      unless sourceGoals.isEmpty do
        throwThe Hex.RealFormula.Reify.Error (.internal
          "lowered sentence differs from the reflected source")
      let sentenceProof ← instantiateMVars
        (← mkAppM ``Iff.trans #[← instantiateMVars sentenceMatch, reflectedProof])
      let sentenceType ← mkAppM ``Iff #[sentence, original]
      unless ← isDefEq (← inferType sentenceProof) sentenceType do
        throwThe Hex.RealFormula.Reify.Error (.internal "lowered sentence equivalence has the wrong target")
      let proof ← instantiateMVars (← mkAppM ``Iff.trans #[specialized, reflectedProof])
      let formula ← instantiateMVars result.formula
      let expected ← mkAppM ``Iff
        #[← mkAppM ``Hex.RealFormula.Prenex.toProp #[formula, valuation], original]
      unless ← isDefEq (← inferType proof) expected do
        throwThe Hex.RealFormula.Reify.Error (.internal "source specialization proof has the wrong target")
      if parameters.any (fun p => proof.containsFVar p.fvarId! ||
          sentenceProof.containsFVar p.fvarId!) then
        throwThe Hex.RealFormula.Reify.Error (.internal "temporary coefficient escaped into proof")
      return {
        original, sentence, sentenceProof, coefficients, divisors, formula
        valuation := ← instantiateMVars valuation
        proof, usage := (← get).budget.consumed } : FrontendM Source).run state).run
  match outcome with
  | .error e => throwThe Hex.RealFormula.Reify.Error e
  | .ok (result, state) =>
      set state
      return result

/-- Recover original divisor syntax in the caller's continued reflection budget.
Charge the alias proof before checking it. Divisions inside `registered`
whole subjects are retained exactly as source preparation retains them. This action
does not discharge guards or construct a formula; callers provide transactional
state restoration around the complete proof operation. -/
def guardSources (original : Expr) (registered : Array Expr := #[]) :
    Hex.RealFormula.Reify.ReifyM (Array Expr) := do
  Core.checkSystem "rcf original divisor inventory"
  checkDomains original
  let (source, proof) ← closeSource original
  let _ ← liftM (withoutModifyingEnv <| Hex.RCF.checkProof `Hex.RCF.RealCoefficients.Reify.guards
    (← mkEq original source) proof)
  Core.checkInterrupted
  let divisors ← preflight registered source
  let divisors ← divisors.mapM instantiateMVars
  if divisors.any Expr.hasMVar then
    throwThe Hex.RealFormula.Reify.Error (.internal "original divisors contain unresolved metavariables")
  return divisors

/-- Recover all original divisor obligations after checked alias substitution.
This reuses source preflight without coefficient lowering, schema construction
or root/sign production. The checked alias proof consumes
`config.ring.budget`; exhaustion returns a structured budget error.
Successful results preserve caller metavariables. -/
def guards (original : Expr) (config : Hex.RealFormula.Reify.Config := {})
    (registered : Array Expr := #[]) :
    MetaM (Except Hex.RealFormula.Reify.Error (Array Expr)) := do
  let saved ← saveState
  let (result, _) ← tryFinally' (withNewMCtxDepth do
      let action := guardSources original registered
      let outcome ← (action.run {config, budget := .ofBudget config.ring.budget}).run
      match outcome with
      | .error error => return .error error
      | .ok (divisors, _) => return .ok divisors)
    (fun result => do
      match result with
      | some (.ok _) => modify fun state => {state with
          mctx := saved.meta.mctx, postponed := saved.meta.postponed,
          zetaDeltaFVarIds := saved.meta.zetaDeltaFVarIds}
      | _ => saved.restore)
  return result

/-- Build a source schema for closed rational, real algebraic, π/e and explicitly
supplied registered subjects. The latter are pending frontend coordinates;
their caller must authenticate containment and any original internal guards.
Retain all original divisor obligations, including those beneath cancellation
and zero multiplication. This is frontend preparation only: guard discharge,
authenticated coefficient interpretation and decision replay are still required.
No optional tactic handler is installed by this module. Callers must synthesize
and instantiate source metavariables first (as the base tactic does).

Coordinates are the maximal closed coefficient subterms. With `split`, maximal
subterms that reach a shared registered subject through ring operations are
split down to it (see `collect`).

The shared budget's one dimension is an uninterruptible-evaluation guard on
the bits of the result of one bignum operation; usage records the largest
operation seen, not a running total. The shared reifier's
walk and proof construction are bounded by heartbeats and cancellation, not by
a budget. Source scans cache by pointer, so their cost follows the size of the
source as a DAG. Exponents and root degrees of evaluated coefficients are
bounded by `EvalGuard`.

Unsupported syntax and
budget limits return structured errors. A known zero original divisor exposed
by checked constructor lowering raises a terminal input error before schema
construction. Unexpected elaboration/kernel errors and
Lean runtime failures remain terminal exceptions, with state restored; callers
must not reclassify them as solver declines. -/
def prepare (source : Expr) (config : Hex.RealFormula.Reify.Config := {})
    (registered : Array Expr := #[]) (split : Bool := false) :
    MetaM (Except Hex.RealFormula.Reify.Error Source) := do
  profileitM Exception "rcf source preparation" (← getOptions) do
    let saved ← saveState
    let (result, _) ← tryFinally'
      (do
        let outcome ← ((prepareCore registered source config split).run
          { config, budget := .ofBudget config.ring.budget }).run
        -- A declined source with a divisor whose rational value is zero, for instance in an
        -- interval endpoint or a real exponent (`2 ^ ((1 : ℝ) / 0)`), is refused instead:
        -- the zero, not the syntax, is the reason. Within the configured coefficient bits.
        if let .error (.unsupported _ _) := outcome then
          Hex.RCF.Reify.checkDivisors source
            (min config.ring.budget.coefficientBits Hex.RCF.Reify.maxClosedBits)
        return outcome.map Prod.fst)
      (fun result => do
        match result with
        | some (.ok _) =>
            modify fun state => { state with
              mctx := saved.meta.mctx
              postponed := saved.meta.postponed
              zetaDeltaFVarIds := saved.meta.zetaDeltaFVarIds }
        | _ => saved.restore)
    return result
end Hex.RCF.RealCoefficients.Reify
