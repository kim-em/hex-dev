/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic.Purify
public import HexCoveringsTheory.Tactic
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Checking that a goal is false

Most false verdicts of the methods come from compiled computations: `virtual_subst`'s closed
computation, `nra`'s search, `cad`'s checker. None of them is a proof. `rcf` reports a goal false
only when its negation is proved and kernel-checked, and `check` supplies that proof from a
concrete counterexample.

The goal `Γ ⊢ T` is false when its closure `∀ Γ, T` is. `check` finds a candidate by the
compiled search of `nra` for a model of the negated goal, after introducing the goal's leading
binders and antecedents, on the goal itself or, when it is not polynomial, on its purification
(`Purify.purify`). It then instantiates the closure at the candidate's values, which must be
rational, proves each hypothesis instance and the negated conclusion by `norm_num`, and checks
the proof of `¬ ∀ Γ, T` in the kernel. A conclusion that still has a real quantifier after the
instantiation, as `¬ ∃ y, y * y < 0`, is a *residue*: the caller proves it, by `rcf` itself.

The check reads the original statement, so Lean's conventions `a / 0 = 0`, `0⁻¹ = 0` and
`√e = 0` for `e < 0` are evaluated, not assumed: a candidate from a weakened goal, such as a
purified goal with opaque terms, simply fails to check.
-/

public meta section

namespace Hex.RealTactic.Refute

open Lean Meta Elab Tactic Hex Hex.RealFormula

/-- How a check of a false verdict ended. -/
inductive Outcome where
  /-- The negation of the goal is kernel-checked; the text is the report's line naming the
  evidence. -/
  | verified (evidence : String)
  /-- The goal was not shown false, for the reason given. -/
  | unverified (why : String)
  deriving Inhabited

/-- Whether the outcome is `verified`. -/
def Outcome.isVerified : Outcome → Bool
  | .verified _ => true
  | .unverified _ => false

/-- The text of the outcome, its evidence or the reason it is not verified. -/
def Outcome.text : Outcome → String
  | .verified e | .unverified e => e

/-- The internal option that marks the proof of a residue (`asResidue`), in which no
counterexample is checked. It is not registered, so a user cannot set it. -/
def residueKey : Name := `Hex.RealTactic.Refute.residue

/-- Whether this runs inside the proof of a residue (`asResidue`). -/
def inResidue : CoreM Bool := return (← getOptions).getBool residueKey

/-- Run `x` as the proof of a residue, in which `check` does not run. -/
def asResidue {α : Type} (x : TacticM α) : TacticM α :=
  withOptions (·.setBool residueKey true) x

/-- Whether `ty` is `ℝ`, up to definitional unfolding. -/
def isRealType (ty : Expr) : MetaM Bool := do
  if ty.isConstOf ``Real then return true
  if ty.hasLooseBVars || ty.hasMVar then return false
  withNewMCtxDepth <| isDefEq ty (mkConst ``Real)

/-- Whether `e` has a quantifier over `ℝ`, an `∃` or a `∀` whose domain is `ℝ`, read
syntactically. -/
def hasRealQuantifier (e : Expr) : Bool :=
  (e.find? fun t => match t with
    | .forallE _ ty _ _ => ty.consumeMData.isConstOf ``Real
    | .app (.app (.const ``Exists _) ty) _ => ty.consumeMData.isConstOf ``Real
    | _ => false).isSome

/-- The value of each coordinate of the sample `s`, or `none` for an irrational one. -/
def rationalCoords (s : Coverings.LiteralSample) : List (Option Rat) :=
  s.coords.map fun (a, d) =>
    if a.natDegree = 0 then some ((a.coeff 0 : Rat) / d) else none

/-- The values that `nra`'s search gives the real locals of `goal`, a quantifier-free target, in a
model of its negation under the hypotheses that reify, or `none` when the goal does not reify or
the search finds no model. An irrational coordinate has no value. -/
def search (goal : MVarId) : MetaM (Option (Array (FVarId × Option Rat))) := goal.withContext do
  let params ← Coverings.Tactic.localReals
  let (hyps, _) ← Reify.contextHyps params
  let target ← instantiateMVars (← goal.getType)
  let some r ← observing? (Coverings.Tactic.reifyQF target params hyps) | return none
  let budget : Coverings.Budget :=
    { projectionSize := ← Reify.denseLimit, projectionRemedy := Hex.Reflect.denseRemedy }
  match ← (Coverings.solveEIO (← Reify.tickEIO "rcf") (QF.not r.value) budget :
      EIO Exception _) with
  | .sat cert => return some (params.map (·.fvarId!) |>.zip (rationalCoords cert.sample).toArray)
  | _ => return none

/-- The real numeral of `q`, as `n`, `-n`, `n / d` or `-n / d`. -/
def ratExpr (q : Rat) : MetaM Expr := do
  let real := mkConst ``Real
  let n ← mkNumeral real q.num.natAbs
  let v ← if q.den == 1 then pure n else mkAppM ``HDiv.hDiv #[n, ← mkNumeral real q.den]
  if q.num < 0 then mkAppM ``Neg.neg #[v] else pure v

/-- Prove `p` by `norm_num`, or `none` if it leaves a goal or fails. Interrupts and heartbeat
exhaustion propagate. -/
def normNum (p : Expr) : TacticM (Option Expr) := do
  let m ← mkFreshExprMVar p
  let code ← `(tactic| norm_num)
  let rest ← tryCatch
      (Term.withSynthesize <| Tactic.run m.mvarId! <| Tactic.withoutRecover
        (evalTactic code *> pruneSolvedGoals))
    fun _ => pure [m.mvarId!]
  unless rest.isEmpty do return none
  return some (← instantiateMVars m)

/-- The candidate of `check`: the rational values that `nra`'s search gives the real locals of
`goal`, whose leading binders and antecedents are introduced, in a model of its negation (`search`),
on the goal itself or, when it does not reify, on its purification. Each real local must have a
value. Otherwise the reason there is none. -/
def candidate (goal : MVarId) : TacticM (Except String (Std.HashMap FVarId Rat)) :=
    goal.withContext do
  let mut reals := #[]
  for d in ← getLCtx do
    if !d.isAuxDecl && !d.isImplementationDetail && !d.isLet && (← isRealType d.type) then
      reals := reals.push d.fvarId
  if reals.isEmpty then return .ok {}
  if hasRealQuantifier (← instantiateMVars (← goal.getType)) then
    return .error "no counterexample search reads a goal with a quantifier inside"
  let found ← match ← search goal with
    | some s => pure (some s)
    | none =>
      let saved ← saveState
      let r ← tryCatch (Purify.purify goal none) fun _ => pure none
      let s ← match r with
        | some r => search r.goal
        | none => pure none
      saved.restore
      pure s
  let some found := found | return .error "the search found no counterexample"
  let mut values : Std.HashMap FVarId Rat := {}
  for (x, q) in found do
    if let some q := q then values := values.insert x q
  if reals.any (!values.contains ·) then
    return .error "the counterexample the search found is irrational"
  return .ok values

/-- Check that `goal` is false at the values that `candidate` gives the real locals of a copy of
`goal` whose leading binders and antecedents are introduced: instantiate the closure of the goal
there, prove each hypothesis instance and the negated conclusion by `norm_num`, or a residue by
`residue`, which returns whether it proved it, and check the proof of the negation in the kernel.
Inside the proof of a residue (`inResidue`) no check runs. -/
def verify (goal : MVarId)
    (candidate : MVarId → TacticM (Except String (Std.HashMap FVarId Rat)))
    (residue : MVarId → TacticM Bool) : TacticM Outcome := goal.withContext do
  if ← inResidue then
    trace[rcf.dispatch] "refute: not run inside the proof of a residue"
    return .unverified "no counterexample is checked inside the proof of a residue"
  let locals := (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.isAuxDecl || d.isImplementationDetail then acc else acc.push d
  for d in locals do
    unless d.isLet || (← isProp d.type) || (← isRealType d.type) do
      return .unverified s!"the goal depends on {d.userName.eraseMacroScopes} : \
        {← ppExpr d.type}, which a counterexample does not assign"
  -- The leading binders and antecedents of the target become locals of a copy of the goal.
  let target ← instantiateMVars (← goal.getType)
  let copy ← mkFreshExprSyntheticOpaqueMVar target
  let (xs, g) ← copy.mvarId!.intros
  g.withContext do
  let body ← instantiateMVars (← g.getType)
  let vars := locals.map (·.toExpr) ++ xs.map Expr.fvar
  let closure ← mkForallFVars vars body (usedLetOnly := false)
  if closure.hasFVar || closure.hasMVar then
    return .unverified "the goal depends on a local that a counterexample does not assign"
  let values ← match ← candidate g with
    | .ok values => pure values
    | .error why => return .unverified why
  -- Instantiate the closure at the candidate, proving each hypothesis by `norm_num`.
  let mut t := closure
  let mut args := #[]
  let mut shown := #[]
  let mut satisfied := #[]
  for v in vars do
    let d ← v.fvarId!.getDecl
    match t with
    | .letE _ _ val b _ => t := b.instantiate1 val
    | .forallE n ty b _ =>
      if let some q := values[v.fvarId!]? then
        let e ← ratExpr q
        t := b.instantiate1 e
        args := args.push e
        -- A value too large to print is abbreviated as `nra`'s counterexamples are.
        shown := shown.push s!"{d.userName.eraseMacroScopes} {Coverings.Tactic.rational q}"
      else
        let some p ← normNum ty | return .unverified s!"a candidate counterexample, \
          {", ".intercalate shown.toList}, did not check: norm_num could not prove \
          {← ppExpr ty}"
        t := b.instantiate1 p
        args := args.push p
        unless n.hasMacroScopes do satisfied := satisfied.push n.toString
    | _ => return .unverified "the closure of the goal does not match its locals"
  let tried := if shown.isEmpty then "" else s!"a candidate counterexample, \
    {", ".intercalate shown.toList}, "
  -- The negated conclusion: by `norm_num`, or as a residue when a real quantifier is left.
  let negation := mkNot t
  let (np, tool) ← if hasRealQuantifier t then
      let m ← mkFreshExprSyntheticOpaqueMVar negation
      unless ← residue m.mvarId! do
        return .unverified s!"{tried}left {← ppExpr negation}, which rcf did not prove"
      pure (← instantiateMVars m, "rcf")
    else
      let some np ← normNum negation | return .unverified s!"{tried}did not check: \
        norm_num could not prove {← ppExpr negation}"
      pure (np, "norm_num")
  let proof ← withLocalDeclD `h closure fun h => do
    mkLambdaFVars #[h] (mkApp np (mkAppN h args))
  -- The kernel checks the proof of the negation; the environment is left as it was.
  let proof ← instantiateMVars proof
  if proof.hasMVar || proof.hasSorry then
    return .unverified "the proof of its negation is incomplete"
  withoutModifyingEnv do
    withOptions (fun o => debug.skipKernelTC.set (Elab.async.set o false) false) do
      discard <| mkAuxTheorem (mkNot closure) proof (zetaDelta := true) (cache := false)
  let tools := if tool == "rcf" && !satisfied.isEmpty then "norm_num and rcf" else
    if tool == "rcf" then "rcf" else "norm_num"
  if shown.isEmpty then return .verified s!"Its negation is proved (checked by {tools})."
  let sat := if satisfied.isEmpty then "" else
    s!" (satisfies {", ".intercalate satisfied.toList})"
  return .verified s!"Counterexample (checked by {tools}): {", ".intercalate shown.toList}{sat}"

/-- Check that `goal` is false (see the module docstring): `verify` at `candidate`'s values. -/
def check (goal : MVarId) (residue : MVarId → TacticM Bool) : TacticM Outcome :=
  verify goal candidate residue

end Hex.RealTactic.Refute
