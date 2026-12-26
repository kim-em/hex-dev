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
binders and antecedents, on the goal itself or, when that finds none, on its purification
(`Purify.purify`). It then instantiates the closure at the candidate's values, which must be
rational, proves each hypothesis instance and the negated conclusion by `norm_num`, and checks
the proof of `¬ ∀ Γ, T` in the kernel. What `norm_num` leaves of an instance, or the instance
when it fails, is a *residue*, which the caller proves by `rcf` itself: a closed one, as
`¬ 1 - Real.pi + 2 > 0`, with the univariate method only, which reads closed real coefficients,
and a negated conclusion that still has a real quantifier after the instantiation, as
`¬ ∃ y, y * y < 0`, with every method the call allows.

The check reads the original statement, so Lean's conventions `a / 0 = 0`, `0⁻¹ = 0` and
`√e = 0` for `e < 0` are evaluated, not assumed: a candidate from a weakened goal, such as a
purified goal with opaque terms, is verified only if it refutes the statement as written.
-/

public meta section

namespace Hex.RealTactic.Refute

open Lean Meta Elab Tactic Hex Hex.RealFormula

/-- How a check of a false verdict ended. -/
inductive Outcome where
  /-- The negation of the goal is kernel-checked; the text is the report's line naming the
  evidence, and the proof is the closed, checked proof of the negation of the goal's closure. -/
  | verified (evidence : String) (proof : Expr)
  /-- The goal was not shown false, for the reason given. -/
  | unverified (why : String)
  deriving Inhabited

/-- Whether the outcome is `verified`. -/
def Outcome.isVerified : Outcome → Bool
  | .verified .. => true
  | .unverified _ => false

/-- The text of the outcome, its evidence or the reason it is not verified. -/
def Outcome.text : Outcome → String
  | .verified e _ | .unverified e => e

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

/-- Run `norm_num` on `p`: the proof, with the goals it leaves, or `none` if it fails. Interrupts
and heartbeat exhaustion propagate. -/
def normNum (p : Expr) : TacticM (Option (Expr × List MVarId)) := do
  let m ← mkFreshExprMVar p
  let code ← `(tactic| norm_num)
  let rest? ← tryCatch
      (some <$> (Term.withSynthesize <| Tactic.run m.mvarId! <| Tactic.withoutRecover
        (evalTactic code *> pruneSolvedGoals)))
    fun _ => pure none
  let some rest := rest? | return none
  return some (m, rest)

/-- The candidate of `check`: the rational values that `nra`'s search gives the real locals of
`goal`, whose leading binders and antecedents are introduced, in a model of its negation (`search`),
on the goal itself or, when that finds none, on its purification. Each real local must have a
value. Otherwise the reason there is none. -/
def candidate (goal : MVarId) : TacticM (Except String (Std.HashMap FVarId Rat)) :=
    goal.withContext do
  let mut reals := #[]
  for d in ← getLCtx do
    if !d.isAuxDecl && !d.isLet (allowNondep := true) && (← isRealType d.type) then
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
    match q with
    | some q => values := values.insert x q
    | none =>
      if reals.contains x then
        return .error "the counterexample the search found has an irrational coordinate"
  return .ok values

/-- How the report shows the value `q`: `= q`, or, when the bit lengths of its numerator and
denominator sum to more than `Coverings.Tactic.printBits`, its size, since such a value cannot be
printed. -/
def shownValue (q : Rat) : String :=
  let a := q.num.natAbs.log2
  let b := q.den.log2
  if a + b + 2 ≤ Coverings.Tactic.printBits then s!"= {q}"
  else s!"= a rational of {a + b + 2} bits near {if q < 0 then "-" else ""}2^{(a : Int) - b}, \
    too large to print"

/-- The value of a local definition as the report shows it: printed, or its size when it prints
longer than a value at `Coverings.Tactic.printBits` bits would. -/
def shownTerm (e : Expr) : MetaM String := do
  let s := toString (← ppExpr e)
  if s.length ≤ Coverings.Tactic.printBits * 3 / 10 + 2 then return s
  return s!"a term of {s.length} characters, too large to print"

/-- Run `x`, a kernel check or the proof of a residue, with the `maxHeartbeats` option, which the
kernel reads, lowered to what is left of the current limit, so that its kernel checks stop within
it. -/
def withinLimit {m : Type → Type} [Monad m] [MonadLiftT CoreM m] [MonadWithOptions m] {α : Type}
    (x : m α) : m α := do
  let (ctx, used, option) ← (liftM (m := CoreM) do
    let ctx ← readThe Core.Context
    return (ctx, (← IO.getNumHeartbeats) - ctx.initHeartbeats, maxHeartbeats.get (← getOptions)))
  if ctx.maxHeartbeats == 0 then return ← x
  let left := (ctx.maxHeartbeats - used) / 1000
  let limit := if option == 0 then max left 1 else max (min option left) 1
  withOptions (maxHeartbeats.set · limit) x

/-- Check that `goal` is false at the values that `candidate` gives the real locals of a copy of
`goal` whose leading binders and antecedents are introduced. The closure of the goal over every
local of its context but auxiliary declarations is instantiated there; each hypothesis instance and
the negated conclusion are proved by `norm_num` in the empty context, so that no proof uses a local.
A negated conclusion with a real quantifier left, and what `norm_num` leaves of a closed instance or
the instance when it fails, is a residue, proved by `residue`, which is told whether a real
quantifier is left and returns whether it proved it. The proof of the negation is checked by the
kernel. Inside the proof of a residue (`inResidue`) no check runs. -/
def verify (goal : MVarId)
    (candidate : MVarId → TacticM (Except String (Std.HashMap FVarId Rat)))
    (residue : MVarId → Bool → TacticM Bool) : TacticM Outcome := goal.withContext do
  if ← inResidue then
    trace[rcf.dispatch] "refute: not run inside the proof of a residue"
    return .unverified "no counterexample is checked inside the proof of a residue"
  let locals := (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.isAuxDecl then acc else acc.push d
  -- The leading binders and antecedents of the target become locals of a copy of the goal.
  let target ← instantiateMVars (← goal.getType)
  let copy ← mkFreshExprSyntheticOpaqueMVar target
  -- Binder names are kept, so that the report names the goal's own variables.
  let (xs, g) ← copy.mvarId!.introNP (getIntrosSize target)
  g.withContext do
  let body ← instantiateMVars (← g.getType)
  let vars := locals.map (·.toExpr) ++ xs.map Expr.fvar
  let mut reals := #[]
  for v in vars do
    let d ← v.fvarId!.getDecl
    if d.isLet (allowNondep := true) then continue
    if ← isRealType d.type then reals := reals.push v.fvarId!
    else unless ← isProp d.type do
      return .unverified s!"the goal depends on {← ppExpr v} : {← ppExpr d.type}, which a \
        counterexample does not assign"
  -- The values and types of the locals may hold assigned metavariables, which are instantiated.
  let closure ← instantiateMVars <|
    ← mkForallFVars vars body (usedLetOnly := false) (generalizeNondepLet := false)
  if closure.hasFVar || closure.hasMVar then
    return .unverified "the goal depends on a local that a counterexample does not assign"
  let values ← match ← candidate g with
    | .ok values => pure values
    | .error why => return .unverified why
  -- The instances are closed: they are proved in the empty context.
  let closed {β : Type} (x : TacticM β) : TacticM β := withLCtx {} {} x
  -- A closed instance is proved by `norm_num`, and what it leaves, or the whole instance when
  -- it fails, by the univariate method (`residue`), which reads closed real coefficients.
  let mut byNormNum := false
  let mut byRcf := false
  let prove (p : Expr) : TacticM (Option (Expr × Bool × Bool)) := closed do
    match ← normNum p with
    | some (np, []) => return some (← instantiateMVars np, true, false)
    | some (np, rest) =>
      -- `norm_num` may succeed without changing the instance; then only `rcf` proves it.
      let changed ← match rest with
        | [g] => pure ((← instantiateMVars (← g.getType)) != p)
        | _ => pure true
      for g in rest do
        unless ← withinLimit (residue g false) do return none
      return some (← instantiateMVars np, changed, true)
    | none =>
      let m ← mkFreshExprSyntheticOpaqueMVar p
      unless ← withinLimit (residue m.mvarId! false) do return none
      return some (← instantiateMVars m, false, true)
  -- The whole assignment, which a failure names.
  let assigned ← vars.filterMapM fun v => do
    let some q := values[v.fvarId!]? | return none
    return some s!"{← ppExpr v} {shownValue q}"
  let tried := if assigned.isEmpty then "the closed goal " else s!"a candidate counterexample, \
    {", ".intercalate assigned.toList}, "
  -- Instantiate the closure at the candidate, proving each hypothesis instance (`prove`).
  let mut t := closure
  let mut args := #[]
  let mut shown := #[]
  let mut satisfied := #[]
  let mut antecedents := 0
  let mut definitions := #[]
  -- The local definitions that the instance depends on: those that occur in the target, in the
  -- type of a local that is not a definition, or in the value of one that it depends on.
  let mut used : Std.HashSet FVarId := {}
  let mut uses := #[← instantiateMVars (← g.getType)]
  for v in vars.reverse do
    let d ← v.fvarId!.getDecl
    if let some val := d.value? (allowNondep := true) then
      if uses.any (·.containsFVar v.fvarId!) then
        used := used.insert v.fvarId!
        uses := uses.push (← instantiateMVars val) |>.push (← instantiateMVars d.type)
    else uses := uses.push (← instantiateMVars d.type)
  for v in vars do
    let name := toString (← ppExpr v)
    match t with
    | .letE _ _ val b _ =>
      -- A local definition that the instance depends on is named with its stored value.
      if used.contains v.fvarId! then
        -- The value as the context states it, in terms of the earlier locals.
        let stated := ((← v.fvarId!.getDecl).value? (allowNondep := true)).getD val
        definitions := definitions.push s!"{name} := {← shownTerm (← instantiateMVars stated)}"
      t := b.instantiate1 val
    | .forallE n ty b _ =>
      if let some q := values[v.fvarId!]? then
        let e ← ratExpr q
        t := b.instantiate1 e
        args := args.push e
        shown := shown.push s!"{name} {shownValue q}"
      else
        if reals.contains v.fvarId! then
          return .unverified s!"the search gave no value to {name}"
        let some (p, n₁, r₁) ← prove ty | return .unverified s!"{tried}did not check: neither \
          norm_num nor the univariate method proved {← ppExpr ty}"
        byNormNum := byNormNum || n₁
        byRcf := byRcf || r₁
        t := b.instantiate1 p
        args := args.push p
        -- An antecedent of the target without a name of its own is counted, not named.
        if xs.contains v.fvarId! && (n.hasMacroScopes || n.isAnonymous) then
          antecedents := antecedents + 1
        else satisfied := satisfied.push name
    | _ => return .unverified "the closure of the goal does not match its locals"
  -- The negated conclusion: as a closed instance, or as a residue with a real quantifier.
  let negation := mkNot t
  let np ← if hasRealQuantifier t then
      let m ← closed (mkFreshExprSyntheticOpaqueMVar negation)
      unless ← withinLimit (residue m.mvarId! true) do
        return .unverified s!"{tried}left {← ppExpr negation}, which rcf did not prove"
      byRcf := true
      instantiateMVars m
    else
      let some (np, n₁, r₁) ← prove negation | return .unverified s!"{tried}did not check: \
        neither norm_num nor the univariate method proved {← ppExpr negation}"
      byNormNum := byNormNum || n₁
      byRcf := byRcf || r₁
      pure np
  let proof ← closed do
    withLocalDeclD `h closure fun h => do
      mkLambdaFVars #[h] (mkApp np (mkAppN h args))
  let proof ← instantiateMVars proof
  if proof.hasFVar || proof.hasMVar || proof.hasSorry then
    return .unverified "the proof of its negation is not closed"
  -- The kernel checks the proof of the negation within what is left of the limit, as a theorem
  -- whose transitive dependencies use only the standard axioms and no unsafe declaration
  -- (`Hex.RCF.checkProof`); the environment is left as it was.
  let rejected ← withoutModifyingEnv <| closed <| withinLimit do
    tryCatch (do discard <| Hex.RCF.checkProof `rcf.refute (mkNot closure) proof "rcf refutation"
                 pure none)
      fun e => do
        -- A kernel timeout is the check running out of heartbeats, which the caller reports.
        let text ← e.toMessageData.toString
        if text.startsWith "(kernel) deterministic timeout" then throw e
        return some text
  if let some why := rejected then
    return .unverified s!"the proof of its negation was rejected: {why}"
  let counted : Array String := match antecedents with
    | 0 => #[]
    | 1 => #["the antecedent"]
    | k => #[s!"the {k} antecedents"]
  let parts := satisfied ++ counted
  let tools := if byRcf && byNormNum then "norm_num and rcf"
    else if byRcf then "rcf" else "norm_num"
  let defined := if definitions.isEmpty then ""
    else s!", with {", ".intercalate definitions.toList}"
  if shown.isEmpty then
    return .verified s!"Its negation is proved (checked by {tools}){defined}." proof
  let sat := if parts.isEmpty then "" else s!" (satisfies {", ".intercalate parts.toList})"
  return .verified s!"Counterexample (checked by {tools}): {", ".intercalate shown.toList}\
    {defined}{sat}" proof

/-- Check that `goal` is false (see the module docstring): `verify` at `candidate`'s values. -/
def check (goal : MVarId) (residue : MVarId → Bool → TacticM Bool) : TacticM Outcome :=
  verify goal candidate residue

/-- A proof of `leaf` from `h : p`, when `leaf` is a conjunct of `p` under its binders: `p` and
`leaf` begin with the same `∀` binders, and below them `leaf` is reached by `And.left` and
`And.right`, as a split of a universal conjunction leaves it. Compared up to reducible
unfolding. -/
partial def project (h p leaf : Expr) :
    StateRefT (Std.HashSet (Expr × Expr)) MetaM (Option Expr) := do
  -- A conjunct met again, as in `A ∧ A`, is not searched again.
  if (← get).contains (p, leaf) then return none
  if ← withReducible (isDefEq p leaf) then return some h
  let found ← match p.consumeMData.getAppFnArgs with
  | (``And, #[a, b]) =>
    if let some e ← project (mkProj ``And 0 h) a leaf then pure (some e)
    else project (mkProj ``And 1 h) b leaf
  | _ =>
    match p.consumeMData, leaf.consumeMData with
    | .forallE n ty body bi, .forallE _ ty' body' _ =>
      if ← withReducible (isDefEq ty ty') then
        withLocalDecl n bi ty fun x => do
          let some e ← project (mkApp h x) (body.instantiate1 x) (body'.instantiate1 x)
            | return none
          return some (← mkLambdaFVars #[x] e)
      else pure none
    | _, _ => pure none
  if found.isNone then modify (·.insert (p, leaf))
  return found

/-- The negation of the closure of `goal`, from `refutation`, a proof of the negation of the
closure of `leaf` over the same context, a conjunct of the target of `goal` under its binders
(`project`). The goal, the conjunct and the refutation must have no metavariables, and none is
assigned. The proof is checked as `verify`'s is (`Hex.RCF.checkProof`); `none` when `leaf` is not
such a conjunct, the refutation does not apply, or the check rejects the proof. A kernel timeout
and other runtime errors propagate. -/
def lift (goal : MVarId) (leaf refutation : Expr) : MetaM (Option Expr) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let leaf ← instantiateMVars leaf
  let refutation ← instantiateMVars refutation
  if target.hasMVar || leaf.hasMVar || refutation.hasMVar || refutation.hasFVar then return none
  let locals := (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.isAuxDecl then acc else acc.push d.toExpr
  if (← locals.anyM fun x => return (← instantiateMVars (← inferType x)).hasMVar) then
    return none
  tryCatch (withNewMCtxDepth do
      let close (e : Expr) : MetaM Expr := do
        instantiateMVars (← mkForallFVars locals e (usedLetOnly := false)
          (generalizeNondepLet := false))
      let whole ← close target
      let part ← close leaf
      unless ← withReducible (isDefEq (← inferType refutation) (mkNot part)) do return none
      -- `fun H => refutation (fun Γ => π (H Γ))`, with `π` the projection of the target.
      let some proof ← withLocalDeclD `H whole fun H => do
          -- A local definition is a `let` of the closure, not an argument.
          let args ← locals.filterM fun x => return !(← x.fvarId!.isLetVar (allowNondep := true))
          let some e ← (project (mkAppN H args) target leaf).run' {} | return none
          let inner ← mkLambdaFVars locals e (usedLetOnly := false) (generalizeNondepLet := false)
          return some (← mkLambdaFVars #[H] (mkApp refutation inner))
        | return none
      let proof ← instantiateMVars proof
      if proof.hasFVar || proof.hasMVar then return none
      withoutModifyingEnv <| withLCtx {} {} <| withinLimit do
        discard <| Hex.RCF.checkProof `rcf.refute (mkNot whole) proof "rcf refutation"
        return some proof)
    fun e => do
      if (← e.toMessageData.toString).startsWith "(kernel) deterministic timeout" then throw e
      return none

end Hex.RealTactic.Refute
