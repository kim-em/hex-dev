/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexVirtualSubstTheory.Tactic
public import HexCoveringsTheory.Tactic
public meta import Mathlib.Tactic.LinearCombination
public meta import Mathlib.Tactic.NormNum

/-!
# Substituting linear equations

Before `nra` and `cad` run under `rcf` without hints (`HexRealTactic.run`), the real variables
that an equation determines linearly are removed: the cost of their coverings and decompositions
grows quickly with the number of variables. The other methods see the goal as stated.

* A hypothesis `h : a = b` in which a real variable `x` of the local context occurs linearly
  with a constant coefficient, `a - b = β x + γ` with `β` a nonzero integer, gives
  `x = -γ / β` by `linear_combination`, and `x` is substituted away (`subst`). The real
  equations among the conjuncts of a hypothesis are used too.
* The goal's quantifier blocks, innermost first, are reduced by Gauss elimination on the
  equations among the top-level conjuncts of the matrix (for `∀`, of its negation): the
  elimination of `virtual_subst` (`Hex.VirtualSubst.Gauss`, one coordinate at a time by
  `Kernel.elimQuant`, which falls back to virtual substitution when a pivot exceeds its budget),
  replayed by the kernel (`traceProof`). The reduced goal is unfolded back into real
  arithmetic.

Both steps only rewrite the goal into an equivalent one, so a method's verdict on the reduced
goal is a verdict on the original. A goal whose equations are not linear in any variable, or
whose coefficients are not constants, is left as it is, and so is its context. The reduced goal
can be larger than the original, as `x ^ 60000` is after `x = 1 / 16`: the method then reads
that one. Equations inside a disjunction, as in the
defining constraint `(0 ≤ e ∧ ρ = e) ∨ (e < 0 ∧ ρ = -e)` of a purified `|e|`, are not used:
that would need a case split, with one goal per branch.
-/

public section

namespace Hex.RealTactic.Gauss

open Hex.RealFormula Hex.VirtualSubst

/-- A sentence over `n` parameters whose kernel parts are `(qs, φ)` holds when their
interpretation does. -/
theorem ofParts {n : Nat} {p : Prenex n} {qs : List Quantifier} {φ : Formula}
    (hp : kernelParts p = (qs, φ)) (ρ : Fin n → ℝ) (h : Kernel.prenexToProp n qs φ ρ) :
    p.toProp ρ :=
  (kernelParts_correct p ρ).mpr (by rw [hp]; exact h)

end Hex.RealTactic.Gauss

end

public meta section

namespace Hex.RealTactic.Gauss

open Lean Meta Elab Tactic Hex.RealFormula Hex.VirtualSubst Hex.VirtualSubst.Meta

/-! ## Hypotheses -/

/-- The real value `c` as a numeral expression. -/
def ratExpr (c : Rat) : MetaM Expr := do
  let nat (k : Nat) : MetaM Expr := mkNumeral (mkConst ``Real) k
  let mag ← if c.den == 1 then nat c.num.natAbs
    else mkAppM ``HDiv.hDiv #[← nat c.num.natAbs, ← nat c.den]
  if c.num < 0 then mkAppM ``Neg.neg #[mag] else pure mag

/-- `Σ c * ∏ xᵢ ^ eᵢ` over the terms `(e, c)` of `p`, scaled by `s`, at the variables `xs`. -/
def polyExpr (xs : Array Expr) (s : Rat) (p : ListPoly) : MetaM Expr := do
  let mut acc : Option Expr := none
  for (e, c) in p do
    let mut mono : Option Expr := none
    for (k, i) in e.zipIdx do
      if k == 0 then continue
      let some x := xs[i]? | throwError "rcf: internal error: exponent past the variables"
      let f ← if k == 1 then pure x else mkAppM ``HPow.hPow #[x, toExpr k]
      mono ← some <$> match mono with | some m => mkAppM ``HMul.hMul #[m, f] | none => pure f
    let a := s * c
    let t ← match mono with
      | none => ratExpr a
      | some m => if a == 1 then pure m else mkAppM ``HMul.hMul #[← ratExpr a, m]
    acc ← some <$> match acc with | some x => mkAppM ``HAdd.hAdd #[x, t] | none => pure t
  acc.getDM (ratExpr 0)

/-- The polynomial `a - b`, up to sign, of a hypothesis type `a = b` over the real variables
`xs`, when it reifies to one equation. -/
def equationPoly? (xs : Array Expr) (type : Expr) : MetaM (Option ListPoly) := do
  let some (ty, _, _) := type.eq? | return none
  unless ← isDefEq ty (mkConst ``Real) do return none
  let some r ← observing? (Reify.reify! type xs #[]) | return none
  match (kernelParts r.formulaValue).2 with
  | .atom p .eq => return some p
  | _ => return none

/-- Substitute away one variable determined linearly by a hypothesis of the main goal; `false`
when there is none. -/
def substOne : TacticM Bool := withMainContext do
  let xs ← Hex.Coverings.Tactic.localReals
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let some p ← equationPoly? xs (← instantiateMVars d.type) | continue
    let last := xs.size - 1
    for i in [0:xs.size] do
      -- `linear?` reads the last coordinate: exchange `i` with it, and the variables with them.
      let q := if i = last then p else ListPoly.swap i last p
      let some (b, c) := Gauss.linear? last q | continue
      let x := xs[i]!
      let ys := (xs.set! i xs[last]!).set! last x
      -- `x = -c / b`, and `x - t = ±(a - b) / b` by `linear_combination`.
      let t ← polyExpr ys (-1 / (b : Rat)) c
      let goal ← getMainGoal
      let hxTy ← mkEq x t
      for s in [(1 : Rat) / b, -1 / b] do
        let hx ← mkFreshExprMVar hxTy
        let coeff := Syntax.mkNumLit (toString s.num.natAbs)
        let den := Syntax.mkNumLit (toString s.den)
        let h ← Term.exprToSyntax d.toExpr
        let tac ← if s < 0 then `(tactic| linear_combination (-($coeff : ℝ) / $den) * $h)
          else `(tactic| linear_combination (($coeff : ℝ) / $den) * $h)
        let ok ← try
            let gs ← Tactic.run hx.mvarId! (evalTactic tac)
            pure gs.isEmpty
          catch _ => pure false
        unless ok do continue
        let step : MetaM MVarId := do
          let (hxF, goal') ← (← goal.assert `hx hxTy hx).intro1
          let goal' ← goal'.tryClear d.fvarId
          goal'.withContext (subst goal' hxF)
        let saved ← saveState
        try
          let goal' ← step
          replaceMainGoal [goal']
          return true
        catch _ =>
          saved.restore
          continue
  return false
where
  subst (g : MVarId) (h : FVarId) : MetaM MVarId := do
    let some (_, lhs, _) := (← h.getType).eq? | throwError "not an equation"
    unless lhs.isFVar do throwError "not a variable"
    -- The variable on the left, even when the right side is another one.
    return (← substCore g h (symm := false)).2

/-! ## The goal's innermost quantifier block -/

/-- The trace of Gauss steps eliminating the innermost quantifier blocks of `qs` over the free
arity `n` and matrix `φ`, appended to `acc`: a batch when two or more coordinates of the block
have a linear pivot, one step when one does. -/
partial def items (n : Nat) (budget : Budget) (qs : Array Quantifier) (φ : Formula)
    (acc : Array TraceItem) : Array TraceItem :=
  match qs.back? with
  | none => acc
  | some q =>
    let m := n + qs.size
    let b := (qs.toList.reverse.takeWhile (· == q)).length
    let s := m - b
    let eqs := Gauss.equations (q == .forallReal) (Formula.normalizeAtoms φ)
    let pivot (j : Nat) := eqs.any fun p =>
      (Gauss.linear? (m - 1) (if j = m - 1 then p else ListPoly.swap j (m - 1) p)).isSome
    let step (j : Nat) : Array TraceItem :=
      match Kernel.elimQuant q (m - 1) (Formula.swapTo j (m - 1) φ) budget with
      | .success χ => items n budget qs.pop χ (acc.push (.step s j χ))
      | _ => acc
    -- Descending, so that the exchanges `batchOf` derives move each to its own last position.
    match ((List.range b).reverse.map (s + ·)).filter pivot with
    | [] => acc
    | [j] => step j
    | j :: js =>
      match batchOf n qs φ budget ((j :: js).map fun j => (s, j, (Kernel.Body.tt : Formula))) with
      | some (ps, sel, χ) =>
        items n budget (qs.extract 0 (qs.size - sel.length)) χ (acc.push (.batch s ps sel χ))
      | none => step j

/-- The names of the leading real binders `∀ x : ℝ` and `∃ x : ℝ` of `e`. -/
partial def binderNames (e : Expr) (acc : Array Name := #[]) : Array Name :=
  match e with
  | .forallE x ty b _ => if ty.isConstOf ``Real then binderNames b (acc.push x) else acc
  | .app (.app (.const ``Exists _) ty) (.lam x _ b _) =>
      if ty.isConstOf ``Real then binderNames b (acc.push x) else acc
  | _ => acc

/-- `e` with its leading real binders named `xs` in order. -/
partial def renameBinders (e : Expr) (xs : List Name) : Expr :=
  match xs, e with
  | [], _ => e
  | x :: xs, .forallE _ ty b bi =>
      if ty.isConstOf ``Real then .forallE x ty (renameBinders b xs) bi else e
  | x :: xs, .app (.app (.const ``Exists u) ty) (.lam _ d b bi) =>
      if ty.isConstOf ``Real then
        .app (.app (.const ``Exists u) ty) (.lam x d (renameBinders b xs) bi)
      else e
  | _, _ => e

/-- The names of the coordinates `names` after the trace `its`: a step exchanges its
coordinate with the last and drops it, a batch makes its exchanges and drops as many of the
last coordinates as it eliminates. -/
def survivors (names : Array Name) (its : Array TraceItem) : Array Name :=
  let swap (a : Array Name) (j t : Nat) : Array Name :=
    if j < a.size && t < a.size then (a.set! j a[t]!).set! t a[j]! else a
  its.foldl (init := names) fun a it => match it with
    | .step _ j _ => (swap a j (a.size - 1)).pop
    | .batch _ ps sel _ =>
        (ps.foldl (fun a (j, t) => swap a j t) a).extract 0 (a.size - sel.length)

/-- Whether `e` is the elaborator's or the kernel's heartbeat timeout. -/
def isTimeout (e : Exception) : MetaM Bool := do
  if e.isMaxHeartbeat then return true
  let text ← e.toMessageData.toString
  return text.startsWith "(deterministic) timeout" ||
    text.startsWith "(kernel) deterministic timeout"

/-- `reduceBlock`, committing its changes even when it fails. -/
def reduceCore : TacticM Bool := do
  let goal ← getMainGoal
  let reduced? ← goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let xs ← Hex.Coverings.Tactic.localReals
    let some r ← observing? (Reify.reify! target xs #[]) | return none
    let n := xs.size
    let (qsV, φV) := kernelParts r.formulaValue
    if qsV.isEmpty then return none
    let budget : Budget := {}
    let its := items n budget qsV.toArray φV #[]
    if its.isEmpty then return none
    -- The reduced goal's binders are named after the original ones they stand for, when the
    -- target's leading binders are the sentence's quantifiers.
    let bound := binderNames target
    let names := if bound.size == qsV.length then
        some (survivors ((Array.replicate n Name.anonymous) ++ bound) its |>.extract n) else none
    let (hp, _, _, _, _) ← literalParts r.formula (qsV, φV)
    let (tp, qs', ψ) ← traceProof n qsV φV budget its
    let ρ := r.valuation
    let qsE := quoteList (mkConst ``Quantifier) (qs'.map quoteQuantifier)
    let reducedTy := mkApp4 (mkConst ``Kernel.prenexToProp) (mkNatLit n) qsE (quoteFormula ψ) ρ
    let reduced ← mkFreshExprSyntheticOpaqueMVar reducedTy
    let sentence ← mkAppM ``ofParts #[hp, ρ, ← mkAppM ``Iff.mp #[mkApp tp ρ, reduced]]
    let proof ← mkAppM ``Iff.mp #[r.localProof, sentence]
    let some proof ← Reify.statedAs? proof target | return none
    goal.assign proof
    return some (reduced.mvarId!, names)
  let some (reduced, names) := reduced? | return false
  replaceMainGoal [reduced]
  -- Without simprocs first: one would reduce the arities `n + 1` and leave the valuations
  -- under `Fin.cast`, where `ofFn_append` no longer applies.
  evalTactic (← `(tactic| set_option simprocs false in
    simp only [Hex.VirtualSubst.Kernel.prenexToProp, Hex.RealFormula.Kernel.Body.toProp,
      Cmp.toProp, Hex.RealFormula.Kernel.evalPoly, Hex.MvPoly.Kernel.evalMono,
      Hex.MvPoly.Kernel.pow_eq_pow, Hex.VirtualSubst.ofFn_append, List.ofFn_zero,
      List.nil_append, List.cons_append]))
  if (← getGoals).isEmpty then return true
  -- Renamed before the cleanup, which can drop a binder that the matrix no longer mentions.
  if let (some names, some g) := (names, (← getGoals).head?) then
    let t ← instantiateMVars (← g.getType)
    if (binderNames t).size == names.size then
      replaceMainGoal [← g.replaceTargetDefEq (renameBinders t names.toList)]
  evalTactic (← `(tactic| try simp only [pow_zero, pow_one, mul_one, one_mul, add_zero,
    zero_add, Int.cast_one, Int.cast_neg, Int.cast_ofNat, neg_mul, implies_true, forall_const,
    exists_const]))
  return true

/-- Reduce the innermost quantifier block of the main goal by Gauss elimination; `false` when
no coordinate of it has a linear pivot.
Leaves the goal unchanged when the reduction or its unfolding fails, and rethrows a timeout. -/
def reduceBlock : TacticM Bool := do
  let saved ← saveState
  try reduceCore
  catch e =>
    saved.restore
    if ← isTimeout e then throw e
    return false

/-- The real equations among the conjuncts of `type`, with their proofs from `h`, appended to
`acc`: the first `maxConjuncts` conjuncts visited, each distinct one once. -/
partial def conjunctEquations (h type : Expr) (acc : Array (Expr × Expr)) (seen : Std.HashSet Expr)
    (fuel : Nat) : MetaM (Array (Expr × Expr) × Std.HashSet Expr × Nat) := do
  if fuel == 0 || seen.contains type then return (acc, seen, fuel)
  let seen := seen.insert type
  let fuel := fuel - 1
  if let some (a, b) := type.app2? ``And then
    let (acc, seen, fuel) ← conjunctEquations (mkProj ``And 0 h) a acc seen fuel
    return ← conjunctEquations (mkProj ``And 1 h) b acc seen fuel
  if let some (ty, _, _) := type.eq? then
    if ← isDefEq ty (mkConst ``Real) then return (acc.push (h, type), seen, fuel)
  return (acc, seen, fuel)

/-- How many conjuncts of one hypothesis `splitConjunctions` visits. -/
def maxConjuncts : Nat := 64

/-- Add the real equations among the conjuncts of conjunctive hypotheses as hypotheses, as the
defining constraint `b ≠ 0 ∧ t * b = 1` of a purified inverse. -/
def splitConjunctions : TacticM Unit := do
  let goal ← getMainGoal
  let goal ← goal.withContext do
    let mut goal := goal
    let mut k := 0
    for d in ← getLCtx do
      if d.isImplementationDetail || !(← isProp d.type) then continue
      let type ← instantiateMVars d.type
      unless type.isAppOf ``And do continue
      let (eqs, _, _) ← conjunctEquations d.toExpr type #[] {} maxConjuncts
      for (h, type) in eqs do
        goal ← goal.assert `h type h
        k := k + 1
    pure (goal, k)
  let (goal, k) := goal
  let (_, goal) ← goal.introN k
  replaceMainGoal [goal]

/-- Whether `e` mentions a real equation. -/
def hasRealEq (e : Expr) : Bool :=
  (e.find? fun t => t.isAppOfArity ``Eq 3 && t.appFn!.appFn!.appArg!.isConstOf ``Real).isSome

/-- Substitute the linear equations of the main goal: its hypotheses' first, then its innermost
quantifier block's; `true` when that closes it. The other goals are kept. A goal and context
without a real equation are left untouched without reifying anything. The pass draws on the
heartbeats of the method's stage. When it fails the goal is left as it was; when it runs out of
them, the method stops with it. The conjuncts it splits off a hypothesis stay only when a substitution uses one. -/
def substitute : TacticM Bool := do
  let goal :: rest ← getGoals | return false
  let relevant ← goal.withContext do
    if hasRealEq (← instantiateMVars (← goal.getType)) then return true
    (← getLCtx).anyM fun d => do
      return !d.isImplementationDetail && hasRealEq (← instantiateMVars d.type)
  unless relevant do return false
  let saved ← saveState
  let pass : TacticM Unit := do
    setGoals [goal]
    let unsplit ← saveState
    splitConjunctions
    let mut fuel := 64
    let mut used := false
    while fuel > 0 do
      fuel := fuel - 1
      unless ← substOne do break
      used := true
    unless used do unsplit.restore
    if (← getGoals).isEmpty then return
    discard <| reduceBlock
  tryCatchRuntimeEx pass fun e => do
    saved.restore (restoreInfo := true)
    setGoals [goal]
    -- The method would find no heartbeats left: it stops here, where they ran out.
    if ← isTimeout e then throw e
  let gs ← getGoals
  setGoals (gs ++ rest)
  return gs.isEmpty

end Hex.RealTactic.Gauss
