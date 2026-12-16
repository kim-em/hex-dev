/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRCF.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Positivity.Core
public meta import Qq

/-!
# Purification of non-polynomial terms

The polynomial methods `virtual_subst`, `nra` and `cad` read only polynomial arithmetic. Before
the front-end gives up on a goal, it *purifies* it: each real term outside that grammar becomes a
fresh real variable `ρᵢ`, and a hypothesis states the term's defining polynomial constraint.

* `a / b`, `b⁻¹`, `√e`, `|e|`, `max a b`, `min a b` and `x ^ (k : ℝ)` for a literal natural `k`
  are *interpreted*: the constraint has exactly one solution, the value of the term, so
  purification by these alone loses nothing. Lean's conventions are part of the constraint:
  `a / 0 = 0`, `0⁻¹ = 0` and `√e = 0` for `e < 0`.
* Every other real term outside the grammar, such as `f x`, `‖v‖`, `↑n`, `Real.log x` or `x ^ y`
  with a real `y`, is *opaque*: it becomes a variable with at most a valid bound (`0 ≤ ↑n`,
  `0 < Real.exp x`, bounds on `π`, signs of powers). This is a weakening.

A proof of the purified goal proves the original goal by instantiating the fresh variables with
the terms; the methods still close it only through their own certificates. A failure after
purification is not a verdict about the original goal.
-/

public section

namespace Hex.RealTactic.Purify

/-! ## Defining constraints -/

theorem div_graph (a b : ℝ) : (b ≠ 0 ∧ a / b * b = a) ∨ (b = 0 ∧ a / b = 0) := by
  by_cases h : b = 0
  · exact Or.inr ⟨h, by simp [h]⟩
  · exact Or.inl ⟨h, div_mul_cancel₀ a h⟩

theorem div_graph_of_ne {a b : ℝ} (h : b ≠ 0) : b ≠ 0 ∧ a / b * b = a :=
  ⟨h, div_mul_cancel₀ a h⟩

theorem inv_graph (b : ℝ) : (b ≠ 0 ∧ b⁻¹ * b = 1) ∨ (b = 0 ∧ b⁻¹ = 0) := by
  by_cases h : b = 0
  · exact Or.inr ⟨h, by simp [h]⟩
  · exact Or.inl ⟨h, inv_mul_cancel₀ h⟩

theorem inv_graph_of_ne {b : ℝ} (h : b ≠ 0) : b ≠ 0 ∧ b⁻¹ * b = 1 :=
  ⟨h, inv_mul_cancel₀ h⟩

theorem sqrt_graph (e : ℝ) : 0 ≤ √e ∧ (√e ^ 2 = e ∨ (e < 0 ∧ √e = 0)) := by
  refine ⟨Real.sqrt_nonneg e, ?_⟩
  by_cases h : 0 ≤ e
  · exact Or.inl (Real.sq_sqrt h)
  · exact Or.inr ⟨lt_of_not_ge h, Real.sqrt_eq_zero_of_nonpos (le_of_lt (lt_of_not_ge h))⟩

theorem sqrt_graph_of_nonneg {e : ℝ} (h : 0 ≤ e) : 0 ≤ e ∧ 0 ≤ √e ∧ √e ^ 2 = e :=
  ⟨h, Real.sqrt_nonneg e, Real.sq_sqrt h⟩

theorem abs_graph (e : ℝ) : (0 ≤ e ∧ |e| = e) ∨ (e < 0 ∧ |e| = -e) := by
  by_cases h : 0 ≤ e
  · exact Or.inl ⟨h, abs_of_nonneg h⟩
  · exact Or.inr ⟨lt_of_not_ge h, abs_of_neg (lt_of_not_ge h)⟩

theorem max_graph (a b : ℝ) : (b ≤ a ∧ max a b = a) ∨ (a < b ∧ max a b = b) := by
  by_cases h : b ≤ a
  · exact Or.inl ⟨h, max_eq_left h⟩
  · exact Or.inr ⟨lt_of_not_ge h, max_eq_right (le_of_lt (lt_of_not_ge h))⟩

theorem min_graph (a b : ℝ) : (a ≤ b ∧ min a b = a) ∨ (b < a ∧ min a b = b) := by
  by_cases h : a ≤ b
  · exact Or.inl ⟨h, min_eq_left h⟩
  · exact Or.inr ⟨lt_of_not_ge h, min_eq_right (le_of_lt (lt_of_not_ge h))⟩

theorem rpow_nat_graph (x y : ℝ) (k : ℕ) (h : y = k) : x ^ y = x ^ k := by
  rw [h, Real.rpow_natCast]

theorem rpow_bound (x y : ℝ) : (x < 0 ∨ 0 ≤ x ^ y) ∧ (x ≤ 0 ∨ 0 < x ^ y) := by
  refine ⟨?_, ?_⟩
  · by_cases h : 0 ≤ x
    · exact Or.inr (Real.rpow_nonneg h y)
    · exact Or.inl (lt_of_not_ge h)
  · by_cases h : 0 < x
    · exact Or.inr (Real.rpow_pos_of_pos h y)
    · exact Or.inl (le_of_not_gt h)

theorem pow_bound (x : ℝ) (n : ℕ) : (x < 0 ∨ 0 ≤ x ^ n) ∧ (x ≤ 0 ∨ 0 < x ^ n) := by
  refine ⟨?_, ?_⟩
  · by_cases h : 0 ≤ x
    · exact Or.inr (pow_nonneg h n)
    · exact Or.inl (lt_of_not_ge h)
  · by_cases h : 0 < x
    · exact Or.inr (pow_pos h n)
    · exact Or.inl (le_of_not_gt h)

theorem natCast_bound (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n

theorem exp_bound (x : ℝ) : 0 < Real.exp x := Real.exp_pos x

end Hex.RealTactic.Purify

end

public meta section

namespace Hex.RealTactic.Purify

open Lean Meta Elab Tactic Qq

/-! ## The polynomial grammar

These mirror the arithmetic accepted by the shared reifier of `virtual_subst`, `nra` and `cad`
(`Hex.RealFormula.Reify.arithmetic`), head by head. -/

/-- The rational value of a closed literal expression, by `norm_num`. -/
def literalValue? (e : Expr) : MetaM (Option ℚ) := do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return none
  let eQ : Q(ℝ) := e
  try
    let ⟨value, _, _, _⟩ ← Mathlib.Meta.NormNum.deriveRat eQ (_inst := q(inferInstance))
    return some value
  catch _ => return none

/-- The real arguments of a polynomial operation that are read as real terms. -/
def polyArgs (e : Expr) : Array Expr :=
  let e := e.consumeMData
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``HAdd.hAdd | some ``HSub.hSub | some ``HMul.hMul => #[args[4]!, args[5]!]
  | some ``Neg.neg => #[args[2]!]
  | some ``HPow.hPow => #[args[4]!]
  | some ``HDiv.hDiv => #[args[4]!]
  | _ => #[]

/-- The subterms already read by a search, so that a goal built with sharing is read in time
linear in its distinct subterms. -/
structure Seen where
  /-- Whether each closed term read is in the polynomial grammar. -/
  closed : Std.HashMap Expr Bool := {}
  /-- Terms searched that contain nothing to purify. -/
  searched : Std.HashSet Expr := {}
  /-- Propositions searched that contain nothing to purify. -/
  props : Std.HashSet Expr := {}

/-- A search that remembers the subterms it has read. -/
abbrev SeenM := StateRefT Seen MetaM

mutual
/-- Whether the closed term `e` is in the polynomial grammar, as the reifier checks a divisor. -/
partial def closedPoly (e : Expr) : SeenM Bool := do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return false
  if let some b := (← get).closed[e]? then return b
  Core.checkSystem "rcf purification"
  let b ← (do
    unless ← polyHead e do return false
    (polyArgs e).allM closedPoly)
  modify fun s => { s with closed := s.closed.insert e b }
  return b

/-- Whether the head of `e` is an operation of the polynomial grammar, whose arguments are then
read as real terms. A literal or variable has no arguments to read. -/
partial def polyHead (e : Expr) : SeenM Bool := do
  let e := e.consumeMData
  if e.isFVar || e.isBVar then return true
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``HAdd.hAdd | some ``HSub.hSub | some ``HMul.hMul => return args.size == 6
  | some ``Neg.neg => return args.size == 3
  | some ``HPow.hPow =>
      return args.size == 6 && (args[1]!.isConstOf ``Nat) && (← getNatValue? args[5]!).isSome
  | some ``HDiv.hDiv =>
      if args.size != 6 || !(← closedPoly args[5]!) then return false
      match ← literalValue? args[5]! with
      | some v => return v != 0
      | none => return false
  | some ``OfNat.ofNat | some ``Int.cast | some ``Nat.cast | some ``Rat.cast
  | some ``RatCast.ratCast | some ``OfScientific.ofScientific =>
      return !e.hasFVar && !e.hasMVar && !e.hasLooseBVars
  | _ => return false
end

/-- How a non-polynomial real term is purified. -/
inductive Kind where
  | div (a b : Expr)
  | inv (b : Expr)
  | sqrt (e : Expr)
  | abs (e : Expr)
  | max (a b : Expr)
  | min (a b : Expr)
  /-- `x ^ y` with `y` a closed real literal equal to the natural `k`. -/
  | rpowNat (x y : Expr) (k : ℕ)
  | rpow (x y : Expr)
  | pow (x n : Expr)
  | natCast (n : Expr)
  | exp (x : Expr)
  | pi
  | opaque

/-- Whether `ty` is `ℝ`, up to reducible unfolding. -/
def isRealTy (ty : Expr) : MetaM Bool := do
  let ty := ty.consumeMData
  if ty.isConstOf ``Real then return true
  if ty.hasLooseBVars || ty.hasMVar then return false
  return (← withReducible (whnf ty)).isConstOf ``Real

/-- Classify a real term that is not a polynomial operation. -/
def kind (e : Expr) : MetaM Kind := do
  let e := e.consumeMData
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``HDiv.hDiv =>
      if args.size == 6 && (← isRealTy args[0]!) && (← isRealTy args[1]!) then
        return .div args[4]! args[5]!
  | some ``Inv.inv => if args.size == 3 && (← isRealTy args[0]!) then return .inv args[2]!
  | some ``Real.sqrt => if args.size == 1 then return .sqrt args[0]!
  | some ``abs => if args.size == 4 && (← isRealTy args[0]!) then return .abs args[3]!
  | some ``Max.max => if args.size == 4 && (← isRealTy args[0]!) then return .max args[2]! args[3]!
  | some ``Min.min => if args.size == 4 && (← isRealTy args[0]!) then return .min args[2]! args[3]!
  | some ``HPow.hPow =>
      if args.size == 6 && (← isRealTy args[0]!) then
        if (← isRealTy args[1]!) then
          if let some v ← literalValue? args[5]! then
            if v.den == 1 && 0 ≤ v then return .rpowNat args[4]! args[5]! v.num.toNat
          return .rpow args[4]! args[5]!
        if args[1]!.isConstOf ``Nat then return .pow args[4]! args[5]!
  | some ``Nat.cast => if args.size == 3 && (← isRealTy args[0]!) then return .natCast args[2]!
  | some ``Real.exp => if args.size == 1 then return .exp args[0]!
  | some ``Real.pi => return .pi
  | _ => pure ()
  return .opaque

/-- The real arguments of an interpreted or bounded term, which are purified before it. -/
def Kind.args : Kind → Array Expr
  | .div a b | .max a b | .min a b => #[a, b]
  | .inv e | .sqrt e | .abs e | .exp e => #[e]
  | .rpowNat x _ _ | .pow x _ => #[x]
  | .rpow x y => #[x, y]
  | .natCast _ | .pi | .opaque => #[]

/-- Whether the constraint of this kind determines the term. -/
def Kind.exact : Kind → Bool
  | .div .. | .inv .. | .sqrt .. | .abs .. | .max .. | .min .. | .rpowNat .. => true
  | _ => false

/-! ## Finding the terms -/

/-- The first non-polynomial real term of `e` whose arguments are polynomial, read inside the
arithmetic of the real term `e`. A term that mentions a bound variable is not returned, but its
arguments are searched, unless `bound`. Terms in `skip` are not returned. -/
partial def termFind (skip : Array Expr) (bound : Bool) (e : Expr) : SeenM (Option Expr) := do
  let e := e.consumeMData
  if (← get).searched.contains e then return none
  Core.checkSystem "rcf purification"
  let t? ← (do
    if ← polyHead e then
      for a in polyArgs e do
        if let some t ← termFind skip bound a then return some t
      return none
    let k ← kind e
    for a in k.args do
      if let some t ← termFind skip bound a then return some t
    if (e.hasLooseBVars && !bound) || e.hasMVar || skip.contains e then return none
    return some e)
  if t?.isNone then modify fun s => { s with searched := s.searched.insert e }
  return t?

/-- The first term to purify in the proposition `p`, read through the connectives, the real
quantifiers and the real comparisons. -/
partial def propFind (skip : Array Expr) (bound : Bool) (p : Expr) :
    SeenM (Option Expr) := do
  let p := p.consumeMData
  if (← get).props.contains p then return none
  Core.checkSystem "rcf purification"
  let t? ← (do
    match p.getAppFnArgs with
    | (``Eq, #[ty, a, b]) | (``Ne, #[ty, a, b])
    | (``LT.lt, #[ty, _, a, b]) | (``LE.le, #[ty, _, a, b])
    | (``GT.gt, #[ty, _, a, b]) | (``GE.ge, #[ty, _, a, b]) =>
        if ← isRealTy ty then
          if let some t ← termFind skip bound a then return some t
          termFind skip bound b
        else return none
    | (``Not, #[a]) => propFind skip bound a
    | (``And, #[a, b]) | (``Or, #[a, b]) | (``Iff, #[a, b]) =>
        if let some t ← propFind skip bound a then return some t
        propFind skip bound b
    | (``Exists, #[_, .lam _ _ body _]) => propFind skip bound body
    | _ =>
        match p with
        | .forallE _ d b _ =>
            if let some t ← propFind skip bound d then return some t
            propFind skip bound b
        | _ => return none)
  if t?.isNone then modify fun s => { s with props := s.props.insert p }
  return t?

/-- The Prop hypotheses of the local context. -/
def propHyps : MetaM (Array LocalDecl) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    if ← isProp d.type then out := out.push d
  return out

/-- The first term to purify in the target or a hypothesis of `goal`. -/
def find (goal : MVarId) (skip : Array Expr) (bound := false) : MetaM (Option Expr) :=
    goal.withContext <| Prod.fst <$> (go.run {})
where
  go : SeenM (Option Expr) := do
    if let some t ← propFind skip bound (← instantiateMVars (← goal.getType)) then return some t
    for d in ← propHyps do
      if let some t ← propFind skip bound (← instantiateMVars d.type) then return some t
    return none

/-! ## Facts from the context -/

/-- The hypotheses and their distinct conjuncts, each with its first proof. -/
partial def facts : MetaM (Array (Expr × Expr)) := do
  let mut out := (#[], {})
  for d in ← propHyps do
    out ← split d.toExpr (← instantiateMVars d.type) out
  return out.1
where
  split (h ty : Expr) (acc : Array (Expr × Expr) × Std.HashSet Expr) :
      MetaM (Array (Expr × Expr) × Std.HashSet Expr) := do
    if acc.2.contains ty then return acc
    Core.checkSystem "rcf purification"
    let acc := (acc.1.push (h, ty), acc.2.insert ty)
    match ty.consumeMData.getAppFnArgs with
    | (``And, #[a, b]) =>
        split (mkApp3 (mkConst ``And.right) a b h) b
          (← split (mkApp3 (mkConst ``And.left) a b h) a acc)
    | _ => return acc

/-- Prove `goal` by one of `facts`, transformed by one of the lemma names `via`, or by
`positivity`, or by `norm_num` when it is closed. -/
def proveFact (facts : Array (Expr × Expr)) (via : List Name) (goal : Expr) :
    TacticM (Option Expr) := do
  for (h, _) in facts do
    for v in via do
      let p? ← observing? do
        let p ← if v == .anonymous then pure h else mkAppM v #[h]
        unless ← withReducible (isDefEq (← inferType p) goal) do failure
        instantiateMVars p
      if let some p := p? then return some p
  let saved ← saveState
  let mvar ← mkFreshExprMVar goal
  let closed := !goal.hasFVar
  try
    let tac ← if closed then `(tactic| first | positivity | norm_num) else `(tactic| positivity)
    let gs ← Tactic.run mvar.mvarId! (evalTactic tac)
    if gs.isEmpty then return some (← instantiateMVars mvar)
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

/-- Prove `b ≠ 0` from the context. -/
def nonzero (facts : Array (Expr × Expr)) (b : Expr) : TacticM (Option Expr) := do
  let b : Q(ℝ) := b
  proveFact facts [.anonymous, ``Ne.symm, ``LT.lt.ne', ``LT.lt.ne] q($b ≠ 0)

/-- Prove `0 ≤ e` from the context. -/
def nonneg (facts : Array (Expr × Expr)) (e : Expr) : TacticM (Option Expr) := do
  let e : Q(ℝ) := e
  proveFact facts [.anonymous, ``LT.lt.le] q(0 ≤ $e)

/-- The defining constraint of a term of kind `k`, as a proof. `none` when the term has
no constraint. -/
def constraint (facts : Array (Expr × Expr)) : Kind → TacticM (Option Expr)
  | .div a b => do
      if let some h ← nonzero facts b then return some (mkApp3 (mkConst ``div_graph_of_ne) a b h)
      return some (mkApp2 (mkConst ``div_graph) a b)
  | .inv b => do
      if let some h ← nonzero facts b then return some (mkApp2 (mkConst ``inv_graph_of_ne) b h)
      return some (mkApp (mkConst ``inv_graph) b)
  | .sqrt e => do
      if let some h ← nonneg facts e then return some (mkApp2 (mkConst ``sqrt_graph_of_nonneg) e h)
      return some (mkApp (mkConst ``sqrt_graph) e)
  | .abs e => return some (mkApp (mkConst ``abs_graph) e)
  | .max a b => return some (mkApp2 (mkConst ``max_graph) a b)
  | .min a b => return some (mkApp2 (mkConst ``min_graph) a b)
  | .rpowNat x y k => do
      let y' : Q(ℝ) := y
      let kQ : Q(ℕ) := toExpr k
      let mvar ← mkFreshExprMVar q($y' = ($kQ : ℝ))
      let gs ← Tactic.run mvar.mvarId! (evalTactic (← `(tactic| norm_num)))
      unless gs.isEmpty do return none
      return some (mkApp4 (mkConst ``rpow_nat_graph) x y kQ (← instantiateMVars mvar))
  | .rpow x y => return some (mkApp2 (mkConst ``rpow_bound) x y)
  | .pow x n => return some (mkApp2 (mkConst ``pow_bound) x n)
  | .natCast n => return some (mkApp (mkConst ``natCast_bound) n)
  | .exp x => return some (mkApp (mkConst ``exp_bound) x)
  | .pi => do
      let env ← getEnv
      if env.contains `Real.pi_gt_d2 && env.contains `Real.pi_lt_d2 then
        return some (← mkAppM ``And.intro #[mkConst `Real.pi_gt_d2, mkConst `Real.pi_lt_d2])
      if env.contains `Real.pi_gt_three && env.contains `Real.pi_lt_four then
        return some (← mkAppM ``And.intro #[mkConst `Real.pi_gt_three, mkConst `Real.pi_lt_four])
      return some (mkConst ``Real.pi_pos)
  | .opaque => return none

/-! ## Purifying a goal -/

/-- A purified term: the fresh variable and the term it stands for. -/
structure Entry where
  var : Expr
  term : Expr
  exact : Bool
  /-- `ρᵢ := term`, rendered in the context of its step. -/
  shown : String

/-- The result of purifying a goal. -/
structure Result where
  goal : MVarId
  entries : Array Entry := #[]
  /-- The constraint hypotheses, in the purified goal's context. -/
  hyps : Array FVarId := #[]
  /-- Hints, remapped into the purified goal's context. -/
  hints : Option (Array Expr) := none

/-- Whether every purified term was interpreted, so that the purified goal is equivalent to the
original (under the hypotheses that the methods keep). -/
def Result.exact (r : Result) : Bool := r.entries.all (·.exact)

/-- Introduce the leading `∀ x : ℝ` binders of the target and the antecedents between them.
Returns the introduced antecedents too. -/
partial def introBlock (goal : MVarId) (props : Array FVarId := #[]) :
    MetaM (MVarId × Array FVarId) := goal.withContext do
  match (← instantiateMVars (← goal.getType)).consumeMData with
  | .forallE _ d b _ =>
      let prop := !b.hasLooseBVar 0 && (← isProp d)
      if (← isRealTy d) || prop then
        let (h, g) ← goal.intro1P
        introBlock g (if prop then props.push h else props)
      else return (goal, props)
  | _ => return (goal, props)

/-- Purify `goal`: replace each non-polynomial real term of its target and hypotheses, innermost
first, by a fresh variable `ρᵢ` with its defining constraint. Each hint becomes a hypothesis
first, so that its statement is purified with the rest. Returns `none` when nothing changed. -/
def purify (goal : MVarId) (hints : Option (Array Expr)) : TacticM (Option Result) := do
  let saved ← saveState
  -- Local definitions are unfolded in the target, as the methods do.
  let mut goal ← goal.withContext do
    goal.replaceTargetDefEq (← zetaReduce (← instantiateMVars (← goal.getType)))
  -- The hint copies, the introduced antecedents and the constraint hypotheses, with `false`
  -- for the constraints.
  let mut tracked : Array (FVarId × Bool) := #[]
  for h in hints.getD #[] do
    let (v, g) ← (← goal.assert `hint (← instantiateMVars (← inferType h)) h).intro1P
    goal := g; tracked := tracked.push (v, true)
  let some _ ← find goal #[] (bound := true) | saved.restore; return none
  let target ← goal.withContext do instantiateMVars (← goal.getType)
  if (← goal.withContext do return (← (propFind #[] true target).run' {})).isSome then
    let (g, props) ← introBlock goal
    goal := g; tracked := tracked ++ props.map (·, true)
  let mut entries : Array Entry := #[]
  let mut skip : Array Expr := #[]
  repeat
    let some s ← find goal skip | break
    let step ← goal.withContext do
      let saved ← saveState
      try
        let k ← kind s
        let mut g := goal
        let mut new := #[]
        if let some c ← constraint (← facts) k then
          let (h, g') ← (← g.assert `hρ (← instantiateMVars (← inferType c)) c).intro1P
          g := g'; new := new.push (h, false)
        let name := Name.mkSimple s!"ρ{Nat.toSubscriptString (entries.size + 1)}"
        let all ← g.withContext do return (← propHyps).map (·.fvarId)
        let (sub, vars, g') ← g.withContext do
          g.generalizeHyp #[{ expr := s, xName? := name }] all
        pure (some (k, sub, vars, g', new))
      catch _ =>
        saved.restore
        pure none
    match step with
    | none => skip := skip.push s
    | some (k, sub, vars, g', new) =>
        goal := g'
        tracked := (tracked ++ new).map fun (h, hint) => match sub.apply (.fvar h) with
          | .fvar h' => (h', hint)
          | _ => (h, hint)
        let shown ← g'.withContext do
          return s!"{← ppExpr (.fvar vars[0]!)} := {← ppExpr s}"
        entries := entries.push { var := .fvar vars[0]!, term := s, exact := k.exact, shown }
  if entries.isEmpty then
    saved.restore
    return none
  let hyps := tracked.filterMap fun (h, hint) => if hint then none else some h
  let hints := hints.map fun _ => tracked.filterMap fun (h, hint) =>
    if hint then some (Expr.fvar h) else none
  return some { goal, entries, hyps, hints }

end Hex.RealTactic.Purify
