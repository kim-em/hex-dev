/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic.Rational
public import Mathlib.Basic.Real.Basic
public meta import Mathlib.Tactic.Ring
public meta import Mathlib.Tactic.NormNum.Core
public meta import Qq
public meta import Lean.Elab.Tactic

/-!
# Linear goals over `ℚ`, proved over `ℝ`

`transfer?` reads a goal over `ℚ` as a linear `Formula`, and replaces it by the same sentence
over `ℝ`. `Formula.transfer` proves that the two are equivalent, so the methods over `ℝ` decide
the goal. Rational constants are read exactly: a term without rational variables built from
numerals by `+`, `-`, `*`, `/`, `⁻¹` and `^` is its rational value, with `q / 0 = 0` and
`0⁻¹ = 0` as in `ℚ` and `ℝ`, and any other term without rational variables is evaluated by
`norm_num`, after each literal exponent of `^` in it passes `checkExponent` and each decimal in it
has a literal mantissa and a literal exponent that passes it. A comparison over `ℚ` is linear when
each product has a factor whose form is constant, each divisor and inverted term mentions no
rational variable, and each power of a term with a variable has exponent `0` or `1`. A power of
a constant is evaluated only when its exponent passes `checkExponent`.

Every rational variable of the local context is reverted into the goal, with the hypotheses that
mention it, so the sentence is closed and no hypothesis about a rational is dropped. Anything
else over `ℚ` declines: a nonlinear term, a quantifier over another type in the reverted goal,
or a comparison over another type. A goal over `ℚ` declines when its target or the type of a
reverted local has a `let`, or a reverted local is a local definition.
-/

public meta section

namespace Hex.RealTactic.Rational

open Lean Meta Elab Tactic Qq

/-- The decline for a goal over `ℚ` outside the linear fragment, naming the term. -/
def decline (e : Expr) : MetaM α :=
  throwError m!"rcf: over ℚ only linear sentences are supported (found {e})"

/-- A bound variable, over `ℚ` and over `ℝ`. -/
structure Var where
  /-- The variable over `ℚ`. -/
  q : Expr
  /-- Its counterpart over `ℝ`. -/
  r : Expr
  deriving Inhabited

/-- A linear form read from a term: the coefficient of each variable, by binder level, and the
constant. -/
structure Form where
  /-- The coefficient of each variable, by binder level. -/
  c : Array ℚ
  /-- The constant. -/
  d : ℚ

namespace Form

/-- The constant form `d` over `n` variables. -/
def const (n : Nat) (d : ℚ) : Form := ⟨Array.replicate n 0, d⟩
/-- Variable `i` of `n`, counted from zero, for `i < n`. -/
def var (n i : Nat) : Form := ⟨(Array.replicate n 0).set! i 1, 0⟩
/-- Sum of two forms over the same number of variables (`zipWith` truncates otherwise). -/
def add (f g : Form) : Form := ⟨f.c.zipWith (· + ·) g.c, f.d + g.d⟩
/-- A rational multiple of a form. -/
def smul (q : ℚ) (f : Form) : Form := ⟨f.c.map (q * ·), q * f.d⟩
/-- Difference of two forms over the same number of variables. -/
def sub (f g : Form) : Form := f.add (g.smul (-1))
/-- Whether every coefficient is zero. -/
def isConst (f : Form) : Bool := f.c.all (· == 0)

end Form

/-- A natural number literal. -/
def natLit? (e : Expr) : Option Nat :=
  let raw (e : Expr) : Option Nat := match e.consumeMData with
    | .lit (.natVal n) => some n
    | _ => none
  let e := e.consumeMData
  if e.isAppOfArity ``OfNat.ofNat 3 then raw (e.getArg! 1) else raw e

/-- The rational `q` as a numeral term of type `ty`, `ℚ` by default. -/
def ratExpr (q : ℚ) (ty : Expr := mkConst ``Rat) : MetaM Expr := do
  let n ← mkNumeral ty q.num.natAbs
  let v ← if q.den == 1 then pure n else mkAppM ``HDiv.hDiv #[n, ← mkNumeral ty q.den]
  if q.num < 0 then mkAppM ``Neg.neg #[v] else pure v

/-- The type is `ℚ`, up to reducible unfolding of constants: no `let` and no local definition is
unfolded, and no metavariable is assigned. -/
def isRat (ty : Expr) : MetaM Bool := do
  let ty := (← instantiateMVars ty).consumeMData
  if ty.hasLooseBVars || ty.hasMVar then return false
  let noZeta (c : Meta.Config) := { c with zeta := false, zetaDelta := false, zetaUnused := false }
  withConfig noZeta <| withNewMCtxDepth <| withReducible <| isDefEq ty (mkConst ``Rat)

/-- Every literal exponent of `^` in `e` passes `checkExponent`, and every decimal in `e` has a
literal mantissa and a literal exponent that passes it. Each distinct subterm is visited once. -/
partial def exponentsOk (e : Expr) : StateRefT (Std.HashSet Expr) MetaM Bool := do
  if (← get).contains e then return true
  modify (·.insert e)
  let k? := if e.isAppOfArity ``HPow.hPow 6 then natLit? (e.getArg! 5)
    else if e.isAppOfArity ``OfScientific.ofScientific 5 then
      if (natLit? (e.getArg! 2)).isNone || (natLit? (e.getArg! 4)).isNone then none
      else natLit? (e.getArg! 4)
    else none
  if e.isAppOfArity ``OfScientific.ofScientific 5 && k?.isNone then return false
  if let some k := k? then
    unless ← checkExponent k (warning := false) do return false
  match e with
  | .app f a => return (← exponentsOk f) && (← exponentsOk a)
  | .forallE _ t b _ | .lam _ t b _ => return (← exponentsOk t) && (← exponentsOk b)
  | .letE _ t v b _ => return (← exponentsOk t) && (← exponentsOk v) && (← exponentsOk b)
  | .mdata _ b | .proj _ _ b => exponentsOk b
  | _ => return true

/-- The value of a closed term of type `ℚ`, by `norm_num`. -/
def evalRat? (e : Expr) : MetaM (Option ℚ) := do
  try
    let r ← Mathlib.Meta.NormNum.derive (u := Level.zero) (α := q(ℚ)) e
    return r.toRat
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    return none

/-- Read a term of type `ℚ` as a linear form in `vars`, with the same term over `ℝ`. -/
partial def term (vars : Array Var) (e : Expr) : MetaM (Form × Expr) := do
  let e := e.consumeMData
  let n := vars.size
  let real := mkConst ``Real
  if let some i := vars.findIdx? (·.q == e) then return (.var n i, vars[i]!.r)
  let args := e.getAppArgs
  let hasVar (t : Expr) : Bool := t.hasAnyFVar fun x => vars.any (·.q.fvarId! == x)
  let argVar (i : Nat) : Bool := (args[i]?.map hasVar).getD false
  let binary (f : Form → Form → MetaM Form) (op : Name) : MetaM (Form × Expr) := do
    let (a, ra) ← term vars args[4]!
    let (b, rb) ← term vars args[5]!
    return (← f a b, ← mkAppM op #[ra, rb])
  match e.getAppFn.constName?, args.size with
  | some ``HAdd.hAdd, 6 => binary (fun a b => pure (a.add b)) ``HAdd.hAdd
  | some ``HSub.hSub, 6 => binary (fun a b => pure (a.sub b)) ``HSub.hSub
  | some ``HMul.hMul, 6 => binary (op := ``HMul.hMul) fun a b =>
      if a.isConst then pure (b.smul a.d) else if b.isConst then pure (a.smul b.d) else decline e
  | some ``HDiv.hDiv, 6 =>
    let div (a b : Form) : MetaM Form := pure (a.smul b.d⁻¹)
    if argVar 5 then decline e else binary div ``HDiv.hDiv
  | some ``Neg.neg, 3 =>
    let (a, ra) ← term vars args[2]!
    return (a.smul (-1), ← mkAppM ``Neg.neg #[ra])
  | some ``Inv.inv, 3 =>
    let (a, ra) ← term vars args[2]!
    if argVar 2 then decline e
    return (.const n a.d⁻¹, ← mkAppM ``Inv.inv #[ra])
  | some ``HPow.hPow, 6 =>
    let some k := natLit? args[5]! | decline e
    unless args[1]!.isConstOf ``Nat do decline e
    let (a, ra) ← term vars args[4]!
    let f ← if a.isConst then
        unless ← checkExponent k (warning := false) do decline e
        pure (.const n (a.d ^ k))
      else
      match k with
      | 0 => pure (.const n 1)
      | 1 => pure a
      | _ => decline e
    return (f, ← mkAppM ``HPow.hPow #[ra, args[5]!])
  | some ``OfNat.ofNat, 3 =>
    let some k := natLit? args[1]! | decline e
    return (.const n k, ← mkNumeral real k)
  | some ``OfScientific.ofScientific, 5 =>
    let (some m, some x) := (natLit? args[2]!, natLit? args[4]!) | decline e
    unless ← checkExponent x (warning := false) do decline e
    let v : ℚ := if args[3]!.isConstOf ``Bool.true then (m : ℚ) / 10 ^ x else (m : ℚ) * 10 ^ x
    return (.const n v,
      ← mkAppOptM ``OfScientific.ofScientific #[real, none, args[2]!, args[3]!, args[4]!])
  | some ``Zero.zero, 2 => return (.const n 0, ← mkNumeral real 0)
  | some ``One.one, 2 => return (.const n 1, ← mkNumeral real 1)
  | _, _ =>
    if hasVar e then decline e
    unless ← (exponentsOk e).run' {} do decline e
    let some q ← evalRat? e | decline e
    return (.const n q, ← ratExpr q real)

/-- The form as a `Lin` over de Bruijn indices, innermost variable first. -/
def linExpr (f : Form) : MetaM Expr := do
  let mut cs := f.c.reverse
  while cs.back? == some 0 do cs := cs.pop
  let ty := mkConst ``Rat
  return mkApp2 (mkConst ``Lin.mk) (← mkListLit ty (← cs.toList.mapM (ratExpr ·)))
    (← ratExpr f.d)

/-- Prove `a - b = l.eval ρ` for an atom whose form was read from `a` and `b`. -/
def proveForm (ty : Expr) : TacticM Expr := do
  let m ← mkFreshExprMVar ty
  let tac ← `(tactic| (simp only [Hex.RealTactic.Rational.Lin.eval,
    Hex.RealTactic.Rational.evalC, List.headD_cons, List.tail_cons, List.headD_nil,
    List.tail_nil, Rat.cast_id] <;> (try push_cast) <;> first | ring1 | (norm_num <;> ring1)))
  let gs ← Tactic.run m.mvarId! (evalTactic tac)
  unless gs.isEmpty do throwError "rcf: could not read a linear form over ℚ: {ty}"
  instantiateMVars m

/-- The proposition read over both fields: the formula, the proposition over `ℝ`, and the
proofs that each proposition is the formula's meaning. -/
structure Read where
  /-- The formula. -/
  φ : Expr
  /-- The proposition over `ℝ`. -/
  real : Expr
  /-- The proof that the proposition over `ℚ` is the formula's meaning over `ℚ`. -/
  q : Expr
  /-- The proof that the proposition over `ℝ` is the formula's meaning over `ℝ`. -/
  r : Expr

/-- Prove the comparison `thm` on both sides, `a` and `b` over `ℚ`, `ra` and `rb` over
`ℝ`, with the form `f` of `a - b`. -/
def atom (ctor : Expr) (thm : Name) (rel : Name) (f : Form) (a b ra rb ρq ρr : Expr)
    (swap : Bool) : TacticM Read := do
  let l ← linExpr f
  let φ := ctor.beta #[mkApp2 (mkConst ``Formula.atom) (mkConst rel) l]
  let side (x y ρ : Expr) : TacticM Expr := do
    let (x, y) := if swap then (y, x) else (x, y)
    let ty ← mkEq (← mkAppM ``HSub.hSub #[x, y]) (← mkAppM ``Lin.eval #[l, ρ])
    mkAppM thm #[← proveForm ty]
  let real ← mkAppM (match thm with
    | ``Formula.lt_iff => ``LT.lt | ``Formula.le_iff => ``LE.le
    | ``Formula.gt_iff => ``GT.gt | ``Formula.ge_iff => ``GE.ge
    | ``Formula.eq_iff => ``Eq | _ => ``Ne) #[ra, rb]
  return ⟨φ, real, ← side a b ρq, ← side ra rb ρr⟩

/-- Read a proposition over `ℚ` in the environments `ρq` and `ρr` of `vars`. -/
partial def prop (vars : Array Var) (ρq ρr e : Expr) : TacticM Read := do
  let e := e.consumeMData
  let rat := mkConst ``Rat
  let real := mkConst ``Real
  let binder (n : Name) (body : Expr → Expr) (ctor thm : Name) (mk : Expr → Expr → MetaM Expr) :
      TacticM Read :=
    withLocalDeclD n real fun xr => withLocalDeclD n rat fun xq => do
      let r ← prop (vars.push ⟨xq, xr⟩) (← mkAppM ``List.cons #[xq, ρq])
        (← mkAppM ``List.cons #[xr, ρr]) (body xq)
      return ⟨mkApp (mkConst ctor) r.φ, ← mk xr r.real,
        ← mkAppM thm #[← mkLambdaFVars #[xq] r.q], ← mkAppM thm #[← mkLambdaFVars #[xr] r.r]⟩
  let two (p q : Expr) (ctor thm : Name) (mk : Expr → Expr → MetaM Expr) : TacticM Read := do
    let a ← prop vars ρq ρr p
    let b ← prop vars ρq ρr q
    return ⟨mkApp2 (mkConst ctor) a.φ b.φ, ← mk a.real b.real,
      ← mkAppM thm #[a.q, b.q], ← mkAppM thm #[a.r, b.r]⟩
  let cmp (thm rel : Name) (a b : Expr) (swap := false) (neg := false) : TacticM Read := do
    let (fa, ra) ← term vars a
    let (fb, rb) ← term vars b
    let f := if swap then fb.sub fa else fa.sub fb
    let ctor := if neg then mkConst ``Formula.not
      else .lam `p (mkConst ``Formula) (.bvar 0) .default
    try atom ctor thm rel f a b ra rb ρq ρr swap
    catch ex =>
      if ex.isInterrupt || ex.isRuntime then throw ex
      decline e
  match e with
  | .forallE n ty body _ =>
    if ← isRat ty then
      binder n (body.instantiate1 ·) ``Formula.all ``Formula.all_iff fun x b =>
        mkForallFVars #[x] b
    else
      if body.hasLooseBVars || !(← isProp ty) then decline e
      two ty body ``Formula.imp ``Formula.imp_iff fun p q => pure (mkForall `_ .default p q)
  | _ =>
  let args := e.getAppArgs
  match e.getAppFn.constName?, args.size with
  | some ``Exists, 2 =>
    unless ← isRat args[0]! do decline e
    let pred := args[1]!
    let n := if let .lam n .. := pred then n else `x
    binder n (fun x => (mkApp pred x).headBeta) ``Formula.ex ``Formula.ex_iff fun x b => do
      mkAppM ``Exists #[← mkLambdaFVars #[x] b]
  | some ``And, 2 =>
    two args[0]! args[1]! ``Formula.and ``Formula.and_iff fun p q => pure (mkAnd p q)
  | some ``Or, 2 =>
    two args[0]! args[1]! ``Formula.or ``Formula.or_iff fun p q => pure (mkOr p q)
  | some ``Iff, 2 =>
    two args[0]! args[1]! ``Formula.iff ``Formula.iff_iff fun p q => pure (mkIff p q)
  | some ``Not, 1 =>
    let a ← prop vars ρq ρr args[0]!
    return ⟨mkApp (mkConst ``Formula.not) a.φ, mkNot a.real,
      ← mkAppM ``Formula.not_iff #[a.q], ← mkAppM ``Formula.not_iff #[a.r]⟩
  | some ``True, 0 =>
    return ⟨mkConst ``Formula.tt, mkConst ``True,
      ← mkAppOptM ``Formula.true_iff' #[rat, none, none, ρq],
      ← mkAppOptM ``Formula.true_iff' #[real, none, none, ρr]⟩
  | some ``False, 0 =>
    return ⟨mkConst ``Formula.ff, mkConst ``False,
      ← mkAppOptM ``Formula.false_iff' #[rat, none, none, ρq],
      ← mkAppOptM ``Formula.false_iff' #[real, none, none, ρr]⟩
  | some name, k =>
    unless k ≥ 3 && (← isRat args[0]!) do decline e
    if name == ``Eq && k == 3 then cmp ``Formula.eq_iff ``Rel.eq args[1]! args[2]!
    else if name == ``Ne && k == 3 then
      cmp ``Formula.ne_iff ``Rel.eq args[1]! args[2]! (neg := true)
    else if name == ``LT.lt && k == 4 then cmp ``Formula.lt_iff ``Rel.lt args[2]! args[3]!
    else if name == ``LE.le && k == 4 then cmp ``Formula.le_iff ``Rel.le args[2]! args[3]!
    else if name == ``GT.gt && k == 4 then
      cmp ``Formula.gt_iff ``Rel.lt args[2]! args[3]! (swap := true)
    else if name == ``GE.ge && k == 4 then
      cmp ``Formula.ge_iff ``Rel.le args[2]! args[3]! (swap := true)
    else decline e
  | none, _ => decline e

/-- The comparison heads, with their arities. -/
def comparison (e : Expr) : Bool :=
  e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Ne 3 || e.isAppOfArity ``LT.lt 4 ||
    e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``GT.gt 4 || e.isAppOfArity ``GE.ge 4

/-- `e` binds a variable of type `ℚ`, by a binder or by `Exists`, or compares rationals. Each
distinct subterm is visited once, the value of a `let` is not visited, and the search stops at
the first such binder or comparison. -/
partial def overRat (e : Expr) : StateRefT (Std.HashSet Expr) MetaM Bool := do
  if (← get).contains e then return false
  modify (·.insert e)
  match e with
  | .forallE _ ty b _ | .lam _ ty b _ =>
    if ← isRat ty then return true
    if ← overRat ty then return true
    overRat b
  | .app f a =>
    if (comparison e || e.isAppOfArity ``Exists 2) && (← isRat (e.getArg! 0)) then return true
    if ← overRat f then return true
    overRat a
  | .letE _ ty _ b _ =>
    if ← overRat ty then return true
    overRat b
  | .mdata _ b | .proj _ _ b => overRat b
  | _ => return false

/-- Check the hints of a goal over `ℚ`: a hint that is a proof among `reverted` is accepted and
dropped; any other hint declines. -/
def checkHints (hints : Option (Array Expr)) (reverted : Array Expr) : MetaM Unit := do
  let some hs := hints | return
  for h in hs do
    unless h.isFVar && reverted.contains h && (← isProp (← inferType h)) do
      throwError "rcf: hints are not used on goals over ℚ; hypotheses about rational variables \
        are already part of the goal"

/-- Replace a goal over `ℚ` by the same linear sentence over `ℝ`, after reverting every rational
variable of the local context and the hypotheses that mention them. Returns the hints to use:
`hints` unchanged, changing nothing, for a goal that is not over `ℚ`, and none after a transfer,
whose hints are reverted hypotheses (`checkHints`). Declines a goal over `ℚ` outside the linear
fragment. -/
def transfer? (hints : Option (Array Expr)) : TacticM (Option (Array Expr)) := withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  unless ← (overRat target).run' {} do return hints
  let mut vars := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isRat d.type) then
      vars := vars.push (mkFVar d.fvarId)
  let reverted ← collectForwardDeps vars (preserveOrder := true)
  let hasLet (e : Expr) : Bool := (e.find? (·.isLet)).isSome
  let isLet (x : Expr) : TacticM Bool := do
    if ← x.fvarId!.isLetVar (allowNondep := true) then return true
    return hasLet (← instantiateMVars (← inferType x))
  if hasLet target || (← reverted.anyM isLet) then
    throwError "rcf: let-bound terms in ℚ goals are not supported; use `intro` or `simp only []` \
      first"
  checkHints hints reverted
  let (_, g) ← g.revert (vars.map (·.fvarId!)) (preserveOrder := true)
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let nilQ := mkApp (mkConst ``List.nil [0]) (mkConst ``Rat)
    let nilR := mkApp (mkConst ``List.nil [0]) (mkConst ``Real)
    let r ← prop #[] nilQ nilR target
    let goal ← mkFreshExprSyntheticOpaqueMVar r.real (← g.getTag)
    let proof ← try
        let transfer ← mkAppOptM ``Formula.transfer_nil #[mkConst ``Real, none, none, none, r.φ]
        let proof ← mkAppM ``Iff.mpr #[r.q, ← mkAppM ``Iff.mpr #[transfer,
          ← mkAppM ``Iff.mp #[r.r, goal]]]
        unless ← isDefEq (← inferType proof) target do decline target
        pure proof
      catch ex =>
        if ex.isInterrupt || ex.isRuntime then throw ex
        decline target
    g.assign proof
    replaceMainGoal [goal.mvarId!]
  return none

end Hex.RealTactic.Rational
