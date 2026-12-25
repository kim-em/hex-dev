/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexRealCoefficients.AlgebraicBounds
public meta import Mathlib.Tactic.Ring
public meta import Lean.Meta.Sym.ExprPtr
public import HexRealCoefficients.Registration
public import Mathlib.Algebra.Order.Group.Defs

/-! Exact coefficients of comparisons over the algebraic field `K` of the
source. Each supported comparison `a ⋈ b` is collected as the polynomial
`a - b` in the quantified variable and opaque atoms (registered subjects and
other non-algebraic closed terms), whose coefficients are closed algebraic
expressions. A coefficient whose exact value is rational is replaced by that
value, with the equality proved by the exact algebraic frontend, so relations
in `K` such as `√2 · √2 = 2` or `√2 · √3 = √6` are used even when they only
appear after polynomial arithmetic. -/

public section

namespace Hex.RCF.RealCoefficients.Relations

/-- `a ≤ b` is the proposition `a - b ≤ 0`. -/
theorem le_eq (a b : ℝ) : (a ≤ b) = (a - b ≤ 0) := propext sub_nonpos.symm
/-- `a < b` is the proposition `a - b < 0`. -/
theorem lt_eq (a b : ℝ) : (a < b) = (a - b < 0) := propext sub_neg.symm
/-- `a ≥ b` is the proposition `a - b ≥ 0`. -/
theorem ge_eq (a b : ℝ) : (a ≥ b) = (a - b ≥ 0) := propext sub_nonneg.symm
/-- `a > b` is the proposition `a - b > 0`. -/
theorem gt_eq (a b : ℝ) : (a > b) = (a - b > 0) := propext sub_pos.symm
/-- `a = b` is the proposition `a - b = 0`. -/
theorem eq_eq (a b : ℝ) : (a = b) = (a - b = 0) := propext sub_eq_zero.symm
/-- `a ≠ b` is the proposition `a - b ≠ 0`. -/
theorem ne_eq (a b : ℝ) : (a ≠ b) = (a - b ≠ 0) := propext sub_ne_zero.symm

end Hex.RCF.RealCoefficients.Relations

public meta section

namespace Hex.RCF.RealCoefficients.Relations

open Lean Meta Qq

/-- A monomial: sorted pairs of atom index and positive exponent. -/
abbrev Monomial := List (Nat × Nat)

/-- A sparse polynomial with rational coefficients over indexed atoms. -/
abbrev Poly := Std.HashMap Monomial Rat

/-- The most terms of a collected polynomial, and the most term pairs of a product of
two collected operands, before it is expanded; exceeding it declines the rewrite. -/
def maxTerms : Nat := 512
/-- The largest exponent of a collected natural power or monomial degree; exceeding it
declines the rewrite. -/
def maxExponent : Nat := 64
/-- The largest size of a collected rational coefficient, `Nat.log2` of its numerator's
absolute value plus that of its denominator (`bits`); exceeding it declines the rewrite. -/
def maxBits : Nat := 4096

/-- A collection bound that declined a rewrite, with the requested size. -/
inductive Limit where
  | terms (requested : Nat)
  | exponent (requested : Nat)
  | bits (requested : Nat)

/-- The bound's name, value and the requested size, for the reported failure. -/
def Limit.describe : Limit → String
  | .terms n => s!"collected terms (Relations.maxTerms) exceeded: limit {maxTerms}, requested {n}"
  | .exponent n =>
    s!"collected exponent (Relations.maxExponent) exceeded: limit {maxExponent}, requested {n}"
  | .bits n => s!"coefficient bits (Relations.maxBits) exceeded: limit {maxBits}, requested {n}"

/-- The first bound that declined a rewrite. -/
private abbrev Hit := IO.Ref (Option Limit)

/-- Record the bound `l`, unless an earlier bound is already recorded. -/
private def Hit.note (hit : Hit) (l : Limit) : MetaM Unit :=
  hit.modify fun h => h.orElse fun _ => some l

/-- The product of two monomials, each a list of `(variable index, exponent)` pairs
sorted by strictly increasing index: a sorted merge that adds the exponents of equal
indices, so the result is sorted the same way. -/
private def Monomial.mul : Monomial → Monomial → Monomial
  | [], m => m
  | m, [] => m
  | (i, a) :: s, (j, b) :: t =>
    if i < j then (i, a) :: Monomial.mul s ((j, b) :: t)
    else if j < i then (j, b) :: Monomial.mul ((i, a) :: s) t
    else (i, a + b) :: Monomial.mul s t

/-- Descending lexicographic order, for a deterministic term order. -/
private def Monomial.gt : Monomial → Monomial → Bool
  | [], _ => false
  | _ :: _, [] => true
  | (i, a) :: s, (j, b) :: t =>
    if i != j then i < j else if a != b then a > b else Monomial.gt s t

private def Poly.const (q : Rat) : Poly := if q == 0 then {} else ({} : Poly).insert [] q

private def Poly.atom (i : Nat) : Poly := ({} : Poly).insert [(i, 1)] 1

/-- Add `q` to the coefficient of `m`, an absent entry counting as zero, and erase
the entry when the sum is zero, so that no zero coefficient is stored. -/
private def Poly.addTerm (p : Poly) (m : Monomial) (q : Rat) : Poly :=
  let r := p.getD m 0 + q
  if r == 0 then p.erase m else p.insert m r

private def Poly.add (p r : Poly) : Poly := r.fold (fun acc m q => acc.addTerm m q) p

private def Poly.scale (q : Rat) (p : Poly) : Poly :=
  if q == 0 then {} else p.fold (fun acc m c => acc.insert m (q * c)) {}

private def Poly.mul (p r : Poly) : Poly :=
  p.fold (fun acc m a => r.fold (fun acc n b => acc.addTerm (m.mul n) (a * b)) acc) {}

private def Monomial.degree (m : Monomial) : Nat := m.foldl (fun d (_, k) => d + k) 0

/-- The coefficient size compared with `maxBits`, computed as
`Nat.log2 q.num.natAbs + Nat.log2 q.den`. -/
private def bits (q : Rat) : Nat := q.num.natAbs.log2 + q.den.log2

/-- The first term, degree or coefficient-size bound that `p` exceeds. -/
private def Poly.excess (p : Poly) : Option Limit :=
  if p.size > maxTerms then some (.terms p.size)
  else p.fold (init := none) fun found m q =>
    found.orElse fun _ =>
      if m.degree > maxExponent then some (.exponent m.degree)
      else if bits q > maxBits then some (.bits (bits q))
      else none

/-- Whether `p` is within the term, degree and coefficient-size bounds; otherwise the
exceeded bound is noted in `hit`. -/
private def Poly.small (hit : Hit) (p : Poly) : MetaM Bool := do
  match p.excess with
  | none => return true
  | some l => hit.note l; return false

/-- The atoms of a comparison side: the variable, opaque atoms (registered
subjects and other non-algebraic closed terms), and closed algebraic leaves. -/
private structure Atoms where
  exprs : Array Expr := #[]
  algebraic : Array Bool := #[]
  /-- Collected subterms by pointer, so collection follows the DAG size. -/
  collected : Std.HashMap Lean.Meta.Sym.ExprPtr Poly := {}

private abbrev CollectM := ReaderT Hit (StateT Atoms (OptionT MetaM))

/-- The index of atom `e`. A structurally equal atom already collected is reused,
keeping its recorded algebraic classification; otherwise `e` is appended with
`algebraic`. -/
private def atomIndex (e : Expr) (algebraic : Bool) : CollectM Nat := do
  let atoms ← get
  if let some i := atoms.exprs.findIdx? (· == e) then return i
  set { atoms with exprs := atoms.exprs.push e, algebraic := atoms.algebraic.push algebraic }
  return atoms.exprs.size

/-- Decline collection through the option layer, without recording a resource-limit
hit. -/
private def fail {α : Type} : CollectM α := failure

/-- Decline at a collection bound, noting it. -/
private def exceed {α : Type} (l : Limit) : CollectM α := do
  (← read).note l
  failure

/-- Decline unless `p` is within the collection bounds. -/
private def ensureSmall (p : Poly) : CollectM Unit := do
  unless ← Poly.small (← read) p do failure

/-- The rational value of rational syntax for the shared polynomial reifier.
A value whose bits exceed the guard of rational recognition is an error, not a
decline (`Reify.checkClosedBits`); a tree too large for `norm_num` to walk is
a decline. -/
private def rationalValue? (e : Expr) : MetaM (Option Rat) := do
  Hex.RCF.Reify.checkClosedBits e
  try
    match ← (Hex.RCF.Reify.recognizeCoefficient e).run with
    | .ok q => pure (some q)
    | .error _ => pure none
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    Core.checkMaxHeartbeats "rcf"
    pure none

private def isReal (e : Expr) : MetaM Bool := do
  return (← whnfR (← inferType e)).isConstOf ``Real

/-- Whether `e` divides by, or inverts, a registered subject. -/
private def registeredDivisor (entries : Array (Name × Expr)) (e : Expr) : MetaM Bool := do
  if entries.isEmpty then return false
  let found ← IO.mkRef false
  discard <| Meta.transform e (pre := fun s => do
    if ← found.get then return .done s
    if s.isAppOfArity ``HDiv.hDiv 6 || s.isAppOfArity ``Inv.inv 3 then
      if ← entries.anyM fun (_, subject) => Registration.sameSubject s.appArg! subject then
        found.set true
        return .done s
    return .continue)
  found.get

/-- Whether every real power in `e` has a base with a nonnegative exact value
(`AlgebraicBounds.nonnegative?`). A real power of a negative base has no
signed-root reading, so a leaf containing one is not an algebraic coefficient.
Subterms are visited once, by pointer. -/
private partial def nonnegativeBases (e : Expr) : MetaM Bool := do
  let rec visit (e : Expr) : StateRefT (Std.HashSet Lean.Meta.Sym.ExprPtr) MetaM Bool := do
    if (← get).contains { expr := e } then return true
    modify (·.insert { expr := e })
    let e := e.consumeMData
    let base? ← if e.isAppOfArity ``Real.rpow 2 then pure (some e.getAppArgs[0]!)
      else if ← RationalRoot.isRealPower e then pure (some e.getAppArgs[4]!)
      else pure none
    if let some base := base? then
      unless ← AlgebraicBounds.nonnegative? base do return false
    match e with
    | .app fn arg => if ← visit fn then visit arg else return false
    | _ => return true
  (visit e).run' {}

mutual
/-- Collect through the pointer cache, so collection follows the DAG size. Each
distinct subterm is collected, and probed by `rationalValue?`, once. -/
private partial def collect (entries : Array (Name × Expr)) (x : Option Expr) (e : Expr) :
    CollectM Poly := do
  if let some p := (← get).collected[({ expr := e } : Lean.Meta.Sym.ExprPtr)]? then return p
  let p ← collectStep entries x e
  modify fun atoms => { atoms with collected := atoms.collected.insert { expr := e } p }
  return p

/-- Collect a real expression as a polynomial over its atoms. Whole registered
subjects are matched before ring descent; ring operations, natural powers with
literal exponents and division by rational syntax are expanded; the variable is
an atom; a closed term in the exact frontend's algebraic syntax
(`Registration.exactSyntax`) without a registered subject is an algebraic leaf,
and any other closed term an opaque atom. Anything else declines. Operands are
collected through `collect`. -/
private partial def collectStep (entries : Array (Name × Expr)) (x : Option Expr) (e : Expr) :
    CollectM Poly := do
  for (_, subject) in entries do
    if ← Registration.sameSubject e subject then return Poly.atom (← atomIndex e false)
  -- A registered divisor keeps its guard, even when it is rational syntax: the check precedes
  -- every rational fold, which would erase the division.
  if (e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``Inv.inv 3) then
    for (_, subject) in entries do
      if ← Registration.sameSubject e.appArg! subject then fail
  if let some q ← rationalValue? e then
    -- A fold of `-(1 / 7)` would erase a registered divisor below it; collect it instead.
    unless ← registeredDivisor entries e do
      if bits q > maxBits then exceed (.bits (bits q))
      return Poly.const q
  let (op, args) := e.getAppFnArgs
  if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul].contains op && args.size == 6 then
    let a ← collect entries x args[4]!
    let b ← collect entries x args[5]!
    if op == ``HMul.hMul && a.size * b.size > maxTerms then exceed (.terms (a.size * b.size))
    let p := if op == ``HAdd.hAdd then a.add b
      else if op == ``HSub.hSub then a.add (b.scale (-1)) else a.mul b
    ensureSmall p
    return p
  if op == ``Neg.neg && args.size == 3 then
    return (← collect entries x args[2]!).scale (-1)
  if op == ``HDiv.hDiv && args.size == 6 then
    if ← registeredDivisor entries args[5]! then fail
    let some q ← rationalValue? args[5]! | fail
    if q == 0 then fail
    if bits q > maxBits then exceed (.bits (bits q))
    let p := (← collect entries x args[4]!).scale q⁻¹
    ensureSmall p
    return p
  -- A real exponent is a closed leaf, classified below.
  let natPower ← if op == ``HPow.hPow && args.size == 6 then isNatExponent args[5]!
    else pure false
  if natPower then
    let some n ← natExponent? (← instantiateMVars args[5]!) | fail
    if n > maxExponent then exceed (.exponent n)
    unless ← isReal args[4]! do fail
    let a : Q(ℝ) := args[4]!
    let k : Q(ℕ) := args[5]!
    unless ← isDefEq e q($a ^ $k) do fail
    let base ← collect entries x args[4]!
    let mut p := Poly.const 1
    for _ in [:n] do
      Core.checkSystem "rcf coefficient collection"
      if p.size * base.size > maxTerms then exceed (.terms (p.size * base.size))
      p := p.mul base
      ensureSmall p
    return p
  if x == some e then return Poly.atom (← atomIndex e false)
  if e.hasLooseBVars || e.hasFVar || e.hasMVar then fail
  unless ← isReal e do fail
  -- Only the exact frontend's algebraic syntax is a coefficient leaf; every
  -- other closed term, such as `Real.sin 1` or a real power of a negative
  -- base, is an opaque atom.
  let named := !(← Registration.matching entries #[e]).isEmpty
  let algebraic ← if named then pure false
    else if !(← Registration.exactSyntax e) then pure false
    else nonnegativeBases e
  return Poly.atom (← atomIndex e algebraic)
end

/-- A real literal for `q`. -/
private def literal (q : Rat) : MetaM Expr := do
  let natural (n : Nat) : MetaM Expr := mkNumeral (mkConst ``Real) n
  let numerator ← if q.num < 0 then mkAppM ``Neg.neg #[← natural q.num.natAbs]
    else natural q.num.natAbs
  if q.den == 1 then return numerator
  mkAppM ``HDiv.hDiv #[numerator, ← natural q.den]

/-- The product of the atom powers of `m`, left to right; `none` for the empty
monomial. -/
private def monomialExpr (atoms : Array Expr) (m : Monomial) : MetaM (Option Expr) := do
  let mut result : Option Expr := none
  for (i, k) in m do
    let factor ← if k == 1 then pure atoms[i]! else mkAppM ``HPow.hPow #[atoms[i]!, mkNatLit k]
    result ← match result with
      | none => pure (some factor)
      | some r => some <$> mkAppM ``HMul.hMul #[r, factor]
  return result

/-- The sum `Σ cᵢ · mᵢ` in a deterministic order, `0` when empty. -/
private def sumExpr (terms : Array (Expr × Monomial)) (atoms : Array Expr) : MetaM Expr := do
  let mut result : Option Expr := none
  for (c, m) in terms do
    let term ← match ← monomialExpr atoms m with
      | none => pure c
      | some me => mkAppM ``HMul.hMul #[c, me]
    result ← match result with
      | none => pure (some term)
      | some r => some <$> mkAppM ``HAdd.hAdd #[r, term]
  match result with
  | some r => return r
  | none => mkNumeral (mkConst ``Real) 0

/-- `p` as a real sum of rational literals times monomials, in descending
lexicographic monomial order, so the term order is deterministic. -/
private def Poly.toExpr (p : Poly) (atoms : Array Expr) : MetaM Expr := do
  let terms := p.toArray.qsort (fun a b => a.1.gt b.1)
  sumExpr (← terms.mapM fun (m, q) => return (← literal q, m)) atoms

/-- Replace marked occurrences by local values, check the motive, and return
`original = reduced` by one congruence over all marked occurrences. `holes`
lists, by marker index, the original subterm, its replacement and a proof
`original = replacement`. -/
def congruence (key : Name) (marked original : Expr)
    (holes : Array (Expr × Expr × Expr)) : MetaM (Option (Expr × Expr)) := do
  if holes.isEmpty then return some (original, ← mkEqRefl original)
  let types ← holes.mapM fun (o, _, _) => inferType o
  withLocalDeclsDND (types.map fun t => (`value, t)) fun values => do
    let body := marked.replace fun s => match s with
      | .mdata data _ => (data.find key).bind fun
          | .ofNat i => values[i]?
          | _ => none
      | _ => none
    let motive ← mkLambdaFVars values body
    -- An occurrence in a dependent position would give an ill-typed motive.
    unless ← isTypeCorrect motive do return none
    -- The congruence's left endpoint must be exactly the original.
    unless (mkAppN motive (holes.map (·.1))).headBeta == original do return none
    let mut equality ← mkEqRefl motive
    for (_, _, proof) in holes do
      equality ← mkCongr equality proof
    return some ((mkAppN motive (holes.map (·.2.1))).headBeta, equality)

/-- Wrap `e` in metadata marking it as occurrence `i` under `key`, as read by
`congruence`. -/
private def mark (key : Name) (i : Nat) (e : Expr) : Expr :=
  mkMData (KVMap.empty.insert key (.ofNat i)) e

/-- Whether `ring` replay can take the expression `d`: its `norm_num` atom
evaluation walks terms as trees, so an expression beyond the tree-size guard of
rational recognition is declined. The bit guard remains an error. -/
private def fitsTree (d : Expr) : MetaM Bool := do
  Hex.RCF.Reify.checkClosedBits d
  try
    Hex.RCF.Reify.checkClosed d
    return true
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    Core.checkMaxHeartbeats "rcf"
    return false

/-- Prove `lhs = rhs` as a commutative ring identity, or decline when either
side, original or synthesized, is beyond the tree-size guard (`fitsTree`). -/
private def ringEq (lhs rhs : Expr) : MetaM (Option Expr) := do
  unless ← fitsTree lhs do return none
  unless ← fitsTree rhs do return none
  let goal ← mkFreshExprMVar (← mkEq lhs rhs)
  Mathlib.Tactic.AtomM.run .reducible (Mathlib.Tactic.Ring.proveEq goal.mvarId!)
  return some (← instantiateMVars goal)

/-- Exact rational coefficients, memoized across the target. -/
private abbrev Memo := IO.Ref (ExprMap (Option (Expr × Expr)))

/-- Reduce the coefficients of a collected polynomial `p`: grouped by the
non-algebraic part of each monomial, every closed algebraic coefficient with a
rational exact value becomes that literal, and zero terms are dropped. Returns
the collected form `Σ cᵢ · mᵢ`, the reduced form and their equality, or `none`
unless some algebraic coefficient has a rational value. -/
private def coefficients (memo : Memo) (p : Poly) (atoms : Atoms) (require : Bool := true) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let mut groups : Std.HashMap Monomial Poly := {}
  for (m, q) in p.toList do
    let (leaf, rest) := m.partition fun (i, _) => atoms.algebraic[i]!
    groups := groups.insert rest ((groups.getD rest {}).addTerm leaf q)
  let order := groups.toArray.qsort (fun a b => a.1.gt b.1)
  let key ← mkFreshUserName `rcfCoefficient
  -- `collected`: every coefficient as an expression; `marked`: the same with
  -- the rational algebraic coefficients marked; `final`: the normal form.
  let mut collected : Array (Expr × Monomial) := #[]
  let mut marked : Array (Expr × Monomial) := #[]
  let mut final : Array (Expr × Monomial) := #[]
  let mut holes : Array (Expr × Expr × Expr) := #[]
  for (rest, coefficient) in order do
    let c ← coefficient.toExpr atoms.exprs
    collected := collected.push (c, rest)
    if coefficient.toList.all fun (m, _) => m.isEmpty then
      marked := marked.push (c, rest)
      final := final.push (c, rest)
      continue
    let probe ← match (← memo.get)[c]? with
      | some probe => pure probe
      | none =>
          let probe ← AlgebraicBounds.rational? c
          memo.modify (·.insert c probe)
          pure probe
    match probe with
    | some (lit, proof) =>
        marked := marked.push (mark key holes.size c, rest)
        holes := holes.push (c, lit, proof)
        unless (← rationalValue? lit) == some 0 do final := final.push (lit, rest)
    | none =>
        marked := marked.push (c, rest)
        final := final.push (c, rest)
  if holes.isEmpty && require then return none
  let collectedExpr ← sumExpr collected atoms.exprs
  if holes.isEmpty then return some (collectedExpr, collectedExpr, ← mkEqRefl collectedExpr)
  let markedExpr ← sumExpr marked atoms.exprs
  let finalExpr ← sumExpr final atoms.exprs
  -- Each rational coefficient equals its literal.
  let some (literalExpr, first) ← congruence key markedExpr collectedExpr holes | return none
  -- Dropping zero terms is a ring identity.
  let some second ← ringEq literalExpr finalExpr | return none
  return some (collectedExpr, finalExpr, ← mkEqTrans first second)

/-- Whether every polynomial of `values` over the closed real `coordinates`, each
given by its terms `c · ∏ xᵢ ^ eᵢ` as exponent lists and rational `c`, is exactly
zero. Each polynomial is collected over the atoms of the coordinates and grouped
as in `coefficients`; it is zero when every group is formally zero or a closed
algebraic coefficient whose exact rational value is zero. At least one such
algebraic coefficient is required, so a zero that holds only through registered
providers is never reported, unless `formal`, when a ring identity in the atoms also counts.
No proof is built. -/
def zero? (entries : Array (Name × Expr)) (coordinates : Array Expr)
    (values : Array (List (List Nat × Rat))) (formal : Bool := false) : MetaM Bool := do
  let hit ← IO.mkRef none
  let some (coordinates, atoms) ← (coordinates.mapM (collect entries none) |>.run hit
      |>.run {}).run
    | return false
  let mut algebraic := false
  for value in values do
    let mut p : Poly := {}
    for (exponents, c) in value do
      let mut term := Poly.const c
      for (e, i) in exponents.zipIdx do
        let some x := coordinates[i]? | return false
        for _ in [:e] do
          if term.size * x.size > maxTerms then return false
          term := term.mul x
          unless ← term.small hit do return false
      p := p.add term
      unless ← p.small hit do return false
    let mut groups : Std.HashMap Monomial Poly := {}
    for (m, q) in p.toList do
      let (leaf, rest) := m.partition fun (i, _) => atoms.algebraic[i]!
      groups := groups.insert rest ((groups.getD rest {}).addTerm leaf q)
    for (_, coefficient) in groups.toList do
      if coefficient.isEmpty then continue
      -- A nonzero rational coefficient of a non-algebraic monomial.
      if coefficient.toList.all fun (m, _) => m.isEmpty then return false
      unless (← AlgebraicBounds.value? (← coefficient.toExpr atoms.exprs)) == some 0 do
        return false
      algebraic := true
  return algebraic || formal

/-- Rewrite one difference `d` into its collected normal form `Σ cᵢ · mᵢ`, where
`mᵢ` ranges over monomials in the variable and opaque atoms and `cᵢ` is a closed
algebraic coefficient, with the rational coefficients reduced (`coefficients`).
Returns `d = normal`, or `none` unless some coefficient was reduced. -/
private def normalize (hit : Hit) (entries : Array (Name × Expr)) (x : Option Expr)
    (memo : Memo) (d : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (p, atoms) ← (collect entries x d |>.run hit |>.run {}).run | return none
  let some (collected, final, reduction) ← coefficients memo p atoms | return none
  -- `d = Σ cᵢ · mᵢ` is a ring identity in the atoms.
  let some expansion ← ringEq d collected | return none
  return some (final, ← mkEqTrans expansion reduction)

/-- Complete the square of a difference `d` that is quadratic in the variable
`x` with a nonzero rational leading coefficient: `d = A x² + B x + C` with `B`
and `C` polynomials in the other atoms becomes `A (x + β)² + R` with
`β = B / (2A)` and `R = C - A β²`, collected over the atoms and with the
rational coefficients of `R` reduced (`coefficients`). This uses relations
between coefficients of different monomials, such as `(√2)² = 2` between the
coefficient `-2√2` of `π x` and the coefficient `2` of `π²` in
`x² - 2√2 π x + 2π²`. Returns `d = A (x + β)² + R`, or `none` unless some
coefficient of `R` was reduced. -/
private def square (hit : Hit) (entries : Array (Name × Expr)) (x : Expr) (memo : Memo)
    (d : Expr) (require : Bool := true) (preferred : Option Expr := none) :
    MetaM (Option (Expr × Expr)) := do
  let some (p, atoms) ← (collect entries (some x) d |>.run hit |>.run {}).run | return none
  let some ix := atoms.exprs.findIdx? (· == x) | return none
  let mut leading : Rat := 0
  let mut linear : Poly := {}
  let mut constant : Poly := {}
  for (m, q) in p.toList do
    -- `0` is the exact exponent of a variable absent from the monomial.
    let k := (m.find? (·.1 == ix)).map (·.2) |>.getD 0
    let rest := m.filter (·.1 != ix)
    if k == 2 && rest.isEmpty then leading := leading + q
    else if k == 1 then linear := linear.addTerm rest q
    else if k == 0 then constant := constant.addTerm rest q
    else return none
  if leading == 0 then return none
  let shift := linear.scale (2 * leading)⁻¹
  unless ← shift.small hit do return none
  if shift.size * shift.size > maxTerms then
    hit.note (.terms (shift.size * shift.size))
    return none
  let residue := constant.add ((shift.mul shift).scale (-leading))
  unless ← residue.small hit do return none
  let some (collected, final, reduction) ← coefficients memo residue atoms require
    | return none
  let coefficient ← literal leading
  let mut shiftExpr ← shift.toExpr atoms.exprs
  -- Reuse an equal shift already emitted, so both squares share one coordinate.
  if let some other := preferred then
    try
      if (← ringEq other shiftExpr).isSome then shiftExpr := other
    catch error =>
      if error.isInterrupt || error.isRuntime then throw error
      Core.checkMaxHeartbeats "rcf"
  -- The shift is new syntax; its registered subjects must validate, so a
  -- duplicate or invalid provider never displaces the rest of the rewrite.
  try discard <| Registration.used entries #[shiftExpr]
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    Core.checkMaxHeartbeats "rcf"
    return none
  let squared ← mkAppM ``HPow.hPow
    #[← mkAppM ``HAdd.hAdd #[x, shiftExpr], mkNatLit 2]
  let completed ← if leading == 1 then pure squared
    else mkAppM ``HMul.hMul #[coefficient, squared]
  -- `d = A (x + β)² + (C - A β²)` is a ring identity in the atoms.
  let some expansion ← ringEq d (← mkAppM ``HAdd.hAdd #[completed, collected])
    | return none
  let add ← withLocalDeclD `t (mkConst ``Real) fun t => do
    mkLambdaFVars #[t] (← mkAppM ``HAdd.hAdd #[completed, t])
  let congr ← mkCongrArg add reduction
  let equality ← mkEqTrans expansion congr
  -- A zero residue is dropped.
  unless (← rationalValue? final) == some 0 do
    return some (← mkAppM ``HAdd.hAdd #[completed, final], equality)
  let some dropped ← ringEq (← mkAppM ``HAdd.hAdd #[completed, final]) completed
    | return none
  return some (completed, ← mkEqTrans equality dropped)

/-- Complete the square twice in a difference `d` that is quartic in the
variable `x` with a nonzero rational leading coefficient:
`d = A x⁴ + B₃ x³ + B₂ x² + B₁ x + B₀` becomes `A (x² + a x)² + r` with
`a = B₃ / (2A)` and `r` the quadratic remainder, collected over the atoms with
its rational coefficients reduced; `r` is then completed as a quadratic
(`square`) or kept when constant, and a linear remainder declines. Some
coefficient must reduce in one of the two remainders. In
`(x² - 2√2 π x + 2π²)(x² + 1)` this gives `(x² - √2 π x)² + (x - √2 π)²`. -/
private def quartic (hit : Hit) (entries : Array (Name × Expr)) (x : Expr) (memo : Memo)
    (d : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (p, atoms) ← (collect entries (some x) d |>.run hit |>.run {}).run | return none
  let some ix := atoms.exprs.findIdx? (· == x) | return none
  let mut leading : Rat := 0
  let mut cubic : Poly := {}
  for (m, q) in p.toList do
    -- `0` is the exact exponent of a variable absent from the monomial.
    let k := (m.find? (·.1 == ix)).map (·.2) |>.getD 0
    let rest := m.filter (·.1 != ix)
    if k == 4 && rest.isEmpty then leading := leading + q
    else if k == 3 then cubic := cubic.addTerm rest q
    else if k > 2 then return none
  if leading == 0 then return none
  let shift := cubic.scale (2 * leading)⁻¹
  unless ← shift.small hit do return none
  if (shift.size + 1) * (shift.size + 1) > maxTerms then
    hit.note (.terms ((shift.size + 1) * (shift.size + 1)))
    return none
  -- `q = x² + a x` over the atoms.
  let inner : Poly := Poly.add (({} : Poly).insert [(ix, 2)] 1) (shift.mul (Poly.atom ix))
  let remainder := p.add ((inner.mul inner).scale (-leading))
  unless ← remainder.small hit do return none
  -- The remainder has degree at most two in `x` by construction. `0` is the
  -- exact exponent of a variable absent from a monomial.
  unless remainder.toList.all fun (m, _) => ((m.find? (·.1 == ix)).map (·.2) |>.getD 0) ≤ 2 do
    return none
  let some (collected, reduced, reduction) ← coefficients memo remainder atoms false
    | return none
  let changed := collected != reduced
  let shiftExpr ← shift.toExpr atoms.exprs
  try discard <| Registration.used entries #[shiftExpr]
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    Core.checkMaxHeartbeats "rcf"
    return none
  -- Complete the reduced remainder, or keep it when it is constant in `x`.
  let (rest, restEq) ← match ← square hit entries x memo reduced
      (require := !changed) (preferred := some shiftExpr) with
    | some r => pure r
    | none =>
      unless changed && !reduced.containsFVar x.fvarId! do return none
      pure (reduced, ← mkEqRefl reduced)
  let squared ← mkAppM ``HPow.hPow #[← mkAppM ``HAdd.hAdd
    #[← mkAppM ``HPow.hPow #[x, mkNatLit 2], ← mkAppM ``HMul.hMul #[shiftExpr, x]], mkNatLit 2]
  let completed ← if leading == 1 then pure squared
    else mkAppM ``HMul.hMul #[← literal leading, squared]
  let zero := (← rationalValue? rest) == some 0
  -- `d = A (x² + a x)² + r` is a ring identity in the atoms.
  let some expansion ← ringEq d (← mkAppM ``HAdd.hAdd #[completed, collected])
    | return none
  let add ← withLocalDeclD `t (mkConst ``Real) fun t => do
    mkLambdaFVars #[t] (← mkAppM ``HAdd.hAdd #[completed, t])
  let equality ← mkEqTrans expansion
    (← mkEqTrans (← mkCongrArg add reduction) (← mkCongrArg add restEq))
  unless zero do return some (← mkAppM ``HAdd.hAdd #[completed, rest], equality)
  let some dropped ← ringEq (← mkAppM ``HAdd.hAdd #[completed, rest]) completed
    | return none
  return some (completed, ← mkEqTrans equality dropped)

/-- The comparison lemma and arguments for a real comparison, if any. -/
private def comparison? (e : Expr) : MetaM (Option (Name × Expr × Expr)) := do
  let (op, args) := e.getAppFnArgs
  let rule? := match op, args.size with
    | ``LE.le, 4 => some ``le_eq
    | ``LT.lt, 4 => some ``lt_eq
    | ``GE.ge, 4 => some ``ge_eq
    | ``GT.gt, 4 => some ``gt_eq
    | ``Eq, 3 => some ``eq_eq
    | ``Ne, 3 => some ``ne_eq
    | _, _ => none
  let some rule := rule? | return none
  unless (← whnfR args[0]!).isConstOf ``Real do return none
  return some (rule, args[args.size - 2]!, args[args.size - 1]!)

/-- Rewrite every comparison of the body whose difference `rewrite` reduces.
Returns `body = reduced`. -/
private def body (rewrite : Expr → MetaM (Option (Expr × Expr)))
    (b : Expr) : MetaM (Option (Expr × Expr)) := do
  let key ← mkFreshUserName `rcfComparison
  let holes ← IO.mkRef (#[] : Array (Expr × Expr × Expr))
  let marked ← Meta.transform b (pre := fun e => do
    if e.hasLooseBVars then return .continue
    let some (rule, lhs, rhs) ← comparison? e | return .continue
    let difference ← mkAppM ``HSub.hSub #[lhs, rhs]
    let some (normal, proof) ← rewrite difference | return .done e
    let step ← mkAppM rule #[lhs, rhs]
    let rel := (← inferType step).appArg!
    let relFn := rel.appFn!.appFn!
    let zero := rel.appArg!
    let reduced := mkApp2 relFn normal zero
    let congr ← mkCongrArg (.lam `t (mkConst ``Real) (mkApp2 relFn (.bvar 0) zero) .default)
      proof
    let equality ← mkEqTrans step congr
    let i := (← holes.get).size
    holes.modify (·.push (e, reduced, equality))
    return .done (mark key i e))
  let holes ← holes.get
  if holes.isEmpty then return none
  congruence key marked b holes

/-- Rewrite one difference `d`: its normal form, or with `complete` its completed
square or quartic. A bound that declined an attempt is noted in `hit` only when no
attempt rewrote `d`. -/
private def comparison (hit : Hit) (entries : Array (Name × Expr)) (x : Expr) (memo : Memo)
    (complete : Bool) (d : Expr) : MetaM (Option (Expr × Expr)) := do
  unless ← fitsTree d do return none
  let attempt : Hit ← IO.mkRef none
  let result ← if !complete then normalize attempt entries (some x) memo d
    else match ← square attempt entries x memo d with
      | some r => pure (some r)
      | none => quartic attempt entries x memo d
  if result.isNone then
    if let some l ← attempt.get then hit.note l
  return result

/-- The reduced target and the map from its proofs back to proofs of `target`,
or `none` when no comparison has an algebraic coefficient with a rational value.
With `complete`, each comparison that `square` accepts (quadratic in the
variable with a nonzero rational leading coefficient, within the collection
bounds, and with a reduced residue coefficient) is rewritten to its completed
square instead. The rewrite can remove a divisor, so the caller
declines targets with original divisors other than rational literals. -/
private def reduceWith (hit : Hit) (entries : Array (Name × Expr)) (target : Expr)
    (complete : Bool) : MetaM (Option (Expr × (Expr → MetaM Expr))) := do
  let memo ← IO.mkRef {}
  let back (equality : Expr) (proof : Expr) : MetaM Expr :=
    mkAppM ``Eq.mpr #[equality, proof]
  match target with
  | .forallE n t b bi =>
    unless (← whnfR t).isConstOf ``Real do return none
    withLocalDecl n bi t fun x => do
      let rewrite := comparison hit entries x memo complete
      let some (reduced, equality) ← body rewrite (b.instantiate1 x) | return none
      let pointwise ← mkLambdaFVars #[x] equality
      let functions ← mkAppM ``funext #[pointwise]
      let quantified ← mkCongrArg (.lam `P (← mkArrow t (mkSort 0))
        (.forallE n t (mkApp (.bvar 1) (.bvar 0)) bi) .default) functions
      let reducedTarget := Expr.forallE n t (← mkLambdaFVars #[x] reduced).bindingBody! bi
      return some (reducedTarget, back quantified)
  | _ =>
    let_expr Exists t p := target | return none
    unless (← whnfR t).isConstOf ``Real do return none
    let .lam n _ b bi := p | return none
    withLocalDecl n bi t fun x => do
      let rewrite := comparison hit entries x memo complete
      let some (reduced, equality) ← body rewrite (b.instantiate1 x) | return none
      let pointwise ← mkLambdaFVars #[x] equality
      let functions ← mkAppM ``funext #[pointwise]
      let reducedFn ← mkLambdaFVars #[x] reduced
      let quantified ← mkCongrArg (mkConst ``Exists [Level.one] |>.app t) functions
      return some (mkApp2 (mkConst ``Exists [Level.one]) t reducedFn, back quantified)

/-- `reduceWith` without a record of the declining bound: the reduced target and the
map from its proofs back to proofs of `target`, or `none`. -/
def reduce? (entries : Array (Name × Expr)) (target : Expr) (complete : Bool := false) :
    MetaM (Option (Expr × (Expr → MetaM Expr))) := do
  reduceWith (← IO.mkRef none) entries target complete

/-- `reduce?` with the first collection bound (`maxTerms`, `maxExponent`, `maxBits`)
that declined a comparison, so a caller reporting the original failure can name it. A
comparison declined by a bound is kept unchanged, as in `reduce?`. -/
def reduceLimit? (entries : Array (Name × Expr)) (target : Expr) (complete : Bool := false) :
    MetaM (Option (Expr × (Expr → MetaM Expr)) × Option Limit) := do
  let hit ← IO.mkRef none
  let result ← reduceWith hit entries target complete
  return (result, ← hit.get)

end Hex.RCF.RealCoefficients.Relations
