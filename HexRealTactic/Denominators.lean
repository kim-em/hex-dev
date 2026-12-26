/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic.Purify

/-!
# Clearing denominators

The polynomial methods refuse division by an expression that mentions a variable. When the
sign of each such divisor is known from the context, a comparison of rational functions is
equivalent to a polynomial comparison: `l ≤ r` with `l * dl = nl`, `r * dr = nr`, `0 < dl` and
`0 < dr` holds exactly when `nl * dr ≤ nr * dl`. An equation or disequation needs only
`dl ≠ 0` and `dr ≠ 0`.

Each side `e` is read into a numerator `n` and a denominator `d`, products of subterms of `e`,
with a proof of `e * d = n` assembled from the lemmas below, one per operation, and a proof of
the sign of `d` from the sign of each divisor. Nothing is normalized: the methods' reifiers
expand the products. The step is an equivalence, so a false verdict on the cleared goal is one
about the goal, under the hypotheses that gave the signs.
-/

public section

namespace Hex.RealTactic.Denominators

/-! ## Reading a side -/

/-- A term without a divisor to clear has denominator `1`. -/
theorem leaf (e : ℝ) : e * 1 = e := mul_one e

/-- A sum: the product of the denominators, numerators cross-multiplied. -/
theorem add (a b da db na nb : ℝ) (ha : a * da = na) (hb : b * db = nb) :
    (a + b) * (da * db) = na * db + nb * da := by
  rw [← ha, ← hb]; ring

/-- A difference: the product of the denominators, numerators cross-multiplied. -/
theorem sub (a b da db na nb : ℝ) (ha : a * da = na) (hb : b * db = nb) :
    (a - b) * (da * db) = na * db - nb * da := by
  rw [← ha, ← hb]; ring

/-- A sum of two terms with the same denominator keeps it. -/
theorem addSame (a b d na nb : ℝ) (ha : a * d = na) (hb : b * d = nb) :
    (a + b) * d = na + nb := by
  rw [← ha, ← hb]; ring

/-- A difference of two terms with the same denominator keeps it. -/
theorem subSame (a b d na nb : ℝ) (ha : a * d = na) (hb : b * d = nb) :
    (a - b) * d = na - nb := by
  rw [← ha, ← hb]; ring

/-- A product: the products of the numerators and of the denominators. -/
theorem mul (a b da db na nb : ℝ) (ha : a * da = na) (hb : b * db = nb) :
    (a * b) * (da * db) = na * nb := by
  rw [← ha, ← hb]; ring

/-- A negation keeps the denominator. -/
theorem neg (a da na : ℝ) (ha : a * da = na) : (-a) * da = -na := by
  rw [← ha]; ring

/-- A power: the powers of the numerator and of the denominator. -/
theorem pow (a da na : ℝ) (k : ℕ) (ha : a * da = na) : a ^ k * da ^ k = na ^ k := by
  rw [← ha, mul_pow]

/-- A quotient: the denominator of `a`, times the numerator of the divisor. -/
theorem div (a b da db na nb : ℝ) (ha : a * da = na) (hb : b * db = nb) (h : b ≠ 0) :
    a / b * (da * nb) = na * db := by
  rw [← ha, ← hb]
  calc a / b * (da * (b * db)) = a / b * b * (da * db) := by ring
    _ = a * da * db := by rw [div_mul_cancel₀ a h]; ring

/-- A quotient by a term without a variable keeps it as a divisor of the numerator. -/
theorem divConst (a b da na : ℝ) (ha : a * da = na) : a / b * da = na / b := by
  rw [← ha]; ring

/-- An inverse: its denominator is the numerator of its argument. -/
theorem inv (b db nb : ℝ) (hb : b * db = nb) (h : b ≠ 0) : b⁻¹ * nb = db := by
  rw [← hb, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

/-! ## Signs of denominators -/

/-- The denominator `1` is positive. -/
theorem one_pos : (0 : ℝ) < 1 := zero_lt_one

/-- The denominator `1` is nonzero. -/
theorem one_ne : (1 : ℝ) ≠ 0 := one_ne_zero

/-- A product of positive denominators is positive. -/
theorem mul_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := _root_.mul_pos ha hb

/-- A product of nonzero denominators is nonzero. -/
theorem mul_ne (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := mul_ne_zero ha hb

/-- A power of a positive denominator is positive. -/
theorem pow_pos (a : ℝ) (k : ℕ) (ha : 0 < a) : 0 < a ^ k := _root_.pow_pos ha k

/-- A power of a nonzero denominator is nonzero. -/
theorem pow_ne (a : ℝ) (k : ℕ) (ha : a ≠ 0) : a ^ k ≠ 0 := pow_ne_zero k ha

/-- A positive denominator is nonzero. -/
theorem ne_of_pos (a : ℝ) (ha : 0 < a) : a ≠ 0 := ha.ne'

/-- The numerator of a positive divisor with a positive denominator is positive. -/
theorem num_pos (b db nb : ℝ) (hb : b * db = nb) (h : 0 < b) (hd : 0 < db) : 0 < nb :=
  hb ▸ _root_.mul_pos h hd

/-- The numerator of a nonzero divisor with a nonzero denominator is nonzero. -/
theorem num_ne (b db nb : ℝ) (hb : b * db = nb) (h : b ≠ 0) (hd : db ≠ 0) : nb ≠ 0 :=
  hb ▸ mul_ne_zero h hd

/-! ## Comparisons -/

/-- `≤` cleared, for positive denominators. -/
theorem le (l r dl dr nl nr : ℝ) (hl : l * dl = nl) (hr : r * dr = nr) (h₁ : 0 < dl)
    (h₂ : 0 < dr) : l ≤ r ↔ nl * dr ≤ nr * dl := by
  rw [eq_div_of_mul_eq h₁.ne' hl, eq_div_of_mul_eq h₂.ne' hr]
  exact div_le_div_iff₀ h₁ h₂

/-- `<` cleared, for positive denominators. -/
theorem lt (l r dl dr nl nr : ℝ) (hl : l * dl = nl) (hr : r * dr = nr) (h₁ : 0 < dl)
    (h₂ : 0 < dr) : l < r ↔ nl * dr < nr * dl := by
  rw [eq_div_of_mul_eq h₁.ne' hl, eq_div_of_mul_eq h₂.ne' hr]
  exact div_lt_div_iff₀ h₁ h₂

/-- `≥` cleared, for positive denominators. -/
theorem ge (l r dl dr nl nr : ℝ) (hl : l * dl = nl) (hr : r * dr = nr) (h₁ : 0 < dl)
    (h₂ : 0 < dr) : l ≥ r ↔ nr * dl ≤ nl * dr :=
  le r l dr dl nr nl hr hl h₂ h₁

/-- `>` cleared, for positive denominators. -/
theorem gt (l r dl dr nl nr : ℝ) (hl : l * dl = nl) (hr : r * dr = nr) (h₁ : 0 < dl)
    (h₂ : 0 < dr) : l > r ↔ nr * dl < nl * dr :=
  lt r l dr dl nr nl hr hl h₂ h₁

/-- `=` cleared, for nonzero denominators. -/
theorem eq (l r dl dr nl nr : ℝ) (hl : l * dl = nl) (hr : r * dr = nr) (h₁ : dl ≠ 0)
    (h₂ : dr ≠ 0) : l = r ↔ nl * dr = nr * dl := by
  rw [eq_div_of_mul_eq h₁ hl, eq_div_of_mul_eq h₂ hr]
  exact div_eq_div_iff h₁ h₂

/-- `≠` cleared, for nonzero denominators. -/
theorem ne (l r dl dr nl nr : ℝ) (hl : l * dl = nl) (hr : r * dr = nr) (h₁ : dl ≠ 0)
    (h₂ : dr ≠ 0) : l ≠ r ↔ nl * dr ≠ nr * dl :=
  not_congr (eq l r dl dr nl nr hl hr h₁ h₂)

end Hex.RealTactic.Denominators

end

public meta section

namespace Hex.RealTactic.Denominators

open Lean Meta Elab Tactic Qq

/-- The most divisor occurrences cleared in one comparison. -/
def maxDivisors : Nat := 8

/-- The highest estimated degree of a cleared comparison. -/
def maxDegree : Nat := 12

/-- The divisor of a real quotient or inverse at the head of the application `e`, if any. -/
def divisor? (e : Expr) : Option Expr :=
  match Purify.head? e with
  | some (``HDiv.hDiv, #[ty, _, _, _, _, b]) => if ty.isConstOf ``Real then some b else none
  | some (``Inv.inv, #[ty, _, b]) => if ty.isConstOf ``Real then some b else none
  | _ => none

/-- Whether `e` has a real quotient or inverse whose divisor mentions a variable: a local or a
variable bound in `e`'s context. Each subterm in memory is visited once (`Expr.find?`), and only
applications are read. -/
def hasDivisor (e : Expr) : Bool :=
  (e.find? fun x => x.isApp && match divisor? x with
    | some b => b.hasFVar || b.hasLooseBVars
    | none => false).isSome

/-- Which sign each denominator needs: `0 < d` for an order comparison, `d ≠ 0` for an
equation. -/
inductive Sign where
  | pos
  | ne
  deriving BEq

/-- A side read: `e * den = num` by `proof`, the sign of `den` by `sign`, the estimated degrees
of the numerator and the denominator, and the number of divisor occurrences. -/
structure Frac where
  /-- The numerator. -/
  num : Expr
  /-- The denominator. -/
  den : Expr
  /-- A proof of `e * den = num`. -/
  proof : Expr
  /-- A proof of the sign of `den`. -/
  sign : Expr
  /-- The estimated degree of the numerator. -/
  numDeg : Nat
  /-- The estimated degree of the denominator. -/
  denDeg : Nat
  /-- The number of divisor occurrences read. -/
  count : Nat

/-- What a reading remembers: the context's facts, the sign proof of each divisor, and the
divisors in the order met. -/
structure State where
  /-- The sign facts of the context. -/
  facts : Purify.Facts
  /-- The sign proof of each divisor, keyed by the divisor and whether `0 <` is needed. -/
  signs : Std.HashMap (Expr × Bool) Expr := {}
  /-- The divisors, in the order met. -/
  divisors : Array Expr := #[]
  /-- The estimated degree of each term already read, by pointer. -/
  degrees : Std.HashMap Sym.ExprPtr Nat := {}

/-- A reading of the sides of comparisons. -/
abbrev ReadM := StateRefT State TacticM

/-- The degree of a polynomial term as its expression tree states it: a term without a local
has degree `0`, and a term that is not an operation of the grammar, degree `1`. Each subterm in
memory is read once. -/
partial def degree (e : Expr) : ReadM Nat := do
  if let some d := (← get).degrees[(⟨e⟩ : Sym.ExprPtr)]? then return d
  Core.checkSystem "rcf denominators"
  let e' := e.consumeMData
  let d ← if !e'.hasFVar then pure 0 else
    match Purify.head? e' with
    | some (``HAdd.hAdd, #[_, _, _, _, a, b]) | some (``HSub.hSub, #[_, _, _, _, a, b]) =>
        return max (← degree a) (← degree b)
    | some (``HMul.hMul, #[_, _, _, _, a, b]) => return (← degree a) + (← degree b)
    | some (``Neg.neg, #[_, _, a]) => degree a
    | some (``HPow.hPow, #[_, _, _, _, a, k]) =>
        -- The exponent as the reifiers read it (`getNatValue?`).
        match ← getNatValue? k with
        | some n => return n * (← degree a)
        | none => pure 1
    | some (``HDiv.hDiv, #[_, _, _, _, a, _]) => degree a
    | _ => pure 1
  modify fun st => { st with degrees := st.degrees.insert ⟨e⟩ d }
  return d

/-- Decline the clearing with `why`. -/
def decline {α : Type} (why : MessageData) : ReadM α :=
  throwError m!"denominators: {why}"

/-- The sign of the divisor `b` that `s` needs, from the context (`Purify.pos`,
`Purify.nonzero`). -/
def divisorSign (b : Expr) (s : Sign) : ReadM Expr := do
  let key := (b, s == .pos)
  if let some p := (← get).signs[key]? then return p
  let facts := (← get).facts
  let p? ← match s with
    | .pos => Purify.pos facts b
    | .ne => Purify.nonzero facts b
  let some p := p? | decline m!"no sign of the divisor {b} is known \
    ({if s == .pos then "0 < d" else "d ≠ 0"} is needed)"
  let st ← get
  let divisors := if st.divisors.contains b then st.divisors else st.divisors.push b
  set { st with signs := st.signs.insert key p, divisors }
  return p

/-- `d ≠ 0` from the sign proof `h` of `d`. -/
def nonzeroOf (d h : Expr) : Sign → Expr
  | .pos => mkApp2 (mkConst ``ne_of_pos) d h
  | .ne => h

/-- The sign of the product `a * b` from those of `a` and `b`. -/
def mulSign (s : Sign) (a b ha hb : Expr) : Expr :=
  mkApp4 (mkConst (if s == .pos then ``mul_pos else ``mul_ne)) a b ha hb

/-- Read the real term `e` (`Frac`). A term without a divisor to clear is a leaf. -/
partial def read (s : Sign) (e : Expr) : ReadM Frac := do
  Core.checkSystem "rcf denominators"
  let one := q((1 : ℝ))
  let oneSign := mkConst (if s == .pos then ``one_pos else ``one_ne)
  if !hasDivisor e then
    return { num := e, den := one, proof := mkApp (mkConst ``leaf) e, sign := oneSign,
             numDeg := ← degree e, denDeg := 0, count := 0 }
  let e' := e.consumeMData
  unless ← Purify.standard e' do
    decline m!"{e} is not a standard operation on ℝ"
  let (op, args) := Purify.headArgs e'
  match op with
  | some ``HAdd.hAdd | some ``HSub.hSub =>
      let add := op == some ``HAdd.hAdd
      let a ← read s args[4]!
      let b ← read s args[5]!
      if a.den == b.den then
        let thm := if add then ``addSame else ``subSame
        let (an, bn) : Q(ℝ) × Q(ℝ) := (a.num, b.num)
        let num := if add then q($an + $bn) else q($an - $bn)
        return { num, den := a.den,
                 proof := mkAppN (mkConst thm) #[args[4]!, args[5]!, a.den, a.num, b.num,
                   a.proof, b.proof]
                 sign := a.sign, numDeg := max a.numDeg b.numDeg, denDeg := a.denDeg,
                 count := a.count + b.count }
      let (an, ad, bn, bd) : Q(ℝ) × Q(ℝ) × Q(ℝ) × Q(ℝ) := (a.num, a.den, b.num, b.den)
      let num := if add then q($an * $bd + $bn * $ad) else q($an * $bd - $bn * $ad)
      return { num, den := q($ad * $bd),
               proof := mkAppN (mkConst (if add then ``Denominators.add else ``Denominators.sub))
                 #[args[4]!, args[5]!, ad, bd, an, bn, a.proof, b.proof]
               sign := mulSign s ad bd a.sign b.sign
               numDeg := max (a.numDeg + b.denDeg) (b.numDeg + a.denDeg)
               denDeg := a.denDeg + b.denDeg, count := a.count + b.count }
  | some ``HMul.hMul =>
      let a ← read s args[4]!
      let b ← read s args[5]!
      let (an, ad, bn, bd) : Q(ℝ) × Q(ℝ) × Q(ℝ) × Q(ℝ) := (a.num, a.den, b.num, b.den)
      return { num := q($an * $bn), den := q($ad * $bd),
               proof := mkAppN (mkConst ``Denominators.mul)
                 #[args[4]!, args[5]!, ad, bd, an, bn, a.proof, b.proof]
               sign := mulSign s ad bd a.sign b.sign, numDeg := a.numDeg + b.numDeg
               denDeg := a.denDeg + b.denDeg, count := a.count + b.count }
  | some ``Neg.neg =>
      let a ← read s args[2]!
      let an : Q(ℝ) := a.num
      return { a with num := q(-$an),
                      proof := mkAppN (mkConst ``Denominators.neg) #[args[2]!, a.den, an, a.proof] }
  | some ``HPow.hPow =>
      unless args[1]!.isConstOf ``Nat do decline m!"{e} has an exponent that is not natural"
      let some k ← Purify.natValue? args[5]! | decline m!"{e} has an exponent that is not a literal"
      let a ← read s args[4]!
      let kQ : Q(ℕ) := toExpr k
      let (an, ad) : Q(ℝ) × Q(ℝ) := (a.num, a.den)
      return { num := q($an ^ $kQ), den := q($ad ^ $kQ),
               proof := mkAppN (mkConst ``Denominators.pow) #[args[4]!, ad, an, kQ, a.proof]
               sign := mkApp3 (mkConst (if s == .pos then ``pow_pos else ``pow_ne)) ad kQ a.sign
               numDeg := k * a.numDeg, denDeg := k * a.denDeg, count := a.count }
  | some ``HDiv.hDiv =>
      let a ← read s args[4]!
      if !args[5]!.hasFVar && !args[5]!.hasLooseBVars then
        -- A divisor without a variable stays: the reifiers read a quotient by a constant.
        let (an, bt) : Q(ℝ) × Q(ℝ) := (a.num, args[5]!)
        return { a with num := q($an / $bt),
                        proof := mkAppN (mkConst ``divConst) #[args[4]!, bt, a.den, an, a.proof] }
      let (bt, b) ← divisorOf args[5]!
      let (an, ad, bn, bd) : Q(ℝ) × Q(ℝ) × Q(ℝ) × Q(ℝ) := (a.num, a.den, b.num, b.den)
      return { num := q($an * $bd), den := q($ad * $bn),
               proof := mkAppN (mkConst ``Denominators.div)
                 #[args[4]!, bt, ad, bd, an, bn, a.proof, b.proof, ← nonzeroOf' bt]
               sign := mulSign s ad bn a.sign (← numSign bt b)
               numDeg := a.numDeg + b.denDeg, denDeg := a.denDeg + b.numDeg
               count := a.count + b.count + 1 }
  | some ``Inv.inv =>
      let (bt, b) ← divisorOf args[2]!
      return { num := b.den, den := b.num,
               proof := mkAppN (mkConst ``Denominators.inv)
                 #[bt, b.den, b.num, b.proof, ← nonzeroOf' bt]
               sign := ← numSign bt b, numDeg := b.denDeg, denDeg := b.numDeg
               count := b.count + 1 }
  | _ => decline m!"{e} is not read"
where
  /-- A divisor and its reading, which must mention no variable bound in the goal. -/
  divisorOf (b : Expr) : ReadM (Expr × Frac) := do
    if b.hasLooseBVars then decline m!"a divisor mentions a variable bound inside the goal"
    return (b, ← read s b)
  /-- `b ≠ 0` for the divisor `b`, from its sign. -/
  nonzeroOf' (b : Expr) : ReadM Expr := do
    return nonzeroOf b (← divisorSign b s) s
  /-- The sign of the numerator `nb` of the divisor `b`: `b * db = nb` with `b` and `db` of
  the needed sign. -/
  numSign (b : Expr) (f : Frac) : ReadM Expr := do
    let hb ← divisorSign b s
    return mkAppN (mkConst (if s == .pos then ``num_pos else ``num_ne))
      #[b, f.den, f.num, f.proof, hb, f.sign]

/-- The comparison lemmas by head, with the sign they need. -/
def comparisons : List (Name × Name × Sign) :=
  [(``LE.le, ``le, .pos), (``LT.lt, ``lt, .pos), (``GE.ge, ``ge, .pos), (``GT.gt, ``gt, .pos),
    (``Eq, ``eq, .ne), (``Ne, ``ne, .ne)]

/-- The cleared comparison `p'` and a proof of `p ↔ p'`, or `none` when `p` has no divisor to
clear. -/
def comparison (p : Expr) : ReadM (Option (Expr × Expr)) := do
  let some (h, args) := Purify.head? p.consumeMData | return none
  let some (_, thm, s) := comparisons.find? (·.1 == h) | return none
  let (l, r) ← match h, args with
    | ``Eq, #[ty, l, r] | ``Ne, #[ty, l, r] =>
        if ty.isConstOf ``Real then pure (l, r) else return none
    | _, #[ty, _, l, r] => if ty.isConstOf ``Real then pure (l, r) else return none
    | _, _ => return none
  unless hasDivisor l || hasDivisor r do return none
  -- The order of `ℝ`, under the standard instance, as the lemmas state it.
  let order := match h with
    | ``LE.le | ``GE.ge => some ``LE.le
    | ``LT.lt | ``GT.gt => some ``LT.lt
    | _ => none
  if let some o := order then
    unless ← Purify.standardArgs o args do decline m!"{p} is not the standard order on ℝ"
  let a ← read s l
  let b ← read s r
  if a.count + b.count > maxDivisors then
    decline m!"{a.count + b.count} divisor occurrences, more than {maxDivisors}"
  let deg := max (a.numDeg + b.denDeg) (b.numDeg + a.denDeg)
  if deg > maxDegree then
    decline m!"the cleared comparison has estimated degree {deg}, more than {maxDegree}"
  let iff := mkAppN (mkConst thm)
    #[l, r, a.den, b.den, a.num, b.num, a.proof, b.proof, a.sign, b.sign]
  let ty ← inferType iff
  let some (_, rhs) := ty.iff? | decline m!"internal error: {thm} is not an equivalence"
  return some (rhs, iff)

/-- The proposition `p` with its comparisons outside binders cleared, and a proof of
`p ↔ p'`, or `none` when nothing was cleared. A divisor left under a binder or in a
proposition that is not read declines. -/
partial def prop (p : Expr) : ReadM (Option (Expr × Expr)) := do
  Core.checkSystem "rcf denominators"
  if !hasDivisor p then return none
  if let some r ← comparison p then return some r
  let two (a b : Expr) (k : Expr → Expr → Expr) (congr : Name) :
      ReadM (Option (Expr × Expr)) := do
    let ra ← prop a
    let rb ← prop b
    if ra.isNone && rb.isNone then return none
    let (a', ha) ← match ra with
      | some r => pure r
      | none => pure (a, ← mkAppM ``Iff.refl #[a])
    let (b', hb) ← match rb with
      | some r => pure r
      | none => pure (b, ← mkAppM ``Iff.refl #[b])
    return some (k a' b', ← mkAppM congr #[ha, hb])
  match (Purify.head? p.consumeMData).getD (.anonymous, #[]) with
  | (``And, #[a, b]) => two a b mkAnd ``and_congr
  | (``Or, #[a, b]) => two a b mkOr ``or_congr
  | (``Iff, #[a, b]) => two a b mkIff ``iff_congr
  | (``Not, #[a]) =>
      let some (a', h) ← prop a | return none
      return some (mkNot a', ← mkAppM ``not_congr #[h])
  | _ =>
      if let .forallE _ a b _ := p.consumeMData then
        if !b.hasLooseBVars then
          if (← isProp a) && (← isProp b) then return ← two a b mkForall' ``imp_congr
      decline m!"a divisor to clear is under a binder or in a proposition that is not read"
where
  mkForall' (a b : Expr) : Expr := .forallE `_ a b .default

/-- A goal with denominators cleared: the goal, and the divisors cleared, in the order met, as
the report shows them. -/
structure Result where
  /-- The cleared goal. -/
  goal : MVarId
  /-- The divisors cleared, as the report shows them. -/
  divisors : Array String

/-- Clear the denominators of the target of `goal`, outside binders after its leading
quantifiers and antecedents, whose divisors have the needed sign by the context or those
antecedents. Returns the cleared goal, with the leading binders restored, whose proof proves
`goal`; `none` when nothing is to clear. Throws `denominators: <why>` when a divisor cannot be
cleared, the goal has a `let`, or a division by a variable is left. -/
def clear (goal : MVarId) : TacticM (Option Result) := do
  let target ← instantiateMVars (← goal.getType)
  if !hasDivisor target then return none
  -- The methods read a `let` and a local definition unfolded, which the degree estimate and
  -- the checks below do not.
  if (target.find? (·.isLet)).isSome then
    throwError "denominators: the goal has a `let`"
  let lctx ← getLCtx
  if (target.find? fun e => e.isFVar && ((lctx.find? e.fvarId!).map (·.isLet)).getD false).isSome then
    throwError "denominators: the goal mentions a local definition"
  -- The binders keep their names, which the report and the trace show.
  let (fvars, g) ← goal.introNP (getIntrosSize target)
  g.withContext do
    let p ← instantiateMVars (← g.getType)
    let (some (p', h), st) ← (prop p).run { facts := ← Purify.facts }
      | throwError "denominators: there is no divisor to clear outside the leading binders"
    let g' ← mkFreshExprSyntheticOpaqueMVar p' (← g.getTag)
    let proof := mkApp3 (mkConst ``Iff.mpr) p p' h |>.app g'
    -- The lemmas state the operations with the standard instances; the goal may reach them by
    -- unfolding.
    unless ← isDefEq (← inferType h) (mkIff p p') do
      throwError "denominators: internal error: the equivalence states another goal"
    try check proof catch _ =>
      throwError "denominators: internal error: the equivalence does not type-check"
    g.assign proof
    let shown ← st.divisors.mapM fun d => return toString (← ppExpr d)
    let (_, g'') ← g'.mvarId!.revert fvars (preserveOrder := true)
    -- No division by a variable is left, antecedents included; the caller checks the rest of
    -- the polynomial grammar with the shape scan.
    if hasDivisor (← instantiateMVars (← g''.getType)) then
      throwError "denominators: the cleared goal still divides by a variable"
    return some { goal := g'', divisors := shown }

end Hex.RealTactic.Denominators
