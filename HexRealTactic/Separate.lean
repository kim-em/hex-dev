/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexBasic.Float
public import HexRealTactic.Purify

/-!
# Separating closed comparisons by a rational

The univariate method reads each maximal closed subterm of a goal as one real algebraic or
registered coordinate. A closed comparison `a < b` with two such coordinates is decided in a
common field of both, whose degree is the product of theirs: `√2 + √3 < √10` needs degree 8.
The same comparison follows from `a < q` and `q < b` for a rational `q` between the two values,
each of which has a single coordinate.

`prove?` estimates both sides in floating point, picks the decimal with fewest digits in the
middle half of the gap, and asks the univariate method for the two halves. The estimate only
chooses `q`; the halves are proved by the method's own certificates. If either half fails, the
caller proceeds with the comparison itself, so nothing is declined. `refute?` does the same for the
reversed comparison, to report a false closed goal that the comparison itself left undecided.
-/

public meta section

namespace Hex.RealTactic.Separate

open Lean Meta

/-- Estimates of the closed real terms read so far, and the values of the closed scalars. -/
abbrev ApproxM := StateRefT (Std.HashMap Sym.ExprPtr (Option Float) × Purify.Seen) MetaM

/-- The value of the closed scalar `e`, by `Purify.closedValue?`, sharing its memo. -/
def scalar (e : Expr) : ApproxM (Option ℚ) := do
  let seen ← modifyGet fun (m, s) => (s, (m, {}))
  let (v, seen) ← (Purify.closedValue? e).run seen
  modify fun (m, _) => (m, seen)
  return v

mutual
/-- A finite floating-point estimate of a closed real term, if every operation in it has one.
A divisor near zero gives none, since rounding may have hidden which side of Lean's `x / 0 = 0`
the exact value is on. Each subterm in memory is estimated once, a metadata wrapper included, so
a term built with sharing is read with one visit per subterm in memory. A chain of wrappers is
read by a loop down to a cached term or to the term it wraps. -/
partial def approx (e : Expr) : ApproxM (Option Float) := do
  if let some v := (← get).1[(⟨e⟩ : Sym.ExprPtr)]? then return v
  Core.checkSystem "rcf separation"
  let mut chain := #[]
  let mut b := e
  let mut cached := none
  repeat
    if let some v := (← get).1[(⟨b⟩ : Sym.ExprPtr)]? then
      cached := some v
      break
    chain := chain.push b
    let .mdata _ c := b | break
    b := c
  let v ← match cached with
    | some v => pure v
    | none => estimate b
  modify fun (m, s) => (chain.foldl (fun m x => m.insert ⟨x⟩ v) m, s)
  return v

/-- The estimate of `e` from the estimates of its operands, as `approx` describes. -/
partial def estimate (e : Expr) : ApproxM (Option Float) := do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return none
  let (op, args) := Purify.headArgs e
  -- An operation under another instance has no estimate.
  if let some h := op then
    if Purify.references.contains h then
      unless ← Purify.standard e do return none
  let real (i : Nat) : MetaM Bool :=
    if h : i < args.size then Purify.isRealTy args[i] else pure false
  let finite (x : Option Float) : Option Float := x.filter Float.isFinite
  let two (f : Float → Float → Option Float) : ApproxM (Option Float) := do
    let some a ← approx args[args.size - 2]! | return none
    let some b ← approx args[args.size - 1]! | return none
    return finite (f a b)
  let one (f : Float → Option Float) : ApproxM (Option Float) := do
    let some a ← approx args.back! | return none
    return finite (f a)
  let recip (b : Float) : Option Float := if b.abs < 1.0e-9 then none else some (1 / b)
  match op, args.size with
  | some ``HAdd.hAdd, 6 => if ← real 0 then return ← two fun a b => some (a + b)
  | some ``HSub.hSub, 6 => if ← real 0 then return ← two fun a b => some (a - b)
  | some ``HMul.hMul, 6 => if ← real 0 then return ← two fun a b => some (a * b)
  | some ``HDiv.hDiv, 6 => if ← real 0 then return ← two fun a b => (a * ·) <$> recip b
  | some ``Neg.neg, 3 => if ← real 0 then return ← one fun a => some (-a)
  | some ``Inv.inv, 3 => if ← real 0 then return ← one recip
  | some ``abs, 4 => if ← real 0 then return ← one fun a => some a.abs
  | some ``Max.max, 4 => if ← real 0 then return ← two fun a b => some (max a b)
  | some ``Min.min, 4 => if ← real 0 then return ← two fun a b => some (min a b)
  | some ``Real.sqrt, 1 => return ← one fun a => if a < 0 then some 0 else some a.sqrt
  | some ``Real.exp, 1 => return ← one fun a => some a.exp
  | some ``Real.pi, 0 => return some 3.141592653589793
  | some ``HPow.hPow, 6 =>
      if ← real 0 then
        let some x ← approx args[4]! | return none
        if ← Purify.isNatTy args[1]! then
          let some n ← Purify.natValue? args[5]! | return none
          return finite (some (x ^ Float.ofLargeNat n))
        if ← real 1 then
          -- Lean's real power of a base that is not positive is not the floating-point one.
          if x < 1.0e-9 then return none
          let some y ← approx args[5]! | return none
          return finite (some (x ^ y))
  | some ``Real.rpow, 2 =>
      let some x ← approx args[0]! | return none
      if x < 1.0e-9 then return none
      let some y ← approx args[1]! | return none
      return finite (some (x ^ y))
  | _, _ => pure ()
  let some v ← scalar e | return none
  let num := Float.ofLargeInt v.num
  let den := Float.ofLargeNat v.den
  if !num.isFinite || !den.isFinite then return none
  return finite (some (num / den))
end

/-- The decimal with fewest digits in `[lo, hi]`, as far as rounding of the scaled endpoints
allows, while its numerator is an exact float. -/
def decimal (lo hi : Float) : Option ℚ := Id.run do
  if lo ≤ 0 && 0 ≤ hi then return some 0
  for k in [0:19] do
    let s := (10 : Float) ^ k.toFloat
    let m := (lo * s).ceil
    if m.abs ≥ 9.0e15 then return none
    if m ≤ hi * s then return some (mkRat m.toInt64.toInt (10 ^ k))
  return none

/-- A rational strictly between estimates `a < b`, in the middle half of the gap. The estimates
carry no error bound; a gap below `10⁻⁹` relative to the values is taken as too small to
trust. -/
def between (a b : Float) : Option ℚ :=
  let gap := b - a
  if gap ≤ 1.0e-9 * (1 + a.abs + b.abs) then none
  else decimal (a + gap / 4) (b - gap / 4)

/-- The real literal `q`, built from the standard operations (`Purify.Standard`), whatever the
instances of the local context. -/
def literal (q : ℚ) : MetaM Expr := do
  let nat (k : ℕ) : MetaM Expr := do
    if k == 0 then return ← Purify.reference ``Purify.Standard.zero_real #[]
    if k == 1 then return ← Purify.reference ``Purify.Standard.one_real #[]
    let lit := mkRawNatLit k
    let h ← withLCtx {} {} <| synthInstance (mkApp (mkConst ``Nat.AtLeastTwo) lit)
    Purify.reference ``Purify.Standard.ofNat_real #[lit, h]
  let n ← nat q.num.natAbs
  let v ← if q.den == 1 then pure n
    else Purify.reference ``Purify.Standard.div_real #[n, ← nat q.den]
  if q.num < 0 then Purify.reference ``Purify.Standard.neg_real #[v] else pure v

/-- Run `x`, keeping its state only if it returns a value. An exception other than an
interrupt, heartbeat exhaustion included, counts as no value. -/
def speculate (x : MetaM (Option α)) : MetaM (Option α) := do
  let saved ← saveState
  tryCatchRuntimeEx
    (do
      let r ← x
      if r.isNone then saved.restore
      return r)
    fun e => do
      if e.isInterrupt then throw e
      saved.restore
      return none

/-- Whether the estimates order `a` below `b` with a rational between them. -/
def below (a b : Expr) : MetaM (Option ℚ) := do
  -- With a rational side the comparison already has at most one coordinate.
  let (va, seen) ← (Purify.closedValue? a).run {}
  let (vb, seen) ← (Purify.closedValue? b).run seen
  if va.isSome || vb.isSome then return none
  let (some fa, cache) ← (approx a).run ({}, seen) | return none
  let some fb ← (approx b).run' cache | return none
  return between fa fb

/-- A proof of `a < b` from proofs of `a < q` and `q < b`. `prove` proves a closed goal or
throws. -/
def lt (prove : Expr → MetaM Expr) (a b : Expr) (q : ℚ) : MetaM Expr := do
  let q ← literal q
  let lo ← prove (← Purify.reference ``Purify.Standard.lt_real #[a, q])
  let hi ← prove (← Purify.reference ``Purify.Standard.lt_real #[q, b])
  return mkAppN (mkConst ``Purify.Standard.lt_trans) #[a, q, b, lo, hi]

/-- The sides of a closed real comparison `a < b`, `a ≤ b`, `a > b`, `a ≥ b` or `a ≠ b`, with
the comparison as `a < b` or `a ≤ b` (`strict`), or `none` for `≠`. The order is checked later,
against the propositions the proofs have. -/
def sides? (target : Expr) : MetaM (Option (Expr × Expr × Option Bool)) := do
  if let some (ty, a, b) := target.ne? then
    return if ← Purify.isRealTy ty then some (a, b, none) else none
  let target ← whnfR target
  match target.getAppFnArgs with
  | (``LT.lt, #[ty, _, a, b]) => return if ← Purify.isRealTy ty then some (a, b, some true) else none
  | (``LE.le, #[ty, _, a, b]) => return if ← Purify.isRealTy ty then some (a, b, some false) else none
  | _ => return none

/-- `proof` if it proves `p`. A comparison under another order instance on `ℝ` does not. -/
def checked (proof p : Expr) : MetaM (Option Expr) := do
  return if ← isDefEq (← inferType proof) p then some proof else none

/-- A proof of the closed comparison `target` through a rational between its sides, or
`none`. -/
def prove? (prove : Expr → MetaM Expr) (target : Expr) : MetaM (Option Expr) := speculate do
  let some (a, b, strict) ← sides? target | return none
  let proof ← match strict with
    | some true =>
        let some q ← below a b | return none
        lt prove a b q
    | some false =>
        let some q ← below a b | return none
        pure <| mkAppN (mkConst ``Purify.Standard.le_of_lt) #[a, b, ← lt prove a b q]
    | none =>
        if let some q ← below a b then
          pure <| mkAppN (mkConst ``Purify.Standard.ne_of_lt) #[a, b, ← lt prove a b q]
        else
          let some q ← below b a | return none
          pure <| mkAppN (mkConst ``Purify.Standard.ne_of_gt) #[a, b, ← lt prove b a q]
  checked proof target

/-- For a closed `a < b` or `a ≤ b`, the proposition `b < a` once it is proved through a rational
between the sides and shown to refute `target`, or `none`. -/
def refute? (prove : Expr → MetaM Expr) (target : Expr) : MetaM (Option Expr) := speculate do
  let some (a, b, some strict) ← sides? target | return none
  let some q ← below b a | return none
  let h ← lt prove b a q
  let neg := if strict then mkAppN (mkConst ``Purify.Standard.lt_asymm) #[b, a, h]
    else mkAppN (mkConst ``Purify.Standard.not_le_of_lt) #[a, b, h]
  let some _ ← checked neg (mkNot target) | return none
  inferType h

end Hex.RealTactic.Separate
