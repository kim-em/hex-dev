/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRCF.Soundness
public import HexRCF.RealExpr
public meta import HexRCF.RealExpr
public import HexRealRootsTheory.IsolateRoots
public meta import HexRCF.Syntax
public meta import HexRCF.Tick
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Ring
public meta import Mathlib.Lean.Elab.Tactic.Meta
public meta import Qq
public meta import Lean
public meta import Lean.Meta.Sym.ExprPtr

public section
set_option backward.proofsInPublic true

/-!
# Reification support for the `rcf` tactic

The trusted portion of reification consists of small transport lemmas. Meta
code may propose integer coefficients and a positive denominator scale, but the
kernel checks the resulting polynomial-evaluation identity before any reflected
atom is related to the source goal.
-/

namespace Hex.RCF

/-- Transport any supported comparison across subtraction and multiplication
by a positive scalar. -/
theorem Cmp.scale_sub_iff (cmp : Cmp) {lhs rhs scale : ℝ}
    (hscale : 0 < scale) :
    cmp.toProp (scale * (lhs - rhs)) 0 ↔ cmp.toProp lhs rhs := by
  have hscale0 : scale ≠ 0 := ne_of_gt hscale
  have hscaleNonneg : 0 ≤ scale := hscale.le
  have hscaleNotNeg : ¬scale < 0 := not_lt_of_ge hscaleNonneg
  have hscaleNotNonpos : ¬scale ≤ 0 := not_le_of_gt hscale
  cases cmp <;>
    simp [Cmp.toProp, mul_neg_iff, mul_nonpos_iff, sub_eq_zero,
      hscale, hscale0, hscaleNonneg, hscaleNotNeg, hscaleNotNonpos]

/-- A kernel-checked scaled evaluation identity validates one reified atom. -/
theorem Atom.toProp_iff_scale {p : ZPoly} {cmp : Cmp}
    {x lhs rhs scale : ℝ} (hscale : 0 < scale)
    (heval : Polynomial.aeval x (HexPolyZTheory.toPolynomial p) =
      scale * (lhs - rhs)) :
    (Atom.mk p cmp).toProp x ↔ cmp.toProp lhs rhs := by
  rw [Atom.toProp, heval]
  exact cmp.scale_sub_iff hscale

/-- Natural denominator clearing is a convenient literal specialization for
the meta reifier. -/
theorem Atom.toProp_iff_natScale {p : ZPoly} {cmp : Cmp}
    {x lhs rhs : ℝ} {scale : Nat} (hscale : 0 < scale)
    (heval : Polynomial.aeval x (HexPolyZTheory.toPolynomial p) =
      (scale : ℝ) * (lhs - rhs)) :
    (Atom.mk p cmp).toProp x ↔ cmp.toProp lhs rhs := by
  apply Atom.toProp_iff_scale (by exact_mod_cast hscale) heval

namespace Sentence

/-- Transport a reflected universal sentence along its formula equivalence. -/
theorem forallReal_iff {formula : Formula} {predicate : ℝ → Prop}
    (h : ∀ x, formula.toProp x ↔ predicate x) :
    Sentence.toProp (.forallReal formula) ↔ ∀ x, predicate x := by
  exact forall_congr' h

/-- Transport a reflected existential sentence along its formula equivalence. -/
theorem existsReal_iff {formula : Formula} {predicate : ℝ → Prop}
    (h : ∀ x, formula.toProp x ↔ predicate x) :
    Sentence.toProp (.existsReal formula) ↔ ∃ x, predicate x := by
  exact exists_congr h

/-- Transport a reflected bounded universal sentence and its dyadic endpoints. -/
theorem forallIoc_iff {a b : Dyadic} {a' b' : ℝ} {formula : Formula}
    {predicate : ℝ → Prop}
    (ha : HexRealRootsTheory.Dyadic.toReal a = a')
    (hb : HexRealRootsTheory.Dyadic.toReal b = b')
    (h : ∀ x, formula.toProp x ↔ predicate x) :
    Sentence.toProp (.forallIoc a b formula) ↔
      ∀ x ∈ Set.Ioc a' b', predicate x := by
  simp only [Sentence.toProp, ha, hb]
  exact forall_congr' fun _ => imp_congr Iff.rfl (h _)

/-- Transport a reflected bounded existential sentence and its dyadic endpoints. -/
theorem existsIoc_iff {a b : Dyadic} {a' b' : ℝ} {formula : Formula}
    {predicate : ℝ → Prop}
    (ha : HexRealRootsTheory.Dyadic.toReal a = a')
    (hb : HexRealRootsTheory.Dyadic.toReal b = b')
    (h : ∀ x, formula.toProp x ↔ predicate x) :
    Sentence.toProp (.existsIoc a b formula) ↔
      ∃ x ∈ Set.Ioc a' b', predicate x := by
  simp only [Sentence.toProp, ha, hb]
  exact exists_congr fun _ => and_congr Iff.rfl (h _)

end Sentence

namespace RealExpr

/-- An accepted endpoint reflection identifies a shifted dyadic literal with the
closed source expression. -/
theorem endpoint_shift {e : RealExpr} {n : Int} {k : Nat}
    (h : checkEndpoint e n k = true) :
    HexRealRootsTheory.Dyadic.toReal (Dyadic.ofInt n >>> (Int.ofNat k)) = denote 0 e := by
  rw [HexRealRootsTheory.toReal_ofInt_shiftRight, ← checkEndpoint_sound e n k h]
  rfl

/-- An accepted endpoint reflection identifies an integral dyadic literal with
the closed source expression. -/
theorem endpoint_int {e : RealExpr} {n : Int} (h : checkEndpoint e n 0 = true) :
    HexRealRootsTheory.Dyadic.toReal (Dyadic.ofInt n) = denote 0 e := by
  rw [HexRealRootsTheory.toReal_ofInt, ← checkEndpoint_sound e n 0 h]
  simp

end RealExpr

/-- Close evaluation identities for literal `ZPoly` coefficients and accepted
ring syntax. The parser remains untrusted: unsupported or misparsed syntax
merely makes this proof fail during elaboration. -/
macro (name := rcfRing) "rcf_ring" : tactic =>
  `(tactic|
    (simp only [HexRealRootsTheory.aeval_toPolynomial_ofCoeffs] <;>
     simp [Hex.DensePoly.coeff_ofCoeffs, Finset.sum_range_succ,
       Finset.sum_range_zero, Polynomial.aeval_X, Polynomial.aeval_C,
       map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one] <;>
     norm_num <;>
     push_cast <;>
     ring))

/-- Bit length above which a diagnostic abbreviates a rational (`renderRat`):
decimal conversion is quadratic in the bit length and does not poll heartbeats or
cancellation. -/
meta def renderBits : Nat := 4096

/-- The top 64 bits of `n` and the shift recovering its scale: `n ≈ m * 2 ^ s`. The
shift is applied in steps of at most `2 ^ 31` bits, since the native shift panics on a
shift of `2 ^ 32` or more that leaves bits. -/
private meta def topBits (n : Nat) : Nat × Nat := Id.run do
  let s := n.log2 - 63
  let mut m := n
  let mut rest := s
  while rest > 0 do
    let step := min rest (2 ^ 31)
    m := m >>> step
    rest := rest - step
  return (m, s)

open Lean in
/-- `q` in a diagnostic: exact when its numerator and denominator have at most
`renderBits` bits. Otherwise `≈`, its sign, five significant digits (approximate in
the last digit) and decimal exponent, from the top 64 bits of the numerator and
denominator, and their bit lengths. The work is linear below `2 ^ 31` bits; each
further `2 ^ 31`-bit step of `topBits` copies the rest. -/
meta def renderRat (q : Rat) : MessageData :=
  let n := q.num.natAbs
  if n.log2 < renderBits && q.den.log2 < renderBits then m!"{q}" else
  let (a, sa) := topBits n
  let (b, sb) := topBits q.den
  -- `log₁₀ |q| ≈ log₁₀ (a / b) + k log₁₀ 2` with `k = sa - sb`, where `k log₁₀ 2` is
  -- computed in integers from `5553023288523357132 = ⌊log₁₀ 2 * 2 ^ 64⌋`, within `k / 2 ^ 64`.
  let scaled := ((sa : Int) - sb) * 5553023288523357132
  let whole := scaled.ediv (2 ^ 64)
  let fraction := (scaled.emod (2 ^ 64)).toNat.toFloat / 18446744073709551616.0
  let x := fraction + Float.log10 a.toFloat - Float.log10 b.toFloat
  let floor := x.floor
  let digits := (Float.pow 10 (x - floor + 4)).round.toUInt64.toNat
  let (digits, carry) := if digits ≥ 100000 then (digits / 10, 1) else (digits, 0)
  let e : Int := whole + ((floor + 64).toUInt64.toNat : Int) - 64 + carry
  let sign := if q.num < 0 then "-" else ""
  let size := if q.den == 1 then s!"{n.log2 + 1}-bit integer"
    else s!"{n.log2 + 1}-bit numerator, {q.den.log2 + 1}-bit denominator"
  m!"≈ {sign}{digits / 10000}.{digits / 1000 % 10}{digits / 100 % 10}{digits / 10 % 10}\
    {digits % 10}e{e} ({size})"

namespace Reify

open Lean Meta Qq

/-- Runtime and literal forms of a reflected formula, together with its checked
equivalence to the source proposition at the current bound variable. -/
private meta structure FormulaResult where
  formula : Formula
  expr : Expr
  proof : Expr

/-- A coefficient expression and an ordinary proof that it equals a closed
real value. This is syntax authentication, not a sign or domain decision. -/
meta structure ClosedCoefficient where
  /-- A real expression with no free variables or metavariables. -/
  value : Expr
  /-- Equality of the original expression with `value`. -/
  proof : Expr

/-- Find a direct, explicitly assumed equality in either orientation. Chained,
nonclosed and cyclic bindings are not searched. -/
private meta def alias? (symbol : Expr) : MetaM (Option ClosedCoefficient) := do
  unless ← isDefEq (← inferType symbol) (mkConst ``Real) do return none
  for decl in ← getLCtx do
    let some (type, lhs, rhs) := decl.type.eq? | continue
    unless ← isDefEq type (mkConst ``Real) do continue
    let (value, reverse) ←
      if lhs == symbol then pure (rhs, false)
      else if rhs == symbol then pure (lhs, true)
      else continue
    if value.hasFVar || value.hasMVar || value.hasLooseBVars then continue
    let proof ← if reverse then mkEqSymm decl.toExpr else pure decl.toExpr
    check proof
    unless ← isDefEq (← inferType proof) (← mkEq symbol value) do continue
    return some { value, proof }
  return none

/-- Close a real coefficient using only explicit local equalities to closed
values. Every free symbol needs its own direct witness. Substitution preserves
all arithmetic syntax, including original divisors and zero multiplication. -/
meta def closeCoefficient? (source : Expr) : MetaM (Option ClosedCoefficient) := do
  if source.hasMVar || source.hasLooseBVars then return none
  withNewMCtxDepth do
    unless ← isDefEq (← inferType source) (mkConst ``Real) do return none
    let mut value := source
    let mut proof ← mkEqRefl source
    for id in (collectFVars {} source).fvarIds do
      let symbol := mkFVar id
      let some replacement ← alias? symbol | return none
      let function := mkLambda `coefficient .default (mkConst ``Real) (value.abstract #[symbol])
      let step ← mkAppM ``congrArg #[function, replacement.proof]
      proof ← mkEqTrans proof step
      value := value.replaceFVar symbol replacement.value
    if value.hasFVar || value.hasMVar || value.hasLooseBVars then return none
    proof ← instantiateMVars proof
    unless ← isDefEq (← inferType proof) (← mkEq source value) do
      throwError "rcf: internal closed-coefficient equality mismatch"
    return some { value, proof }

/-- Rational recognition stopped at closed coefficient syntax. This is the only
reification outcome that permits an optional coefficient handler. -/
meta structure UnsupportedCoefficient where
  /-- The source coefficient that rational normalization did not recognize. -/
  expr : Expr
  /-- The checked closed value, including explicit local-equality witnesses. -/
  closed : ClosedCoefficient

/-- Preserve the rational frontend's diagnostic when no handler accepts. -/
meta def UnsupportedCoefficient.message (reason : UnsupportedCoefficient) : MessageData :=
  m!"rcf: symbolic or non-rational coefficient{indentExpr reason.expr}"

private meta abbrev RecognitionM := ExceptT UnsupportedCoefficient MetaM

/-- Tree-size cap for terms handed to `norm_num` or `rcf_ring`, which walk
them as trees. -/
private meta def maxTreeNodes : Nat := 100000

/-- Tree sizes by pointer, saturating at `limit + 1`. -/
private meta partial def nodeSize (limit : Nat) (e : Expr) :
    StateM (Std.HashMap Sym.ExprPtr Nat) Nat := do
  if let some n := (← get)[({ expr := e } : Sym.ExprPtr)]? then return n
  let children : Array Expr := match e with
    | .app f a => #[f, a]
    | .lam _ t b _ | .forallE _ t b _ => #[t, b]
    | .letE _ t v b _ => #[t, v, b]
    | .mdata _ b | .proj _ _ b => #[b]
    | _ => #[]
  let mut n := 1
  for child in children do n := min (limit + 1) (n + (← nodeSize limit child))
  modify (·.insert { expr := e } n)
  return n

/-- Whether `e`, expanded as a tree, has more than `limit` nodes. Shared
subterms are sized once. -/
private meta def exceedsNodes (e : Expr) (limit : Nat) : Bool :=
  ((nodeSize limit e).run' {}).run > limit

/-- The closed-coefficient bit limit is an *uninterruptible-evaluation guard*.
`norm_num` computes a closed rational coefficient natively, each power of a
literal as one big-integer operation that neither heartbeats nor cancellation
can stop, so a few nested literal powers such as `((2 ^ 64) ^ 64) ^ 64` run
unbounded before any later bit bound applies. A coefficient whose syntactic
bound (`closedBits`) on the bit length of a numerator or denominator, its own or
a subterm's, exceeds this limit is declined by name before `norm_num` runs. It is
the default `coefficientBits` limit of `Hex.Reflect.Budget`, which the
real-coefficient handler applies to the rationals it evaluates. -/
meta def maxClosedBits : Nat := 2 ^ 18

/-- The name reported when `maxClosedBits` declines: the report of
`Hex.Reflect.BudgetExhausted` for its `coefficientBits` dimension, which
`HexRCF` does not import. -/
private meta def closedName : String :=
  "coefficient bits (uninterruptible-evaluation guard)"

/-- Exponents `(n, d)` with `|numerator| ≤ 2 ^ n` and `denominator ≤ 2 ^ d` for
the value of a closed rational coefficient, from its syntax and saturating at
`cap`, or `none` when a subterm is not modelled. Every reached subterm is bounded
and recorded, including the head and operands of an unmodelled operation, the
siblings of an unmodelled operand and the bodies (not the types) of binders, so
`closedBitsMax` sees each closed value `norm_num` may compute on the way. Sums,
products, quotients, inverses, negations, absolute values, `max`, `min` and casts
follow the rational operations; natural and integer remainders, `Int.natAbs`,
`Int.toNat`, `Nat.gcd` and `Nat.lcm` their integer bounds. A natural power
multiplies both exponents by an upper bound on its exponent. A power with any
other exponent type (an integer, which may be negative, or a real exponent `p / q`,
for which `norm_num` raises the base to `q - 1` in a Newton step of its `q`-th
root and then to `p`) multiplies the larger of the two by a bound on `|p|`, plus
one on `q` for a real exponent. So a power of `0`, `1` or `-1` stays
at `(0, 0)`. `Nat.succ` adds one bit and `Nat.factorial k` is below `k ^ k`.
Shared subterms are bounded once, `mdata` is transparent, and a `let` is
bounded through its body with the value substituted. An applied lambda is not
reduced, which could take exponentially many steps: its body and arguments are
bounded separately, so a closed power in either is found. -/
private meta partial def closedBits (cap : Nat) (e : Expr) :
    StateM (Std.HashMap Sym.ExprPtr (Option (Nat × Nat))) (Option (Nat × Nat)) := do
  if let some b := (← get)[({ expr := e } : Sym.ExprPtr)]? then return b
  let b ← bound
  modify (·.insert { expr := e } b)
  return b
where
  /-- The bound of `e` itself; `closedBits` records it, whichever arm returns. -/
  bound : StateM (Std.HashMap Sym.ExprPtr (Option (Nat × Nat))) (Option (Nat × Nat)) := do
    let sat (n : Nat) : Nat := min n cap
    -- `n ≤ 2 ^ ceilLog n`.
    let ceilLog (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1
    let lit (n : Nat) : Nat × Nat := (sat (ceilLog n), 0)
    -- A natural number `k` bounded by `2 ^ n`: exact for a literal, otherwise `2 ^ n`
    -- up to `2 ^ 64`, which saturates any positive bound it multiplies.
    let natMax (k : Expr) (n : Nat) : Nat :=
      match k.getAppFnArgs with
      | (``OfNat.ofNat, #[_, l, _]) => l.rawNatLit?.getD (2 ^ min n 64)
      | _ => k.rawNatLit?.getD (2 ^ min n 64)
    let two (a b : Expr) := do return (← closedBits cap a, ← closedBits cap b)
    match e with
      | .mdata _ x => closedBits cap x
      | .letE _ _ v body _ => do
        discard <| closedBits cap v
        closedBits cap (body.instantiate1 v)
      | .lit (.natVal n) => pure (some (lit n))
      | .forallE _ _ b _ | .lam _ _ b _ => do
        -- A binder type is not evaluated as a coefficient.
        discard <| closedBits cap b
        pure none
      | .proj _ _ x => do
        discard <| closedBits cap x
        pure none
      | _ =>
        match e.getAppFnArgs with
      | (``OfNat.ofNat, #[_, n, _]) =>
        match n.rawNatLit? with
        | some k => pure (some (lit k))
        | none => return (← closedBits cap n).map fun (b, _) => (b, 0)
      | (``OfScientific.ofScientific, #[_, _, m, _, d]) => do
        -- `m * 10 ^ (± d)`, and `10 ^ d ≤ 2 ^ (4 * d)`.
        let (some (nm, _), some (nd, _)) ← two m d | return none
        let digits := sat (4 * natMax d nd)
        return some (sat (nm + digits), digits)
      | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b]) => do
        let (some (na, da), some (nb, db)) ← two a b | return none
        return some (sat (max (na + db) (nb + da) + 1), sat (da + db))
      | (``HMul.hMul, #[_, _, _, _, a, b]) => do
        let (some (na, da), some (nb, db)) ← two a b | return none
        return some (sat (na + nb), sat (da + db))
      | (``HDiv.hDiv, #[_, _, _, _, a, b]) => do
        let (some (na, da), some (nb, db)) ← two a b | return none
        return some (sat (na + db), sat (da + nb))
      | (``Max.max, #[_, _, a, b]) | (``Min.min, #[_, _, a, b]) => do
        let (some (na, da), some (nb, db)) ← two a b | return none
        return some (max na nb, max da db)
      | (``Neg.neg, #[_, _, a]) | (`abs, #[_, _, _, a]) => closedBits cap a
      | (``Inv.inv, #[_, _, a]) => return (← closedBits cap a).map fun (n, d) => (d, n)
      | (``Nat.cast, #[_, _, a]) | (``Int.cast, #[_, _, a]) | (``Rat.cast, #[_, _, a])
      | (``NatCast.natCast, #[_, _, a]) | (``IntCast.intCast, #[_, _, a])
      | (``RatCast.ratCast, #[_, _, a]) | (``Int.ofNat, #[a]) | (``Int.negOfNat, #[a])
      | (``Rat.ofInt, #[a]) =>
        closedBits cap a
      | (``Int.negSucc, #[a]) => return (← closedBits cap a).map fun (n, _) => (sat (n + 1), 0)
      | (``mkRat, #[a, b]) | (``Rat.divInt, #[a, b]) => do
        let (some (na, _), some (nb, _)) ← two a b | return none
        return some (na, nb)
      | (``Nat.succ, #[a]) => return (← closedBits cap a).map fun (n, _) => (sat (n + 1), 0)
      | (`Nat.factorial, #[a]) =>
        return (← closedBits cap a).map fun (n, _) => (sat (natMax a n * n), 0)
      | (``HMod.hMod, #[_, _, _, _, a, b]) => do
        -- A natural or integer remainder is at most the larger operand in magnitude
        -- (`a % 0 = a`, and an integer remainder is below `|b|`).
        let (some (na, _), some (nb, _)) ← two a b | return none
        return some (max na nb, 0)
      | (``Int.natAbs, #[a]) | (``Int.toNat, #[a]) =>
        return (← closedBits cap a).map fun (n, _) => (n, 0)
      | (``Nat.gcd, #[a, b]) => do
        let (some (na, _), some (nb, _)) ← two a b | return none
        return some (max na nb, 0)
      | (``Nat.lcm, #[a, b]) => do
        let (some (na, _), some (nb, _)) ← two a b | return none
        return some (sat (na + nb), 0)
      | (``HPow.hPow, #[_, exponentType, _, _, a, k]) => do
        let (some (n, d), some (nk, dk)) ← two a k | return none
        let kmax := natMax k nk
        if exponentType.isConstOf ``Nat then return some (sat (n * kmax), sat (d * kmax))
        -- For a real exponent `p / q`, `norm_num` takes a `q`-th root of the base by
        -- Newton's method from the base itself, raising it to the power `q - 1`, then
        -- the `p`-th power. An integer exponent is a power or an inverse power.
        let m := max n d
        let work := if exponentType.isConstOf ``Int then kmax else kmax + 2 ^ min dk 64
        return some (sat (m * work), sat (m * work))
      | _ => do
        -- An unmodelled operation: its head (the body of an applied lambda) and
        -- arguments are still bounded, so a closed literal power under it is found
        -- before `norm_num` computes it.
        if e.isApp then discard <| closedBits cap e.getAppFn
        for arg in e.getAppArgs do discard <| closedBits cap arg
        pure none

/-- An upper bound on the largest bit length of a numerator or denominator that
`closedBits` finds for `e` or any subterm it reaches, saturating at `cap + 1`. -/
private meta def closedBitsMax (cap : Nat) (e : Expr) : Nat :=
  let (_, bounds) := ((closedBits cap e).run {}).run
  bounds.fold (init := 0) fun acc _ b => match b with
    | some (n, d) => max acc (max n d + 1)
    | none => acc

/-- Whether `closedBits` models `e` and every subterm it reaches, so its bound
covers every value `norm_num` may compute for `e`. A caller that evaluates
syntax with `norm_num` only when this holds never meets an unbounded head. -/
meta def closedModelled (e : Expr) : Bool :=
  let (top, bounds) := ((closedBits maxClosedBits e).run {}).run
  top.isSome && bounds.fold (init := true) fun ok _ b => ok && b.isSome

/-- Decline `e` by name when a value `norm_num` may compute for it, or for any of
its subterms, could have more than `maxClosedBits` bits. -/
meta def checkClosedBits (e : Expr) : MetaM Unit := do
  let requested := closedBitsMax maxClosedBits e
  if requested > maxClosedBits then
    throwError "rcf: {closedName} exceeded: limit {maxClosedBits}, requested {requested}"

/-- The diagnostic for a closed divisor of the source whose value is exactly zero. -/
meta def zeroDivisor : String :=
  "rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` " ++
    "(Lean's x / 0 = 0) before calling rcf"

/-- The exact rational value `norm_num` computes for a closed term of type `ℝ` or `ℚ`, if it
computes one within the coefficient size and bit limits. The probe leaves no metavariable
assignments behind. -/
private meta def closedRat? (bits : Nat) (ty e : Expr) : MetaM (Option Rat) := do
  if exceedsNodes e maxTreeNodes then return none
  -- The bit bound precedes evaluation, also for a divisor in a binder type, which
  -- `checkClosedBits` does not read; a term without a bound is not evaluated.
  let (bound, bounds) := ((closedBits bits e).run {}).run
  if bound.isNone then return none
  if bounds.fold (init := false) fun acc _ b =>
      acc || b.any fun (n, d) => max n d + 1 > bits then
    return none
  let saved ← saveState
  try
    if ty.isConstOf ``Real then
      let eQ : Q(ℝ) := e
      let ⟨value, _, _, _⟩ ← Mathlib.Meta.NormNum.deriveRat eQ (_inst := q(inferInstance))
      return some value
    else
      let eQ : Q(ℚ) := e
      let ⟨value, _, _, _⟩ ← Mathlib.Meta.NormNum.deriveRat eQ (_inst := q(inferInstance))
      return some value
  catch _ => return none
  finally saved.restore

/-- The divisor of `e`, with its type `ℝ` or `ℚ`, when `e` is a division or an inversion in `ℝ`
or `ℚ`, up to reducible unfolding of the type. -/
private meta def divisorOf? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let field (ty : Expr) : MetaM (Option Expr) := do
    let ty ← whnfR ty
    return if ty.isConstOf ``Real || ty.isConstOf ``Rat then some ty else none
  let divisor? := match e.getAppFnArgs with
    | (``HDiv.hDiv, #[_, ty, _, _, _, d]) => some (ty, d)
    | (``Div.div, #[ty, _, _, d]) => some (ty, d)
    | (``Inv.inv, #[ty, _, d]) => some (ty, d)
    | _ => none
  let some (ty, d) := divisor? | return none
  return (← field ty).map (·, d)

/-- `checkDivisors` on `e`, skipping the subterms in `visited`; a divisor is evaluated once
however many divisions share it. -/
private meta partial def visitDivisors
    (bits : Nat) (visited divisors : IO.Ref (Std.HashSet Sym.ExprPtr)) (e : Expr) : MetaM Unit := do
  if (← visited.get).contains ⟨e⟩ then return
  visited.modify (·.insert ⟨e⟩)
  Core.checkSystem "rcf divisor guards"
  if let some (ty, d) ← divisorOf? e then
    if !d.hasLooseBVars && !d.hasFVar && !d.hasMVar then
      unless (← divisors.get).contains ⟨d⟩ do
        divisors.modify (·.insert ⟨d⟩)
        if (← closedRat? bits ty d) == some 0 then throwError zeroDivisor
  let visit := visitDivisors bits visited divisors
  match e with
  | .app f a => visit f; visit a
  | .lam _ t b _ | .forallE _ t b _ => visit t; visit b
  -- A `let` body is read with its value, so a divisor bound by the `let` is closed.
  | .letE _ t v b _ => visit t; visit v; visit (b.instantiate1 v)
  | .mdata _ b | .proj _ _ b => visit b
  | _ => pure ()

/-- Refuse `e` when one of its divisions, in `ℝ` or `ℚ`, has a closed divisor whose value is
exactly zero (`zeroDivisor`): every division of the source is guarded by `c ≠ 0`, including one
that a cast, a root, a cancellation or a multiplication by zero would hide, so the rational
path does not read Lean's `c / 0 = 0`. A divisor whose value `norm_num` does not compute, such
as one containing `Real.pi` or `Real.sqrt 2`, is left to the coefficient handlers, which guard
it the same way, as is one whose evaluation could exceed `bits` bits. Each distinct subterm is
visited once. -/
meta def checkDivisors (e : Expr) (bits : Nat := maxClosedBits) : MetaM Unit := do
  visitDivisors bits (← IO.mkRef {}) (← IO.mkRef {}) e

/-- The resource guards of rational recognition, raised before `norm_num` sees
`e`: its tree size, which `norm_num` walks, and the bits of every value it may
compute natively (`checkClosedBits`). A caller that calls `norm_num` on closed
syntax directly runs these first. -/
meta def checkClosed (e : Expr) : MetaM Unit := do
  if exceedsNodes e maxTreeNodes then
    throwError "rcf: a closed coefficient expands to more than {maxTreeNodes} syntax nodes"
  checkClosedBits e

/-- Exact rational recognition. Only failure of the scalar recognizer becomes
an unsupported-coefficient result; kernel transport and solver failures never
do. Lean's ordinary exception handler propagates heartbeat/depth exhaustion
and interrupts. Scalar probing leaves no metavariable assignments behind. -/
private meta def scalarRat (e : Expr) : RecognitionM Rat := do
  checkClosed e
  let value? ← (do
    let saved ← saveState
    try
      let eQ : Q(ℝ) := e
      let ⟨value, _num, _den, _proof⟩ ←
        Mathlib.Meta.NormNum.deriveRat eQ (_inst := q(inferInstance))
      return some value
    catch _ => return none
    finally saved.restore : MetaM (Option Rat))
  if let some value := value? then return value
  let some closed ← closeCoefficient? e
    | throwError "rcf: symbolic or non-rational coefficient{indentExpr e}"
  throwThe UnsupportedCoefficient { expr := e, closed }

/-- Probe one scalar through the rational frontend's typed recognition boundary.
Unsupported closed syntax is a result; runtime/resource exceptions propagate.
The probe preserves caller metavariable state. -/
meta def recognizeCoefficient (e : Expr) : ExceptT UnsupportedCoefficient MetaM Rat := ExceptT.mk do
  let saved ← saveState
  let (result, _) ← tryFinally' (withNewMCtxDepth do
    match ← (scalarRat e).run with
    | .ok value => return .ok value
    | .error error =>
      let expr ← instantiateMVars error.expr
      let value ← instantiateMVars error.closed.value
      let proof ← instantiateMVars error.closed.proof
      return .error {error with expr, closed := {value, proof}})
    (fun result => do
      match result with
      | some _ => modify fun state => {state with
          mctx := saved.meta.mctx, postponed := saved.meta.postponed,
          zetaDeltaFVarIds := saved.meta.zetaDeltaFVarIds}
      | none => saved.restore)
  return result

/-- Interval endpoints stay in the rational frontend, even when optional
coefficient handlers are installed. -/
private meta def endpointRat (e : Expr) : MetaM Rat := do
  match ← (scalarRat e).run with
  | .ok value => return value
  | .error reason => throwError reason.message

/-- `base ^ power` when `base` is `0`, `1` or `-1`, at any exponent. -/
private meta def unitPow? (base : DensePoly Rat) (power : Nat) : Option (DensePoly Rat) :=
  if base.size > 1 then none
  else
    let c := base.coeff 0
    if c == 0 then some (if power = 0 then DensePoly.C 1 else 0)
    else if c == 1 then some (DensePoly.C 1)
    else if c == -1 then some (DensePoly.C (if power % 2 = 0 then 1 else -1))
    else none

/-- `Core.checkSystem "rcf"` as an `EIO` action at the current context: the tick
of the compiled `rcf` entry points (`build?EIO`, `mulEIO`), as
`Hex.RealFormula.Reify.tickEIO` is for the methods that import it (see
`SPEC/benchmarking.md`, "Compiled solvers called from tactics"). -/
meta def tickEIO : CoreM (EIO Exception Unit) :=
  fun ctx s => pure (Core.checkSystem "rcf" ctx s)

/-- The coefficient-bit limit of the parser's products is an
*uninterruptible-evaluation guard*. The parsed polynomial is the literal the
kernel's certificate check and `rcf_ring` identity evaluate, each big-integer
operation as one step that neither heartbeats nor cancellation can stop, so
the limit follows kernel replay, as `maxRawBits` does for reflected values,
rather than the parser's own cost. That cost is smaller: a product polls once
per row, and one row of a degree-1 product with operands of `2^25` bits each
takes about 0.9 s natively on one CPU. Repeated squaring of a constant
doubles its size per step while allocating almost nothing, so heartbeats would
not stop it. A product whose operands' cleared coefficients total more bits is
declined by name before it is computed, and the front end tries the other
methods (issue #11435). -/
private meta def maxCoefficientBits : Nat := 4096

/-- The name reported when `maxCoefficientBits` declines. -/
private meta def coefficientName : String :=
  "polynomial coefficient bits (uninterruptible-evaluation guard)"

/-- Bits of `p` over a common denominator: of the denominator plus of the
largest cleared numerator. Every partial sum of a product's coefficient has a
denominator dividing the product of the operands' common denominators. -/
private meta def clearedBits (p : DensePoly Rat) : Nat :=
  let den := p.toArray.foldl (fun d q => Nat.lcm d q.den) 1
  den.log2 + 1 + p.toArray.foldl (fun bits q => max bits (q.num.natAbs * (den / q.den)).log2) 0

/-- A product of parsed polynomials, polled once per row of the convolution,
so a large product stops at `maxHeartbeats` or on cancellation. With `guard`,
operands past `maxCoefficientBits` are declined first; the reflected path
bounds its values by `RawSize.check` instead. -/
private meta def mulPoly (a b : DensePoly Rat) (guard := false) : CoreM (DensePoly Rat) := do
  if guard && clearedBits a + clearedBits b > maxCoefficientBits then
    throwError "rcf: {coefficientName} exceeded: limit {maxCoefficientBits}"
  let tick ← tickEIO
  (mulEIO tick a b : EIO Exception _)

/-- Natural exponentiation by repeated multiplication through `mulPoly`. -/
private meta def powPoly (base : DensePoly Rat) (power : Nat) (guard := false) :
    CoreM (DensePoly Rat) := do
  if let some p := unitPow? base power then return p
  let mut result := DensePoly.C (1 : Rat)
  for _ in [0:power] do
    result ← mulPoly result base guard
  return result

/-- Whether `e` mentions the variable `x`, with a pointer-cached scan. -/
private meta def mentions (x e : Expr) : Bool := (e.find? (· == x)).isSome

/-- Parsed polynomials by source pointer and unfolding fuel, so a shared
subterm is parsed, and its closed scalars normalized, once. -/
private meta abbrev ParseM :=
  StateRefT (Std.HashMap (Sym.ExprPtr × Nat) (DensePoly Rat)) RecognitionM

mutual
/-- Parse one real polynomial expression relative to its sole permitted free
variable. Closed subexpressions are normalized exactly by `norm_num`. -/
private meta partial def parseCore (x : Expr) (fuel : Nat) (source : Expr) :
    ParseM (DensePoly Rat) := do
  if let some known := (← get)[(({ expr := source } : Sym.ExprPtr), fuel)]? then return known
  let result ← parseStep x fuel source.consumeMData
  modify (·.insert ({ expr := source }, fuel) result)
  return result

/-- One parsing step; operands are parsed through `parseCore`. -/
private meta partial def parseStep (x : Expr) (fuel : Nat) (input : Expr) :
    ParseM (DensePoly Rat) := do
  if input == x then
    return DensePoly.ofCoeffs #[(0 : Rat), 1]
  if !mentions x input then
    return DensePoly.C (← scalarRat input)
  match input.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, left, right]) =>
      return (← parseCore x fuel left) + (← parseCore x fuel right)
  | (``HSub.hSub, #[_, _, _, _, left, right]) =>
      return (← parseCore x fuel left) - (← parseCore x fuel right)
  | (``HMul.hMul, #[_, _, _, _, left, right]) =>
      mulPoly (← parseCore x fuel left) (← parseCore x fuel right) (guard := true)
  | (``Neg.neg, #[_, _, value]) => return -(← parseCore x fuel value)
  | (``HPow.hPow, #[_, _, _, _, base, power]) =>
      let some n ← getNatValue? power
        | throwError "rcf: polynomial exponent is not a natural literal{indentExpr power}"
      powPoly (← parseCore x fuel base) n (guard := true)
  | (``HDiv.hDiv, #[_, _, _, _, numerator, denominator]) =>
      if mentions x denominator then
        throwError "rcf: division by an expression containing the variable is not polynomial. \
          Clear denominators by hand"
      let q ← scalarRat denominator
      if q = 0 then throwError zeroDivisor
      return DensePoly.scale q⁻¹ (← parseCore x fuel numerator)
  | (``Inv.inv, #[_, _, value]) =>
      if mentions x value then
        throwError "rcf: inversion of an expression containing the variable is not polynomial. \
          Clear denominators by hand"
      return DensePoly.C (← scalarRat input)
  | _ =>
      let (fn, _) := input.getAppFnArgs
      if fn == ``Real.sin || fn == ``Real.exp then
        throwError "rcf: non-polynomial real functions such as sin and exp are unsupported"
      if fuel = 0 then
        throwError "rcf: unsupported polynomial syntax{indentExpr input}"
      match ← unfoldDefinition? input with
      | some unfolded => parseCore x (fuel - 1) unfolded
      | none =>
          if input.isFVar then
            throwError "rcf: more than one variable or a symbolic coefficient is unsupported"
          throwError "rcf: unsupported polynomial syntax{indentExpr input}"
end

/-- Parse both sides of a comparison as their difference, sharing their parses. -/
private meta def parsePoly (x : Expr) (fuel : Nat) (lhs rhs : Expr) :
    RecognitionM (DensePoly Rat) :=
  (do return (← parseCore x fuel lhs) - (← parseCore x fuel rhs) : ParseM _).run' {}

/-- Clear one positive common denominator from a rational polynomial. -/
private meta def clearPoly (p : DensePoly Rat) : Nat × ZPoly :=
  let den := p.toArray.foldl (fun acc q => Nat.lcm acc q.den) 1
  let coeffs := p.toArray.map fun q => q.num * Int.ofNat (den / q.den)
  (den, DensePoly.ofCoeffs coeffs)

/-- Recover the reflected comparison and its two real operands. -/
private meta def comparison? (e : Expr) : Option (Cmp × Expr × Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``LT.lt, #[_, _, left, right]) => some (.lt, left, right)
  | (``LE.le, #[_, _, left, right]) => some (.le, left, right)
  | (``GT.gt, #[_, _, left, right]) => some (.gt, left, right)
  | (``GE.ge, #[_, _, left, right]) => some (.ge, left, right)
  | (``Eq, #[_, left, right]) => some (.eq, left, right)
  | (``Ne, #[_, left, right]) => some (.ne, left, right)
  | (``Not, #[body]) =>
      match body.consumeMData.getAppFnArgs with
      | (``Eq, #[_, left, right]) => some (.ne, left, right)
      | _ => none
  | _ => none

/-- Whether a comparison uses the canonical real order. Equalities carry no
instance. -/
private meta def canonicalCmp (e : Expr) : Bool :=
  match e.consumeMData.getAppFnArgs with
  | (``LT.lt, #[_, inst, _, _]) | (``GT.gt, #[_, inst, _, _]) =>
      inst == (q((0 : ℝ) < 0) : Expr).getAppArgs[1]!
  | (``LE.le, #[_, inst, _, _]) | (``GE.ge, #[_, inst, _, _]) =>
      inst == (q((0 : ℝ) ≤ 0) : Expr).getAppArgs[1]!
  | _ => true

/-- Literal array expression built from a literal list. -/
private meta def arrayLit (ty : Expr) (xs : List Expr) : Expr :=
  let nil := mkApp (mkConst ``List.nil [Level.zero]) ty
  let list := xs.foldr
    (fun x rest => mkApp3 (mkConst ``List.cons [Level.zero]) ty x rest) nil
  mkApp2 (mkConst ``List.toArray [Level.zero]) ty list

/-- Literal list expression. -/
private meta def listLit (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x rest => mkApp3 (mkConst ``List.cons [Level.zero]) ty x rest)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

/-- Literal option expression. -/
private meta def optionLit (ty : Expr) : Option Expr → Expr
  | none => mkApp (mkConst ``Option.none [Level.zero]) ty
  | some value => mkApp2 (mkConst ``Option.some [Level.zero]) ty value

/-- A literal list as a balanced `List.append` tree of `List.cons` chunks of
at most 128 entries. A single `List.cons` chain costs the kernel recursion depth
of about one sixteenth of its length; the tree's depth grows with the logarithm
of the number of chunks (kernel depth 10 measured at 8192 entries). -/
private meta partial def chunkedListLit (ty : Expr) (xs : Array Expr) : Expr :=
  if xs.size ≤ 128 then listLit ty xs.toList
  else
    let half := xs.size / 2
    mkApp3 (mkConst ``List.append [Level.zero]) ty
      (chunkedListLit ty (xs.extract 0 half)) (chunkedListLit ty (xs.extract half xs.size))

/-- Literal integer polynomial as `DensePoly.ofCoeffs #[...]`, the form the
`rcf_ring` rewrite `aeval_toPolynomial_ofCoeffs` matches. -/
private meta def ofCoeffsExpr (p : ZPoly) : MetaM Expr :=
  mkAppM ``Hex.DensePoly.ofCoeffs
    #[arrayLit (mkConst ``Int) (p.toArray.toList.map mkIntLit)]

/-- Literal integer polynomial, built with `DensePoly.mk` and a kernel-decided
proof that the last coefficient is nonzero. `DensePoly.ofCoeffs` would make the
kernel scan and rebuild the coefficient list in `trimTrailingZerosList`. -/
private meta def zpolyExpr (p : ZPoly) : MetaM Expr := do
  let int := mkConst ``Int
  let list := chunkedListLit int (p.toArray.map mkIntLit)
  let arr := mkApp2 (mkConst ``List.toArray [Level.zero]) int list
  let size0 ← mkEq (mkApp2 (mkConst ``Array.size [Level.zero]) int arr) (mkNatLit 0)
  let back := mkApp2 (mkConst ``Array.back? [Level.zero]) int arr
  let ne ← mkAppM ``Ne #[back, mkApp2 (mkConst ``Option.some [Level.zero]) int (mkIntLit 0)]
  let normalized ←
    if p.toArray.isEmpty then mkAppOptM ``Or.inl #[size0, ne, ← mkEqRefl (mkNatLit 0)]
    else mkAppOptM ``Or.inr #[size0, ne, ← mkDecideProof ne]
  let normalized ← mkExpectedTypeHint normalized (← mkAppM ``Hex.DensePolyNormalized #[arr])
  mkAppM ``Hex.DensePoly.mk #[arr, normalized]

/-- Literal dyadic value. -/
private meta def dyadicExpr (d : Dyadic) : MetaM Expr := do
  let q := d.toRat
  let base ← mkAppM ``Dyadic.ofInt #[mkIntLit q.num]
  if q.den = 1 then return base
  mkAppM ``HShiftRight.hShiftRight #[base, mkIntLit (Int.ofNat q.den.log2)]

/-- Literal dyadic interval with a regenerated kernel proof of endpoint order. -/
private meta def intervalExpr (interval : DyadicInterval) : MetaM Expr := do
  let lower ← dyadicExpr interval.lower
  let upper ← dyadicExpr interval.upper
  let orderTy ← mkAppM ``LT.lt #[lower, upper]
  let order ← mkDecideProof orderTy
  mkAppM ``DyadicInterval.mk #[lower, upper, order]

/-- Literal comparison constructor. -/
private meta def cmpExpr : Cmp → Expr
  | .lt => mkConst ``Cmp.lt
  | .le => mkConst ``Cmp.le
  | .eq => mkConst ``Cmp.eq
  | .ge => mkConst ``Cmp.ge
  | .gt => mkConst ``Cmp.gt
  | .ne => mkConst ``Cmp.ne

/-- Literal atom. -/
private meta def atomExpr (atom : Atom) : MetaM Expr := do
  mkAppM ``Atom.mk #[← zpolyExpr atom.p, cmpExpr atom.cmp]

/-- Literal reflected formula. -/
private meta partial def formulaExpr : Formula → MetaM Expr
  | .atom atom => do mkAppM ``Formula.atom #[← atomExpr atom]
  | .tt => return mkConst ``Formula.tt
  | .ff => return mkConst ``Formula.ff
  | .not formula => do mkAppM ``Formula.not #[← formulaExpr formula]
  | .and left right => do
      mkAppM ``Formula.and #[← formulaExpr left, ← formulaExpr right]
  | .or left right => do
      mkAppM ``Formula.or #[← formulaExpr left, ← formulaExpr right]
  | .imp left right => do
      mkAppM ``Formula.imp #[← formulaExpr left, ← formulaExpr right]
  | .iff left right => do
      mkAppM ``Formula.iff #[← formulaExpr left, ← formulaExpr right]

/-- Literal reflected sentence. -/
meta def sentenceExpr : Sentence → MetaM Expr
  | .forallReal formula => do
      mkAppM ``Sentence.forallReal #[← formulaExpr formula]
  | .existsReal formula => do
      mkAppM ``Sentence.existsReal #[← formulaExpr formula]
  | .forallIoc lower upper formula => do
      mkAppM ``Sentence.forallIoc
        #[← dyadicExpr lower, ← dyadicExpr upper, ← formulaExpr formula]
  | .existsIoc lower upper formula => do
      mkAppM ``Sentence.existsIoc
        #[← dyadicExpr lower, ← dyadicExpr upper, ← formulaExpr formula]

/-- Whether the literal `e` is the reifier's literal for `formula`: an atom
polynomial may be in either the `DensePoly.mk` form of a reflected atom or the
`ofCoeffs` form of a parsed one. The comparison is syntactic, so it never
unfolds a coefficient array; a shared literal is quoted once, and a repeat is
checked by comparing runtime formulas. -/
private meta partial def formulaMatches (formula : Formula) (e : Expr) :
    StateRefT (Std.HashMap Sym.ExprPtr Formula) MetaM Bool := do
  if let some known := (← get)[({ expr := e } : Sym.ExprPtr)]? then
    return known == formula
  let ok ← match formula, e.getAppFnArgs with
    | .atom atom, (``Formula.atom, #[a]) => do
        -- Quote only the form the literal uses.
        let reflected := match a.getAppFnArgs with
          | (``Atom.mk, #[p, _]) => p.isAppOf ``Hex.DensePoly.mk
          | _ => false
        let p ← if reflected then zpolyExpr atom.p else ofCoeffsExpr atom.p
        pure (e == (← mkAppM ``Formula.atom #[← mkAppM ``Atom.mk #[p, cmpExpr atom.cmp]]))
    | .tt, _ => pure (e == mkConst ``Formula.tt)
    | .ff, _ => pure (e == mkConst ``Formula.ff)
    | .not f, (``Formula.not, #[g]) => formulaMatches f g
    | .and l r, (``Formula.and, #[a, b]) => pure ((← formulaMatches l a) && (← formulaMatches r b))
    | .or l r, (``Formula.or, #[a, b]) => pure ((← formulaMatches l a) && (← formulaMatches r b))
    | .imp l r, (``Formula.imp, #[a, b]) => pure ((← formulaMatches l a) && (← formulaMatches r b))
    | .iff l r, (``Formula.iff, #[a, b]) => pure ((← formulaMatches l a) && (← formulaMatches r b))
    | _, _ => pure false
  if ok then modify (·.insert { expr := e } formula)
  return ok

/-- Whether the literal `e` is the reifier's literal for `sentence`, compared
syntactically as in `formulaMatches`. -/
meta def sentenceMatches (sentence : Sentence) (e : Expr) : MetaM Bool := do
  let run (f : Formula) (g : Expr) := (formulaMatches f g).run' {}
  match sentence, e.getAppFnArgs with
  | .forallReal f, (``Sentence.forallReal, #[g]) => run f g
  | .existsReal f, (``Sentence.existsReal, #[g]) => run f g
  | .forallIoc lo hi f, (``Sentence.forallIoc, #[a, b, g]) =>
      return a == (← dyadicExpr lo) && b == (← dyadicExpr hi) && (← run f g)
  | .existsIoc lo hi f, (``Sentence.existsIoc, #[a, b, g]) =>
      return a == (← dyadicExpr lo) && b == (← dyadicExpr hi) && (← run f g)
  | _, _ => return false

/-- Literal generalized Sturm recurrence step. -/
private meta def sturmStepExpr (step : SturmStep) : MetaM Expr := do
  mkAppM ``SturmStep.mk
    #[mkIntLit step.leftScale, ← zpolyExpr step.quotient,
      mkIntLit step.rightScale]

/-- Literal generalized Sturm replay. -/
private meta def sturmReplayExpr (replay : SturmReplay) : MetaM Expr := do
  let chain ← replay.chain.toList.mapM zpolyExpr
  let steps ← replay.steps.toList.mapM sturmStepExpr
  mkAppM ``SturmReplay.mk
    #[arrayLit (mkConst ``ZPoly) chain, mkIntLit replay.derivScale,
      arrayLit (mkConst ``SturmStep) steps]

/-- Literal carrier certificate. -/
private meta def carrierExpr (carrier : CarrierCert) : MetaM Expr := do
  mkAppM ``CarrierCert.mk
    #[← zpolyExpr carrier.carrier, ← zpolyExpr carrier.repeated,
      ← zpolyExpr carrier.derivPart, mkIntLit carrier.factorScale,
      mkIntLit carrier.derivScale, ← sturmReplayExpr carrier.replay]

/-- Literal generalized isolation certificate. -/
private meta def isolationsExpr (isolations : IsolationCert) : MetaM Expr := do
  let intervals ← isolations.intervals.toList.mapM intervalExpr
  mkAppM ``IsolationCert.mk
    #[arrayLit (mkConst ``DyadicInterval) intervals]

/-- Literal common-root certificate. -/
private meta def commonRootExpr (common : CommonRootCert) : MetaM Expr := do
  let replay ← common.replay.mapM sturmReplayExpr
  mkAppM ``CommonRootCert.mk
    #[← zpolyExpr common.gcd, ← zpolyExpr common.atomFactor,
      ← zpolyExpr common.carrierFactor, ← zpolyExpr common.atomCoeff,
      ← zpolyExpr common.carrierCoeff, mkIntLit common.scale,
      optionLit (mkConst ``SturmReplay) replay]

/-- Literal sign-matrix certificate. -/
private meta def signMatrixExpr (signs : SignMatrixCert) : MetaM Expr := do
  let commons ← signs.commonRoots.mapM commonRootExpr
  mkAppM ``SignMatrixCert.mk
    #[listLit (mkConst ``CommonRootCert) commons]

/-- Literal endpoint-order constructor. -/
private meta def rootCmpExpr : Separation.RootCmp → Expr
  | .lt => mkConst ``Separation.RootCmp.lt
  | .eq => mkConst ``Separation.RootCmp.eq
  | .gt => mkConst ``Separation.RootCmp.gt

/-- Literal size-indexed vector whose size proof reduces by reflexivity. -/
private meta def rootCmpVectorExpr {n : Nat}
    (values : Vector Separation.RootCmp n) : MetaM Expr := do
  let data := arrayLit (mkConst ``Separation.RootCmp)
    (values.toArray.toList.map rootCmpExpr)
  let size := mkNatLit n
  let proof ← mkAppM ``Eq.refl #[size]
  mkAppM ``Vector.mk #[data, proof]

/-- Literal bounded endpoint-comparison package. -/
private meta def iocCmpsExpr {n : Nat} (cmps : IocCmps n) : MetaM Expr := do
  mkAppM ``IocCmps.mk
    #[← rootCmpVectorExpr cmps.lower, ← rootCmpVectorExpr cmps.upper]

/-- Literal top-level replay certificate. -/
meta def certificateExpr : Certificate → MetaM Expr
  | .emptyIoc => return mkConst ``Certificate.emptyIoc
  | .constants => return mkConst ``Certificate.constants
  | .noRoots data => do
      let decomp ← mkAppM ``DecompCert.mk
        #[← carrierExpr data.carrier, ← isolationsExpr data.isolations]
      mkAppM ``Certificate.noRoots #[decomp]
  | .cells data => do
      let cmps ← data.iocCmps.mapM iocCmpsExpr
      let cells ← mkAppM ``CellsCert.mk
        #[← carrierExpr data.carrier, ← isolationsExpr data.isolations,
          ← signMatrixExpr data.signs,
          optionLit
            (mkApp (mkConst ``IocCmps) (mkNatLit data.isolations.intervals.size))
            cmps]
      mkAppM ``Certificate.cells #[cells]

/-- `⌈log₂ n⌉`, and `0` for `n ≤ 1`. -/
private meta def clog2 (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

/-- Bounds on the unreduced value `RealExpr.toRaw` computes, which the kernel
evaluates: the coefficient-list length, `⌈log₂⌉` of the largest numerator
coefficient magnitude, and `⌈log₂⌉` of the denominator. -/
private meta structure RawSize where
  length : Nat
  num : Nat
  den : Nat

/-- The bit limit on the unreduced numerators and denominators of kernel replay
is an *uninterruptible-evaluation guard*. The kernel evaluates
`RealExpr.toRaw` without reducing, each multiply or gcd as one big-integer
operation that neither heartbeats nor cancellation can stop, and repeated
squaring doubles the size per node. A reflected value past it is declined by
name before its polynomial is computed, and the front end tries the other
methods (issue #11435). A closed value past it that `norm_num` computes under
`maxClosedBits` is not reflected but left to the parser instead (issue #11865). -/
private meta def maxRawBits : Nat := 16384

/-- The name reported when `maxRawBits` declines. -/
private meta def rawName : String := "reflected coefficient bits (uninterruptible-evaluation guard)"

/-- The tag of the `maxRawBits` decline, so a closed value can fall back on it. -/
private meta def rawTag : Name := `Hex.RCF.rawBits

/-- The size of a raw sum or difference `(e·l ± d·m) / (d·e)`. -/
private meta def RawSize.sum (a b : RawSize) : RawSize :=
  ⟨max a.length b.length, max (a.num + b.den) (b.num + a.den) + 1, a.den + b.den⟩

/-- Decline a reflected value whose unreduced kernel numerators or denominators
are past `maxRawBits`. -/
private meta def RawSize.check (size : RawSize) : MetaM RawSize := do
  if size.num > maxRawBits || size.den > maxRawBits then
    throw <| .error (← getRef) <| .tagged rawTag m!"rcf: {rawName} exceeded: limit {maxRawBits}"
  return size

/-- The untagged message of a `RawSize.check` decline, if `e` is one. -/
private meta def rawDecline? : Exception → Option (Syntax × MessageData)
  | .error ref (.tagged tag msg) => if tag == rawTag then some (ref, msg) else none
  | _ => none

/-- Whether `norm_num` computes the closed real `e`, under the checks `scalarRat`
makes first. The probe leaves no state behind. -/
private meta def normNumComputes (e : Expr) : MetaM Bool := do
  if exceedsNodes e maxTreeNodes then return false
  checkClosedBits e
  let saved ← saveState
  try
    let eQ : Q(ℝ) := e
    discard <| Mathlib.Meta.NormNum.deriveRat eQ (_inst := q(inferInstance))
    return true
  catch err =>
    if err.isRuntime || err.isInterrupt then throw err
    return false
  finally saved.restore

/-- A reflected expression, its literal, and, unless a divisor is not a nonzero
constant, its exact rational polynomial (mirroring `RealExpr.toRaw`) with the
size of its unreduced kernel value. -/
private meta abbrev Reflected := RealExpr × Expr × Option (DensePoly Rat × RawSize)

/-- Reflections by source pointer, so a shared subterm is reflected once and
yields the same `RealExpr` and literal pointers. -/
private meta abbrev ReflectM := StateRefT (Std.HashMap Sym.ExprPtr (Option Reflected)) MetaM

/-- The canonical instances of the literal types: the `OfNat` instance
family, `Neg`, and (for `ℚ`) `HDiv`. The literal guards compare against these
rather than synthesizing, so local instances cannot change a literal's value. -/
private meta structure LitType where
  ty : Expr
  ofNat : Name
  neg : Option Expr

private meta def natType : LitType := ⟨mkConst ``Nat, ``instOfNatNat, none⟩
private meta def intType : LitType :=
  ⟨mkConst ``Int, ``instOfNat, some (q(-(2 : ℤ)) : Expr).getAppArgs[1]!⟩
private meta def ratType : LitType :=
  ⟨mkConst ``Rat, ``Rat.instOfNat, some (q(-(2 : ℚ)) : Expr).getAppArgs[1]!⟩

/-- The value of a numeral of type `t` with its canonical instance. -/
private meta def natLit? (t : LitType) (e : Expr) : Option Nat := do
  let (``OfNat.ofNat, #[_, .lit (.natVal n), _]) := e.getAppFnArgs | none
  let canonical := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) t.ty (mkRawNatLit n)
    (mkApp (mkConst t.ofNat) (mkRawNatLit n))
  if e == canonical then some n else none

/-- The value of an integer literal `n` or `-n` of type `t`. -/
private meta def intLit? (t : LitType) (e : Expr) : Option Int := do
  if let some n := natLit? t e then return n
  let (``Neg.neg, #[_, _, a]) := e.getAppFnArgs | none
  let n ← natLit? t a
  let neg ← t.neg
  if e == mkApp3 (mkConst ``Neg.neg [Level.zero]) t.ty neg a then some (-n) else none

/-- The value of a rational literal: an integer literal, a quotient `a / b` of
integer literals, or the negation `-(a / b)` of such a quotient. The
guard bounds the operands, which the kernel reduces, before dividing. -/
private meta def ratLit? (e : Expr) : MetaM (Option Rat) := do
  if let some z := intLit? ratType e then return some z
  let div := (q((1 : ℚ) / 2) : Expr).getAppArgs[3]!
  let quotient (e : Expr) : MetaM (Option Rat) := do
    let (``HDiv.hDiv, #[_, _, _, _, a, b]) := e.getAppFnArgs | return none
    let some m := intLit? ratType a | return none
    let some n := intLit? ratType b | return none
    let rat := mkConst ``Rat
    let u := Level.zero
    unless e == mkApp6 (mkConst ``HDiv.hDiv [u, u, u]) rat rat rat div a b do
      return none
    -- `(m / 0 : ℚ)` is `0` in Lean; the source's divisor guard `0 ≠ 0` fails instead.
    if n = 0 then throwError zeroDivisor
    discard <| RawSize.check ⟨1, clog2 m.natAbs, clog2 n.natAbs⟩
    return some ((m : Rat) / n)
  if let some q ← quotient e then return some q
  let (``Neg.neg, #[_, _, a]) := e.getAppFnArgs | return none
  let some q ← quotient a | return none
  let some neg := ratType.neg | return none
  let canonical := mkApp3 (mkConst ``Neg.neg [Level.zero]) (mkConst ``Rat) neg a
  return if e == canonical then some (-q) else none

mutual
/-- Reflect real polynomial syntax built from the canonical real instances.
`x` is the bound variable, or `none` for closed endpoints. Anything else,
including nonstandard instances, returns `none`, and the caller falls back to
the `simp`/`norm_num` reifier. A value past the caps is a terminal error: the
fallback would rebuild the same polynomial. The exception is a closed value,
one with no free variable, that `norm_num` computes: it returns `none`, and the
fallback computes it under `maxClosedBits`. -/
private meta partial def reflectCore (x : Option Expr) (source : Expr) :
    ReflectM (Option Reflected) := do
  if let some known := (← get)[({ expr := source } : Sym.ExprPtr)]? then return known
  let step := reflectStep x source.consumeMData
  let result ← if source.hasFVar then step else
    try step catch e =>
      let some (ref, msg) := rawDecline? e | throw e
      -- Untagged, so a closed parent does not probe again.
      unless ← normNumComputes source.consumeMData do throw (.error ref msg)
      pure none
  modify (·.insert { expr := source } result)
  return result

/-- One reflection step; operands are reflected through `reflectCore`. Sizes
are checked before the polynomial is computed. -/
private meta partial def reflectStep (x : Option Expr) (input : Expr) :
    ReflectM (Option Reflected) := do
  if let some x := x then
    if input == x then
      return some (.var, mkConst ``RealExpr.var,
        some (DensePoly.ofCoeffs #[(0 : Rat), 1], ⟨2, 0, 0⟩))
  let real := mkConst ``Real
  -- Divisors containing the variable are left to `parsePoly`, which rejects
  -- them even when they cancel to a constant.
  let closed (e : Expr) : Bool := x.all fun x => !mentions x e
  let constant (p : DensePoly Rat) : Option Rat :=
    if p.size = 1 then some (p.coeff 0) else none
  let binary (ctor : RealExpr → RealExpr → RealExpr) (name : Name)
      (size : RawSize → RawSize → RawSize)
      (poly : DensePoly Rat → DensePoly Rat → MetaM (Option (DensePoly Rat))) (a b : Expr) := do
    let some (ra, ea, va) ← reflectCore x a | return none
    let some (rb, eb, vb) ← reflectCore x b | return none
    let value ← match va, vb with
      | some (pa, sa), some (pb, sb) =>
          let sized ← (size sa sb).check
          pure <| (← poly pa pb).map (·, sized)
      | _, _ => pure none
    return some (ctor ra rb, mkApp2 (mkConst name) ea eb, value)
  match input.getAppFnArgs with
  | (``OfNat.ofNat, #[ty, .lit (.natVal n), _]) =>
      unless ty == real do return none
      if n = 0 then
        return if input == q((0 : ℝ)) then
            some (.zero, mkConst ``RealExpr.zero, some (0, ⟨0, 0, 0⟩))
          else none
      if n = 1 then
        return if input == q((1 : ℝ)) then
            some (.one, mkConst ``RealExpr.one, some (DensePoly.C 1, ⟨1, 0, 0⟩))
          else none
      unless input == (← mkNumeral real n) do return none
      let size ← RawSize.check ⟨1, clog2 n, 0⟩
      return some (.nat n, mkApp (mkConst ``RealExpr.nat) (mkRawNatLit n),
        some (DensePoly.C (n : Rat), size))
  | (``HAdd.hAdd, #[_, _, _, inst, a, b]) =>
      unless inst == (q((0 : ℝ) + 0) : Expr).getAppArgs[3]! do return none
      binary .add ``RealExpr.add RawSize.sum (fun p q => pure (some (p + q))) a b
  | (``HSub.hSub, #[_, _, _, inst, a, b]) =>
      unless inst == (q((0 : ℝ) - 0) : Expr).getAppArgs[3]! do return none
      binary .sub ``RealExpr.sub RawSize.sum (fun p q => pure (some (p - q))) a b
  | (``HMul.hMul, #[_, _, _, inst, a, b]) =>
      unless inst == (q((0 : ℝ) * 0) : Expr).getAppArgs[3]! do return none
      binary .mul ``RealExpr.mul
        (fun a b => ⟨if a.length = 0 then 0 else a.length + max b.length 1 - 1,
          a.num + b.num + clog2 (min a.length b.length), a.den + b.den⟩)
        (fun p q => return some (← mulPoly p q)) a b
  | (``HDiv.hDiv, #[_, _, _, inst, a, b]) =>
      unless inst == (q((0 : ℝ) / 0) : Expr).getAppArgs[3]! && closed b do return none
      binary .div ``RealExpr.div (fun a b => ⟨a.length, a.num + b.den, a.den + b.num⟩)
        (fun p q => pure do return DensePoly.scale (← constant q)⁻¹ p) a b
  | (``Neg.neg, #[_, inst, a]) =>
      unless inst == (q(-(0 : ℝ)) : Expr).getAppArgs[1]! do return none
      let some (ra, ea, va) ← reflectCore x a | return none
      return some (.neg ra, mkApp (mkConst ``RealExpr.neg) ea, va.map fun (p, s) => (-p, s))
  | (``Inv.inv, #[_, inst, a]) =>
      unless inst == (q((0 : ℝ)⁻¹) : Expr).getAppArgs[1]! && closed a do return none
      let some (ra, ea, va) ← reflectCore x a | return none
      let value ← match va with
        | some (p, s) =>
            let sized ← RawSize.check ⟨1, s.den, s.num⟩
            pure <| (constant p).map fun c => (DensePoly.C c⁻¹, sized)
        | none => pure none
      return some (.inv ra, mkApp (mkConst ``RealExpr.inv) ea, value)
  | (``HPow.hPow, #[_, _, _, inst, a, k]) =>
      unless inst == (q((0 : ℝ) ^ (0 : ℕ)) : Expr).getAppArgs[3]! do return none
      let some n ← getNatValue? k | return none
      let some (ra, ea, va) ← reflectCore x a | return none
      let value ← match va with
        | some (p, s) =>
            let size : RawSize :=
              if n = 0 then ⟨1, 0, 0⟩
              else if s.length ≤ 1 then ⟨s.length, n * s.num, n * s.den⟩
              else ⟨n * (s.length - 1) + 1, n * (s.num + clog2 s.length), n * s.den⟩
            let sized ← size.check
            pure (some (← powPoly p n, sized))
        | none => pure none
      return some (.pow ra n, mkApp2 (mkConst ``RealExpr.pow) ea (mkRawNatLit n), value)
  | (``OfScientific.ofScientific, #[ty, inst, .lit (.natVal m), sign, .lit (.natVal e)]) =>
      unless ty == real && inst == (q((0.5 : ℝ)) : Expr).getAppArgs[1]! do return none
      let neg ← match sign.constName? with
        | some ``Bool.true => pure true
        | some ``Bool.false => pure false
        | _ => return none
      -- `⌈log₂ 10⌉ · e` bounds the bits of `10 ^ e` before it is computed.
      let tenBits := 4 * e
      let size ← RawSize.check
        (if neg then ⟨1, clog2 m, tenBits⟩ else ⟨1, clog2 m + tenBits, 0⟩)
      let value : Rat := if neg then (m : Rat) / (10 ^ e : Nat) else ((m * 10 ^ e : Nat) : Rat)
      return some (.sci m neg e,
        mkApp3 (mkConst ``RealExpr.sci) (mkRawNatLit m) sign (mkRawNatLit e),
        some (DensePoly.C value, size))
  | (``Nat.cast, #[ty, inst, n]) =>
      unless ty == real && inst == (q(((0 : ℕ) : ℝ)) : Expr).getAppArgs[1]! do return none
      let some k := natLit? natType n | return none
      let size ← RawSize.check ⟨1, clog2 k, 0⟩
      return some (.nat k, mkApp (mkConst ``RealExpr.nat) n, some (DensePoly.C (k : Rat), size))
  | (``Int.cast, #[ty, inst, z]) =>
      unless ty == real && inst == (q(((0 : ℤ) : ℝ)) : Expr).getAppArgs[1]! do return none
      let some v := intLit? intType z | return none
      let size ← RawSize.check ⟨1, clog2 v.natAbs, 0⟩
      return some (.int v, mkApp (mkConst ``RealExpr.int) z, some (DensePoly.C (v : Rat), size))
  | (``Rat.cast, #[ty, inst, r]) =>
      unless ty == real && inst == (q(((0 : ℚ) : ℝ)) : Expr).getAppArgs[1]! do return none
      let some v ← ratLit? r | return none
      let size ← RawSize.check ⟨1, clog2 v.num.natAbs, clog2 v.den⟩
      return some (.rat v, mkApp (mkConst ``RealExpr.rat) r, some (DensePoly.C v, size))
  | _ => return none
end

/-- Reflect both sides of a comparison, sharing their reflections. -/
private meta def reflect? (x : Option Expr) (inputs : Array Expr) :
    MetaM (Option (Array Reflected)) :=
  (do
    let mut out := #[]
    for input in inputs do
      let some r ← reflectCore x input | return none
      out := out.push r
    return some out : ReflectM _).run' {}

/-- `Eq.refl true`, the kernel-checked proof of an accepted reflection. -/
private meta def reflTrue : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Reflect one closed endpoint and prove its dyadic literal equal to it. -/
private meta def reflectEndpoint? (source : Expr) : MetaM (Option (Dyadic × Expr × Expr)) := do
  let some #[(_, e, some (p, _))] ← reflect? none #[source] | return none
  if p.size > 1 then return none
  let q := p.coeff 0
  let shift := q.den.log2
  unless q.den = 2 ^ shift do return none
  let value := Dyadic.ofInt q.num >>> (Int.ofNat shift)
  let literal ← dyadicExpr value
  let proof :=
    if q.den = 1 then
      mkApp3 (mkConst ``RealExpr.endpoint_int) e (mkIntLit q.num) reflTrue
    else
      mkApp4 (mkConst ``RealExpr.endpoint_shift) e (mkIntLit q.num) (mkRawNatLit shift) reflTrue
  let type ← mkEq (← mkAppM ``HexRealRootsTheory.Dyadic.toReal #[literal]) source
  return some (value, literal, ← mkExpectedTypeHint proof type)

/-- Discharge one proposed polynomial evaluation identity with the kernel ring
normalizer. -/
private meta def proveRing (type : Expr) : MetaM Expr := do
  let goal ← mkFreshExprMVar type
  let goals ← Lean.Elab.runTactic' goal.mvarId! (← `(tactic| rcf_ring))
  unless goals.isEmpty do
    throwError "rcf: failed to certify the normalized polynomial identity{indentExpr type}"
  instantiateMVars goal

/-- Reify one comparison atom and certify its scaled evaluation identity. -/
private meta def reifyAtom (x source : Expr) (cmp : Cmp)
    (lhs rhs : Expr) : RecognitionM FormulaResult := do
  let realType := mkConst ``Real
  unless ← isDefEq (← inferType lhs) realType do
    throwError "rcf: comparison operand is not real{indentExpr lhs}"
  unless ← isDefEq (← inferType rhs) realType do
    throwError "rcf: comparison operand is not real{indentExpr rhs}"
  -- Reflective path: a canonical real comparison of `RealExpr` syntax with an
  -- exact rational value. Anything else falls back to `parsePoly`, `rcf_ring`
  -- and the agreement check below.
  let reflected? ← do
    let true := canonicalCmp source | pure none
    let some #[(_, el, pl), (_, er, pr)] ← reflect? (some x) #[lhs, rhs] | pure none
    let some ((pl, sl), (pr, sr)) := (do return (← pl, ← pr) : Option _) | pure none
    discard <| (sl.sum sr).check
    pure (some (pl - pr, mkApp2 (mkConst ``RealExpr.sub) el er))
  let rational ← match reflected? with
    | some (p, _) => pure p
    | none =>
        let p ← parsePoly x 16 lhs rhs
        -- `rcf_ring` proves this identity by walking the comparison as a tree.
        if exceedsNodes source maxTreeNodes then
          throwError "rcf: a comparison outside the reflected syntax expands to more than \
            {maxTreeNodes} syntax nodes"
        pure p
  let (scale, polynomial) := clearPoly rational
  let atom : Atom := { p := polynomial, cmp }
  -- `rcf_ring` rewrites only the `ofCoeffs` form, so a parsed atom keeps it and
  -- still costs the kernel the trimming depth of half its coefficient count.
  let polynomialE ← if reflected?.isSome then zpolyExpr polynomial else ofCoeffsExpr polynomial
  let atomE ← mkAppM ``Atom.mk #[polynomialE, cmpExpr cmp]
  let formulaE ← mkAppM ``Formula.atom #[atomE]
  let xQ : Q(ℝ) := x
  let lhsQ : Q(ℝ) := lhs
  let rhsQ : Q(ℝ) := rhs
  let polynomialQ : Q(ZPoly) := polynomialE
  let scaleQ : Q(Nat) := mkNatLit scale
  let hevalType : Q(Prop) :=
    q(Polynomial.aeval $xQ (HexPolyZTheory.toPolynomial $polynomialQ) =
      ($scaleQ : ℝ) * ($lhsQ - $rhsQ))
  let heval ← match reflected? with
    | some (_, e) =>
        -- The kernel evaluates `check` and unfolds `denote x e` to `lhs - rhs`.
        mkExpectedTypeHint
          (mkApp5 (mkConst ``RealExpr.check_sound) x e polynomialE (mkNatLit scale) reflTrue)
          hevalType
    | none => proveRing hevalType
  let positiveType : Q(Prop) := q(0 < $scaleQ)
  let positive ← mkDecideProof positiveType
  let proof := mkAppN (mkConst ``Atom.toProp_iff_natScale)
    #[polynomialE, cmpExpr cmp, x, lhs, rhs, mkNatLit scale, positive, heval]
  let expected ← mkAppM ``Iff #[← mkAppM ``Formula.toProp #[formulaE, x], source]
  -- A reflected atom is checked by the kernel only. Keeping the
  -- elaboration-time agreement check below for it measured 2–21% more
  -- elaboration time (HexRCF/SPEC/hex-rcf.md, Performance).
  if reflected?.isSome then
    return { formula := .atom atom, expr := formulaE,
             proof := ← mkExpectedTypeHint proof expected }
  unless ← isDefEq (← inferType proof) expected do
    throwError "rcf: internal comparison equivalence mismatch"
  return { formula := .atom atom, expr := formulaE, proof := proof }

/-- Expanded formula size cap: the runtime formula is a tree, so a shared
proposition counts once per occurrence. -/
private meta def maxFormulaNodes : Nat := 20000

/-- Reified formulas by source pointer, with their expanded sizes, so a shared
proposition and its atoms are reified once. -/
private meta abbrev FormulaM :=
  StateRefT (Std.HashMap Sym.ExprPtr (FormulaResult × Nat)) RecognitionM

mutual
/-- Reify through the pointer cache, declining past `maxFormulaNodes`. -/
private meta partial def formulaCore (x source : Expr) : FormulaM (FormulaResult × Nat) := do
  if let some known := (← get)[({ expr := source } : Sym.ExprPtr)]? then return known
  let result ← formulaStep x source
  if result.2 > maxFormulaNodes then
    throwError "rcf: the formula has more than {maxFormulaNodes} connectives and atoms"
  modify (·.insert { expr := source } result)
  return result

/-- Reify a Boolean formula under one real bound variable, with its expanded
size. Subformulas are reified through `formulaCore`. -/
private meta partial def formulaStep (x source : Expr) : FormulaM (FormulaResult × Nat) := do
  if let some (cmp, lhs, rhs) := comparison? source then
    return (← reifyAtom x source cmp lhs rhs, 1)
  let source := source.consumeMData
  match source.getAppFnArgs with
  | (``True, #[]) =>
      let proof := mkApp (mkConst ``Iff.rfl) source
      return ({ formula := .tt, expr := mkConst ``Formula.tt, proof := proof }, 1)
  | (``False, #[]) =>
      let proof := mkApp (mkConst ``Iff.rfl) source
      return ({ formula := .ff, expr := mkConst ``Formula.ff, proof := proof }, 1)
  | (``Not, #[body]) =>
      let (result, size) ← formulaCore x body
      let expr ← mkAppM ``Formula.not #[result.expr]
      let proof ← mkAppM ``not_congr #[result.proof]
      let formula := Formula.not result.formula
      return ({ formula := formula, expr := expr, proof := proof }, size + 1)
  | (``And, #[left, right]) =>
      let (leftResult, leftSize) ← formulaCore x left
      let (rightResult, rightSize) ← formulaCore x right
      let expr ← mkAppM ``Formula.and #[leftResult.expr, rightResult.expr]
      let proof ← mkAppM ``and_congr #[leftResult.proof, rightResult.proof]
      let formula := Formula.and leftResult.formula rightResult.formula
      return ({ formula := formula, expr := expr, proof := proof }, leftSize + rightSize + 1)
  | (``Or, #[left, right]) =>
      let (leftResult, leftSize) ← formulaCore x left
      let (rightResult, rightSize) ← formulaCore x right
      let expr ← mkAppM ``Formula.or #[leftResult.expr, rightResult.expr]
      let proof ← mkAppM ``or_congr #[leftResult.proof, rightResult.proof]
      let formula := Formula.or leftResult.formula rightResult.formula
      return ({ formula := formula, expr := expr, proof := proof }, leftSize + rightSize + 1)
  | (``Iff, #[left, right]) =>
      let (leftResult, leftSize) ← formulaCore x left
      let (rightResult, rightSize) ← formulaCore x right
      let expr ← mkAppM ``Formula.iff #[leftResult.expr, rightResult.expr]
      let proof ← mkAppM ``iff_congr #[leftResult.proof, rightResult.proof]
      let formula := Formula.iff leftResult.formula rightResult.formula
      return ({ formula := formula, expr := expr, proof := proof }, leftSize + rightSize + 1)
  | (``Exists, _) =>
      throwError "rcf: the univariate method reads one quantifier at the head; the body has another"
  | _ =>
      match source with
      | .forallE _ domain body _ =>
          unless ← isDefEq (← inferType domain) (mkSort Level.zero) do
            throwError "rcf: more than one variable or a nested quantifier is unsupported"
          if body.hasLooseBVar 0 then
            throwError "rcf: more than one variable or a nested quantifier is unsupported"
          let (leftResult, leftSize) ← formulaCore x domain
          let (rightResult, rightSize) ← formulaCore x body
          let expr ← mkAppM ``Formula.imp #[leftResult.expr, rightResult.expr]
          let proof ← mkAppM ``imp_congr #[leftResult.proof, rightResult.proof]
          let formula := Formula.imp leftResult.formula rightResult.formula
          return ({ formula := formula, expr := expr, proof := proof }, leftSize + rightSize + 1)
      | _ => throwError "rcf: unsupported proposition in the quantifier body{indentExpr source}"
end

/-- Reify a Boolean formula under one real bound variable. -/
private meta def reifyFormula (x source : Expr) : RecognitionM FormulaResult :=
  return (← (formulaCore x source).run' {}).1

/-- Runtime and literal forms of a reflected sentence, together with its
checked equivalence to the source goal. -/
meta structure SentenceResult where
  /-- The reflected sentence used by compiled certificate construction. -/
  sentence : Sentence
  /-- The literal expression representing `sentence` in the generated proof. -/
  expr : Expr
  /-- A proof that `sentence` is equivalent to the source goal. -/
  proof : Expr

/-- Recognize membership in a standard two-ended interval without unfolding it
to inequalities. -/
private meta def intervalMembership? (x membership : Expr) :
    Option (Name × Expr × Expr) :=
  match membership.consumeMData.getAppFnArgs with
  | (``Membership.mem, #[_, _, _, set, point]) =>
      if point != x then none else
        match set.consumeMData.getAppFnArgs with
        | (kind, #[_, _, a, b]) => some (kind, a, b)
        | _ => none
  | _ => none

/-- Explain the supported rewrites for the two common unsupported interval
conventions. -/
private meta def rejectInterval (kind : Name) (universal : Bool) :
    MetaM SentenceResult := do
  if kind == ``Set.Icc then
    if universal then
      throwError "rcf: Set.Icc quantifiers are unsupported. Rewrite
  ∀ x ∈ Set.Icc a b, φ x
as
  (a ≤ b → φ a) ∧ ∀ x ∈ Set.Ioc a b, φ x"
    else
      throwError "rcf: Set.Icc quantifiers are unsupported. Rewrite
  ∃ x ∈ Set.Icc a b, φ x
as
  a ≤ b ∧ (φ a ∨ ∃ x ∈ Set.Ioc a b, φ x)"
  else if kind == ``Set.Ioo then
    if universal then
      throwError "rcf: Set.Ioo quantifiers are unsupported. Rewrite
  ∀ x ∈ Set.Ioo a b, φ x
as
  ∀ x ∈ Set.Ioc a b, x ≠ b → φ x"
    else
      throwError "rcf: Set.Ioo quantifiers are unsupported. Rewrite
  ∃ x ∈ Set.Ioo a b, φ x
as
  ∃ x ∈ Set.Ioc a b, φ x ∧ x ≠ b"
  else
    throwError "rcf: only Set.Ioc bounded quantifiers are supported"

/-- Convert an exact rational endpoint to a dyadic, rejecting every other
denominator instead of approximating it. -/
private meta def ratDyadic (q : Rat) : MetaM Dyadic := do
  let shift := q.den.log2
  -- A power-of-two test that builds no power: `2 ^ shift` panics natively for a
  -- shift of `2 ^ 32` or more.
  unless q.den &&& (q.den - 1) == 0 do
    throwError "rcf: bounded endpoints must be dyadic rationals. Got {renderRat q}"
  return Dyadic.ofInt q.num >>> (Int.ofNat shift)

/-- Certify that a literal dyadic denotes the source rational real endpoint. -/
private meta def proveEndpoint (dyadicExpr source : Expr) : MetaM Expr := do
  let lhs ← mkAppM ``HexRealRootsTheory.Dyadic.toReal #[dyadicExpr]
  let type ← mkAppM ``Eq #[lhs, source]
  let goal ← mkFreshExprMVar type
  let goals ← Lean.Elab.runTactic' goal.mvarId!
    (← `(tactic|
      (simp only [HexRealRootsTheory.toReal_ofInt,
          HexRealRootsTheory.toReal_ofInt_shiftRight] <;>
       push_cast <;>
       norm_num)))
  unless goals.isEmpty do
    throwError "rcf: failed to certify a dyadic endpoint{indentExpr source}"
  instantiateMVars goal

/-- A dyadic endpoint, its literal and a proof that the literal denotes the
source, reflectively when possible. -/
private meta def endpoint (source : Expr) : MetaM (Dyadic × Expr × Expr) := do
  if let some result ← reflectEndpoint? source then return result
  let value ← ratDyadic (← endpointRat source)
  let literal ← dyadicExpr value
  return (value, literal, ← proveEndpoint literal source)

/-- Check the final sentence equivalence before returning it to the tactic. -/
private meta def finishSentence (source : Expr) (sentence : Sentence)
    (expr proof : Expr) : MetaM SentenceResult := do
  let reflected ← mkAppM ``Sentence.toProp #[expr]
  let expected ← mkAppM ``Iff #[reflected, source]
  unless ← isDefEq (← inferType proof) expected do
    throwError "rcf: internal quantified-sentence equivalence mismatch"
  return { sentence, expr, proof }

/-- Reify a universal sentence, preferring the exact `Set.Ioc` shape before
treating implication as an ordinary Boolean connective. -/
private meta def reifyForall (source domain body : Expr) : RecognitionM SentenceResult := do
  unless ← isDefEq domain (mkConst ``Real) do
    throwError "rcf: the quantified variable must have type Real"
  ExceptT.mk <| withLocalDeclD `x domain fun x => ExceptT.run do
    let instantiated := body.instantiate1 x
    if let .forallE _ membership consequent _ := instantiated.consumeMData then
      if !consequent.hasLooseBVar 0 then
        if let some (kind, aSource, bSource) := intervalMembership? x membership then
          unless kind == ``Set.Ioc do
            return ← rejectInterval kind true
          let (aValue, aExpr, ha) ← endpoint aSource
          let (bValue, bExpr, hb) ← endpoint bSource
          let formula ← reifyFormula x consequent
          let sentence := Sentence.forallIoc aValue bValue formula.formula
          let expr ← mkAppM ``Sentence.forallIoc #[aExpr, bExpr, formula.expr]
          let formulaProof ← mkLambdaFVars #[x] formula.proof
          let predicate ← mkLambdaFVars #[x] consequent
          let proof := mkAppN (mkConst ``Sentence.forallIoc_iff)
            #[aExpr, bExpr, aSource, bSource, formula.expr, predicate,
              ha, hb, formulaProof]
          return ← finishSentence source sentence expr proof
    let formula ← reifyFormula x instantiated
    let sentence := Sentence.forallReal formula.formula
    let expr ← mkAppM ``Sentence.forallReal #[formula.expr]
    let formulaProof ← mkLambdaFVars #[x] formula.proof
    let predicate ← mkLambdaFVars #[x] instantiated
    let proof := mkAppN (mkConst ``Sentence.forallReal_iff)
      #[formula.expr, predicate, formulaProof]
    return ← finishSentence source sentence expr proof

/-- Reify an existential sentence, recognizing an `Ioc` membership conjunct
before the quantifier-free body. -/
private meta def reifyExists (source domain predicate : Expr) : RecognitionM SentenceResult := do
  unless ← isDefEq domain (mkConst ``Real) do
    throwError "rcf: the quantified variable must have type Real"
  let .lam _ binderType body _ := predicate.consumeMData
    | throwError "rcf: malformed existential predicate"
  unless ← isDefEq binderType domain do
    throwError "rcf: malformed existential binder"
  ExceptT.mk <| withLocalDeclD `x domain fun x => ExceptT.run do
    let instantiated := body.instantiate1 x
    if let (``And, #[membership, consequent]) :=
        instantiated.consumeMData.getAppFnArgs then
      if let some (kind, aSource, bSource) := intervalMembership? x membership then
        unless kind == ``Set.Ioc do
          return ← rejectInterval kind false
        let (aValue, aExpr, ha) ← endpoint aSource
        let (bValue, bExpr, hb) ← endpoint bSource
        let formula ← reifyFormula x consequent
        let sentence := Sentence.existsIoc aValue bValue formula.formula
        let expr ← mkAppM ``Sentence.existsIoc #[aExpr, bExpr, formula.expr]
        let formulaProof ← mkLambdaFVars #[x] formula.proof
        let predicate ← mkLambdaFVars #[x] consequent
        let proof := mkAppN (mkConst ``Sentence.existsIoc_iff)
          #[aExpr, bExpr, aSource, bSource, formula.expr, predicate,
            ha, hb, formulaProof]
        return ← finishSentence source sentence expr proof
    let formula ← reifyFormula x instantiated
    let sentence := Sentence.existsReal formula.formula
    let expr ← mkAppM ``Sentence.existsReal #[formula.expr]
    let formulaProof ← mkLambdaFVars #[x] formula.proof
    let predicateExpr ← mkLambdaFVars #[x] instantiated
    let proof := mkAppN (mkConst ``Sentence.existsReal_iff)
      #[formula.expr, predicateExpr, formulaProof]
    return ← finishSentence source sentence expr proof

/-- Reify one singly quantified real sentence, distinguishing unsupported
closed coefficients from terminal syntax, proof and resource errors. -/
meta def recognizeSentence (source : Expr) : ExceptT UnsupportedCoefficient MetaM SentenceResult := do
  -- Before any coefficient is declined to a handler, so the guard ends `rcf`
  -- whichever coefficient a handler would evaluate.
  checkClosedBits source
  checkDivisors source
  let source := source.consumeMData
  match source with
  | .forallE _ domain body _ => reifyForall source domain body
  | _ =>
      match source.getAppFnArgs with
      | (``Exists, #[domain, predicate]) => reifyExists source domain predicate
      | _ => throwError "rcf: expected one universal or existential real quantifier"

/-- Reify a rational sentence, reporting unsupported coefficients as diagnostics
for callers that do not participate in optional handler dispatch. -/
meta def reifySentence (source : Expr) : MetaM SentenceResult := do
  match ← (recognizeSentence source).run with
  | .ok result => return result
  | .error reason => throwError reason.message

end Reify

end Hex.RCF
