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
public meta import HexRealFormulaTheory.Reify

/-!
# Purification of non-polynomial terms

The polynomial methods `psatz`, `virtual_subst`, `nra` and `cad` read only polynomial arithmetic.
Before the front-end gives up on a goal, it *purifies* it: each real term outside that grammar
becomes a fresh real variable `ρᵢ`, and a hypothesis states the term's defining polynomial
constraint.

* `a / b`, `b⁻¹`, `√e`, `|e|`, `max a b`, `min a b` and `x ^ (k : ℝ)` for a literal natural `k`
  are *interpreted*: the constraint has exactly one solution, the value of the term, so
  purification by these alone loses nothing. Lean's conventions are part of the constraint:
  `a / 0 = 0`, `0⁻¹ = 0` and `√e = 0` for `e < 0`.
* Every other real term outside the grammar, such as `f x`, `‖v‖`, `↑n`, `Real.log x` or `x ^ y`
  with a real `y`, is *opaque*: it becomes a variable with at most a valid bound (`0 ≤ ↑n`,
  `0 < Real.exp x`, bounds on `π`, signs of powers). This is a weakening.

A term that mentions a variable bound inside the target, under an `∃` or a nested quantifier,
cannot become a variable. When it is `|e|`, `max a b` or `min a b`, each comparison holding it
is rewritten by an equivalence instead (`expandBound`); other such terms stay.

A proof of the purified goal proves the original goal by instantiating the fresh variables with
the terms; the methods still close it only through their own certificates. A failure after
purification is not a verdict about the original goal.
-/

public section

namespace Hex.RealTactic.Purify

/-! ## Defining constraints

Each lemma takes the term `t` with an equation `t = …` to the operation, so that its constraint
states `t` exactly as it occurs in the goal. The front-end closes the equation by `rfl` once it
has checked that the term is definitionally the operation of the lemma. -/

/-- The defining constraint of `t = a / b`, with Lean's convention `a / 0 = 0`. -/
theorem div_graph (a b t : ℝ) (h : t = a / b) : (b ≠ 0 ∧ t * b = a) ∨ (b = 0 ∧ t = 0) := by
  subst h
  by_cases hb : b = 0
  · exact Or.inr ⟨hb, by simp [hb]⟩
  · exact Or.inl ⟨hb, div_mul_cancel₀ a hb⟩

/-- The defining constraint of `t = a / b` when `b ≠ 0` is known. -/
theorem div_graph_of_ne (a b t : ℝ) (h : t = a / b) (hb : b ≠ 0) : b ≠ 0 ∧ t * b = a :=
  ⟨hb, h ▸ div_mul_cancel₀ a hb⟩

/-- The defining constraint of `t = b⁻¹`, with Lean's convention `0⁻¹ = 0`. -/
theorem inv_graph (b t : ℝ) (h : t = b⁻¹) : (b ≠ 0 ∧ t * b = 1) ∨ (b = 0 ∧ t = 0) := by
  subst h
  by_cases hb : b = 0
  · exact Or.inr ⟨hb, by simp [hb]⟩
  · exact Or.inl ⟨hb, inv_mul_cancel₀ hb⟩

/-- The defining constraint of `t = b⁻¹` when `b ≠ 0` is known. -/
theorem inv_graph_of_ne (b t : ℝ) (h : t = b⁻¹) (hb : b ≠ 0) : b ≠ 0 ∧ t * b = 1 :=
  ⟨hb, h ▸ inv_mul_cancel₀ hb⟩

/-- The defining constraint of `t = √e`, with `√e = 0` for `e < 0`. -/
theorem sqrt_graph (e t : ℝ) (h : t = √e) : 0 ≤ t ∧ (t ^ 2 = e ∨ (e < 0 ∧ t = 0)) := by
  subst h
  refine ⟨Real.sqrt_nonneg e, ?_⟩
  by_cases he : 0 ≤ e
  · exact Or.inl (Real.sq_sqrt he)
  · exact Or.inr ⟨lt_of_not_ge he, Real.sqrt_eq_zero_of_nonpos (le_of_lt (lt_of_not_ge he))⟩

/-- The defining constraint of `t = √e` when `0 ≤ e` is known. -/
theorem sqrt_graph_of_nonneg (e t : ℝ) (h : t = √e) (he : 0 ≤ e) : 0 ≤ e ∧ 0 ≤ t ∧ t ^ 2 = e :=
  h ▸ ⟨he, Real.sqrt_nonneg e, Real.sq_sqrt he⟩

/-- The defining constraint of `t = |e|`. -/
theorem abs_graph (e t : ℝ) (h : t = |e|) : (0 ≤ e ∧ t = e) ∨ (e < 0 ∧ t = -e) := by
  subst h
  by_cases he : 0 ≤ e
  · exact Or.inl ⟨he, abs_of_nonneg he⟩
  · exact Or.inr ⟨lt_of_not_ge he, abs_of_neg (lt_of_not_ge he)⟩

/-- The defining constraint of `t = max a b`. -/
theorem max_graph (a b t : ℝ) (h : t = max a b) : (b ≤ a ∧ t = a) ∨ (a < b ∧ t = b) := by
  subst h
  by_cases hab : b ≤ a
  · exact Or.inl ⟨hab, max_eq_left hab⟩
  · exact Or.inr ⟨lt_of_not_ge hab, max_eq_right (le_of_lt (lt_of_not_ge hab))⟩

/-- The defining constraint of `t = min a b`. -/
theorem min_graph (a b t : ℝ) (h : t = min a b) : (a ≤ b ∧ t = a) ∨ (b < a ∧ t = b) := by
  subst h
  by_cases hab : a ≤ b
  · exact Or.inl ⟨hab, min_eq_left hab⟩
  · exact Or.inr ⟨lt_of_not_ge hab, min_eq_right (le_of_lt (lt_of_not_ge hab))⟩

/-- A real power `x ^ y` with `y` a natural number `k` is the monoid power `x ^ k`. -/
theorem rpow_nat_graph (x y t : ℝ) (k : ℕ) (h : t = x ^ y) (hy : y = k) : t = x ^ k := by
  rw [h, hy, Real.rpow_natCast]

/-- The sign facts of `t = x ^ y` for a real exponent: `0 ≤ t` if `0 ≤ x`, `0 < t` if `0 < x`. -/
theorem rpow_bound (x y t : ℝ) (h : t = x ^ y) : (x < 0 ∨ 0 ≤ t) ∧ (x ≤ 0 ∨ 0 < t) := by
  subst h
  refine ⟨?_, ?_⟩
  · by_cases hx : 0 ≤ x
    · exact Or.inr (Real.rpow_nonneg hx y)
    · exact Or.inl (lt_of_not_ge hx)
  · by_cases hx : 0 < x
    · exact Or.inr (Real.rpow_pos_of_pos hx y)
    · exact Or.inl (le_of_not_gt hx)

/-- The sign facts of `t = x ^ n`: `0 ≤ t` if `0 ≤ x`, and `0 < t` if `0 < x`. -/
theorem pow_bound (x : ℝ) (n : ℕ) (t : ℝ) (h : t = x ^ n) : (x < 0 ∨ 0 ≤ t) ∧ (x ≤ 0 ∨ 0 < t) := by
  subst h
  refine ⟨?_, ?_⟩
  · by_cases hx : 0 ≤ x
    · exact Or.inr (pow_nonneg hx n)
    · exact Or.inl (lt_of_not_ge hx)
  · by_cases hx : 0 < x
    · exact Or.inr (pow_pos hx n)
    · exact Or.inl (le_of_not_gt hx)

/-- A natural number cast to `ℝ` is nonnegative. -/
theorem natCast_bound (n : ℕ) (t : ℝ) (h : t = n) : 0 ≤ t := h ▸ Nat.cast_nonneg n

/-- `Real.exp` is positive. -/
theorem exp_bound (x t : ℝ) (h : t = Real.exp x) : 0 < t := h ▸ Real.exp_pos x

/-! ## Expansion under binders

A comparison that holds `|t|`, `max a b` or `min a b` in a variable bound inside the goal is
rewritten by an equivalence: directly, when the term is a whole side of `<` or `≤`, and otherwise
by the case split of the term's defining constraint. The statements are over `ℝ` under the
instances the goal elaborates to. -/

namespace Expand

/-- `|t| < d` as two comparisons. -/
theorem abs_lt (t d : ℝ) : |t| < d ↔ -d < t ∧ t < d := _root_.abs_lt

/-- `|t| ≤ d` as two comparisons. -/
theorem abs_le (t d : ℝ) : |t| ≤ d ↔ -d ≤ t ∧ t ≤ d := _root_.abs_le

/-- `d < |t|` as two comparisons. -/
theorem lt_abs (d t : ℝ) : d < |t| ↔ d < t ∨ d < -t := _root_.lt_abs

/-- `d ≤ |t|` as two comparisons. -/
theorem le_abs (d t : ℝ) : d ≤ |t| ↔ d ≤ t ∨ d ≤ -t := _root_.le_abs

/-- `max a b < d` as two comparisons. -/
theorem max_lt (a b d : ℝ) : max a b < d ↔ a < d ∧ b < d := max_lt_iff

/-- `max a b ≤ d` as two comparisons. -/
theorem max_le (a b d : ℝ) : max a b ≤ d ↔ a ≤ d ∧ b ≤ d := max_le_iff

/-- `d < max a b` as two comparisons. -/
theorem lt_max (d a b : ℝ) : d < max a b ↔ d < a ∨ d < b := lt_max_iff

/-- `d ≤ max a b` as two comparisons. -/
theorem le_max (d a b : ℝ) : d ≤ max a b ↔ d ≤ a ∨ d ≤ b := le_max_iff

/-- `min a b < d` as two comparisons. -/
theorem min_lt (a b d : ℝ) : min a b < d ↔ a < d ∨ b < d := min_lt_iff

/-- `min a b ≤ d` as two comparisons. -/
theorem min_le (a b d : ℝ) : min a b ≤ d ↔ a ≤ d ∨ b ≤ d := min_le_iff

/-- `d < min a b` as two comparisons. -/
theorem lt_min (d a b : ℝ) : d < min a b ↔ d < a ∧ d < b := lt_min_iff

/-- `d ≤ min a b` as two comparisons. -/
theorem le_min (d a b : ℝ) : d ≤ min a b ↔ d ≤ a ∧ d ≤ b := le_min_iff

/-- A statement about `|t|`, split on the sign of `t`, as in `abs_graph`. -/
theorem abs_split (P : ℝ → Prop) (t : ℝ) : P |t| ↔ (0 ≤ t ∧ P t) ∨ (t < 0 ∧ P (-t)) := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
    exact ⟨fun p => .inl ⟨h, p⟩, fun q => q.elim (·.2) fun q => absurd h (not_le.mpr q.1)⟩
  · rw [abs_of_neg h]
    exact ⟨fun p => .inr ⟨h, p⟩, fun q => q.elim (fun q => absurd h (not_lt.mpr q.1)) (·.2)⟩

/-- A statement about `max a b`, split on the order of `a` and `b`, as in `max_graph`. -/
theorem max_split (P : ℝ → Prop) (a b : ℝ) :
    P (max a b) ↔ (b ≤ a ∧ P a) ∨ (a < b ∧ P b) := by
  rcases le_or_gt b a with h | h
  · rw [max_eq_left h]
    exact ⟨fun p => .inl ⟨h, p⟩, fun q => q.elim (·.2) fun q => absurd h (not_le.mpr q.1)⟩
  · rw [max_eq_right h.le]
    exact ⟨fun p => .inr ⟨h, p⟩, fun q => q.elim (fun q => absurd h (not_lt.mpr q.1)) (·.2)⟩

/-- A statement about `min a b`, split on the order of `a` and `b`, as in `min_graph`. -/
theorem min_split (P : ℝ → Prop) (a b : ℝ) :
    P (min a b) ↔ (a ≤ b ∧ P a) ∨ (b < a ∧ P b) := by
  rcases le_or_gt a b with h | h
  · rw [min_eq_left h]
    exact ⟨fun p => .inl ⟨h, p⟩, fun q => q.elim (·.2) fun q => absurd h (not_le.mpr q.1)⟩
  · rw [min_eq_right h.le]
    exact ⟨fun p => .inr ⟨h, p⟩, fun q => q.elim (fun q => absurd h (not_lt.mpr q.1)) (·.2)⟩

end Expand

/-! ## Standard operations

The left side of each equation below is a standard operation of `ℕ`, `ℤ`, `ℚ` or `ℝ`, under the
instances it elaborates to here. Purification and separation read an operation only when its
type and instance arguments agree with one of these, and separation builds its terms from them,
so an operation under another instance, local or scoped, is an opaque term. -/

namespace Standard

variable (a b : ℝ) (q r : ℚ) (i j : ℤ) (m k : ℕ)

theorem add_real : a + b = a + b := rfl
theorem sub_real : a - b = a - b := rfl
theorem mul_real : a * b = a * b := rfl
theorem div_real : a / b = a / b := rfl
theorem neg_real : -a = -a := rfl
theorem pow_real : a ^ m = a ^ m := rfl
theorem rpow_real : a ^ b = a ^ b := rfl
theorem inv_real : a⁻¹ = a⁻¹ := rfl
theorem abs_real : |a| = |a| := rfl
theorem max_real : max a b = max a b := rfl
theorem min_real : min a b = min a b := rfl
theorem zero_real : (0 : ℝ) = 0 := rfl
theorem one_real : (1 : ℝ) = 1 := rfl
theorem ofNat_real (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ℝ) = OfNat.ofNat n := rfl
theorem ofScientific_real (m : ℕ) (s : Bool) (e : ℕ) :
    (OfScientific.ofScientific m s e : ℝ) = OfScientific.ofScientific m s e := rfl
theorem natCast_real : (Nat.cast m : ℝ) = Nat.cast m := rfl
theorem intCast_real : (Int.cast i : ℝ) = Int.cast i := rfl
theorem ratCast_real : (Rat.cast q : ℝ) = Rat.cast q := rfl
theorem ratCast_real' : (RatCast.ratCast q : ℝ) = RatCast.ratCast q := rfl
theorem lt_real : (a < b) = (a < b) := rfl
theorem le_real : (a ≤ b) = (a ≤ b) := rfl

theorem add_rat : q + r = q + r := rfl
theorem sub_rat : q - r = q - r := rfl
theorem mul_rat : q * r = q * r := rfl
theorem div_rat : q / r = q / r := rfl
theorem neg_rat : -q = -q := rfl
theorem pow_rat : q ^ m = q ^ m := rfl
theorem ofNat_rat (n : ℕ) : (OfNat.ofNat n : ℚ) = OfNat.ofNat n := rfl
theorem ofScientific_rat (m : ℕ) (s : Bool) (e : ℕ) :
    (OfScientific.ofScientific m s e : ℚ) = OfScientific.ofScientific m s e := rfl
theorem natCast_rat : (Nat.cast m : ℚ) = Nat.cast m := rfl
theorem intCast_rat : (Int.cast i : ℚ) = Int.cast i := rfl
theorem ratCast_rat : (Rat.cast q : ℚ) = Rat.cast q := rfl
theorem ratCast_rat' : (RatCast.ratCast q : ℚ) = RatCast.ratCast q := rfl

theorem add_int : i + j = i + j := rfl
theorem sub_int : i - j = i - j := rfl
theorem mul_int : i * j = i * j := rfl
theorem div_int : i / j = i / j := rfl
theorem neg_int : -i = -i := rfl
theorem pow_int : i ^ m = i ^ m := rfl
theorem ofNat_int (n : ℕ) : (OfNat.ofNat n : ℤ) = OfNat.ofNat n := rfl
theorem natCast_int : (Nat.cast m : ℤ) = Nat.cast m := rfl
theorem intCast_int : (Int.cast i : ℤ) = Int.cast i := rfl

theorem add_nat : m + k = m + k := rfl
theorem sub_nat : m - k = m - k := rfl
theorem mul_nat : m * k = m * k := rfl
theorem div_nat : m / k = m / k := rfl
theorem pow_nat : m ^ k = m ^ k := rfl
theorem ofNat_nat (n : ℕ) : (OfNat.ofNat n : ℕ) = OfNat.ofNat n := rfl
theorem natCast_nat : (Nat.cast m : ℕ) = Nat.cast m := rfl

/-! The equations above state each operation as itself on purpose: purification reads their
left sides as the patterns of the standard operations, so they are syntactic tautologies with no
content of their own to document. -/
attribute [nolint synTaut docBlameThm] add_real sub_real mul_real div_real neg_real pow_real
  rpow_real inv_real abs_real max_real min_real zero_real one_real ofNat_real ofScientific_real
  natCast_real intCast_real ratCast_real ratCast_real' lt_real le_real add_rat sub_rat mul_rat
  div_rat neg_rat pow_rat ofNat_rat ofScientific_rat natCast_rat intCast_rat ratCast_rat
  ratCast_rat' add_int sub_int mul_int div_int neg_int pow_int ofNat_int natCast_int intCast_int
  add_nat sub_nat mul_nat div_nat pow_nat ofNat_nat natCast_nat

/-- `a < c` from `a < b` and `b < c`; separation composes two real inequalities through the
rational middle value `b` it chooses. -/
theorem lt_trans {a b c : ℝ} (h₁ : a < b) (h₂ : b < c) : a < c := _root_.lt_trans h₁ h₂
/-- Separation's step for `a ≤ b` from `a < b`. -/
theorem le_of_lt {a b : ℝ} (h : a < b) : a ≤ b := h.le
/-- Separation's step for `a ≠ b` from `a < b`. -/
theorem ne_of_lt {a b : ℝ} (h : a < b) : a ≠ b := h.ne
/-- Separation's step for `a ≠ b` from `b < a`. -/
theorem ne_of_gt {a b : ℝ} (h : b < a) : a ≠ b := h.ne'
/-- Separation's step for `¬b < a` from `a < b`. -/
theorem lt_asymm {a b : ℝ} (h : a < b) : ¬b < a := _root_.lt_asymm h
/-- Separation's step for `¬a ≤ b` from `b < a`. -/
theorem not_le_of_lt {a b : ℝ} (h : b < a) : ¬a ≤ b := not_le_of_gt h

end Standard

end Hex.RealTactic.Purify

end

public meta section

namespace Hex.RealTactic.Purify

open Lean Meta Elab Tactic Qq

/-! ## The polynomial grammar

These mirror the arithmetic accepted by the shared reifier of `virtual_subst`, `nra` and `cad`
(`Hex.RealFormula.Reify.cleared`), head by head. -/

/-- The constant head of `e` and its arguments, when `e` applies a constant to at most `max`
arguments. Every head the shape pass and purification read takes at most six, so a longer
application is read in constant time. -/
def head? (e : Expr) (max : Nat := 6) : Option (Name × Array Expr) := go e max []
where
  go : Expr → Nat → List Expr → Option (Name × Array Expr)
    | .const n _, _, acc => some (n, acc.toArray)
    | .app f a, k + 1, acc => go f k (a :: acc)
    | _, _, _ => none

/-- The constant head of `e` and its arguments as `head?` reads them, or no head. -/
def headArgs (e : Expr) : Option Name × Array Expr :=
  match head? e with
  | some (n, args) => (some n, args)
  | none => (none, #[])

/-- The real arguments of a polynomial operation that are read as real terms. -/
def polyArgs (e : Expr) : Array Expr :=
  let e := e.consumeMData
  let (op, args) := headArgs e
  match op with
  | some ``HAdd.hAdd | some ``HSub.hSub | some ``HMul.hMul => #[args[4]!, args[5]!]
  | some ``Neg.neg => #[args[2]!]
  | some ``HPow.hPow => #[args[4]!]
  | some ``HDiv.hDiv => #[args[4]!]
  | _ => #[]

/-- The subterms already read by a search, so that a goal built with sharing is read with one
visit per distinct subterm. -/
structure Seen where
  /-- The rational value of each closed term read that is in the polynomial grammar. -/
  values : Std.HashMap Sym.ExprPtr (Option ℚ) := {}
  /-- Terms searched. -/
  searched : Std.HashSet Sym.ExprPtr := {}
  /-- Propositions searched. -/
  props : Std.HashSet Sym.ExprPtr := {}
  /-- The terms found, up to structure. -/
  recorded : Std.HashSet Expr := {}
  /-- The terms of `found` by the constant head and argument count that `head?` reads. -/
  byHead : Std.HashMap (Name × Nat) (Array Expr) := {}
  /-- Terms equal to an earlier term of `found` up to reducible unfolding and instances, each
  with that term, as when two occurrences reach one term by different instance paths. -/
  aliases : Array (Expr × Expr) := #[]
  /-- The closed scalars whose value divides by zero somewhere, which the reifier refuses as a
  divisor. -/
  zeroDiv : Std.HashSet Sym.ExprPtr := {}
  /-- The closed scalars without a value because the evaluation of their value, or of an
  operand it needs, exceeded `maxBits` bits or was estimated to. -/
  large : Std.HashSet Sym.ExprPtr := {}
  /-- The terms to purify found so far, innermost first. -/
  found : Array Expr := #[]

/-- A search that remembers the subterms it has read. -/
abbrev SeenM := StateRefT Seen MetaM

/-- The size in bits of a rational. -/
def bits (q : ℚ) : Nat := q.num.natAbs.log2 + q.den.log2 + 2

/-- Values larger than this many bits are discarded: such a closed term is read as an opaque term
to purify. A power or a decimal literal whose lower size estimate exceeds it is not computed. -/
def maxBits : Nat := 4096

/-- Whether `ty` is `Nat`, up to definitional unfolding, as the reifier checks an exponent. -/
def isNatTy (ty : Expr) : MetaM Bool := do
  if ty.isConstOf ``Nat then return true
  if ty.hasLooseBVars || ty.hasMVar then return false
  withNewMCtxDepth <| isDefEq ty (mkConst ``Nat)

/-- Whether `ty` is `ℝ`, up to reducible unfolding. -/
def isRealTy (ty : Expr) : MetaM Bool := do
  let ty := ty.consumeMData
  if ty.isConstOf ``Real then return true
  if ty.hasLooseBVars || ty.hasMVar then return false
  return (← withReducible (whnf ty)).isConstOf ``Real

/-- The arithmetic of a scalar's type: subtraction and division are exact only in a field, and
negation is exact in `ℤ`. -/
inductive Scalar where
  | nat | int | field

/-- The arithmetic of the scalar type `ty`, if it is `ℕ`, `ℤ`, `ℚ` or `ℝ`. -/
def scalarTy? (ty : Expr) : MetaM (Option Scalar) := do
  let ty := ty.consumeMData
  let ty ← if ty.isConst || ty.hasLooseBVars || ty.hasMVar then pure ty
    else withReducible (whnf ty)
  let ty ← if ty.isConst && !(ty.isConstOf ``Nat || ty.isConstOf ``Int || ty.isConstOf ``Rat)
    then withReducible (whnf ty) else pure ty
  if ty.isConstOf ``Nat then return some .nat
  if ty.isConstOf ``Int then return some .int
  if ty.isConstOf ``Rat || (← isRealTy ty) then return some .field
  return none

/-- The casts the reifier reads through, to the scalar argument they take last. -/
def scalarCasts : List Name :=
  [``Int.cast, ``Nat.cast, ``Rat.cast, ``RatCast.ratCast, ``Int.ofNat, ``Rat.ofInt]

/-- The statements of `Standard` for each head that takes an instance. -/
def references : Std.HashMap Name (Array Name) :=
  open Standard in Std.HashMap.ofList [
    (``HAdd.hAdd, #[``add_real, ``add_rat, ``add_int, ``add_nat]),
    (``HSub.hSub, #[``sub_real, ``sub_rat, ``sub_int, ``sub_nat]),
    (``HMul.hMul, #[``mul_real, ``mul_rat, ``mul_int, ``mul_nat]),
    (``HDiv.hDiv, #[``div_real, ``div_rat, ``div_int, ``div_nat]),
    (``Neg.neg, #[``neg_real, ``neg_rat, ``neg_int]),
    (``HPow.hPow, #[``pow_real, ``rpow_real, ``pow_rat, ``pow_int, ``pow_nat]),
    (``Inv.inv, #[``inv_real]),
    (``abs, #[``abs_real]),
    (``Max.max, #[``max_real]),
    (``Min.min, #[``min_real]),
    (``OfNat.ofNat,
      #[``zero_real, ``one_real, ``ofNat_real, ``ofNat_rat, ``ofNat_int, ``ofNat_nat]),
    (``OfScientific.ofScientific, #[``ofScientific_real, ``ofScientific_rat]),
    (``Nat.cast, #[``natCast_real, ``natCast_rat, ``natCast_int, ``natCast_nat]),
    (``Int.cast, #[``intCast_real, ``intCast_rat, ``intCast_int]),
    (``Rat.cast, #[``ratCast_real, ``ratCast_rat]),
    (``RatCast.ratCast, #[``ratCast_real', ``ratCast_rat']),
    (``LT.lt, #[``lt_real]),
    (``LE.le, #[``le_real])]

/-- Whether the head `h` applied to `args` is the standard operation: its
arity, and its arguments other than the operands, agree with the left side of a statement of
`Standard` for its head, at instance transparency. Operands are not compared. A local or scoped
instance is not standard unless it unfolds to the standard one, and an argument compared that
mentions a bound variable, such as a quantified instance, is not standard. -/
def standardArgs (h : Name) (args : Array Expr) : MetaM Bool := do
  let some refs := references[h]? | return false
  let n := args.size
  withNewMCtxDepth <| withReducibleAndInstances do
    for r in refs do
      let (_, _, ty) ← forallMetaTelescope (← getConstInfo r).type
      let some (_, lhs, _) := ty.eq? | continue
      unless lhs.getAppNumArgs == n do continue
      let refArgs := lhs.getAppArgs
      let mut agree := true
      for i in [0:n] do
        if refArgs[i]!.isMVar then continue
        if args[i]!.hasLooseBVars then
          agree := false
          break
        unless ← isDefEq args[i]! refArgs[i]! do
          agree := false
          break
      if agree then return true
    return false

/-- `standardArgs` for the application `e`. -/
def standard (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  let some h := e.getAppFn.constName? | return false
  standardArgs h e.getAppArgs

/-- The arguments of `e` as a numeral `OfNat.ofNat α n inst`, read through at most nine
metadata or application nodes around it and along its spine. -/
def numeral? (e : Expr) : Option (Array Expr) := go e 9 []
where
  go : Expr → Nat → List Expr → Option (Array Expr)
    | .mdata _ b, k + 1, acc => go b k acc
    | .app f a, k + 1, acc => go f k (a :: acc)
    | .const ``OfNat.ofNat _, _, acc => if acc.length == 3 then some acc.toArray else none
    | _, _, _ => none

/-- The value of the natural literal `e`: a raw literal, or a numeral under the standard
instance. Unlike `getNatValue?`, a numeral under another instance has none. The metadata around
`e` is removed without a memo, so literals sharing a long metadata chain each read it (#11771). -/
def natValue? (e : Expr) : MetaM (Option Nat) := do
  let some n ← getNatValue? e | return none
  if e.consumeMData.isRawNatLit then return some n
  let some args := numeral? e | return none
  if ← standardArgs ``OfNat.ofNat args then return some n
  return none

/-- The left side of the statement `r` of `Standard` at `args`: the standard operation. -/
def reference (r : Name) (args : Array Expr) : MetaM Expr := do
  let some (_, lhs, _) := (← instantiateForall (← getConstInfo r).type args).eq?
    | throwError "rcf: internal error: {r} is not an equation"
  return lhs

mutual
/-- The rational value of the closed scalar `e`, if it is in the reifier's scalar grammar
(`Hex.RealFormula.Reify.cleared`): literals, casts and rational arithmetic with literal
exponents. The value is computed here, not by `norm_num`, each operation as in its own type.
Each distinct subterm is evaluated once. -/
partial def closedValue? (e : Expr) : SeenM (Option ℚ) := do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return none
  if let some v := (← get).values[(⟨e⟩ : Sym.ExprPtr)]? then return v
  Core.checkSystem "rcf purification"
  if let .mdata _ b := e then
    let v ← closedValue? b
    let st ← get
    let zero := st.zeroDiv.contains ⟨b⟩
    let large := st.large.contains ⟨b⟩
    modify fun s => { s with values := s.values.insert ⟨e⟩ v,
                             zeroDiv := if zero then s.zeroDiv.insert ⟨e⟩ else s.zeroDiv,
                             large := if large then s.large.insert ⟨e⟩ else s.large }
    return v
  let (op, args) := headArgs e
  -- A value whose size estimate exceeds `maxBits` is not computed.
  let tooLarge : SeenM (Option ℚ) := do
    modify fun s => { s with large := s.large.insert ⟨e⟩ }
    return none
  -- The value of an operand that the value of `e` needs: an operand without a value because of
  -- `maxBits` leaves `e` without one for the same reason.
  let operand (x : Expr) : SeenM (Option ℚ) := do
    let v ← closedValue? x
    if v.isNone && (← get).large.contains ⟨x⟩ then
      modify fun s => { s with large := s.large.insert ⟨e⟩ }
    return v
  let both (f : ℚ → ℚ → Option ℚ) : SeenM (Option ℚ) := do
    let some a ← operand args[4]! | return none
    let some b ← operand args[5]! | return none
    return f a b
  let v ← do
    if let some n := getRawNatValue? e then return some (n : ℚ)
    if e.isAppOfArity ``OfNat.ofNat 3 then
      unless ← standard e do return none
      return (getRawNatValue? args[1]!).map (·)
    if e.isAppOfArity ``Neg.neg 3 then
      unless ← standard e do return none
      match ← scalarTy? args[0]! with
      | some .int | some .field => return (← operand args[2]!).map (- ·)
      | _ => return none
    if scalarCasts.any (op == some ·) && !args.isEmpty then
      unless op == some ``Int.ofNat || op == some ``Rat.ofInt do
        unless ← standard e do return none
      return ← operand args.back!
    if e.isAppOfArity ``Int.negOfNat 1 then return (← operand args[0]!).map (- ·)
    if e.isAppOfArity ``Int.negSucc 1 then return (← operand args[0]!).map (- · - 1)
    if e.isAppOfArity ``HPow.hPow 6 then
      unless ← isNatTy args[1]! do return none
      unless ← standard e do return none
      let some k ← natValue? args[5]! | return none
      let some a ← operand args[4]! | return none
      -- A power of `0`, `1` or `-1` stays that small.
      if a.den == 1 && a.num.natAbs ≤ 1 then
        return some (if k == 0 then 1 else if k % 2 == 0 then a * a else a)
      -- `a` has at most `maxBits` bits, and the power at least `k` times the logarithms of its
      -- numerator and denominator, one of which is positive.
      if k * (a.num.natAbs.log2 + a.den.log2) > maxBits then return ← tooLarge
      return some (a ^ k)
    if e.isAppOfArity ``OfScientific.ofScientific 5 then
      unless ← standard e do return none
      let some m ← natValue? args[2]! | return none
      let some k ← natValue? args[4]! | return none
      -- `10 ^ k` has more than `3 k` bits, of which `m` cancels at most its own.
      if m == 0 then return some 0
      let neg := args[3]!.isConstOf ``Bool.true
      unless neg || args[3]!.isConstOf ``Bool.false do return none
      if 3 * k > maxBits + m.log2 + 1 then return ← tooLarge
      if neg then return some ((m : ℚ) / 10 ^ k)
      if 3 * k > maxBits then return ← tooLarge
      return some ((m : ℚ) * 10 ^ k)
    unless args.size == 6 do return none
    let some ty ← scalarTy? args[0]! | return none
    unless ← standard e do return none
    match op, ty with
    | some ``HAdd.hAdd, _ => both fun a b => some (a + b)
    | some ``HMul.hMul, _ => both fun a b => some (a * b)
    | some ``HSub.hSub, .int | some ``HSub.hSub, .field => both fun a b => some (a - b)
    -- In `ℕ` and `ℤ` the operations of the type itself, on the integer values.
    | some ``HSub.hSub, .nat => both fun a b => some ((a.num.toNat - b.num.toNat : ℕ) : ℚ)
    | some ``HDiv.hDiv, .nat => both fun a b => some ((a.num.toNat / b.num.toNat : ℕ) : ℚ)
    | some ``HDiv.hDiv, .int => both fun a b => some ((a.num / b.num : ℤ) : ℚ)
    | some ``HDiv.hDiv, .field => both fun a b => some (a / b)
    | _, _ => return none
  let v' := v.filter (bits · ≤ maxBits)
  -- A division by zero, here or in an operand.
  let st ← get
  let zero := (op == some ``HDiv.hDiv && args.size == 6 &&
      st.values[(⟨args[5]!⟩ : Sym.ExprPtr)]? == some (some 0)) ||
    args.any fun a => st.zeroDiv.contains ⟨a⟩
  -- A value past `maxBits`, here or in an operand it needs (`tooLarge`, `operand`).
  let large := v'.isNone && (v.isSome || st.large.contains ⟨e⟩)
  modify fun s => { s with values := s.values.insert ⟨e⟩ v',
                           zeroDiv := if zero then s.zeroDiv.insert ⟨e⟩ else s.zeroDiv,
                           large := if large then s.large.insert ⟨e⟩ else s.large }
  return v'

/-- Whether the closed term `e` is in the polynomial grammar, as the reifier checks a divisor. -/
partial def closedPoly (e : Expr) : SeenM Bool := return (← closedValue? e).isSome

/-- Whether the head of `e` is an operation of the polynomial grammar, whose arguments are then
read as real terms. A variable has no arguments to read, and a scalar is a closed literal. -/
partial def polyHead (e : Expr) : SeenM Bool := do
  let e := e.consumeMData
  if e.isFVar || e.isBVar then return true
  let (op, args) := headArgs e
  match op with
  -- An operation under another instance is a term to purify, as an opaque term.
  | some ``HAdd.hAdd | some ``HSub.hSub | some ``HMul.hMul =>
      unless args.size == 6 do return false
      standard e
  | some ``Neg.neg =>
      unless args.size == 3 do return false
      standard e
  | some ``HPow.hPow =>
      unless args.size == 6 do return false
      unless ← isNatTy args[1]! do return false
      unless ← standard e do return false
      return (← natValue? args[5]!).isSome
  | some ``HDiv.hDiv =>
      unless args.size == 6 do return false
      unless ← standard e do return false
      match ← closedValue? args[5]! with
      | some v => return v != 0 && !(← get).zeroDiv.contains ⟨args[5]!⟩
      | none => return false
  | some ``OfNat.ofNat | some ``Int.cast | some ``Nat.cast | some ``Rat.cast
  | some ``RatCast.ratCast | some ``OfScientific.ofScientific => closedPoly e
  | _ => return (getRawNatValue? e).isSome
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

/-- The kind of a real power `x ^ y` with a real exponent `y`. -/
def realPow (x y : Expr) : MetaM Kind := do
  let y' := y.consumeMData
  -- A real numeral under another instance is not a natural: the power is a general one.
  if y'.isAppOfArity ``OfNat.ofNat 3 then
    if ← standard y' then
      if let some k := getRawNatValue? y'.appFn!.appArg! then return .rpowNat x y k
  return .rpow x y

/-- Classify a real term that is not a polynomial operation. -/
def kind (e : Expr) : MetaM Kind := do
  let e := e.consumeMData
  let (op, args) := headArgs e
  -- An operation under another instance is opaque as a whole: its arguments are not read.
  if let some h := op then
    if references.contains h then
      unless ← standard e do return .opaque
  match op with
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
        if (← isRealTy args[1]!) then return ← realPow args[4]! args[5]!
        if ← isNatTy args[1]! then return .pow args[4]! args[5]!
  | some ``Real.rpow => if args.size == 2 then return ← realPow args[0]! args[1]!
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

/-- The intervals whose membership the shared reifier reads as comparisons, with their number
of endpoints. -/
def intervals : List (Name × Nat) :=
  [(``Set.Icc, 2), (``Set.Ico, 2), (``Set.Ioc, 2), (``Set.Ioo, 2), (``Set.Ici, 1), (``Set.Iic, 1),
    (``Set.Ioi, 1), (``Set.Iio, 1)]

/-- The earlier term of `found` equal to `e` up to reducible unfolding and instances, if any, and
the key under which `e` is filed. Only terms with the same constant head and argument count, as
`head?` reads them, are compared, each in a fresh metavariable context. -/
def same? (e : Expr) : SeenM (Option Expr × Option (Name × Nat)) := do
  if e.hasLooseBVars then return (none, none)
  let some (n, args) := head? e | return (none, none)
  let key := (n, args.size)
  for r in (← get).byHead.getD key #[] do
    Core.checkSystem "rcf purification"
    if ← withNewMCtxDepth <| withReducibleAndInstances <| isDefEq e r then
      return (some r, some key)
  return (none, some key)

/-- Record the non-polynomial real terms read inside the arithmetic of the real term `e`,
innermost first: each is recorded after its arguments. A term that mentions a bound variable is
not recorded, but its arguments are searched, unless `bound`. -/
partial def termCollect (bound : Bool) (e : Expr) : SeenM Unit := do
  if (← get).searched.contains ⟨e⟩ then return
  modify fun s => { s with searched := s.searched.insert ⟨e⟩ }
  Core.checkSystem "rcf purification"
  if let .mdata _ b := e then return ← termCollect bound b
  if ← polyHead e then
    for a in polyArgs e do termCollect bound a
    return
  let k ← kind e
  for a in k.args do termCollect bound a
  unless (e.hasLooseBVars && !bound) || e.hasMVar || (← get).recorded.contains e do
    match ← same? e with
    | (some r, _) =>
        modify fun s => { s with recorded := s.recorded.insert e, aliases := s.aliases.push (e, r) }
    | (none, key) =>
        modify fun s => { s with found := s.found.push e, recorded := s.recorded.insert e,
                                 byHead := match key with
                                   | some k => s.byHead.alter k fun b => some ((b.getD #[]).push e)
                                   | none => s.byHead }

/-- Record the terms to purify in the proposition `p`, read through the connectives, the real
quantifiers, the real comparisons and membership of an interval, as the shared reifier reads
them. -/
partial def propCollect (bound : Bool) (p : Expr) : SeenM Unit := do
  if (← get).props.contains ⟨p⟩ then return
  modify fun s => { s with props := s.props.insert ⟨p⟩ }
  Core.checkSystem "rcf purification"
  if let .mdata _ b := p then return ← propCollect bound b
  match (head? p).getD (.anonymous, #[]) with
  | (``Eq, #[ty, a, b]) | (``Ne, #[ty, a, b])
  | (``LT.lt, #[ty, _, a, b]) | (``LE.le, #[ty, _, a, b])
  | (``GT.gt, #[ty, _, a, b]) | (``GE.ge, #[ty, _, a, b]) =>
      if ← isRealTy ty then
        termCollect bound a
        termCollect bound b
  | (``Not, #[a]) => propCollect bound a
  | (``And, #[a, b]) | (``Or, #[a, b]) | (``Iff, #[a, b]) =>
      propCollect bound a
      propCollect bound b
  | (``Exists, #[_, .lam _ _ body _]) => propCollect bound body
  | (``Membership.mem, #[α, _, _, set, x]) =>
      if !(← isRealTy α) then return
      let some (n, args) := head? set | return
      if let some (_, ends) := intervals.find? (·.1 == n) then
        if args.size ≥ ends then
          for a in args.extract (args.size - ends) args.size do termCollect bound a
          termCollect bound x
  | _ =>
      if let .forallE _ d b _ := p then
        propCollect bound d
        propCollect bound b

/-- The Prop hypotheses of the local context. Local definitions and implementation details are
left out: the methods do not use them. -/
def propHyps : MetaM (Array LocalDecl) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    if ← isProp d.type then out := out.push d
  return out

/-- The search for the terms to purify in the target and the hypotheses of `goal`: its terms,
innermost first and each once, and which closed scalars are too large to read
(`Seen.large`). -/
def collectSeen (goal : MVarId) (bound := false) : MetaM Seen :=
    goal.withContext do return (← go.run {}).2
where
  go : SeenM Unit := do
    propCollect bound (← instantiateMVars (← goal.getType))
    for d in ← propHyps do propCollect bound (← instantiateMVars d.type)

/-- The terms to purify of `goal`, innermost first (`collectSeen`). -/
def collect (goal : MVarId) (bound := false) : MetaM (Array Expr) :=
  return (← collectSeen goal bound).found

/-- The first term to purify in the target or a hypothesis of `goal`. -/
def find (goal : MVarId) (bound := false) : MetaM (Option Expr) :=
  return (← collect goal bound)[0]?

/-! ## Facts from the context -/

/-- `e` up to metadata and beta-reduction at its head. Each reduction step reads the head
through at most six arguments and metadata nodes, and at most six leading metadata nodes are
removed, so a long application or chain of metadata is not walked; the substitution of a
reduction step costs what `Expr.betaRev` does. -/
partial def headNormal (e : Expr) : Expr :=
  let e := strip e 6
  match beta e 6 #[] with
  | some e' => headNormal e'
  | none => e
where
  /-- `e` without at most `k` leading metadata nodes. -/
  strip : Expr → Nat → Expr
    | .mdata _ b, k + 1 => strip b k
    | e, _ => e
  /-- `e` with its head beta-reduced, when its head is a function under at most `k` arguments,
  `rev` the arguments read, last first. -/
  beta : Expr → Nat → Array Expr → Option Expr
    | .app f a, k + 1, rev => beta f k (rev.push a)
    | .mdata _ f, k + 1, rev => beta f k rev
    | f@(.lam ..), _, rev =>
        -- Metadata between the lambdas is kept, for the bounded read of the next step.
        if rev.isEmpty then none else some (f.betaRev rev (preserveMData := true))
    | _, _, _ => none

/-- A side of a comparison as a key, up to metadata and beta-reduction at its head: a zero
numeral is `0` whatever its instance. Metadata is removed as by `headNormal`, at most six nodes
at a time. -/
def side (e : Expr) : Expr :=
  let e := headNormal e
  if e.isAppOfArity ``OfNat.ofNat 3 && headNormal.strip e.appFn!.appArg! 6 == mkRawNatLit 0 then
    mkRawNatLit 0
  else e

/-- The comparison `ty` as a key: `<`, `≤` or `≠` with its sides, `>` and `≥` reversed. -/
def comparison? (ty : Expr) : Option (Name × Expr × Expr) :=
  match (head? (headNormal ty)).getD (.anonymous, #[]) with
  | (``LT.lt, #[_, _, a, b]) => some (``LT.lt, side a, side b)
  | (``GT.gt, #[_, _, a, b]) => some (``LT.lt, side b, side a)
  | (``LE.le, #[_, _, a, b]) => some (``LE.le, side a, side b)
  | (``GE.ge, #[_, _, a, b]) => some (``LE.le, side b, side a)
  | (``Ne, #[_, a, b]) => some (``Ne, side a, side b)
  | (``Not, #[p]) =>
      match (head? (headNormal.strip p 6)).getD (.anonymous, #[]) with
      | (``Eq, #[_, a, b]) => some (``Ne, side a, side b)
      | _ => none
  | _ => none

/-- The hypotheses and their conjuncts, each with its first proof, indexed by comparison. -/
structure Facts where
  /-- The propositions added. -/
  seen : Std.HashSet Expr := {}
  /-- The proofs of each comparison. -/
  index : Std.HashMap (Name × Expr × Expr) (Array Expr) := {}

/-- Add the proposition `ty`, proved by `h`, and its conjuncts to `acc`, each with its first
proof. -/
partial def addFact (h ty : Expr) (acc : Facts) : MetaM Facts := do
  let ty := headNormal.strip ty 6
  if acc.seen.contains ty then return acc
  Core.checkSystem "rcf purification"
  let mut acc := { acc with seen := acc.seen.insert ty }
  if let some key := comparison? ty then
    acc := { acc with index := acc.index.insert key ((acc.index.getD key #[]).push h) }
  match (head? ty).getD (.anonymous, #[]) with
  | (``And, #[a, b]) =>
      addFact (mkApp3 (mkConst ``And.right) a b h) b
        (← addFact (mkApp3 (mkConst ``And.left) a b h) a acc)
  | _ => return acc

/-- The hypotheses and their distinct conjuncts, each with its first proof. -/
def facts : MetaM Facts := do
  let mut out := {}
  for d in ← propHyps do
    out ← addFact d.toExpr (← instantiateMVars d.type) out
  return out

/-- Prove `goal` by a fact with one of the comparison keys of `via`, transformed by its lemma
name, or by `positivity`, or by `norm_num` when it is closed. A lookup tries every fact sharing
the key, which leaves out the order instance and the instance of a zero numeral, so it is linear in
those facts (#11768). -/
def proveFact (facts : Facts) (via : List ((Name × Expr × Expr) × Name)) (goal : Expr) :
    TacticM (Option Expr) := do
  for (key, v) in via do
    for h in facts.index.getD key #[] do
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
def nonzero (facts : Facts) (b : Expr) : TacticM (Option Expr) := do
  let zero := mkRawNatLit 0
  let b' := side b
  let b : Q(ℝ) := b
  proveFact facts [((``Ne, b', zero), .anonymous), ((``Ne, zero, b'), ``Ne.symm),
    ((``LT.lt, zero, b'), ``LT.lt.ne'), ((``LT.lt, b', zero), ``LT.lt.ne)] q($b ≠ 0)

/-- Prove `0 < e` from the context. -/
def pos (facts : Facts) (e : Expr) : TacticM (Option Expr) := do
  let zero := mkRawNatLit 0
  let e' := side e
  let e : Q(ℝ) := e
  proveFact facts [((``LT.lt, zero, e'), .anonymous)] q(0 < $e)

/-- Prove `0 ≤ e` from the context. -/
def nonneg (facts : Facts) (e : Expr) : TacticM (Option Expr) := do
  let zero := mkRawNatLit 0
  let e' := side e
  let e : Q(ℝ) := e
  proveFact facts [((``LE.le, zero, e'), .anonymous), ((``LT.lt, zero, e'), ``LT.lt.le)]
    q(0 ≤ $e)

/-- `thm args t rfl`, once `t` is checked to be definitionally the term that the equation
argument of `thm` states, and `none` otherwise. An operation under an instance other than
the standard one on `ℝ` is not that term. -/
def graph (thm : Name) (args : Array Expr) (t : Expr) : MetaM (Option Expr) := do
  let f := mkAppN (mkConst thm) (args.push t)
  let .forallE _ eq _ _ ← whnfR (← inferType f) | return none
  let some (_, _, rhs) := eq.eq? | return none
  unless ← withNewMCtxDepth (isDefEq t rhs) do return none
  return some (mkApp f (← mkEqRefl t))

/-- The defining constraint of the term `t` of kind `k`, as a proof that states `t`. `none` when
the term has no constraint. -/
def constraint (facts : Facts) (t : Expr) : Kind → TacticM (Option Expr)
  | .div a b => do
      let some c ← graph ``div_graph_of_ne #[a, b] t | return none
      if let some h ← nonzero facts b then return some (mkApp c h)
      graph ``div_graph #[a, b] t
  | .inv b => do
      let some c ← graph ``inv_graph_of_ne #[b] t | return none
      if let some h ← nonzero facts b then return some (mkApp c h)
      graph ``inv_graph #[b] t
  | .sqrt e => do
      let some c ← graph ``sqrt_graph_of_nonneg #[e] t | return none
      if let some h ← nonneg facts e then return some (mkApp c h)
      graph ``sqrt_graph #[e] t
  | .abs e => graph ``abs_graph #[e] t
  | .max a b => graph ``max_graph #[a, b] t
  | .min a b => graph ``min_graph #[a, b] t
  | .rpowNat x y k => do
      let kQ : Q(ℕ) := toExpr k
      let f := mkAppN (mkConst ``rpow_nat_graph) #[x, y, t, kQ]
      let .forallE _ eq _ _ ← whnfR (← inferType f) | return none
      let some (_, _, rhs) := eq.eq? | return none
      unless ← withNewMCtxDepth (isDefEq t rhs) do return none
      let y' : Q(ℝ) := y
      let mvar ← mkFreshExprMVar q($y' = ($kQ : ℝ))
      let gs ← Tactic.run mvar.mvarId! (evalTactic (← `(tactic| norm_num)))
      unless gs.isEmpty do return none
      return some (mkApp2 f (← mkEqRefl t) (← instantiateMVars mvar))
  | .rpow x y => graph ``rpow_bound #[x, y] t
  | .pow x n => graph ``pow_bound #[x, n] t
  | .natCast n => graph ``natCast_bound #[n] t
  | .exp x => graph ``exp_bound #[x] t
  | .pi => do
      let env ← getEnv
      if env.contains `Real.pi_gt_d2 && env.contains `Real.pi_lt_d2 then
        return some (← mkAppM ``And.intro #[mkConst `Real.pi_gt_d2, mkConst `Real.pi_lt_d2])
      if env.contains `Real.pi_gt_three && env.contains `Real.pi_lt_four then
        return some (← mkAppM ``And.intro #[mkConst `Real.pi_gt_three, mkConst `Real.pi_lt_four])
      return some (mkConst ``Real.pi_pos)
  | .opaque => return none

/-! ## Purifying a goal -/

/-- A purified term: its fresh variable and how the purified goal shows it. -/
structure Entry where
  /-- The fresh variable `ρᵢ`. -/
  var : Expr
  /-- Whether a proved constraint determines the variable: the term's own defining constraint,
  or that of an alias replaced by the same variable, has the term's value as its only solution. -/
  exact : Bool
  /-- Whether the term is a closed scalar read as opaque because its evaluation exceeded
  `maxBits` bits. -/
  large : Bool := false
  /-- `ρᵢ`, rendered in the purified goal. -/
  name : String := ""
  /-- `ρᵢ := term`, rendered in the purified goal with the other variables. -/
  shown : String

/-- The result of purifying a goal. -/
structure Result where
  /-- The purified goal. -/
  goal : MVarId
  /-- The purified terms, in the order of their variables. -/
  entries : Array Entry := #[]
  /-- The constraint hypotheses, in the purified goal's context. -/
  hyps : Array FVarId := #[]
  /-- For each constraint hypothesis, the index in `entries` of the term it states; for an
  alias's constraint, that of its representative. -/
  owners : Array Nat := #[]
  /-- Hints, remapped into the purified goal's context. -/
  hints : Option (Array Expr) := none
  /-- The rewriting steps that expanded `|·|`, `max` and `min` under binders (`expandBound`). -/
  expanded : Nat := 0

/-- Whether every purified term was interpreted, so that the purified goal is equivalent to the
original (under the hypotheses that the methods keep). -/
def Result.exact (r : Result) : Bool := r.entries.all (·.exact)

/-- The terms of the report on the purified goal: each variable with its term, then the
expansion under binders, if any. -/
def Result.shown (r : Result) : List String :=
  r.entries.toList.map (·.shown) ++ if r.expanded == 0 then [] else
    [s!"|·|, max and min under binders expanded in {r.expanded} \
      {if r.expanded == 1 then "step" else "steps"}"]

/-- The note of the report on a purified goal that is not equivalent to the original: that
opaque terms were generalized, naming the guard `maxBits` and the variables of the closed
scalars it made opaque. Empty when the purified goal is equivalent. -/
def Result.generalized (r : Result) : String := Id.run do
  if r.exact then return ""
  let large := (r.entries.filter (·.large)).map (·.name)
  let guard := if large.isEmpty then "" else
    s!"; {", ".intercalate large.toList} \
      {if large.size == 1 then "is a closed scalar whose evaluation" else
        "are closed scalars whose evaluations"} exceeded maxBits = {maxBits} bits"
  return s!" (opaque terms generalized{guard})"

/-- The locals of the purified goal that only constrain purified variables the target does not
need. The target needs the variables it mentions and, through their constraints, every variable
a needed variable's constraint mentions. A hypothesis, other than a constraint, is unrelated
when it mentions purified variables and none that the target needs. The result is those
hypotheses, together with the constraints and variables that neither the target nor a remaining
hypothesis needs, or `#[]` when there are no such hypotheses. Clearing locals leaves fewer
hypotheses, a stronger statement, so a proof of the cleared goal proves the purified goal; a
local that a remaining local depends on is not cleared. -/
def Result.unrelated (r : Result) : MetaM (Array FVarId) := r.goal.withContext do
  let vars := r.entries.map (·.var.fvarId!)
  let index : Std.HashMap FVarId Nat := vars.zipIdx.foldl (fun m (v, i) => m.insert v i) {}
  let mentioned (e : Expr) : MetaM (Array Nat) := do
    return (collectFVars {} (← instantiateMVars e)).fvarIds.filterMap index.get?
  let constraints ← (r.hyps.zip r.owners).mapM fun (h, o) => do
    Core.checkSystem "rcf purification"
    return (h, o, ← mentioned (← h.getType))
  let close (seed : Std.HashSet Nat) : Std.HashSet Nat := Id.run do
    let mut s := seed
    let mut changed := true
    while changed do
      changed := false
      for (_, o, is) in constraints do
        if s.contains o then
          for i in is do
            unless s.contains i do
              s := s.insert i
              changed := true
    return s
  let target := close (Std.HashSet.ofArray (← mentioned (← r.goal.getType)))
  let mut dropped := #[]
  let mut kept := target
  for d in ← getLCtx do
    Core.checkSystem "rcf purification"
    if d.isImplementationDetail || r.hyps.contains d.fvarId || index.contains d.fvarId then
      continue
    unless ← isProp d.type do continue
    let is ← mentioned d.type
    if !is.isEmpty && is.all (!target.contains ·) then dropped := dropped.push d.fvarId
    else kept := kept.insertMany is
  if dropped.isEmpty then return #[]
  let needed := close kept
  for (h, o, _) in constraints do
    unless needed.contains o do dropped := dropped.push h
  for (v, i) in vars.zipIdx do
    unless needed.contains i do dropped := dropped.push v
  return dropped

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

/-- Run `k` with `n` fresh real variables `ρ₁, …, ρₙ`. -/
def withReals (n : Nat) (k : Array Expr → MetaM α) : MetaM α := go 0 #[]
where
  go (i : Nat) (acc : Array Expr) : MetaM α :=
    if i < n then
      withLocalDeclD (Name.mkSimple s!"ρ{Nat.toSubscriptString (i + 1)}") (mkConst ``Real)
        fun x => go (i + 1) (acc.push x)
    else k acc
  termination_by n - i

/-- `e` with each term of `index` replaced by its variable. Each subterm is read once per
state. -/
partial def replaceTerms (index : Std.HashMap Expr Nat) (vars : Array FVarId) (e : Expr) :
    StateM (Std.HashMap Sym.ExprPtr Expr) Expr := do
  if let some r := (← get)[(⟨e⟩ : Sym.ExprPtr)]? then return r
  let r ← if let some i := index[e]? then pure (.fvar vars[i]!) else match e with
    | .app f a => pure (e.updateApp! (← replaceTerms index vars f) (← replaceTerms index vars a))
    | .lam _ d b _ =>
        pure (e.updateLambdaE! (← replaceTerms index vars d) (← replaceTerms index vars b))
    | .forallE _ d b _ =>
        pure (e.updateForallE! (← replaceTerms index vars d) (← replaceTerms index vars b))
    | .mdata _ b => pure (e.updateMData! (← replaceTerms index vars b))
    | _ => pure e
  modify (·.insert ⟨e⟩ r)
  return r

/-- Whether `e` contains a term of `index`. Each subterm is read once per state. -/
partial def mentions (index : Std.HashMap Expr Nat) (e : Expr) :
    StateM (Std.HashMap Sym.ExprPtr Bool) Bool := do
  if let some b := (← get)[(⟨e⟩ : Sym.ExprPtr)]? then return b
  let b ← if index.contains e then pure true else match e with
    | .app f a => pure ((← mentions index f) || (← mentions index a))
    | .lam _ d b _ | .forallE _ d b _ => pure ((← mentions index d) || (← mentions index b))
    | .letE _ t v b _ =>
        pure ((← mentions index t) || (← mentions index v) || (← mentions index b))
    | .mdata _ b | .proj _ _ b => mentions index b
    | _ => pure false
  modify (·.insert ⟨e⟩ b)
  return b

/-- The index of each term of `terms` and of each first component of `aliases`, which is given
the index of its second component, a term of `terms`. -/
def termIndex (terms : Array Expr) (aliases : Array (Expr × Expr)) : Std.HashMap Expr Nat :=
  let index : Std.HashMap Expr Nat := terms.zipIdx.foldl (fun m (t, i) => m.insert t i) {}
  aliases.foldl (fun m (a, r) => match index[r]? with
    | some i => m.insert a i
    | none => m) index

/-- Replace every term of `terms`, found in `goal`'s target and hypotheses, by a fresh real
variable at once: the propositional hypotheses that mention one are reverted, the reverted target
is traversed and each subterm that is a term of `terms` is replaced by its variable, stopping
there, so that a term inside a replaced term goes with it, and the variables and hypotheses are
introduced again. Each traversal caches its result by subterm, so a goal built with sharing is
read with one visit per distinct subterm in each traversal; looking a subterm up among `terms`
compares it structurally, which can walk the arguments of separately built copies. Returns the
variables, the new goal and the map from the reverted hypotheses to their copies, or `none` when
the generalized goal does not type-check or a term mentions a reverted hypothesis; the hypotheses
may already be reverted then, so a caller that needs the original state restores it, as `purify`
does. Each first component of `aliases`, definitionally equal to its second component, a term of
`terms`, joins the replacement map with that term's variable, unless it mentions a reverted
hypothesis; the result records, for each alias, whether it joined. An alias inside a replaced term
disappears with that term. -/
def generalizeAll (goal : MVarId) (terms : Array Expr) (aliases : Array (Expr × Expr)) :
    MetaM (Option (Array FVarId × MVarId × Std.HashMap FVarId FVarId × Array Bool)) :=
    goal.withContext do
  let index := termIndex terms aliases
  let mut revert := #[]
  -- Whether a subterm mentions a term, remembered across the hypotheses.
  let mut seen := {}
  for d in ← propHyps do
    let (b, s) := (mentions index (← instantiateMVars d.type)).run seen
    seen := s
    if b then revert := revert.push d.fvarId
  let (reverted, g) ← goal.revert revert (preserveOrder := true)
  let scope : Std.HashMap Expr Nat := reverted.foldl (fun m x => m.insert (.fvar x) 0) {}
  -- One search over all the terms and aliases, so that a subterm they share is read once.
  let (inTerms, inScope) := (mentions scope (mkAppN (mkConst `terms) terms)).run {}
  if inTerms then
    return none
  -- An alias that mentions a reverted local is no longer found as it was recorded, so it is
  -- left in place, as a term distinct from its representative.
  let replaced := (aliases.foldl (init := (#[], inScope)) fun (r, c) (a, _) =>
    let (b, c) := (mentions scope a).run c
    (r.push !b, c)).1
  let index := if aliases.isEmpty then index else
    termIndex terms ((aliases.zip replaced).filterMap fun (p, b) => if b then some p else none)
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let some motive ← withReals terms.size fun vars => do
        let body := target.replace fun t => index[t]?.map (vars[·]!)
        let motive ← mkForallFVars vars body
        return if ← isTypeCorrect motive then some motive else none
      | return none
    let m ← mkFreshExprSyntheticOpaqueMVar motive (← g.getTag)
    g.assign (mkAppN m terms)
    let (vars, g) ← m.mvarId!.introNP terms.size
    let (hyps, g) ← g.introNP reverted.size
    let map := (reverted.zip hyps).foldl (fun m (a, b) => m.insert a b) {}
    return some (vars, g, map, replaced)



/-! ## `|·|`, `max` and `min` under binders

A term that mentions a variable bound inside the target cannot become a variable `ρᵢ`. When it is
`|t|`, `max a b` or `min a b`, each comparison holding it is rewritten instead, by an equivalence
(`Expand`): directly when the term is a whole side of `<` or `≤` (with `>` and `≥` read reversed),
and otherwise by the case split of the term's defining constraint, innermost term first. -/

/-- The most case splits along one branch of the expansion of a comparison. -/
def splitDepth : Nat := 4

/-- The most copies of comparisons that case splits may produce in a target. A split of a
comparison of the target makes two copies of it; a split of a copy makes one more. -/
def splitCopies : Nat := 64

/-- The decline when the expansion would pass `splitDepth` or `splitCopies`. -/
def splitLimit : MessageData :=
  m!"expanding |·|, max and min under binders needs more case splits than allowed: at most \
    {splitDepth} along one branch of a comparison and {splitCopies} copies of comparisons"

/-- The progress of an expansion: its rewriting steps, the copies of comparisons its case splits
made, and each proposition already expanded, with the steps and copies its expansion took. -/
structure Expansion where
  /-- The rewriting steps. -/
  steps : Nat := 0
  /-- The copies of comparisons made by case splits. -/
  copies : Nat := 0
  /-- Each proposition expanded, with its expansion and the steps and copies it took. -/
  done : Std.HashMap Expr (Option (Expr × Expr) × Nat × Nat) := {}
  /-- Each comparison expanded, by its case-split depth, with the same. -/
  atoms : Std.HashMap (Expr × Nat) (Option (Expr × Expr) × Nat × Nat) := {}

/-- Count `steps` and `copies` more, and decline past `splitCopies`. -/
def Expansion.charge (st : IO.Ref Expansion) (steps copies : Nat) : MetaM Unit := do
  st.modify fun s => { s with steps := s.steps + steps, copies := s.copies + copies }
  if (← st.get).copies > splitCopies then throwError splitLimit

/-- Whether `e` mentions a local not in `outer`. Each shared subterm is read once. -/
def mentionsInner (outer : FVarIdSet) (e : Expr) : Bool :=
  (e.find? fun s => s.isFVar && !outer.contains s.fvarId!).isSome

/-- The kind of `e` when it is `|t|`, `max a b` or `min a b` over `ℝ` under the standard instances
and mentions a local not in `outer`. -/
def splittable (outer : FVarIdSet) (e : Expr) : MetaM (Option Kind) := do
  unless mentionsInner outer e do return none
  match (headArgs e.consumeMData).1 with
  | some ``abs | some ``Max.max | some ``Min.min =>
      match ← kind e with
      | k@(.abs _) | k@(.max ..) | k@(.min ..) => return some k
      | _ => return none
  | _ => return none

/-- The first `splittable` subterm of the real term `e` none of whose arguments holds another,
read through the polynomial operations as purification reads them (`polyHead`, `polyArgs`) and
the arguments of `splittable` terms. Other terms are not entered. A subterm searched without
result is not searched again (`Seen.searched`). -/
partial def innermost (outer : FVarIdSet) (e : Expr) : SeenM (Option (Expr × Kind)) := do
  let e := e.consumeMData
  if (← get).searched.contains ⟨e⟩ then return none
  Core.checkSystem "rcf purification"
  let r ← go e
  if r.isNone then modify fun s => { s with searched := s.searched.insert ⟨e⟩ }
  return r
where
  /-- `innermost` on a subterm not searched before. -/
  go (e : Expr) : SeenM (Option (Expr × Kind)) := do
    unless mentionsInner outer e do return none
    if let some k ← splittable outer e then
      for a in k.args do
        if let some r ← innermost outer a then return some r
      return some (e, k)
    unless e.isApp && (← polyHead e) do return none
    for a in polyArgs e do
      if let some r ← innermost outer a then return some r
    return none

/-- The real comparison `p` as its relation and sides, `>` and `≥` reversed to `<` and `≤`; an
order under a nonstandard instance is not a comparison here. -/
def realComparison? (p : Expr) : MetaM (Option (Name × Expr × Expr)) := do
  let (rel, ty, a, b, args) ← match (head? p.consumeMData).getD (.anonymous, #[]) with
    | (``LT.lt, args@#[ty, _, a, b]) => pure (``LT.lt, ty, a, b, args)
    | (``GT.gt, args@#[ty, _, a, b]) => pure (``LT.lt, ty, b, a, args)
    | (``LE.le, args@#[ty, _, a, b]) => pure (``LE.le, ty, a, b, args)
    | (``GE.ge, args@#[ty, _, a, b]) => pure (``LE.le, ty, b, a, args)
    | (``Eq, #[ty, a, b]) => pure (``Eq, ty, a, b, #[])
    | (``Ne, #[ty, a, b]) => pure (``Ne, ty, a, b, #[])
    | _ => return none
  unless ← isRealTy ty do return none
  -- An order under another instance is not read, as `standard` reads an operation.
  if !args.isEmpty && !(← standardArgs rel args) then return none
  return some (rel, a, b)

/-- The direct rewrite of the comparison `l rel r` with `rel` one of `<` and `≤`, when one side
is `splittable`: the statement of `Expand` and its arguments. -/
def direct (outer : FVarIdSet) (rel : Name) (l r : Expr) : MetaM (Option (Name × Array Expr)) := do
  let lt := rel == ``LT.lt
  unless lt || rel == ``LE.le do return none
  if let some k ← splittable outer l then
    match k with
    | .abs t => return some (if lt then ``Expand.abs_lt else ``Expand.abs_le, #[t, r])
    | .max a b => return some (if lt then ``Expand.max_lt else ``Expand.max_le, #[a, b, r])
    | .min a b => return some (if lt then ``Expand.min_lt else ``Expand.min_le, #[a, b, r])
    | _ => pure ()
  if let some k ← splittable outer r then
    match k with
    | .abs t => return some (if lt then ``Expand.lt_abs else ``Expand.le_abs, #[l, t])
    | .max a b => return some (if lt then ``Expand.lt_max else ``Expand.le_max, #[l, a, b])
    | .min a b => return some (if lt then ``Expand.lt_min else ``Expand.le_min, #[l, a, b])
    | _ => pure ()
  return none

/-- `(c₁ ∧ P x) ∨ (c₂ ∧ P y)` with the applications of the motive `P` beta-reduced. -/
def betaSplit (q : Expr) : Expr :=
  match q.app2? ``Or with
  | some (a, b) =>
      match a.app2? ``And, b.app2? ``And with
      | some (c₁, x), some (c₂, y) => mkOr (mkAnd c₁ x.headBeta) (mkAnd c₂ y.headBeta)
      | _, _ => q
  | none => q

/-- `p ↔ q'` from `pf : p ↔ q`, stated as `p ↔ q`, and the expansion of `q`, if any. -/
def chain (p q pf : Expr) (rest : Option (Expr × Expr)) : MetaM (Expr × Expr) := do
  let pf ← mkExpectedTypeHint pf (mkIff p q)
  match rest with
  | none => return (q, pf)
  | some (q', pq) => return (q', ← mkAppM ``Iff.trans #[pf, pq])

/-- The expansions `ra` of `a` and `rb` of `b` combined by `congr`, a statement
`(a ↔ a') → (b ↔ b') → (op a b ↔ op a' b')` that `mk` builds the right side of. -/
def combine (a b : Expr) (ra rb : Option (Expr × Expr)) (mk : Expr → Expr → Expr)
    (congr : Name) : MetaM (Option (Expr × Expr)) := do
  if ra.isNone && rb.isNone then return none
  let (a', pa) ← ra.getDM do return (a, ← mkAppM ``Iff.refl #[a])
  let (b', pb) ← rb.getDM do return (b, ← mkAppM ``Iff.refl #[b])
  return some (mk a' b', ← mkAppM congr #[pa, pb])

mutual

/-- Expand the comparison `p` at case-split depth `depth`: the expanded proposition and a proof
of `p ↔ p'`, or `none` when `p` is not a real comparison or holds no `splittable` term that can
be expanded. -/
partial def expandAtom (outer : FVarIdSet) (st : IO.Ref Expansion) (depth : Nat) (p : Expr) :
    MetaM (Option (Expr × Expr)) := do
  Core.checkSystem "rcf purification"
  if let some (r, steps, copies) := (← st.get).atoms[(p, depth)]? then
    Expansion.charge st steps copies
    return r
  unless mentionsInner outer p do return none
  let (steps, copies) := ((← st.get).steps, (← st.get).copies)
  let r ← expandNew outer st depth p
  st.modify fun s =>
    { s with atoms := s.atoms.insert (p, depth) (r, s.steps - steps, s.copies - copies) }
  return r

/-- `expandAtom` on a comparison not expanded before at this depth. -/
partial def expandNew (outer : FVarIdSet) (st : IO.Ref Expansion) (depth : Nat) (p : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let some (rel, l, r) ← realComparison? p | return none
  if let some (thm, args) ← direct outer rel l r then
    let pf ← mkAppM thm args
    if let some (lhs, rhs) := (← inferType pf).iff? then
      if ← withNewMCtxDepth <| withReducibleAndInstances <| isDefEq lhs p then
        Expansion.charge st 1 0
        return some (← chain p rhs pf (← expandParts outer st depth rhs))
  let some (occ, k) ← (do
      if let some r ← innermost outer l then return some r
      innermost outer r : SeenM _).run' {} | return none
  -- Every occurrence of `occ`, up to syntactic equality, is abstracted.
  let motive ← withLocalDeclD `y (mkConst ``Real) fun y =>
    mkLambdaFVars #[y] (p.replace fun s => if s == occ then some y else none)
  unless ← isTypeCorrect motive do return none
  if depth ≥ splitDepth then throwError splitLimit
  Expansion.charge st 1 (if depth == 0 then 2 else 1)
  let (thm, args) := match k with
    | .abs t => (``Expand.abs_split, #[t])
    | .max a b => (``Expand.max_split, #[a, b])
    | _ => (``Expand.min_split, k.args)
  let pf ← mkAppM thm (#[motive] ++ args)
  let some (_, rhs) := (← inferType pf).iff? | return none
  let rhs := betaSplit rhs
  return some (← chain p rhs pf (← expandParts outer st (depth + 1) rhs))

/-- Expand the comparisons of `q` read through `∧` and `∨`. -/
partial def expandParts (outer : FVarIdSet) (st : IO.Ref Expansion) (depth : Nat) (q : Expr) :
    MetaM (Option (Expr × Expr)) := do
  if let some (a, b) := q.app2? ``And then
    return ← combine a b (← expandParts outer st depth a) (← expandParts outer st depth b)
      mkAnd ``and_congr
  if let some (a, b) := q.app2? ``Or then
    return ← combine a b (← expandParts outer st depth a) (← expandParts outer st depth b)
      mkOr ``or_congr
  expandAtom outer st depth q

end

/-- Expand the comparisons of the proposition `p`, read through `∧`, `∨`, `↔`, `¬`, `→`, `∀`
and `∃` as the reifier reads them, binders opened as fresh locals. Each proposition is expanded
once; a repeat counts the steps and copies of its first expansion again. With `leading`, the
leading block of `∀ x : ℝ` binders and the antecedents between them, as `introBlock` reads it,
is read first: its variables join `outer`, so terms in them are left to purification. -/
partial def expandProp (outer : FVarIdSet) (st : IO.Ref Expansion) (p : Expr)
    (leading := false) : MetaM (Option (Expr × Expr)) := do
  let p := p.consumeMData
  Core.checkSystem "rcf purification"
  if leading then
    if let .forallE n d b bi := p then
      if !b.hasLooseBVar 0 && (← isProp d) then
        return ← combine d b (← expandProp outer st d) (← expandProp outer st b (leading := true))
          (fun a b => .forallE n a b bi) ``imp_congr
      if ← isRealTy d then
        return ← withLocalDecl n bi d fun x => do
          let some (q, pf) ← expandProp (outer.insert x.fvarId!) st (b.instantiate1 x)
              (leading := true) | return none
          return some (← mkForallFVars #[x] q,
            ← mkAppM ``forall_congr' #[← mkLambdaFVars #[x] pf])
  if let some (r, steps, copies) := (← st.get).done[p]? then
    Expansion.charge st steps copies
    return r
  let (steps, copies) := ((← st.get).steps, (← st.get).copies)
  let two (a b : Expr) (mk : Expr → Expr → Expr) (congr : Name) := do
    combine a b (← expandProp outer st a) (← expandProp outer st b) mk congr
  let r ← match p with
    | .forallE n d b bi =>
        if !b.hasLooseBVar 0 && (← isProp d) then
          two d b (fun a b => .forallE n a b bi) ``imp_congr
        else withLocalDecl n bi d fun x => do
          let some (q, pf) ← expandProp outer st (b.instantiate1 x) | return none
          return some (← mkForallFVars #[x] q, ← mkAppM ``forall_congr' #[← mkLambdaFVars #[x] pf])
    | _ =>
      match (head? p).getD (.anonymous, #[]) with
      | (``And, #[a, b]) => two a b mkAnd ``and_congr
      | (``Or, #[a, b]) => two a b mkOr ``or_congr
      | (``Iff, #[a, b]) => two a b mkIff ``iff_congr
      | (``Not, #[a]) =>
          match ← expandProp outer st a with
          | some (a', pa) => pure (some (mkNot a', ← mkAppM ``not_congr #[pa]))
          | none => pure none
      | (``Exists, #[α, f]) =>
          match f.consumeMData with
          | .lam n d b bi => withLocalDecl n bi d fun x => do
              let some (q, pf) ← expandProp outer st (b.instantiate1 x) | return none
              let q' := mkApp2 (.const ``Exists p.getAppFn.constLevels!) α (← mkLambdaFVars #[x] q)
              return some (q', ← mkAppM ``exists_congr #[← mkLambdaFVars #[x] pf])
          | _ => pure none
      | _ => expandAtom outer st 0 p
  st.modify fun s =>
    { s with done := s.done.insert p (r, s.steps - steps, s.copies - copies) }
  return r

/-- The subterms read by `innerCandidate`, with their binder depths, and whether each mentions a
loose bound variable below a depth. -/
structure Candidates where
  /-- The subterms searched, with their depths. -/
  searched : Std.HashSet (Sym.ExprPtr × Nat) := {}
  /-- Whether a subterm has a loose bound variable of index below the depth. -/
  below : Std.HashMap (Sym.ExprPtr × Nat) Bool := {}

/-- Whether `e` has a loose bound variable of index below `k`. Each shared subterm is read once
per `k`. -/
partial def bvarBelow (e : Expr) (k : Nat) : StateRefT Candidates MetaM Bool := do
  if e.looseBVarRange == 0 || k == 0 then return false
  if let some b := (← get).below[((⟨e⟩ : Sym.ExprPtr), k)]? then return b
  Core.checkSystem "rcf purification"
  let r ← match e with
    | .bvar i => pure (decide (i < k))
    | .app f a => pure ((← bvarBelow f k) || (← bvarBelow a k))
    | .lam _ d b _ | .forallE _ d b _ => pure ((← bvarBelow d k) || (← bvarBelow b (k + 1)))
    | .letE _ t v b _ =>
        pure ((← bvarBelow t k) || (← bvarBelow v k) || (← bvarBelow b (k + 1)))
    | .mdata _ b | .proj _ _ b => bvarBelow b k
    | _ => pure false
  modify fun s => { s with below := s.below.insert (⟨e⟩, k) r }
  return r

/-- Whether `e`, entered under `depth` binders past the leading block, has an application of
`abs`, `max` or `min` that mentions one of those binders. Each shared subterm is read once per
depth. -/
partial def innerCandidate (e : Expr) (depth : Nat) : StateRefT Candidates MetaM Bool := do
  if (← get).searched.contains (⟨e⟩, depth) then return false
  modify fun s => { s with searched := s.searched.insert (⟨e⟩, depth) }
  Core.checkSystem "rcf purification"
  if (e.isAppOfArity ``abs 4 || e.isAppOfArity ``Max.max 4 || e.isAppOfArity ``Min.min 4) &&
      (← bvarBelow e depth) then
    return true
  match e with
  | .app f a => return (← innerCandidate f depth) || (← innerCandidate a depth)
  | .lam _ d b _ | .forallE _ d b _ =>
      return (← innerCandidate d depth) || (← innerCandidate b (depth + 1))
  | .letE _ t v b _ =>
      return (← innerCandidate t depth) || (← innerCandidate v depth) ||
        (← innerCandidate b (depth + 1))
  | .mdata _ b | .proj _ _ b => innerCandidate b depth
  | _ => return false

/-- Whether the target `p` has an application of `abs`, `max` or `min` that mentions a variable
bound inside it, other than those of the leading block of `∀ x : ℝ` binders that `introBlock`
reads. Only such a target is expanded. A leading binder whose type mentions an earlier one ends
the search: such a target is not expanded. -/
partial def hasCandidate (p : Expr) : StateRefT Candidates MetaM Bool :=
  return (← go p).getD false
where
  /-- `hasCandidate` on `p`, or `none` when its leading block has a binder whose type mentions
  an earlier binder. -/
  go (p : Expr) : StateRefT Candidates MetaM (Option Bool) := do
    let p := p.consumeMData
    if let .forallE _ d b _ := p then
      if !b.hasLooseBVar 0 && (← isProp d) then
        let some rest ← go b | return none
        return some ((← innerCandidate d 0) || rest)
      if d.hasLooseBVars then return none
      if ← isRealTy d then return ← go b
    return some (← innerCandidate p 0)

/-- Expand `|·|`, `max` and `min` in variables bound inside the target of `goal` (`Expand`),
other than those of its leading block of `∀ x : ℝ` binders, which `introBlock` introduces.
Returns the new goal and the number of rewriting steps, or `goal` itself and `0` when there is
nothing to expand. Throws `splitLimit` when the case splits would pass `splitDepth` or
`splitCopies`. -/
def expandBound (goal : MVarId) : MetaM (MVarId × Nat) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  unless ← (hasCandidate target).run' {} do return (goal, 0)
  let outer : FVarIdSet := (← getLCtx).foldl (fun s d => s.insert d.fvarId) {}
  let st ← IO.mkRef ({} : Expansion)
  let some (target', pf) ← expandProp outer st target (leading := true) | return (goal, 0)
  return (← goal.replaceTargetEq target' (← mkPropExt pf), (← st.get).steps)

/-- Purify `goal`: replace the non-polynomial real terms of its target and hypotheses by fresh
variables `ρᵢ`, numbered innermost first, each with its defining constraint. Each hint becomes a
hypothesis first, so that its statement is purified with the rest. Returns `none` when nothing
changed. -/
def purify (goal : MVarId) (hints : Option (Array Expr)) : TacticM (Option Result) := do
  let saved ← saveState
  -- Local definitions are unfolded in the target, as the methods do.
  let mut goal ← goal.withContext do
    goal.replaceTargetDefEq
      (← Hex.RealFormula.Reify.unfoldLets (← instantiateMVars (← goal.getType)))
  -- The hint copies, the introduced antecedents and the constraint hypotheses, with `false`
  -- for the constraints.
  let mut tracked : Array (FVarId × Bool) := #[]
  for h in hints.getD #[] do
    let (v, g) ← (← goal.assert `hint (← instantiateMVars (← inferType h)) h).intro1P
    goal := g; tracked := tracked.push (v, true)
  let (g, expanded) ← expandBound goal
  goal := g
  if expanded == 0 && (← collect goal (bound := true)).isEmpty then saved.restore; return none
  let inTarget ← goal.withContext do
    return (← (propCollect true (← instantiateMVars (← goal.getType))).run {}).2.found
  if !inTarget.isEmpty then
    let (g, props) ← introBlock goal
    goal := g; tracked := tracked ++ props.map (·, true)
  let seen ← collectSeen goal
  let terms := seen.found
  if terms.isEmpty then
    if expanded == 0 then saved.restore; return none
    return some { goal, expanded, hints := hints.map fun _ => tracked.filterMap fun (h, hint) =>
      if hint then some (Expr.fvar h) else none }
  -- The constraints, stated on the terms as they occur. A constraint is a fact for the guards of
  -- the terms after it.
  let (constraints, exact, exactAliases) ← goal.withContext do
    let mut fs ← facts
    let mut constraints := #[]
    let mut exact := #[]
    for (t, i) in terms.zipIdx do
      let k ← kind t
      let c? ← try constraint fs t k catch _ => pure none
      if let some c := c? then
        let ty ← instantiateMVars (← inferType c)
        constraints := constraints.push (c, ty, i)
        fs ← addFact c ty fs
      exact := exact.push (k.exact && c?.isSome)
    -- An alias keeps its own constraint, which generalization states on its representative's
    -- variable: an alias read exactly makes that variable exact, if generalization replaces it.
    -- The constraint belongs to its representative's term.
    let position := termIndex terms #[]
    let mut exactAliases := #[]
    for (a, r) in seen.aliases, j in [:seen.aliases.size] do
      let k ← kind a
      let c? ← try constraint fs a k catch _ => pure none
      if let some c := c? then
        let ty ← instantiateMVars (← inferType c)
        constraints := constraints.push (c, ty, position[r]?.getD terms.size)
        fs ← addFact c ty fs
        if k.exact then
          if let some i := position[r]? then exactAliases := exactAliases.push (j, i)
    return (constraints, exact, exactAliases)
  for (c, ty, _) in constraints do
    let (h, g) ← goal.withContext do (← goal.assert `hρ ty c).intro1P
    goal := g; tracked := tracked.push (h, false)
  let some (vars, g, map, replaced) ← generalizeAll goal terms seen.aliases
    | saved.restore; return none
  let exact := exactAliases.foldl (fun e (j, i) => if replaced[j]! then e.set! i true else e) exact
  tracked := tracked.map fun (h, hint) => (map.getD h h, hint)
  -- Aliases are not replaced in the display, so that no displayed term refers to its own
  -- variable, directly or through another.
  let index := termIndex terms #[]
  -- Each term is shown with the terms inside it replaced, by one traversal shared by all.
  let mut cache := {}
  let mut shown := #[]
  for t in terms do
    let (s, c) := (match t with
      | .app f a => do return mkApp (← replaceTerms index vars f) (← replaceTerms index vars a)
      | _ => pure t : StateM _ Expr).run cache
    cache := c
    shown := shown.push s
  let entries ← g.withContext do
    -- The context is sanitized once for all the entries, not once per printed term.
    let lctx := (← getLCtx).sanitizeNames.run' { options := ← getOptions }
    Meta.withLCtx' lctx do
      terms.zipIdx.mapM fun (t, i) => do
        let pp (e : Expr) : MetaM Format := do PrettyPrinter.ppTerm (← PrettyPrinter.delab e)
        let name := toString (← pp (.fvar vars[i]!))
        return { var := .fvar vars[i]!, exact := exact[i]!, name,
                 large := !exact[i]! && seen.large.contains ⟨t⟩,
                 shown := s!"{name} := {← pp shown[i]!}" : Entry }
  let hyps := tracked.filterMap fun (h, hint) => if hint then none else some h
  let hints := hints.map fun _ => tracked.filterMap fun (h, hint) =>
    if hint then some (Expr.fvar h) else none
  return some { goal := g, entries, hyps, owners := constraints.map (·.2.2), hints, expanded }

end Hex.RealTactic.Purify
