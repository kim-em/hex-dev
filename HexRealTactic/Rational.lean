/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Linear sentences over `ℚ` hold exactly when they hold over `ℝ`

A linear formula has atoms `∑ cᵢ xᵢ + d < 0`, `≤ 0` or `= 0` with rational coefficients, the
Boolean connectives, and quantifiers over the field. `Formula.denote K` reads it in any ordered
field `K`. Ordered divisible abelian groups admit quantifier elimination, so a linear formula with
rational parameters has the same truth value in every ordered field that contains them.
`Formula.transfer` states this for `ℚ` inside `K`; the front-end uses it with `K = ℝ`.

The proof eliminates quantifiers by the Ferrante–Rackoff method (`Formula.fr`), whose
correctness `Formula.fr_correct` holds in every ordered field: `∃ x, φ x` holds exactly when
`φ` holds at `-∞`, at `+∞`, or at the midpoint of two roots of its atoms, the test points.
A quantifier-free formula transfers because the cast `ℚ → K` is an ordered field embedding.
The elimination is a proof device only: no proof evaluates it.
-/

@[expose] public section

namespace Hex.RealTactic.Rational

/-- Evaluate a coefficient list against an environment: the `i`th coefficient multiplies the
`i`th value, the innermost bound variable first. Missing values count as `0`. -/
def evalC {K : Type*} [Field K] : List ℚ → List K → K
  | [], _ => 0
  | a :: c, ρ => (a : K) * ρ.headD 0 + evalC c ρ.tail

/-- The linear form `∑ cᵢ xᵢ + d`. -/
structure Lin where
  /-- The coefficients `cᵢ`, innermost variable first. -/
  c : List ℚ
  /-- The constant term `d`. -/
  d : ℚ

/-- Coefficientwise sum. -/
def addC : List ℚ → List ℚ → List ℚ
  | [], e => e
  | c, [] => c
  | a :: c, b :: e => (a + b) :: addC c e

namespace Lin

variable {K : Type*} [Field K]

/-- The value of the form in an environment. -/
def eval (l : Lin) (ρ : List K) : K := evalC l.c ρ + (l.d : K)

/-- The coefficient of the innermost variable. -/
def head (l : Lin) : ℚ := l.c.headD 0

/-- The form without its innermost variable, over the outer variables. -/
def tail (l : Lin) : Lin := ⟨l.c.tail, l.d⟩

/-- Sum of two forms. -/
def add (l m : Lin) : Lin := ⟨addC l.c m.c, l.d + m.d⟩

/-- A rational multiple of a form. -/
def smul (q : ℚ) (l : Lin) : Lin := ⟨l.c.map (q * ·), q * l.d⟩

/-- The form `-tail / head`: when `head ≠ 0`, the root of the form in its innermost variable. -/
def root (l : Lin) : Lin := smul (-l.head⁻¹) l.tail

/-- The form after substituting `t` for its innermost variable. -/
def subst (l : Lin) (t : Lin) : Lin := add (smul l.head t) l.tail

/-- The midpoint of two forms. -/
def mid (l m : Lin) : Lin := smul (1 / 2) (add l m)

section CharZero

variable [CharZero K]

/-- `evalC` is additive in the coefficient list. -/
theorem evalC_add (c e : List ℚ) (ρ : List K) :
    evalC (addC c e) ρ = evalC c ρ + evalC e ρ := by
  induction c generalizing e ρ with
  | nil => simp [addC, evalC]
  | cons a c ih =>
    cases e with
    | nil => simp [addC, evalC]
    | cons b e => simp only [addC, evalC, ih]; push_cast; ring

/-- Scaling every coefficient by `q` scales `evalC` by `q`. -/
theorem evalC_smul (q : ℚ) (c : List ℚ) (ρ : List K) :
    evalC (c.map (q * ·)) ρ = (q : K) * evalC c ρ := by
  induction c generalizing ρ with
  | nil => simp [evalC]
  | cons a c ih => simp only [List.map_cons, evalC, ih]; push_cast; ring

/-- The value of a sum of forms is the sum of their values. -/
@[simp] theorem eval_add (l m : Lin) (ρ : List K) : (add l m).eval ρ = l.eval ρ + m.eval ρ := by
  simp only [add, eval, evalC_add]; push_cast; ring

/-- The value of `smul q l` is `q` times the value of `l`. -/
@[simp] theorem eval_smul (q : ℚ) (l : Lin) (ρ : List K) :
    (smul q l).eval ρ = (q : K) * l.eval ρ := by
  simp only [smul, eval, evalC_smul]; push_cast; ring

omit [CharZero K] in
/-- A form's value splits into its head times the innermost variable plus its tail. -/
theorem eval_cons (l : Lin) (x : K) (ρ : List K) :
    l.eval (x :: ρ) = (l.head : K) * x + l.tail.eval ρ := by
  rcases l with ⟨_ | ⟨a, c⟩, d⟩
  · simp [eval, evalC, head, tail]
  · simp only [eval, evalC, head, tail, List.headD_cons, List.tail_cons]; ring

/-- `l.root` evaluates to `-(head⁻¹ * tail)`; when `l.head ≠ 0`, this is the value of the innermost
variable at which `l` vanishes. -/
theorem eval_root (l : Lin) (ρ : List K) :
    l.root.eval ρ = -((l.head : K)⁻¹ * l.tail.eval ρ) := by
  simp [root]

/-- Substituting `t` for the innermost variable evaluates `l` at the value of `t`. -/
theorem eval_subst (l t : Lin) (ρ : List K) :
    (l.subst t).eval ρ = l.eval (t.eval ρ :: ρ) := by
  simp [subst, eval_cons]

/-- The midpoint of two forms evaluates to the mean of their values. -/
theorem eval_mid (l m : Lin) (ρ : List K) : (mid l m).eval ρ = (l.eval ρ + m.eval ρ) / 2 := by
  simp only [mid, eval_smul, eval_add]; push_cast; ring

/-- A form with a nonzero head is its head times the distance to its root. -/
theorem eval_cons_eq (l : Lin) (h : l.head ≠ 0) (x : K) (ρ : List K) :
    l.eval (x :: ρ) = (l.head : K) * (x - l.root.eval ρ) := by
  have : (l.head : K) ≠ 0 := by exact_mod_cast h
  rw [eval_cons, eval_root, mul_sub, mul_neg, ← mul_assoc, mul_inv_cancel₀ this, one_mul,
    sub_neg_eq_add]

end CharZero

/-- `evalC` commutes with the cast from `ℚ` to an ordered field. -/
theorem evalC_cast [LinearOrder K] [IsStrictOrderedRing K] (c : List ℚ) (ρ : List ℚ) :
    evalC c (ρ.map ((↑) : ℚ → K)) = ((evalC c ρ : ℚ) : K) := by
  induction c generalizing ρ with
  | nil => simp [evalC]
  | cons a c ih =>
    cases ρ with
    | nil =>
      have := ih []
      simp only [List.map_nil] at this
      simp [evalC, this]
    | cons x ρ => simp [evalC, ih]

/-- A form's value commutes with the cast from `ℚ` to an ordered field. -/
theorem eval_cast [LinearOrder K] [IsStrictOrderedRing K] (l : Lin) (ρ : List ℚ) :
    l.eval (ρ.map ((↑) : ℚ → K)) = ((l.eval ρ : ℚ) : K) := by
  simp [eval, evalC_cast]

end Lin

/-- The comparisons of a form with `0`. -/
inductive Rel where
  | lt | le | eq
  deriving DecidableEq

attribute [nolint docBlameThm] Rel.ofNat_ctorIdx

/-- The comparison `v ⋈ 0`. -/
def Rel.holds {K : Type*} [Field K] [LinearOrder K] : Rel → K → Prop
  | .lt, v => v < 0
  | .le, v => v ≤ 0
  | .eq, v => v = 0

/-- Linear formulas, with variables by de Bruijn index. -/
inductive Formula where
  | atom (r : Rel) (l : Lin)
  | tt
  | ff
  | not (p : Formula)
  | and (p q : Formula)
  | or (p q : Formula)
  | imp (p q : Formula)
  | iff (p q : Formula)
  | ex (p : Formula)
  | all (p : Formula)

namespace Formula

/-- The meaning of a formula in the ordered field `K`, with `ρ` the values of its free
variables, innermost first. -/
def denote (K : Type*) [Field K] [LinearOrder K] : Formula → List K → Prop
  | atom r l, ρ => r.holds (l.eval ρ)
  | tt, _ => True
  | ff, _ => False
  | not p, ρ => ¬denote K p ρ
  | and p q, ρ => denote K p ρ ∧ denote K q ρ
  | or p q, ρ => denote K p ρ ∨ denote K q ρ
  | imp p q, ρ => denote K p ρ → denote K q ρ
  | iff p q, ρ => (denote K p ρ ↔ denote K q ρ)
  | ex p, ρ => ∃ x, denote K p (x :: ρ)
  | all p, ρ => ∀ x, denote K p (x :: ρ)

/-- The formula has no quantifier. -/
def qf : Formula → Prop
  | atom .. | tt | ff => True
  | not p => p.qf
  | and p q | or p q | imp p q | iff p q => p.qf ∧ q.qf
  | ex _ | all _ => False

/-- The atoms of a quantifier-free formula. -/
def atoms : Formula → List (Rel × Lin)
  | atom r l => [(r, l)]
  | not p => p.atoms
  | and p q | or p q | imp p q | iff p q => p.atoms ++ q.atoms
  | _ => []

/-- Replace every atom of a quantifier-free formula. -/
def map (f : Rel → Lin → Formula) : Formula → Formula
  | atom r l => f r l
  | not p => not (map f p)
  | and p q => and (map f p) (map f q)
  | or p q => or (map f p) (map f q)
  | imp p q => imp (map f p) (map f q)
  | iff p q => iff (map f p) (map f q)
  | p => p

/-- The roots, in the innermost variable, of the atoms that depend on it. -/
def roots (φ : Formula) : List Lin :=
  (φ.atoms.filter fun a => a.2.head ≠ 0).map fun a => a.2.root

/-- The formula with `t` substituted for its innermost variable. -/
def subst (φ : Formula) (t : Lin) : Formula := φ.map fun r l => atom r (l.subst t)

/-- An atom whose form tends to `-∞`. -/
def negInf : Rel → Formula
  | .lt | .le => tt
  | .eq => ff

/-- An atom whose form tends to `+∞`. -/
def posInf (_ : Rel) : Formula := ff

/-- The formula at `-∞` in its innermost variable. -/
def minf (φ : Formula) : Formula := φ.map fun r l =>
  if l.head = 0 then atom r l.tail
  else if 0 < l.head then negInf r else posInf r

/-- The formula at `+∞` in its innermost variable. -/
def pinf (φ : Formula) : Formula := φ.map fun r l =>
  if l.head = 0 then atom r l.tail
  else if 0 < l.head then posInf r else negInf r

/-- The disjunction of a list of formulas. -/
def bigOr : List Formula → Formula
  | [] => ff
  | p :: ps => or p (bigOr ps)

/-- The formula at the midpoints of each pair of roots, a root paired with itself included. -/
def tests (φ : Formula) : List Formula :=
  φ.roots.flatMap fun r => φ.roots.map fun s => φ.subst (r.mid s)

/-- Ferrante–Rackoff elimination of `∃` over the innermost variable of a quantifier-free
formula: the formula at `-∞`, at `+∞`, or at one of its test points. -/
def fr (φ : Formula) : Formula := or (minf φ) (or (pinf φ) (bigOr φ.tests))

/-- Quantifier elimination, innermost quantifier first; `∀` is `¬∃¬`. -/
def qe : Formula → Formula
  | not p => not (qe p)
  | and p q => and (qe p) (qe q)
  | or p q => or (qe p) (qe q)
  | imp p q => imp (qe p) (qe q)
  | iff p q => iff (qe p) (qe q)
  | ex p => fr (qe p)
  | all p => not (fr (not (qe p)))
  | p => p

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- An atom's meaning. -/
abbrev holdsAt (a : Rel × Lin) (ρ : List K) : Prop := a.1.holds (a.2.eval ρ)

/-- Replacing atoms by quantifier-free formulas keeps a formula quantifier-free. -/
theorem map_qf {f : Rel → Lin → Formula} (hf : ∀ r l, (f r l).qf) :
    ∀ {φ : Formula}, φ.qf → (φ.map f).qf
  | atom r l, _ => hf r l
  | tt, _ | ff, _ => trivial
  | not p, h => map_qf hf (φ := p) h
  | and _ _, ⟨h₁, h₂⟩ | or _ _, ⟨h₁, h₂⟩ | imp _ _, ⟨h₁, h₂⟩ | iff _ _, ⟨h₁, h₂⟩ =>
    ⟨map_qf hf h₁, map_qf hf h₂⟩

omit [IsStrictOrderedRing K] in
/-- Replacing each atom by a formula with its meaning preserves the meaning. -/
theorem denote_map {f : Rel → Lin → Formula} {φ : Formula} (hφ : φ.qf) {σ τ : List K}
    (h : ∀ a ∈ φ.atoms, holdsAt a σ ↔ denote K (f a.1 a.2) τ) :
    denote K φ σ ↔ denote K (φ.map f) τ := by
  induction φ with
  | atom r l => exact h (r, l) (by simp [atoms])
  | tt | ff => simp [denote, map]
  | not p ih => simp only [denote, map]; rw [ih hφ fun a ha => h a ha]
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq | iff p q ihp ihq =>
    obtain ⟨h₁, h₂⟩ : p.qf ∧ q.qf := hφ
    simp only [denote, map]
    rw [ihp h₁ fun a ha => h a (by simp [atoms, ha]),
      ihq h₂ fun a ha => h a (by simp [atoms, ha])]
  | ex _ _ | all _ _ => exact (hφ : False).elim

omit [IsStrictOrderedRing K] in
/-- Formulas with the same atom values have the same meaning. -/
theorem denote_congr {φ : Formula} (hφ : φ.qf) {σ τ : List K}
    (h : ∀ a ∈ φ.atoms, holdsAt a σ ↔ holdsAt a τ) : denote K φ σ ↔ denote K φ τ := by
  have := denote_map (f := atom) hφ (σ := σ) (τ := τ) h
  have hid : ∀ {ψ : Formula}, ψ.qf → ψ.map atom = ψ := by
    intro ψ hψ
    induction ψ with
    | atom | tt | ff => rfl
    | not p ih => simp only [map, ih hψ]
    | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq | iff p q ihp ihq =>
      obtain ⟨h₁, h₂⟩ : p.qf ∧ q.qf := hψ
      simp only [map, ihp h₁, ihq h₂]
    | ex _ _ | all _ _ => exact (hψ : False).elim
  rwa [hid hφ] at this

/-- For a quantifier-free formula, substitution for the innermost variable means evaluation at
the substituted value. -/
theorem denote_subst {φ : Formula} (hφ : φ.qf) (t : Lin) (ρ : List K) :
    denote K (φ.subst t) ρ ↔ denote K φ (t.eval ρ :: ρ) :=
  (denote_map hφ fun a _ => by simp [denote, Lin.eval_subst]).symm

/-- An atom of `φ` with a nonzero head contributes its root to `φ.roots`. -/
theorem mem_roots {φ : Formula} {a : Rel × Lin} (ha : a ∈ φ.atoms) (h : a.2.head ≠ 0) :
    a.2.root ∈ φ.roots := by
  simp only [roots, List.mem_map, List.mem_filter]
  exact ⟨a, ⟨ha, by simpa using h⟩, rfl⟩

/-- For `a ≠ 0`, an atom `a * u ⋈ 0` with `u < 0` means `negInf` or `posInf`, by the sign of
`a`. -/
theorem atom_neg_inf (r : Rel) {a : ℚ} (ha : a ≠ 0) {u : K} (hu : u < 0) (σ : List K) :
    r.holds ((a : K) * u) ↔ denote K (if 0 < a then negInf r else posInf r) σ := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · have : (a : K) < 0 := by exact_mod_cast ha
    have hp : 0 < (a : K) * u := mul_pos_of_neg_of_neg this hu
    simp only [not_lt.mpr ha.le, ↓reduceIte]
    cases r <;> simp [Rel.holds, posInf, denote, hp.ne', not_lt.mpr hp.le, not_le.mpr hp]
  · have : 0 < (a : K) := by exact_mod_cast ha
    have hn : (a : K) * u < 0 := mul_neg_of_pos_of_neg this hu
    simp only [ha, ↓reduceIte]
    cases r <;> simp [Rel.holds, negInf, denote, hn, hn.le, hn.ne]

/-- For `a ≠ 0`, an atom `a * u ⋈ 0` with `0 < u` means `posInf` or `negInf`, by the sign of
`a`. -/
theorem atom_pos_inf (r : Rel) {a : ℚ} (ha : a ≠ 0) {u : K} (hu : 0 < u) (σ : List K) :
    r.holds ((a : K) * u) ↔ denote K (if 0 < a then posInf r else negInf r) σ := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · have : (a : K) < 0 := by exact_mod_cast ha
    have hn : (a : K) * u < 0 := mul_neg_of_neg_of_pos this hu
    simp only [not_lt.mpr ha.le, ↓reduceIte]
    cases r <;> simp [Rel.holds, negInf, denote, hn, hn.le, hn.ne]
  · have : 0 < (a : K) := by exact_mod_cast ha
    have hp : 0 < (a : K) * u := mul_pos this hu
    simp only [ha, ↓reduceIte]
    cases r <;> simp [Rel.holds, posInf, denote, hp.ne', not_lt.mpr hp.le, not_le.mpr hp]

/-- Below every root, a quantifier-free `φ` has the meaning of its formula at `-∞`. -/
theorem denote_minf {φ : Formula} (hφ : φ.qf) {x : K} {ρ : List K}
    (hx : ∀ r ∈ φ.roots, x < r.eval ρ) : denote K φ (x :: ρ) ↔ denote K φ.minf ρ := by
  refine denote_map hφ fun a ha => ?_
  by_cases h0 : a.2.head = 0
  · simp [holdsAt, h0, denote, Lin.eval_cons]
  · simp only [h0, ↓reduceIte]
    show a.1.holds (a.2.eval (x :: ρ)) ↔ _
    rw [Lin.eval_cons_eq _ h0]
    exact atom_neg_inf _ h0 (sub_neg.mpr (hx _ (mem_roots ha h0))) ρ

/-- Above every root, a quantifier-free `φ` has the meaning of its formula at `+∞`. -/
theorem denote_pinf {φ : Formula} (hφ : φ.qf) {x : K} {ρ : List K}
    (hx : ∀ r ∈ φ.roots, r.eval ρ < x) : denote K φ (x :: ρ) ↔ denote K φ.pinf ρ := by
  refine denote_map hφ fun a ha => ?_
  by_cases h0 : a.2.head = 0
  · simp [holdsAt, h0, denote, Lin.eval_cons]
  · simp only [h0, ↓reduceIte]
    show a.1.holds (a.2.eval (x :: ρ)) ↔ _
    rw [Lin.eval_cons_eq _ h0]
    exact atom_pos_inf _ h0 (sub_pos.mpr (hx _ (mem_roots ha h0))) ρ

omit [IsStrictOrderedRing K] in
/-- A comparison with `0` has the same truth at two values of the same strict sign. -/
theorem holds_iff_of_sign (r : Rel) {u v : K} (h : (u < 0 ∧ v < 0) ∨ (0 < u ∧ 0 < v)) :
    r.holds u ↔ r.holds v := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases r <;>
    simp [Rel.holds, h₁, h₂, h₁.le, h₂.le, h₁.ne, h₂.ne, h₁.ne', h₂.ne', not_lt.mpr h₁.le,
      not_lt.mpr h₂.le, not_le.mpr h₁, not_le.mpr h₂]

/-- Two points on the same side of every root give the formula the same meaning. -/
theorem denote_cell {φ : Formula} (hφ : φ.qf) {x y : K} {ρ : List K}
    (h : ∀ r ∈ φ.roots, (r.eval ρ < x ∧ r.eval ρ < y) ∨ (x < r.eval ρ ∧ y < r.eval ρ)) :
    denote K φ (x :: ρ) ↔ denote K φ (y :: ρ) := by
  refine denote_congr hφ fun a ha => ?_
  by_cases h0 : a.2.head = 0
  · simp [holdsAt, Lin.eval_cons, h0]
  · simp only [holdsAt, Lin.eval_cons_eq _ h0]
    apply holds_iff_of_sign
    have hc : (a.2.head : K) ≠ 0 := by exact_mod_cast h0
    rcases h _ (mem_roots ha h0) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rcases lt_or_gt_of_ne hc with hc | hc
    · exact .inl ⟨mul_neg_of_neg_of_pos hc (by linarith), mul_neg_of_neg_of_pos hc (by linarith)⟩
    · exact .inr ⟨mul_pos hc (by linarith), mul_pos hc (by linarith)⟩
    · exact .inr ⟨mul_pos_of_neg_of_neg hc (by linarith), mul_pos_of_neg_of_neg hc (by linarith)⟩
    · exact .inl ⟨mul_neg_of_pos_of_neg hc (by linarith), mul_neg_of_pos_of_neg hc (by linarith)⟩

omit [IsStrictOrderedRing K] in
/-- `bigOr ps` holds exactly when some member of `ps` holds. -/
theorem denote_bigOr (ps : List Formula) (ρ : List K) :
    denote K (bigOr ps) ρ ↔ ∃ p ∈ ps, denote K p ρ := by
  induction ps with
  | nil => simp [bigOr, denote]
  | cons p ps ih => simp [bigOr, denote, ih]

/-- Some value lies below every form of a finite list. -/
theorem exists_below (L : List Lin) (ρ : List K) : ∃ x : K, ∀ r ∈ L, x < r.eval ρ := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons r L ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨min x (r.eval ρ) - 1, ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by linarith [min_le_right x (r.eval ρ)],
      fun s hs => by linarith [min_le_left x (r.eval ρ), hx s hs]⟩

/-- Some value lies above every form of a finite list. -/
theorem exists_above (L : List Lin) (ρ : List K) : ∃ x : K, ∀ r ∈ L, r.eval ρ < x := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons r L ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨max x (r.eval ρ) + 1, ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by linarith [le_max_right x (r.eval ρ)],
      fun s hs => by linarith [le_max_left x (r.eval ρ), hx s hs]⟩

omit [Field K] [IsStrictOrderedRing K] in
/-- A largest value of `g` among the members of `L` satisfying `P`. -/
theorem exists_max {α : Type*} (L : List α) (g : α → K) (P : K → Prop)
    (h : ∃ r ∈ L, P (g r)) : ∃ r ∈ L, P (g r) ∧ ∀ s ∈ L, P (g s) → g s ≤ g r := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    by_cases hL : ∃ r ∈ L, P (g r)
    · obtain ⟨r, hr, hPr, hmax⟩ := ih hL
      by_cases ha : P (g a) ∧ g r < g a
      · refine ⟨a, by simp, ha.1, ?_⟩
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨fun _ => le_rfl, fun s hs hPs => (hmax s hs hPs).trans ha.2.le⟩
      · refine ⟨r, by simp [hr], hPr, ?_⟩
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨fun hPa => not_lt.mp fun hlt => ha ⟨hPa, hlt⟩, hmax⟩
    · have ha : P (g a) := by
        obtain ⟨r, hr, hPr⟩ := h
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hPr
        · exact (hL ⟨r, hr, hPr⟩).elim
      refine ⟨a, by simp, ha, ?_⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨fun _ => le_rfl, fun s hs hPs => (hL ⟨s, hs, hPs⟩).elim⟩

/-- The substitution of the midpoint of two roots is one of the tests. -/
theorem mem_tests {φ : Formula} {r s : Lin} (hr : r ∈ φ.roots) (hs : s ∈ φ.roots) :
    φ.subst (r.mid s) ∈ φ.tests := by
  simp only [tests, List.mem_flatMap, List.mem_map]
  exact ⟨r, hr, s, hs, rfl⟩

/-- Ferrante–Rackoff: `fr φ` holds exactly when `φ` holds for some value of its innermost
variable. -/
theorem fr_correct {φ : Formula} (hφ : φ.qf) (ρ : List K) :
    denote K φ.fr ρ ↔ ∃ x, denote K φ (x :: ρ) := by
  simp only [fr, denote, denote_bigOr]
  constructor
  · rintro (h | h | ⟨p, hp, h⟩)
    · obtain ⟨x, hx⟩ := exists_below φ.roots ρ
      exact ⟨x, (denote_minf hφ hx).mpr h⟩
    · obtain ⟨x, hx⟩ := exists_above φ.roots ρ
      exact ⟨x, (denote_pinf hφ hx).mpr h⟩
    · simp only [tests, List.mem_flatMap, List.mem_map] at hp
      obtain ⟨r, -, s, -, rfl⟩ := hp
      exact ⟨_, (denote_subst hφ _ ρ).mp h⟩
  · rintro ⟨x, hx⟩
    have test : ∀ r ∈ φ.roots, ∀ s ∈ φ.roots, denote K φ ((r.mid s).eval ρ :: ρ) →
        ∃ p ∈ φ.tests, denote K p ρ :=
      fun r hr s hs h => ⟨_, mem_tests hr hs, (denote_subst hφ _ ρ).mpr h⟩
    by_cases hroot : ∃ r ∈ φ.roots, r.eval ρ = x
    · obtain ⟨r, hr, rfl⟩ := hroot
      have : (r.mid r).eval ρ = r.eval ρ := by rw [Lin.eval_mid]; ring
      exact .inr (.inr (test r hr r hr (by rw [this]; exact hx)))
    push Not at hroot
    by_cases hb : ∀ r ∈ φ.roots, x < r.eval ρ
    · exact .inl ((denote_minf hφ hb).mp hx)
    by_cases ha : ∀ r ∈ φ.roots, r.eval ρ < x
    · exact .inr (.inl ((denote_pinf hφ ha).mp hx))
    push Not at hb ha
    obtain ⟨l, hl, hlx, hlmax⟩ := exists_max φ.roots (fun r => r.eval ρ) (· < x)
      (by obtain ⟨r, hr, h⟩ := hb; exact ⟨r, hr, lt_of_le_of_ne h (hroot r hr)⟩)
    obtain ⟨u, hu, hux, humin⟩ := exists_max φ.roots (fun r => -r.eval ρ) (· < -x)
      (by obtain ⟨r, hr, h⟩ := ha; exact ⟨r, hr, neg_lt_neg (lt_of_le_of_ne h (hroot r hr).symm)⟩)
    refine .inr (.inr (test l hl u hu
      ((denote_cell (y := (l.mid u).eval ρ) hφ fun r hr => ?_).mp hx)))
    rw [Lin.eval_mid]
    rcases lt_or_gt_of_ne (hroot r hr) with h | h
    · have := hlmax r hr h
      exact .inl ⟨h, by linarith⟩
    · have := humin r hr (neg_lt_neg h)
      exact .inr ⟨h, by linarith⟩

/-- Substitution keeps a quantifier-free formula quantifier-free. -/
theorem subst_qf {φ : Formula} (hφ : φ.qf) (t : Lin) : (φ.subst t).qf :=
  map_qf (f := fun r l => atom r (l.subst t)) (fun _ _ => trivial) hφ

/-- A disjunction of quantifier-free formulas is quantifier-free. -/
theorem bigOr_qf : ∀ {ps : List Formula}, (∀ p ∈ ps, p.qf) → (bigOr ps).qf
  | [], _ => trivial
  | p :: ps, h => ⟨h p (by simp), bigOr_qf fun q hq => h q (by simp [hq])⟩

/-- Ferrante–Rackoff elimination of a quantifier-free formula is quantifier-free. -/
theorem fr_qf {φ : Formula} (hφ : φ.qf) : φ.fr.qf := by
  refine ⟨map_qf (fun r l => ?_) hφ, map_qf (fun r l => ?_) hφ, bigOr_qf fun p hp => ?_⟩
  · split_ifs <;> cases r <;> simp [negInf, posInf, qf]
  · split_ifs <;> cases r <;> simp [negInf, posInf, qf]
  · simp only [tests, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨r, -, s, -, rfl⟩ := hp
    exact subst_qf hφ _

/-- Quantifier elimination returns a quantifier-free formula. -/
theorem qe_qf : ∀ φ : Formula, φ.qe.qf
  | atom .. | tt | ff => trivial
  | not p => qe_qf p
  | and p q | or p q | imp p q | iff p q => ⟨qe_qf p, qe_qf q⟩
  | ex p => fr_qf (qe_qf p)
  | all p => fr_qf (φ := not (qe p)) (qe_qf p)

/-- Quantifier elimination preserves meaning over every ordered field. -/
theorem qe_correct (φ : Formula) (ρ : List K) : denote K φ.qe ρ ↔ denote K φ ρ := by
  induction φ generalizing ρ with
  | atom | tt | ff => exact Iff.rfl
  | not p ih => simp only [qe, denote, ih]
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq | iff p q ihp ihq =>
    simp only [qe, denote, ihp, ihq]
  | ex p ih => simp only [qe, denote, fr_correct (qe_qf p), ih]
  | all p ih =>
    simp only [qe, denote]
    rw [fr_correct (φ := not (qe p)) (qe_qf p)]
    simp only [denote, ih, not_exists, not_not]

/-- A quantifier-free formula has the same meaning over `ℚ` and over an ordered field that
contains it. -/
theorem transfer_qf {φ : Formula} (hφ : φ.qf) (ρ : List ℚ) :
    denote ℚ φ ρ ↔ denote K φ (ρ.map (↑)) := by
  induction φ with
  | atom r l =>
    simp only [denote, Lin.eval_cast]
    cases r <;> simp [Rel.holds, Rat.cast_lt_zero, Rat.cast_nonpos]
  | tt | ff => simp [denote]
  | not p ih => simp only [denote, ih hφ]
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq | iff p q ihp ihq =>
    obtain ⟨h₁, h₂⟩ : p.qf ∧ q.qf := hφ
    simp only [denote, ihp h₁, ihq h₂]
  | ex _ _ | all _ _ => exact (hφ : False).elim

/-- A linear formula has the same meaning over `ℚ` and over every ordered field, for rational
values of its free variables. -/
theorem transfer (φ : Formula) (ρ : List ℚ) : denote ℚ φ ρ ↔ denote K φ (ρ.map (↑)) := by
  rw [← qe_correct φ, ← qe_correct (K := K) φ]
  exact transfer_qf (qe_qf φ) ρ

/-- `transfer` for a sentence. -/
theorem transfer_nil (φ : Formula) : denote ℚ φ [] ↔ denote K φ [] :=
  transfer φ []

/-! ## Reading a proposition as a formula -/

omit [IsStrictOrderedRing K] in
/-- `∃ x, P x` means `ex p` when `P x` means `p` in the environment extended by `x`, for
every `x`. -/
theorem ex_iff {P : K → Prop} {p : Formula} {ρ : List K} (h : ∀ x, P x ↔ denote K p (x :: ρ)) :
    (∃ x, P x) ↔ denote K (ex p) ρ := exists_congr h

omit [IsStrictOrderedRing K] in
/-- `∀ x, P x` means `all p` when `P x` means `p` in the environment extended by `x`, for
every `x`. -/
theorem all_iff {P : K → Prop} {p : Formula} {ρ : List K} (h : ∀ x, P x ↔ denote K p (x :: ρ)) :
    (∀ x, P x) ↔ denote K (all p) ρ := forall_congr' h

omit [IsStrictOrderedRing K] in
/-- `¬P` means `not p` when `P` means `p`. -/
theorem not_iff {P : Prop} {p : Formula} {ρ : List K} (h : P ↔ denote K p ρ) :
    ¬P ↔ denote K (not p) ρ := not_congr h

omit [IsStrictOrderedRing K] in
/-- `P ∧ Q` means `and p q` when `P` means `p` and `Q` means `q`. -/
theorem and_iff {P Q : Prop} {p q : Formula} {ρ : List K} (hp : P ↔ denote K p ρ)
    (hq : Q ↔ denote K q ρ) : P ∧ Q ↔ denote K (and p q) ρ := and_congr hp hq

omit [IsStrictOrderedRing K] in
/-- `P ∨ Q` means `or p q` when `P` means `p` and `Q` means `q`. -/
theorem or_iff {P Q : Prop} {p q : Formula} {ρ : List K} (hp : P ↔ denote K p ρ)
    (hq : Q ↔ denote K q ρ) : P ∨ Q ↔ denote K (or p q) ρ := or_congr hp hq

omit [IsStrictOrderedRing K] in
/-- `P → Q` means `imp p q` when `P` means `p` and `Q` means `q`. -/
theorem imp_iff {P Q : Prop} {p q : Formula} {ρ : List K} (hp : P ↔ denote K p ρ)
    (hq : Q ↔ denote K q ρ) : (P → Q) ↔ denote K (imp p q) ρ := imp_congr hp hq

omit [IsStrictOrderedRing K] in
/-- `P ↔ Q` means `iff p q` when `P` means `p` and `Q` means `q`. -/
theorem iff_iff {P Q : Prop} {p q : Formula} {ρ : List K} (hp : P ↔ denote K p ρ)
    (hq : Q ↔ denote K q ρ) : (P ↔ Q) ↔ denote K (iff p q) ρ := iff_congr hp hq

omit [IsStrictOrderedRing K] in
/-- `True` means `tt`. -/
theorem true_iff' {ρ : List K} : True ↔ denote K tt ρ := Iff.rfl

omit [IsStrictOrderedRing K] in
/-- `False` means `ff`. -/
theorem false_iff' {ρ : List K} : False ↔ denote K ff ρ := Iff.rfl

/-- `a < b` means `atom .lt l` when `a - b` is the value of the form `l`. -/
theorem lt_iff {a b : K} {l : Lin} {ρ : List K} (h : a - b = l.eval ρ) :
    a < b ↔ denote K (atom .lt l) ρ := by
  simp [denote, Rel.holds, ← h]

/-- `a ≤ b` means `atom .le l` when `a - b` is the value of the form `l`. -/
theorem le_iff {a b : K} {l : Lin} {ρ : List K} (h : a - b = l.eval ρ) :
    a ≤ b ↔ denote K (atom .le l) ρ := by
  simp [denote, Rel.holds, ← h]

omit [IsStrictOrderedRing K] in
/-- `a = b` means `atom .eq l` when `a - b` is the value of the form `l`. -/
theorem eq_iff {a b : K} {l : Lin} {ρ : List K} (h : a - b = l.eval ρ) :
    a = b ↔ denote K (atom .eq l) ρ := by
  simp [denote, Rel.holds, ← h, sub_eq_zero]

omit [IsStrictOrderedRing K] in
/-- `a ≠ b` means `not (atom .eq l)` when `a - b` is the value of the form `l`. -/
theorem ne_iff {a b : K} {l : Lin} {ρ : List K} (h : a - b = l.eval ρ) :
    a ≠ b ↔ denote K (not (atom .eq l)) ρ := by
  simp [denote, Rel.holds, ← h, sub_eq_zero]

/-- `a > b` means `atom .lt l` when `b - a` is the value of the form `l`. -/
theorem gt_iff {a b : K} {l : Lin} {ρ : List K} (h : b - a = l.eval ρ) :
    a > b ↔ denote K (atom .lt l) ρ := lt_iff h

/-- `a ≥ b` means `atom .le l` when `b - a` is the value of the form `l`. -/
theorem ge_iff {a b : K} {l : Lin} {ρ : List K} (h : b - a = l.eval ρ) :
    a ≥ b ↔ denote K (atom .le l) ρ := le_iff h

end Field

end Formula

end Hex.RealTactic.Rational
