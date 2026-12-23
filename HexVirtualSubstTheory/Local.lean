/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory.Signs
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

/-!
The local sign theorems. A test point determines a filter on `ℝ`: the principal
filter of a finite root, the right-hand neighbourhoods of a root for `r + ε`,
and `atBot` for `−∞`. At each point the substituted sign formulas describe the
eventual sign of every polynomial of degree at most two.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula ListPoly Filter Topology

/-- Real evaluation of `α*x² + β*x + γ`. -/
noncomputable def qeval (l : List ℝ) (q : Quadratic) (x : ℝ) : ℝ :=
  ev l q.a * x ^ 2 + ev l q.b * x + ev l q.c

/-- The guard facts a finite root relies on. -/
structure Root.Valid (l : List ℝ) (r : Root) : Prop where
  /-- The denominator `w` does not vanish. -/
  w : ev l r.w ≠ 0
  /-- The radicand `d` evaluates to a nonnegative real. -/
  d : 0 ≤ ev l r.d
  /-- The known-zero coefficient `known` vanishes. -/
  known : ev l r.known = 0
  /-- The root's own polynomial does not vanish identically in the last coordinate. -/
  src : ev l (quadratic l.length r.src).a ≠ 0 ∨ ev l (quadratic l.length r.src).b ≠ 0

/-- The real number denoted by a formal root. -/
noncomputable def Root.real (l : List ℝ) (r : Root) : ℝ :=
  (ev l r.u + ev l r.v * √(ev l r.d)) / ev l r.w

/-- The filter along which a test point is evaluated. -/
noncomputable def Point.filter (l : List ℝ) : Point → Filter ℝ
  | .negInf => atBot
  | .root r => pure (r.real l)
  | .eps r => 𝓝[>] (r.real l)

/-- The filter of every test point is nontrivial. -/
instance Point.filter_neBot (l : List ℝ) (t : Point) : (t.filter l).NeBot := by
  cases t <;> simp only [Point.filter] <;> infer_instance

/-- Guard facts for a test point. -/
def Point.Valid (l : List ℝ) : Point → Prop
  | .negInf => True
  | .root r | .eps r => r.Valid l

/-- Under the guard, the numerator `U + V*√d` computed by `r.value q` equals `w² * q(x)`
at the real value `x` of the root. -/
theorem Root.value_eq (l : List ℝ) (r : Root) (q : Quadratic) (hv : r.Valid l) :
    ev l (r.value q).1 + ev l (r.value q).2 * √(ev l r.d) =
      ev l r.w ^ 2 * qeval l q (r.real l) := by
  have hs := Real.sq_sqrt hv.d
  have hx : r.real l * ev l r.w = ev l r.u + ev l r.v * √(ev l r.d) :=
    div_mul_cancel₀ _ hv.w
  have e : ev l r.w ^ 2 * qeval l q (r.real l) =
      ev l q.a * (r.real l * ev l r.w) ^ 2 + ev l q.b * (r.real l * ev l r.w) * ev l r.w +
        ev l q.c * ev l r.w ^ 2 := by
    unfold qeval; ring
  rw [e, hx]
  simp only [Root.value, ev_add, ev_mul, ev_smul]
  push_cast
  linear_combination (-(ev l q.a * ev l r.v ^ 2)) * hs

/-- Under the guard, `r.sign q` describes the sign of `q` at the real value of the finite
root `r`. -/
theorem Root.sign_correct (l : List ℝ) (r : Root) (q : Quadratic) (hv : r.Valid l) :
    SignOf l (r.sign q) (qeval l q (r.real l)) := by
  unfold Root.sign
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    have e : qeval l q (r.real l) = ev l q.c := by
      simp [qeval, ev_isEmpty hc.1, ev_isEmpty hc.2]
    rw [e]; exact signOf_ofPoly l q.c
  dsimp only
  have h := radicalSign_correct l (r.value q).1 (r.value q).2 r.d hv.d
  rw [Root.value_eq l r q hv] at h
  have hw : 0 < ev l r.w ^ 2 := by have := hv.w; positivity
  exact h.congr (sameSign_mul_pos hw)

/-- Under the guard, dropping the known-zero leading coefficient (`Root.reduce`) does not
change the value of `q` at any `x`. -/
theorem Root.reduce_eval (l : List ℝ) (r : Root) (q : Quadratic) (hv : r.Valid l) (x : ℝ) :
    qeval l (r.reduce q) x = qeval l q x := by
  unfold Root.reduce
  split
  · rename_i h
    simp only [qeval, ev_nil, zero_mul, zero_add]
    rw [h, hv.known]; ring
  · rfl

/-- Under the guard, `Root.reduce` does not change the value of the leading coefficient. -/
theorem Root.reduce_a (l : List ℝ) (r : Root) (q : Quadratic) (hv : r.Valid l) :
    ev l (r.reduce q).a = ev l q.a := by
  unfold Root.reduce
  split
  · rename_i h; simp only [ev_nil]; rw [h, hv.known]
  · rfl

/-- `Root.reduce` keeps the linear coefficient. -/
theorem Root.reduce_b (r : Root) (q : Quadratic) : (r.reduce q).b = q.b := by
  unfold Root.reduce; split <;> rfl

/-! # Eventual signs -/

/-- If `g` tends to a nonzero limit `a` along `F`, then eventually along `F` the value
`g y` has the sign of `a`. -/
theorem eventually_sameSign {F : Filter ℝ} {g : ℝ → ℝ} {a : ℝ} (h : Tendsto g F (𝓝 a))
    (ha : a ≠ 0) : ∀ᶠ y in F, SameSign (g y) a := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · filter_upwards [h.eventually (gt_mem_nhds ha)] with y hy
    exact ⟨⟨fun h => absurd h hy.ne, fun h => absurd h ha.ne⟩,
      ⟨fun h => absurd h (not_lt.mpr hy.le), fun h => absurd h (not_lt.mpr ha.le)⟩⟩
  · filter_upwards [h.eventually (lt_mem_nhds ha)] with y hy
    exact ⟨⟨fun h => absurd h hy.ne', fun h => absurd h ha.ne'⟩, ⟨fun _ => ha, fun _ => hy⟩⟩

/-- The first nonzero value among three. -/
noncomputable def firstNonzero (a b c : ℝ) : ℝ := if a ≠ 0 then a else if b ≠ 0 then b else c

/-- Immediately to the right of `r`, `a0 + a1*(y - r) + a2*(y - r)²` has the sign of the
first nonzero coefficient among `a0`, `a1`, `a2`, and sign zero if all three vanish. -/
theorem eps_sameSign (a0 a1 a2 r : ℝ) :
    ∀ᶠ y in 𝓝[>] r, SameSign (a0 + a1 * (y - r) + a2 * (y - r) ^ 2) (firstNonzero a0 a1 a2) := by
  have hpos : ∀ᶠ y in 𝓝[>] r, 0 < y - r := by
    filter_upwards [self_mem_nhdsWithin] with y hy using sub_pos.mpr hy
  unfold firstNonzero
  by_cases h0 : a0 ≠ 0
  · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
    have hc : Continuous (fun y => a0 + a1 * (y - r) + a2 * (y - r) ^ 2) := by fun_prop
    have ht := (hc.tendsto r).mono_left (nhdsWithin_le_nhds (s := Set.Ioi r))
    simp only [sub_self, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at ht
    exact eventually_sameSign ht h0
  · simp only [not_not] at h0
    simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    by_cases h1 : a1 ≠ 0
    · simp only [h1, not_false_eq_true, ↓reduceIte]
      have hc : Continuous (fun y => a1 + a2 * (y - r)) := by fun_prop
      have ht := (hc.tendsto r).mono_left (nhdsWithin_le_nhds (s := Set.Ioi r))
      simp only [sub_self, mul_zero, add_zero] at ht
      filter_upwards [eventually_sameSign ht h1, hpos] with y hy hp
      have e : a1 * (y - r) + a2 * (y - r) ^ 2 = (y - r) * (a1 + a2 * (y - r)) := by ring
      rw [e]
      exact SameSign.pos_mul hp hy
    · simp only [not_not] at h1
      simp only [h1, not_true_eq_false, ↓reduceIte, zero_mul, zero_add]
      filter_upwards [hpos] with y hp
      rw [mul_comm]
      exact sameSign_mul_pos (by positivity)

/-- As `y → -∞`, `a*y² + b*y + c` eventually has the sign of the first nonzero value among
`a`, `-b`, `c`, and sign zero if all three vanish. -/
theorem negInf_sameSign (a b c : ℝ) :
    ∀ᶠ y in atBot, SameSign (a * y ^ 2 + b * y + c) (firstNonzero a (-b) c) := by
  have hneg : ∀ᶠ y : ℝ in atBot, y < 0 := eventually_lt_atBot 0
  have hinv := tendsto_inv_atBot_zero (𝕜 := ℝ)
  unfold firstNonzero
  by_cases ha : a ≠ 0
  · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte]
    have ht : Tendsto (fun y : ℝ => a + b * y⁻¹ + c * y⁻¹ ^ 2) atBot (𝓝 a) := by
      have := ((tendsto_const_nhds (x := a)).add (hinv.const_mul b)).add
        ((hinv.pow 2).const_mul c)
      simpa using this
    filter_upwards [eventually_sameSign ht ha, hneg] with y hy hn
    have hy0 : y ≠ 0 := hn.ne
    have e : a * y ^ 2 + b * y + c = y ^ 2 * (a + b * y⁻¹ + c * y⁻¹ ^ 2) := by
      field_simp
    rw [e]
    exact SameSign.pos_mul (by nlinarith) hy
  · simp only [not_not] at ha
    simp only [ha, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, zero_add, neg_eq_zero]
    by_cases hb : b ≠ 0
    · simp only [hb, not_false_eq_true, ↓reduceIte]
      have ht : Tendsto (fun y : ℝ => -(b + c * y⁻¹)) atBot (𝓝 (-b)) := by
        have := ((tendsto_const_nhds (x := b)).add (hinv.const_mul c)).neg
        simpa using this
      filter_upwards [eventually_sameSign ht (neg_ne_zero.mpr hb), hneg] with y hy hn
      have hy0 : y ≠ 0 := hn.ne
      have e : b * y + c = (-y) * (-(b + c * y⁻¹)) := by
        field_simp
      rw [e]
      exact SameSign.pos_mul (by linarith) hy
    · simp only [not_not] at hb
      simp only [hb, not_true_eq_false, ↓reduceIte, zero_mul, zero_add]
      exact Eventually.of_forall fun _ => SameSign.refl c

/-! # Signs at test points -/

/-- A sign description valid along a filter. -/
def EventualSign (l : List ℝ) (F : Filter ℝ) (s : Sign) (f : ℝ → ℝ) : Prop :=
  ∃ v, SignOf l s v ∧ ∀ᶠ y in F, SameSign (f y) v

/-- From sign descriptions of `a0`, `a1`, `a2`, the lexicographic combination (zero when
all three are zero, otherwise the sign of the first nonzero one) describes the sign of
`firstNonzero a0 a1 a2`. -/
theorem signOf_first (l : List ℝ) (z0 p0 n0 z1 p1 n1 z2 p2 n2 : Formula) (a0 a1 a2 : ℝ)
    (h0 : SignOf l ⟨z0, p0, n0⟩ a0) (h1 : SignOf l ⟨z1, p1, n1⟩ a1)
    (h2 : SignOf l ⟨z2, p2, n2⟩ a2) :
    SignOf l ⟨mkAnd z0 (mkAnd z1 z2),
      mkOr p0 (mkOr (mkAnd z0 p1) (mkAnd z0 (mkAnd z1 p2))),
      mkOr n0 (mkOr (mkAnd z0 n1) (mkAnd z0 (mkAnd z1 n2)))⟩ (firstNonzero a0 a1 a2) := by
  obtain ⟨hz0, hp0, hn0⟩ := h0
  obtain ⟨hz1, hp1, hn1⟩ := h1
  obtain ⟨hz2, hp2, hn2⟩ := h2
  simp only [SignOf, holds_mkAnd, holds_mkOr, hz0, hp0, hn0, hz1, hp1, hn1, hz2, hp2, hn2,
    firstNonzero]
  by_cases e0 : a0 = 0 <;> by_cases e1 : a1 = 0 <;>
    simp [e0, e1]

/-- The eventual sign right of a root, which is nonzero unless `q` vanishes
identically. -/
theorem Root.epsSign_correct (l : List ℝ) (r : Root) (q : Quadratic) (hv : r.Valid l) :
    ∃ v, SignOf l (r.epsSign q) v ∧ (ev l q.a ≠ 0 ∨ ev l q.b ≠ 0 → v ≠ 0) ∧
      ∀ᶠ y in 𝓝[>] (r.real l), SameSign (qeval l q y) v := by
  set x0 := r.real l
  have h0 := r.sign_correct l q hv
  have h1 := r.sign_correct l ⟨[], smul 2 q.a, q.b⟩ hv
  have h2 := signOf_ofPoly l q.a
  refine ⟨firstNonzero (qeval l q x0) (qeval l ⟨[], smul 2 q.a, q.b⟩ x0) (ev l q.a),
    signOf_first l _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2, ?_, ?_⟩
  · intro hq hz
    simp only [firstNonzero] at hz
    split_ifs at hz with e0 e1
    · exact e0 hz
    · exact e1 hz
    · simp only [not_not, qeval, ev_nil, ev_smul] at e0 e1
      push_cast at e1
      rcases hq with hq | hq
      · exact hq hz
      · apply hq; rw [hz] at e1; linear_combination e1
  filter_upwards [eps_sameSign (qeval l q x0) (qeval l ⟨[], smul 2 q.a, q.b⟩ x0) (ev l q.a) x0]
    with y hy
  convert hy using 1
  simp only [qeval, ev_nil, ev_smul]
  push_cast
  ring

/-- `negInfSign q` describes the eventual sign of `q(y)` as `y → -∞`. -/
theorem negInfSign_correct (l : List ℝ) (q : Quadratic) :
    EventualSign l atBot (negInfSign q) (qeval l q) := by
  refine ⟨firstNonzero (ev l q.a) (-ev l q.b) (ev l q.c), ?_, ?_⟩
  · have hb : SignOf l ⟨mkAtom q.b .eq, mkAtom q.b .lt, mkAtom q.b .gt⟩ (-ev l q.b) := by
      simp [SignOf, Cmp.toProp]
    have h := signOf_first l _ _ _ _ _ _ _ _ _ _ _ _ (signOf_ofPoly l q.a) hb
      (signOf_ofPoly l q.c)
    simpa [negInfSign, Sign.ofPoly] using h
  · exact negInf_sameSign _ _ _

/-- Under the guard of the test point `t`, `t.sign` describes the eventual sign of the atom
polynomial `p`, read as a quadratic in the eliminated coordinate, along the filter
of `t`. -/
theorem Point.sign_correct (l : List ℝ) (t : Point) (p : ListPoly) (hv : t.Valid l) :
    EventualSign l (t.filter l) (t.sign l.length p) (qeval l (quadratic l.length p)) := by
  cases t with
  | negInf => exact negInfSign_correct l _
  | root r =>
    refine ⟨qeval l (quadratic l.length p) (r.real l), ?_, ?_⟩
    · have := r.sign_correct l (r.reduce (quadratic l.length p)) hv
      rwa [r.reduce_eval l _ hv] at this
    · simp only [Point.filter, eventually_pure]; exact SameSign.refl _
  | eps r =>
    obtain ⟨v, hs, hnz, he⟩ := r.epsSign_correct l (r.reduce (quadratic l.length p)) hv
    refine ⟨v, ?_, by simpa only [Point.filter, r.reduce_eval l _ hv] using he⟩
    simp only [Point.sign]
    split
    · rename_i hp
      subst hp
      have hv0 : v ≠ 0 := hnz (by rw [r.reduce_a l _ hv, r.reduce_b]; exact hv.src)
      exact ⟨by simp [holds, hv0], hs.2⟩
    · exact hs

end Hex.VirtualSubst
