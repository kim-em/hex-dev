/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

public section

/-! Real realization of infinitesimal sample signs.

The sign of a polynomial `q` at `r+ε` is the sign of the lowest nonzero
Taylor coefficient of `q` at `r`. At `r-ε` it carries the parity of that
coefficient's index, and at `±1/ε` it is given by the leading coefficient and
the parity of the degree. Each theorem below realizes such a list of signs for
a finite family at **one** ordinary real point, or on a whole real
neighbourhood. No field containing `ε` and no embedding of one into `ℝ` is
needed. When the cell is root-free, the same signs hold on the whole real cell.

The definitions, the certificate lemmas and the `*_field` realization
theorems hold over any ordered field. The neighbourhood, ray and root-free
forms use the topology of `ℝ`.

The Taylor coefficients are `(hasseDeriv k q).eval r`. A certificate that
already certifies signs at a selected real root `r` therefore supplies these
signs through `right_eq_of_hasseDeriv`. -/

namespace Hex.RealClosure.LocalSign

open Polynomial Filter Topology Set Asymptotics

variable {K : Type*} [Field K] [LinearOrder K]

/-- The sign of `q` at `r+ε`: the sign of its lowest nonzero Taylor
coefficient at `r`. The zero polynomial has sign zero. -/
@[expose] noncomputable def right (q : K[X]) (r : K) : Int :=
  (SignType.sign (taylor r q).trailingCoeff : Int)

/-- The sign of `q` at `r-ε`, with the parity of the lowest Taylor index. -/
@[expose] noncomputable def left (q : K[X]) (r : K) : Int :=
  (-1) ^ (taylor r q).natTrailingDegree * right q r

/-- The sign of `q` at `1/ε`: the sign of its leading coefficient. -/
@[expose] noncomputable def atTop (q : K[X]) : Int := (SignType.sign q.leadingCoeff : Int)

/-- The sign of `q` at `-1/ε`, with the parity of the degree. -/
@[expose] noncomputable def atBot (q : K[X]) : Int := (-1) ^ q.natDegree * atTop q

section Ordered
variable [IsStrictOrderedRing K]

private theorem sign_of_abs_sub_lt {u v : K} (h : |u - v| < |v|) :
    SignType.sign u = SignType.sign v := by
  rcases lt_trichotomy v 0 with hv | hv | hv
  · rw [abs_of_neg hv] at h
    have : u < 0 := by linarith [le_abs_self (u - v)]
    rw [sign_neg this, sign_neg hv]
  · subst hv
    rw [sub_zero, abs_zero] at h
    exact absurd h (not_lt.mpr (abs_nonneg u))
  · rw [abs_of_pos hv] at h
    have : 0 < u := by linarith [neg_abs_le (u - v)]
    rw [sign_pos this, sign_pos hv]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Factor out the lowest power: `g = h * X^k` with `h(0)` the trailing coefficient. -/
private theorem factor_trailing (g : K[X]) :
    ∃ h : K[X], g = h * X ^ g.natTrailingDegree ∧ h.eval 0 = g.trailingCoeff := by
  obtain ⟨h, hh⟩ := X_pow_dvd_iff.mpr
    (fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd : ∀ d < g.natTrailingDegree, g.coeff d = 0)
  have hg : g = h * X ^ g.natTrailingDegree := by rw [mul_comm]; exact hh
  refine ⟨h, hg, ?_⟩
  rw [← coeff_zero_eq_eval_zero, trailingCoeff]
  have := coeff_mul_X_pow h g.natTrailingDegree 0
  rw [zero_add, ← hg] at this
  exact this.symm

/-- On `|t| ≤ 1` a polynomial is bounded by the sum of its absolute coefficients. -/
private theorem abs_eval_le (u : K[X]) {t : K} (ht : |t| ≤ 1) :
    |u.eval t| ≤ ∑ i ∈ Finset.range (u.natDegree + 1), |u.coeff i| := by
  rw [eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg t) ht)

/-- A polynomial with nonzero constant term keeps that term's sign on a
neighbourhood of zero, in any ordered field. -/
private theorem exists_sign_near (h : K[X]) (nonzero : h.eval 0 ≠ 0) :
    ∃ δ > 0, ∀ t, |t| < δ → SignType.sign (h.eval t) = SignType.sign (h.eval 0) := by
  set S := ∑ i ∈ Finset.range (h.divX.natDegree + 1), |h.divX.coeff i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc : 0 < |h.eval 0| := abs_pos.mpr nonzero
  refine ⟨min 1 (|h.eval 0| / (S + 1)), lt_min one_pos (div_pos hc (by linarith)), ?_⟩
  intro t ht
  apply sign_of_abs_sub_lt
  have split : h.eval t - h.eval 0 = h.divX.eval t * t := by
    conv_lhs => rw [← divX_mul_X_add h]
    simp [coeff_zero_eq_eval_zero]
  have small : |t| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
  have bound := abs_eval_le h.divX small.le
  have scaled : |t| * (S + 1) < |h.eval 0| :=
    (lt_div_iff₀ (by linarith)).mp (lt_of_lt_of_le ht (min_le_right _ _))
  rw [split, abs_mul]
  nlinarith [abs_nonneg t, abs_nonneg (h.divX.eval t)]

/-- Signs of `g` near zero on each side, from its lowest nonzero coefficient,
in any ordered field. -/
theorem exists_lowest (g : K[X]) : ∃ δ > 0, ∀ t, 0 < t → t < δ →
    SignType.sign (g.eval t) = SignType.sign g.trailingCoeff ∧
      (SignType.sign (g.eval (-t)) : Int) =
        (-1) ^ g.natTrailingDegree * (SignType.sign g.trailingCoeff : Int) := by
  by_cases zero : g = 0
  · subst zero
    exact ⟨1, one_pos, fun t _ _ => by simp⟩
  obtain ⟨h, hg, h0⟩ := factor_trailing g
  have nonzero : h.eval 0 ≠ 0 := by rw [h0]; exact mt trailingCoeff_eq_zero.mp zero
  obtain ⟨δ, hδ, near⟩ := exists_sign_near h nonzero
  refine ⟨δ, hδ, fun t positive small => ⟨?_, ?_⟩⟩
  · conv_lhs => rw [hg]
    rw [eval_mul, eval_pow, eval_X, sign_mul, near t (by rwa [abs_of_pos positive]), h0,
      sign_pow, sign_pos positive, one_pow, mul_one]
  · conv_lhs => rw [hg]
    rw [eval_mul, eval_pow, eval_X, sign_mul,
      near (-t) (by rwa [abs_neg, abs_of_pos positive]), h0, sign_pow,
      sign_neg (neg_neg_of_pos positive)]
    simp [mul_comm]

/-- One right neighbourhood of `r` carries all `r+ε` signs of a finite family,
in any ordered field. -/
theorem exists_right_nhds_field (Q : List K[X]) (r : K) :
    ∃ η > 0, ∀ x, r < x → x < r + η → ∀ q ∈ Q, (SignType.sign (q.eval x) : Int) = right q r := by
  induction Q with
  | nil => exact ⟨1, one_pos, fun _ _ _ q member => absurd member List.not_mem_nil⟩
  | cons q Q ih =>
    obtain ⟨η, hη, rest⟩ := ih
    obtain ⟨δ, hδ, near⟩ := exists_lowest (taylor r q)
    refine ⟨min η δ, lt_min hη hδ, fun x hr hx p member => ?_⟩
    rcases List.mem_cons.mp member with rfl | later
    · have value := (near (x - r) (sub_pos.mpr hr)
        (by linarith [min_le_right η δ])).1
      rw [taylor_eval, sub_add_cancel] at value
      rw [right, value]
    · exact rest x hr (by linarith [min_le_left η δ]) p later

/-- One left neighbourhood of `r` carries all `r-ε` signs of a finite family,
in any ordered field. -/
theorem exists_left_nhds_field (Q : List K[X]) (r : K) :
    ∃ η > 0, ∀ x, r - η < x → x < r → ∀ q ∈ Q, (SignType.sign (q.eval x) : Int) = left q r := by
  induction Q with
  | nil => exact ⟨1, one_pos, fun _ _ _ q member => absurd member List.not_mem_nil⟩
  | cons q Q ih =>
    obtain ⟨η, hη, rest⟩ := ih
    obtain ⟨δ, hδ, near⟩ := exists_lowest (taylor r q)
    refine ⟨min η δ, lt_min hη hδ, fun x hx hr p member => ?_⟩
    rcases List.mem_cons.mp member with rfl | later
    · have value := (near (r - x) (sub_pos.mpr hr)
        (by linarith [min_le_right η δ])).2
      rw [taylor_eval, neg_sub, sub_add_cancel] at value
      rw [left, right, value]
    · exact rest x (by linarith [min_le_left η δ]) hr p later

/-- The sample `r+ε` below a finite upper boundary `b>r` is realized by one
point of the cell `(r,b)` of any ordered field, jointly for the whole family. -/
theorem exists_right_field (Q : List K[X]) {r b : K} (hb : r < b) :
    ∃ x, r < x ∧ x < b ∧ ∀ q ∈ Q, (SignType.sign (q.eval x) : Int) = right q r := by
  obtain ⟨η, hη, near⟩ := exists_right_nhds_field Q r
  have positive := lt_min hη (sub_pos.mpr hb)
  refine ⟨r + min η (b - r) / 2, ?_, ?_, near _ ?_ ?_⟩
  all_goals linarith [min_le_left η (b - r), min_le_right η (b - r)]

/-- The sample `r-ε` above a finite lower boundary `a<r` is realized by one
point of the cell `(a,r)` of any ordered field, jointly for the whole family. -/
theorem exists_left_field (Q : List K[X]) {a r : K} (ha : a < r) :
    ∃ x, a < x ∧ x < r ∧ ∀ q ∈ Q, (SignType.sign (q.eval x) : Int) = left q r := by
  obtain ⟨η, hη, near⟩ := exists_left_nhds_field Q r
  have positive := lt_min hη (sub_pos.mpr ha)
  refine ⟨r - min η (r - a) / 2, ?_, ?_, near _ ?_ ?_⟩
  all_goals linarith [min_le_left η (r - a), min_le_right η (r - a)]

end Ordered

/-- Near zero a polynomial with nonzero constant term keeps that term's sign. -/
private theorem eventually_sign_eval (h : ℝ[X]) (nonzero : h.eval 0 ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), SignType.sign (h.eval t) = SignType.sign (h.eval 0) := by
  have continuous : ContinuousAt (fun t => h.eval t) 0 := h.continuous.continuousAt
  have positive : 0 < |h.eval 0| := abs_pos.mpr nonzero
  have near := Metric.tendsto_nhds.mp continuous |h.eval 0| positive
  filter_upwards [near] with t ht
  exact sign_of_abs_sub_lt (by simpa [Real.dist_eq] using ht)

/-- Signs of `g` near zero on each side, from its lowest nonzero coefficient. -/
private theorem eventually_lowest (g : ℝ[X]) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (0 < t → SignType.sign (g.eval t) = SignType.sign g.trailingCoeff) ∧
      (t < 0 → (SignType.sign (g.eval t) : Int) =
        (-1) ^ g.natTrailingDegree * (SignType.sign g.trailingCoeff : Int)) := by
  by_cases zero : g = 0
  · subst zero
    exact Eventually.of_forall fun t => by simp
  obtain ⟨h, hg, h0⟩ := factor_trailing g
  have nonzero : h.eval 0 ≠ 0 := by rw [h0]; exact mt trailingCoeff_eq_zero.mp zero
  filter_upwards [eventually_sign_eval h nonzero] with t ht
  constructor
  · intro positive
    conv_lhs => rw [hg]
    rw [eval_mul, eval_pow, eval_X, sign_mul, ht, h0, sign_pow, sign_pos positive, one_pow,
      mul_one]
  · intro negative
    conv_lhs => rw [hg]
    rw [eval_mul, eval_pow, eval_X, sign_mul, ht, h0, sign_pow, sign_neg negative]
    simp [mul_comm]

/-- Every polynomial takes its `r+ε` sign throughout a right neighbourhood of `r`. -/
theorem eventually_right (q : ℝ[X]) (r : ℝ) :
    ∀ᶠ x in 𝓝[>] r, (SignType.sign (q.eval x) : Int) = right q r := by
  have shifted : Tendsto (fun x => x - r) (𝓝 r) (𝓝 0) := by
    simpa using (tendsto_id.sub_const r : Tendsto (fun x : ℝ => x - r) (𝓝 r) (𝓝 (r - r)))
  have near := (shifted.eventually (eventually_lowest (taylor r q)))
  filter_upwards [nhdsWithin_le_nhds near, self_mem_nhdsWithin] with x hx (hr : r < x)
  have value := (hx.1 (sub_pos.mpr hr))
  rw [taylor_eval, sub_add_cancel] at value
  rw [right, value]

/-- Every polynomial takes its `r-ε` sign throughout a left neighbourhood of `r`. -/
theorem eventually_left (q : ℝ[X]) (r : ℝ) :
    ∀ᶠ x in 𝓝[<] r, (SignType.sign (q.eval x) : Int) = left q r := by
  have shifted : Tendsto (fun x => x - r) (𝓝 r) (𝓝 0) := by
    simpa using (tendsto_id.sub_const r : Tendsto (fun x : ℝ => x - r) (𝓝 r) (𝓝 (r - r)))
  have near := (shifted.eventually (eventually_lowest (taylor r q)))
  filter_upwards [nhdsWithin_le_nhds near, self_mem_nhdsWithin] with x hx (hr : x < r)
  have value := (hx.2 (sub_neg.mpr hr))
  rw [taylor_eval, sub_add_cancel] at value
  rw [left, right, value]

private theorem eventually_lead (q : ℝ[X]) (l : Filter ℝ)
    (equivalent : (fun x => q.eval x) ~[l] fun x => q.leadingCoeff * x ^ q.natDegree)
    (power : ∀ᶠ x in l, x ^ q.natDegree ≠ 0) :
    ∀ᶠ x in l, SignType.sign (q.eval x) = SignType.sign (q.leadingCoeff * x ^ q.natDegree) := by
  by_cases zero : q = 0
  · subst zero
    exact Eventually.of_forall fun x => by simp
  have lead : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr zero
  have bound := equivalent.isLittleO.bound (c := 1 / 2) (by norm_num)
  filter_upwards [bound, power] with x hx hpow
  apply sign_of_abs_sub_lt
  have positive : 0 < |q.leadingCoeff * x ^ q.natDegree| :=
    abs_pos.mpr (mul_ne_zero lead hpow)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hx
  change |q.eval x - q.leadingCoeff * x ^ q.natDegree| ≤ _ at hx
  linarith

/-- Every polynomial takes its `1/ε` sign for all sufficiently large reals. -/
theorem eventually_atTop (q : ℝ[X]) :
    ∀ᶠ x in Filter.atTop, (SignType.sign (q.eval x) : Int) = atTop q := by
  filter_upwards [eventually_lead q _ q.isEquivalent_atTop_lead
    (eventually_gt_atTop 0 |>.mono fun x hx => pow_ne_zero _ hx.ne'),
    eventually_gt_atTop 0] with x hx positive
  rw [hx, sign_mul, sign_pow, sign_pos positive, one_pow, mul_one, atTop]

/-- Every polynomial takes its `-1/ε` sign for all sufficiently negative reals. -/
theorem eventually_atBot (q : ℝ[X]) :
    ∀ᶠ x in Filter.atBot, (SignType.sign (q.eval x) : Int) = atBot q := by
  filter_upwards [eventually_lead q _ q.isEquivalent_atBot_lead
    (eventually_lt_atBot 0 |>.mono fun x hx => pow_ne_zero _ hx.ne),
    eventually_lt_atBot 0] with x hx negative
  rw [hx, sign_mul, sign_pow, sign_neg negative, atBot, atTop]
  simp [mul_comm]

/-! Finite families at one real point -/

private theorem eventually_list {l : Filter ℝ} (Q : List ℝ[X]) (s : ℝ[X] → Int)
    (each : ∀ q, ∀ᶠ x in l, (SignType.sign (q.eval x) : Int) = s q) :
    ∀ᶠ x in l, ∀ q ∈ Q, (SignType.sign (q.eval x) : Int) = s q :=
  (Filter.eventually_all_finite Q.finite_toSet).mpr fun q _ => each q

/-- One right neighbourhood of `r` carries all `r+ε` signs of a finite family. -/
theorem exists_right_nhds (Q : List ℝ[X]) (r : ℝ) :
    ∃ η > 0, ∀ x, r < x → x < r + η → ∀ q ∈ Q, (SignType.sign (q.eval x) : Int) = right q r := by
  obtain ⟨u, hu, subset⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_list Q (right · r) (eventually_right · r))
  exact ⟨u - r, sub_pos.mpr hu, fun x hr hx => subset ⟨hr, by linarith⟩⟩

/-- One left neighbourhood of `r` carries all `r-ε` signs of a finite family. -/
theorem exists_left_nhds (Q : List ℝ[X]) (r : ℝ) :
    ∃ η > 0, ∀ x, r - η < x → x < r → ∀ q ∈ Q, (SignType.sign (q.eval x) : Int) = left q r := by
  obtain ⟨l, hl, subset⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (eventually_list Q (left · r) (eventually_left · r))
  exact ⟨r - l, sub_pos.mpr hl, fun x hx hr => subset ⟨by linarith, hr⟩⟩

/-- The sample `r+ε` below a finite upper boundary `b>r` is realized by one
ordinary real point of the cell `(r,b)`, jointly for the whole family. -/
theorem exists_right (Q : List ℝ[X]) {r b : ℝ} (hb : r < b) :
    ∃ x, r < x ∧ x < b ∧ ∀ q ∈ Q, (SignType.sign (q.eval x) : Int) = right q r := by
  obtain ⟨η, hη, near⟩ := exists_right_nhds Q r
  refine ⟨r + min η (b - r) / 2, ?_, ?_, near _ ?_ ?_⟩
  all_goals have := lt_min hη (sub_pos.mpr hb)
  all_goals have := min_le_left η (b - r)
  all_goals have := min_le_right η (b - r)
  all_goals linarith

/-- The sample `r-ε` above a finite lower boundary `a<r` is realized by one
ordinary real point of `(a,r)`, jointly for the whole family. -/
theorem exists_left (Q : List ℝ[X]) {a r : ℝ} (ha : a < r) :
    ∃ x, a < x ∧ x < r ∧ ∀ q ∈ Q, (SignType.sign (q.eval x) : Int) = left q r := by
  obtain ⟨η, hη, near⟩ := exists_left_nhds Q r
  refine ⟨r - min η (r - a) / 2, ?_, ?_, near _ ?_ ?_⟩
  all_goals have := lt_min hη (sub_pos.mpr ha)
  all_goals have := min_le_left η (r - a)
  all_goals have := min_le_right η (r - a)
  all_goals linarith

/-- The sample `1/ε` above any real bound is realized by one ordinary real point. -/
theorem exists_atTop (Q : List ℝ[X]) (a : ℝ) :
    ∃ x, a < x ∧ ∀ q ∈ Q, (SignType.sign (q.eval x) : Int) = atTop q :=
  ((eventually_gt_atTop a).and (eventually_list Q atTop eventually_atTop)).exists

/-- The sample `-1/ε` below any real bound is realized by one ordinary real point. -/
theorem exists_atBot (Q : List ℝ[X]) (b : ℝ) :
    ∃ x, x < b ∧ ∀ q ∈ Q, (SignType.sign (q.eval x) : Int) = atBot q :=
  ((eventually_lt_atBot b).and (eventually_list Q atBot eventually_atBot)).exists

/-! Root-free cells -/

/-- A polynomial with no root in a preconnected set has the same sign at any
two of its points. -/
theorem sign_eq_of_rootFree (q : ℝ[X]) {s : Set ℝ} (connected : IsPreconnected s)
    (rootFree : ∀ y ∈ s, q.eval y ≠ 0) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    SignType.sign (q.eval x) = SignType.sign (q.eval y) := by
  have image := connected.image (fun t => q.eval t) q.continuous.continuousOn
  have avoid : (0 : ℝ) ∉ (fun t => q.eval t) '' s := by
    rintro ⟨t, ht, zero⟩
    exact rootFree t ht zero
  rcases lt_trichotomy (q.eval x) 0 with ax | ax | ax <;>
    rcases lt_trichotomy (q.eval y) 0 with ay | ay | ay
  all_goals first
    | (rw [sign_neg ax, sign_neg ay])
    | (rw [sign_pos ax, sign_pos ay])
    | exact absurd ax (rootFree x hx)
    | exact absurd ay (rootFree y hy)
    | exact absurd (image.Icc_subset ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨ax.le, ay.le⟩) avoid
    | exact absurd (image.Icc_subset ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ ⟨ay.le, ax.le⟩) avoid

/-- On a root-free cell `(r,b)` every real point carries the `r+ε` signs. -/
theorem right_of_rootFree (Q : List ℝ[X]) {r b : ℝ} (hb : r < b)
    (rootFree : ∀ q ∈ Q, q ≠ 0 → ∀ y, r < y → y < b → q.eval y ≠ 0) :
    ∀ x, r < x → x < b → ∀ q ∈ Q, (SignType.sign (q.eval x) : Int) = right q r := by
  obtain ⟨x₀, hr₀, hb₀, signs⟩ := exists_right Q hb
  intro x hr hx q member
  by_cases zero : q = 0
  · subst zero
    simpa using signs 0 member
  rw [← signs q member, sign_eq_of_rootFree q isPreconnected_Ioo
    (fun y hy => rootFree q member zero y hy.1 hy.2) ⟨hr, hx⟩ ⟨hr₀, hb₀⟩]

/-- On a root-free cell `(a,r)` every real point carries the `r-ε` signs. -/
theorem left_of_rootFree (Q : List ℝ[X]) {a r : ℝ} (ha : a < r)
    (rootFree : ∀ q ∈ Q, q ≠ 0 → ∀ y, a < y → y < r → q.eval y ≠ 0) :
    ∀ x, a < x → x < r → ∀ q ∈ Q, (SignType.sign (q.eval x) : Int) = left q r := by
  obtain ⟨x₀, ha₀, hr₀, signs⟩ := exists_left Q ha
  intro x ha' hx q member
  by_cases zero : q = 0
  · subst zero
    simpa using signs 0 member
  rw [← signs q member, sign_eq_of_rootFree q isPreconnected_Ioo
    (fun y hy => rootFree q member zero y hy.1 hy.2) ⟨ha', hx⟩ ⟨ha₀, hr₀⟩]

/-- On a root-free ray `(a,∞)` every real point carries the `1/ε` signs. -/
theorem atTop_of_rootFree (Q : List ℝ[X]) (a : ℝ)
    (rootFree : ∀ q ∈ Q, q ≠ 0 → ∀ y, a < y → q.eval y ≠ 0) :
    ∀ x, a < x → ∀ q ∈ Q, (SignType.sign (q.eval x) : Int) = atTop q := by
  obtain ⟨x₀, ha₀, signs⟩ := exists_atTop Q a
  intro x ha q member
  by_cases zero : q = 0
  · subst zero
    simpa using signs 0 member
  rw [← signs q member, sign_eq_of_rootFree q isPreconnected_Ioi
    (fun y hy => rootFree q member zero y hy) (mem_Ioi.mpr ha) (mem_Ioi.mpr ha₀)]

/-- On a root-free ray `(-∞,b)` every real point carries the `-1/ε` signs. -/
theorem atBot_of_rootFree (Q : List ℝ[X]) (b : ℝ)
    (rootFree : ∀ q ∈ Q, q ≠ 0 → ∀ y, y < b → q.eval y ≠ 0) :
    ∀ x, x < b → ∀ q ∈ Q, (SignType.sign (q.eval x) : Int) = atBot q := by
  obtain ⟨x₀, hb₀, signs⟩ := exists_atBot Q b
  intro x hb q member
  by_cases zero : q = 0
  · subst zero
    simpa using signs 0 member
  rw [← signs q member, sign_eq_of_rootFree q isPreconnected_Iio
    (fun y hy => rootFree q member zero y hy) (mem_Iio.mpr hb) (mem_Iio.mpr hb₀)]

/-! Certified Taylor signs at a selected root -/

section Certified
variable [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- If the Hasse derivatives of `q` of order below `k` vanish at `r` and the
`k`-th does not, the `r+ε` sign is the sign of the `k`-th at `r`. These are
ordinary sign-at-root facts for the selected real root `r`. -/
theorem right_eq_of_hasseDeriv (q : K[X]) (r : K) (k : ℕ)
    (lower : ∀ j < k, (hasseDeriv j q).eval r = 0) (lowest : (hasseDeriv k q).eval r ≠ 0) :
    right q r = (SignType.sign ((hasseDeriv k q).eval r) : Int) := by
  have nonzero : taylor r q ≠ 0 := by
    intro zero
    apply lowest
    rw [← taylor_coeff, zero, coeff_zero]
  have degree : (taylor r q).natTrailingDegree = k := le_antisymm
    (natTrailingDegree_le_of_ne_zero (by rwa [taylor_coeff]))
    (le_natTrailingDegree nonzero fun j hj => by rw [taylor_coeff]; exact lower j hj)
  rw [right, trailingCoeff, degree, taylor_coeff]

omit [IsStrictOrderedRing K] in
/-- The `r-ε` sign under the same certified Hasse-derivative signs. -/
theorem left_eq_of_hasseDeriv (q : K[X]) (r : K) (k : ℕ)
    (lower : ∀ j < k, (hasseDeriv j q).eval r = 0) (lowest : (hasseDeriv k q).eval r ≠ 0) :
    left q r = (-1) ^ k * (SignType.sign ((hasseDeriv k q).eval r) : Int) := by
  have nonzero : taylor r q ≠ 0 := by
    intro zero
    apply lowest
    rw [← taylor_coeff, zero, coeff_zero]
  have degree : (taylor r q).natTrailingDegree = k := le_antisymm
    (natTrailingDegree_le_of_ne_zero (by rwa [taylor_coeff]))
    (le_natTrailingDegree nonzero fun j hj => by rw [taylor_coeff]; exact lower j hj)
  rw [left, degree, right_eq_of_hasseDeriv q r k lower lowest]

/-- Ordinary iterated derivatives give the same sign as Hasse derivatives. -/
theorem sign_iterate_derivative (q : K[X]) (r : K) (k : ℕ) :
    SignType.sign ((derivative^[k] q).eval r) = SignType.sign ((hasseDeriv k q).eval r) := by
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul, sign_mul,
    sign_pos (by exact_mod_cast k.factorial_pos : (0 : K) < k.factorial), one_mul]

private theorem iterate_eval_eq_zero (q : K[X]) (r : K) (k : ℕ) :
    (derivative^[k] q).eval r = 0 ↔ (hasseDeriv k q).eval r = 0 := by
  rw [← sign_eq_zero_iff, sign_iterate_derivative, sign_eq_zero_iff]

/-- The `r+ε` sign from certified signs of ordinary iterated derivatives at `r`. -/
theorem right_eq_of_derivative (q : K[X]) (r : K) (k : ℕ)
    (lower : ∀ j < k, (derivative^[j] q).eval r = 0) (lowest : (derivative^[k] q).eval r ≠ 0) :
    right q r = (SignType.sign ((derivative^[k] q).eval r) : Int) := by
  rw [sign_iterate_derivative]
  exact right_eq_of_hasseDeriv q r k (fun j hj => (iterate_eval_eq_zero q r j).mp (lower j hj))
    (mt (iterate_eval_eq_zero q r k).mpr lowest)

/-- The `r-ε` sign from certified signs of ordinary iterated derivatives at `r`. -/
theorem left_eq_of_derivative (q : K[X]) (r : K) (k : ℕ)
    (lower : ∀ j < k, (derivative^[j] q).eval r = 0) (lowest : (derivative^[k] q).eval r ≠ 0) :
    left q r = (-1) ^ k * (SignType.sign ((derivative^[k] q).eval r) : Int) := by
  rw [sign_iterate_derivative]
  exact left_eq_of_hasseDeriv q r k (fun j hj => (iterate_eval_eq_zero q r j).mp (lower j hj))
    (mt (iterate_eval_eq_zero q r k).mpr lowest)

end Certified

end Hex.RealClosure.LocalSign

/-- info: 'Hex.RealClosure.LocalSign.exists_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.LocalSign.exists_right

/-- info: 'Hex.RealClosure.LocalSign.right_of_rootFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.LocalSign.right_of_rootFree

/-- info: 'Hex.RealClosure.LocalSign.atBot_of_rootFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.LocalSign.atBot_of_rootFree

/-- info: 'Hex.RealClosure.LocalSign.right_eq_of_hasseDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.LocalSign.right_eq_of_hasseDeriv
