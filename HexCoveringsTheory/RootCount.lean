/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Model
public import HexCoverings.RootCount
public import HexRealRootsTheory.TarskiFoundation

/-!
# Specializing bivariate polynomials at a literal sample

A `BPoly` is a polynomial in `x` with coefficients in `ℤ[t]`. At a real number `θ` it
specializes to `BPoly.spec θ p : ℝ[X]`, evaluating every coefficient at `θ`. This file proves
that specialization is a ring homomorphism on the executable operations, and computes the
specializations of the cleared evaluation `BPoly.evalAt`, of `BPoly.deriv`, of the carry
`BPoly.scaleT` at a root of its multiplier, and of `LiteralSample.specialize`.

A checked `Chain` (`polys_sound`) specializes to a signed remainder sequence of a positive
multiple of the specialized member, seeded by its derivative, so Sturm–Tarski
(`HexRealRootsTheory.Tarski.variation_eq`) reads root counts off its sign variations.
`Fact.check_sound` is the resulting soundness theorem of `Hex.Coverings.Fact.check`: the
counts are the number of distinct real roots of the member over the sample prefix, the
number below the sample coordinate, and whether that coordinate is a root.
-/

@[expose] public section

open Hex Hex.Coverings Hex.RealFormula HexRealRootsTheory Polynomial

namespace HexCoveringsTheory

/-- A `ZPoly` maps to the zero Mathlib polynomial exactly when it is zero: the compatibility with
zero that `DensePoly.Interpret.map` needs to map the coefficients of a `BPoly`. -/
theorem toPolynomial_eq_zero (x : ZPoly) :
    HexPolyZTheory.toPolynomial x = (Zero.zero : ℤ[X]) ↔ x = (Zero.zero : ZPoly) := by
  change HexPolyTheory.toPolynomial x = 0 ↔ x = 0
  constructor
  · intro h
    apply HexPolyTheory.equiv.injective
    rw [HexPolyTheory.equiv_apply, HexPolyTheory.equiv_apply, h, HexPolyTheory.toPolynomial_zero]
  · rintro rfl
    exact HexPolyTheory.toPolynomial_zero

/-- The coefficients of a `BPoly` as Mathlib integer polynomials. -/
noncomputable def BPoly.lift (p : BPoly) : (ℤ[X])[X] :=
  HexPolyTheory.toPolynomial (DensePoly.Interpret.map HexPolyZTheory.toPolynomial
    toPolynomial_eq_zero p)

/-- Specialization of a `BPoly` at `t = θ`. -/
noncomputable def BPoly.spec (θ : ℝ) (p : BPoly) : ℝ[X] :=
  (lift p).map (eval₂RingHom (Int.castRingHom ℝ) θ)

namespace BPoly

variable {θ : ℝ}

/-- Normalises `Zero.zero : ZPoly`, as it appears in `DensePoly` coefficient lemmas, to `0`. -/
@[simp] theorem zero_eq : (Zero.zero : ZPoly) = 0 := rfl

private theorem eval₂_toPolynomial (x : ZPoly) :
    (HexPolyZTheory.toPolynomial x).eval₂ (Int.castRingHom ℝ) θ = (toPolyℝ x).eval θ := by
  rw [eval_map]

/-- Writing `p = ∑ pₙ(t) xⁿ`, the coefficient of `xⁿ` in the specialization at `θ` is `pₙ(θ)`. -/
@[simp] theorem coeff_spec (p : BPoly) (n : ℕ) :
    (spec θ p).coeff n = (toPolyℝ (p.coeff n)).eval θ := by
  simp only [spec, lift, coeff_map, HexPolyTheory.coeff_toPolynomial,
    DensePoly.Interpret.map_coeff, coe_eval₂RingHom]
  exact eval₂_toPolynomial _

/-- Specialization at `θ` commutes with addition. -/
theorem spec_add (p q : BPoly) : spec θ (p + q) = spec θ p + spec θ q := by
  simp only [spec, lift, DensePoly.Interpret.map_add _ _ HexPolyZTheory.toPolynomial_add,
    ← Polynomial.map_add]
  rw [HexPolyTheory.toPolynomial_add]

/-- Specialization at `θ` commutes with subtraction. -/
theorem spec_sub (p q : BPoly) : spec θ (p - q) = spec θ p - spec θ q := by
  simp only [spec, lift, DensePoly.Interpret.map_sub _ _ HexPolyZTheory.toPolynomial_sub,
    ← Polynomial.map_sub]
  rw [HexPolyTheory.toPolynomial_sub]

/-- Specialization at `θ` commutes with multiplication. -/
theorem spec_mul (p q : BPoly) : spec θ (p * q) = spec θ p * spec θ q := by
  simp only [spec, lift, DensePoly.Interpret.map_mul _ _ HexPolyZTheory.toPolynomial_add
    HexPolyZTheory.toPolynomial_mul, ← Polynomial.map_mul]
  rw [HexPolyTheory.toPolynomial_mul]

/-- Scaling by `c ∈ ℤ[t]` specializes to multiplication by the constant `c(θ)`. -/
theorem spec_scale (c : ZPoly) (p : BPoly) :
    spec θ (DensePoly.scale c p) = C ((toPolyℝ c).eval θ) * spec θ p := by
  ext n
  rw [coeff_spec, coeff_C_mul, coeff_spec, DensePoly.coeff_scale c p n (by
    rw [← (toPolynomial_eq_zero _), HexPolyZTheory.toPolynomial_mul, zero_eq,
      HexPolyZTheory.toPolynomial_zero, mul_zero]; rfl), toPolyℝ_mul, eval_mul]

/-- A `BPoly` with no stored coefficients specializes to `0`. -/
theorem spec_eq_zero {p : BPoly} (hp : p.size = 0) : spec θ p = 0 := by
  ext n
  rw [coeff_spec, DensePoly.coeff_eq_zero_of_size_le p (by omega)]
  simp

private theorem coeff_spec_of_le {p : BPoly} {n : ℕ} (hn : p.size ≤ n) :
    (spec θ p).coeff n = 0 := by
  rw [coeff_spec, DensePoly.coeff_eq_zero_of_size_le p hn]
  simp

/-- The specialization has natural degree at most `p.size - 1`, in natural subtraction, whatever `θ`
is. -/
theorem natDegree_spec_le (p : BPoly) : (spec θ p).natDegree ≤ p.size - 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ coeff_spec_of_le (by
    have : p.size - 1 < n := by exact_mod_cast hn
    omega)

/-- A leading coefficient nonzero at `θ` gives the exact degree and leading coefficient. -/
theorem natDegree_spec {p : BPoly} (hp : (toPolyℝ (Hex.Coverings.BPoly.lead p)).eval θ ≠ 0) :
    (spec θ p).natDegree = p.size - 1 ∧
      (spec θ p).leadingCoeff = (toPolyℝ (Hex.Coverings.BPoly.lead p)).eval θ := by
  have hc : (spec θ p).coeff (p.size - 1) ≠ 0 := by rwa [coeff_spec]
  have hd : (spec θ p).natDegree = p.size - 1 :=
    le_antisymm (natDegree_spec_le p) (le_natDegree_of_ne_zero hc)
  refine ⟨hd, ?_⟩
  rw [leadingCoeff, hd, coeff_spec]
  rfl

/-- If the leading coefficient of `p` does not vanish at `θ`, the specialization is nonzero. -/
theorem spec_ne_zero {p : BPoly} (hp : (toPolyℝ (Hex.Coverings.BPoly.lead p)).eval θ ≠ 0) : spec θ p ≠ 0 := by
  intro h
  have hc : (spec θ p).coeff (p.size - 1) ≠ 0 := by rwa [coeff_spec]
  rw [h, coeff_zero] at hc
  exact hc rfl

/-- The specialization at `θ` takes at `x` the value `∑_{i < size} pᵢ(θ) xⁱ`. -/
theorem eval_spec (p : BPoly) (x : ℝ) :
    (spec θ p).eval x = ∑ i ∈ Finset.range p.size, (toPolyℝ (p.coeff i)).eval θ * x ^ i := by
  rcases Nat.eq_zero_or_pos p.size with h | h
  · rw [spec_eq_zero h, h]
    simp
  · rw [eval_eq_sum_range' (n := p.size) (lt_of_le_of_lt (natDegree_spec_le p) (by omega))]
    simp only [coeff_spec]

private theorem coeff_ofCoeffs (a : Array ZPoly) (n : ℕ) :
    (spec θ (DensePoly.ofCoeffs a)).coeff n = (toPolyℝ (a.getD n 0)).eval θ := by
  rw [coeff_spec, DensePoly.coeff_ofCoeffs]
  rfl

/-- Multiplying every coefficient by `c ∈ ℤ[t]` (`BPoly.scaleT`) specializes to multiplication by
the constant `c(θ)`. -/
theorem spec_scaleT (c : ZPoly) (p : BPoly) :
    spec θ (Hex.Coverings.BPoly.scaleT c p) = C ((toPolyℝ c).eval θ) * spec θ p := by
  ext n
  rw [Hex.Coverings.BPoly.scaleT, coeff_ofCoeffs, coeff_C_mul, coeff_spec,
    Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, Array.getElem?_toList]
  by_cases hn : n < p.size
  · have : n < p.toArray.size := hn
    rw [Array.getElem?_eq_getElem this]
    simp only [Option.map_some, Option.getD_some, toPolyℝ_mul, eval_mul]
    congr 3
    have h' : n < p.coeffs.size := this
    simp [DensePoly.coeff, DensePoly.toArray, Array.getD, h']
  · rw [Array.getElem?_eq_none (by
      change p.size ≤ n; omega), DensePoly.coeff_eq_zero_of_size_le p (by omega)]
    simp

/-- Specialization at `θ` commutes with differentiation in `x`. -/
theorem spec_deriv (p : BPoly) : spec θ (Hex.Coverings.BPoly.deriv p) = derivative (spec θ p) := by
  ext n
  rw [Hex.Coverings.BPoly.deriv_eq_impl, Hex.Coverings.BPoly.derivImpl, coeff_ofCoeffs,
    coeff_derivative, coeff_spec]
  by_cases hn : n < p.size - 1
  · rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hn]
    simp only [Option.map_some, Option.getD_some, toPolyℝ_mul, eval_mul, toPolyℝ_constZ,
      eval_C]
    push_cast
    ring
  · rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_eq_none (by simp; omega), DensePoly.coeff_eq_zero_of_size_le p (by omega)]
    simp

/-- Homogenized Horner: the scale is `d^|cs|`, and `d` times the value is `d^|cs|` times the
polynomial with coefficients `cs` at `a / d`. -/
private theorem eval_horner (a d : ZPoly) (hd : (toPolyℝ d).eval θ ≠ 0) : ∀ cs : List ZPoly,
    (toPolyℝ (Hex.Coverings.BPoly.horner a d cs).2).eval θ = (toPolyℝ d).eval θ ^ cs.length ∧
    (toPolyℝ d).eval θ * (toPolyℝ (Hex.Coverings.BPoly.horner a d cs).1).eval θ =
      (toPolyℝ d).eval θ ^ cs.length * ∑ i ∈ Finset.range cs.length,
        (toPolyℝ (cs.getD i 0)).eval θ * ((toPolyℝ a).eval θ / (toPolyℝ d).eval θ) ^ i
  | [] => by simp [Hex.Coverings.BPoly.horner, toPolyℝ_constZ]
  | c :: cs => by
    obtain ⟨h2, h1⟩ := eval_horner a d hd cs
    simp only [Hex.Coverings.BPoly.horner, toPolyℝ_add, toPolyℝ_mul, eval_add, eval_mul, h2,
      List.length_cons, Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero,
      pow_zero, mul_one]
    refine ⟨pow_succ _ _, ?_⟩
    set D := (toPolyℝ d).eval θ
    set A := (toPolyℝ a).eval θ
    have hA : D * (A * (toPolyℝ (Hex.Coverings.BPoly.horner a d cs).1).eval θ) =
        A * (D ^ cs.length * ∑ i ∈ Finset.range cs.length,
          (toPolyℝ (cs.getD i 0)).eval θ * (A / D) ^ i) := by
      rw [← h1]; ring
    rw [mul_add, hA, Finset.mul_sum, Finset.mul_sum]
    have : ∀ i ∈ Finset.range cs.length,
        A * (D ^ cs.length * ((toPolyℝ (cs.getD i 0)).eval θ * (A / D) ^ i)) =
        D ^ (cs.length + 1) * ((toPolyℝ (cs.getD i 0)).eval θ * (A / D) ^ (i + 1)) := by
      intro i _
      rw [pow_succ (A / D), pow_succ D]
      field_simp
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    ring

/-- The cleared evaluation `Σ_k p_k a^k d^{deg - k}` at `θ` is `D^deg · p(A / D)`. -/
theorem eval_evalAt (p : BPoly) (a d : ZPoly) (hd : (toPolyℝ d).eval θ ≠ 0) :
    (toPolyℝ (Hex.Coverings.BPoly.evalAt p a d)).eval θ =
      (toPolyℝ d).eval θ ^ (p.size - 1) *
        (spec θ p).eval ((toPolyℝ a).eval θ / (toPolyℝ d).eval θ) := by
  have hlen : p.toArray.toList.length = p.size := by simp [DensePoly.toArray, DensePoly.size]
  have hget : ∀ i, p.toArray.toList.getD i 0 = p.coeff i := by
    intro i
    simp [DensePoly.toArray, DensePoly.coeff, Array.getD_eq_getD_getElem?,
      List.getD_eq_getElem?_getD]
  obtain ⟨-, h1⟩ := eval_horner a d hd p.toArray.toList
  rw [hlen] at h1
  simp only [hget] at h1
  rw [Hex.Coverings.BPoly.evalAt_eq, eval_spec]
  rcases Nat.eq_zero_or_pos p.size with h0 | hpos
  · have : p.toArray.toList = [] := List.eq_nil_of_length_eq_zero (hlen.trans h0)
    rw [this, h0]
    simp [Hex.Coverings.BPoly.horner]
  · apply mul_left_cancel₀ hd
    rw [h1, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos]

private theorem spec_nil : spec θ (DensePoly.ofCoeffs ([] : List ZPoly).toArray) = 0 := by
  ext n
  rw [coeff_ofCoeffs]
  simp

private theorem spec_cons (c : ZPoly) (L : List ZPoly) :
    spec θ (DensePoly.ofCoeffs (c :: L).toArray) =
      C ((toPolyℝ c).eval θ) + X * spec θ (DensePoly.ofCoeffs L.toArray) := by
  ext n
  rw [coeff_add, coeff_C, coeff_ofCoeffs]
  cases n with
  | zero => simp
  | succ n => simp [coeff_X_mul]

private theorem spec_replicate (k : ℕ) (L : List ZPoly) :
    spec θ (DensePoly.ofCoeffs (List.replicate k (0 : ZPoly) ++ L).toArray) =
      X ^ k * spec θ (DensePoly.ofCoeffs L.toArray) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, spec_cons, ih, toPolyℝ_zero]
    simp [pow_succ]
    ring

end BPoly

/-- Splitting off the last coordinate: a monomial at `y ++ [t]` is its value at `y`, with exponents
truncated to `y.length`, times `t` raised to the exponent in position `y.length`, which defaults to
`0`. -/
theorem evalMono_append (y : List ℝ) (t : ℝ) (e : List ℕ) :
    MvPoly.Kernel.evalMono (y ++ [t]) e =
      MvPoly.Kernel.evalMono y (e.take y.length) * t ^ (e.getD y.length 0) := by
  induction y generalizing e with
  | nil =>
    cases e with
    | nil => simp [MvPoly.Kernel.evalMono]
    | cons e es => simp [MvPoly.Kernel.evalMono, kernel_pow_eq]
  | cons x y ih =>
    cases e with
    | nil => simp [MvPoly.Kernel.evalMono]
    | cons e es =>
      simp only [List.cons_append, MvPoly.Kernel.evalMono, ih, List.length_cons,
        List.take_succ_cons, List.getD_cons_succ]
      ring

/-- The term `v · x^e` of a `(degree, coefficient)` pair, specialized at `θ`. -/
noncomputable def term (θ : ℝ) (u : ℕ × ZPoly) : ℝ[X] := C ((toPolyℝ u.2).eval θ) * X ^ u.1

/-- Invariant of `LiteralSample.collect.go`: for degree-sorted terms all of degree at least `i`,
with accumulated coefficient `acc`, the specialization of the collected coefficients times `xⁱ` is
`acc(θ) xⁱ` plus the sum of the specialized terms. -/
private theorem spec_collect_go (θ : ℝ) : ∀ (l : List (ℕ × ZPoly)) (i : ℕ) (acc : ZPoly),
    (∀ u ∈ l, i ≤ u.1) → DegreeSort.Sorted l →
    X ^ i * BPoly.spec θ (DensePoly.ofCoeffs (LiteralSample.collect.go i acc l).toArray) =
      C ((toPolyℝ acc).eval θ) * X ^ i + (l.map (term θ)).sum
  | [], i, acc, _, _ => by
    simp only [LiteralSample.collect.go, BPoly.spec_cons, BPoly.spec_nil, List.map_nil,
      List.sum_nil]
    ring
  | (e, v) :: l, i, acc, hi, hs => by
    rw [DegreeSort.Sorted, List.pairwise_cons] at hs
    have hie : i ≤ e := hi _ (List.mem_cons_self ..)
    by_cases h : e = i
    · subst h
      rw [LiteralSample.collect.go, ite_eq_left (beq_self_eq_true e),
        spec_collect_go θ l e (acc + v) (fun u hu => hs.1 u hu) hs.2, toPolyℝ_add, eval_add,
        C_add, List.map_cons, List.sum_cons, term]
      ring
    · rw [LiteralSample.collect.go, ite_eq_right (by simpa using h), BPoly.spec_cons,
        BPoly.spec_replicate]
      obtain ⟨k, rfl⟩ : ∃ k, e = i + 1 + k := ⟨e - i - 1, by omega⟩
      have hk : i + 1 + k - i - 1 = k := by omega
      have := spec_collect_go θ l (i + 1 + k) v (fun u hu => hs.1 u hu) hs.2
      rw [hk, mul_add, List.map_cons, List.sum_cons, term]
      dsimp only
      rw [← this]
      ring

/-- Collecting degree-sorted `(degree, coefficient)` pairs into a `BPoly` specializes to the sum of
their terms. -/
private theorem spec_collect (θ : ℝ) {l : List (ℕ × ZPoly)} (hl : DegreeSort.Sorted l) :
    BPoly.spec θ (DensePoly.ofCoeffs (LiteralSample.collect l).toArray) = (l.map (term θ)).sum := by
  match l, hl with
  | [], _ => simp [LiteralSample.collect, BPoly.spec_eq_zero (p := 0) rfl]
  | (e, v) :: l, hl =>
    rw [LiteralSample.collect, BPoly.spec_replicate,
      spec_collect_go θ l e v (fun u hu => (List.pairwise_cons.1 hl).1 u hu)
        (List.pairwise_cons.1 hl).2, List.map_cons, List.sum_cons, term]

/-- Specializing the first `j - 1` coordinates at a sample gives the clearing denominator times
the polynomial in the remaining coordinate. -/
theorem eval_specialize (θ : ℝ) {cs : List (ZPoly × Nat)} (hcs : ∀ c ∈ cs, 0 < c.2) {j : ℕ}
    (hj : j - 1 ≤ cs.length) {f : KPoly} (hf : ∀ u ∈ f, u.1.length = j) (t : ℝ) :
    (BPoly.spec θ (LiteralSample.specialize cs j f)).eval t =
      clearing (cs.take (j - 1)) ((LiteralSample.degrees f).take (j - 1)) *
        Kernel.evalPoly ((samplePoint cs θ).take (j - 1) ++ [t]) f := by
  set base := cs.take (j - 1)
  set degs := (LiteralSample.degrees f).take (j - 1)
  have hbase : ∀ c ∈ base, 0 < c.2 := fun c hc ↦ hcs c (List.mem_of_mem_take hc)
  have hy : samplePoint base θ = (samplePoint cs θ).take (j - 1) := by
    simp [base, samplePoint, List.map_take]
  have hylen : ((samplePoint cs θ).take (j - 1)).length = j - 1 := by
    simp [samplePoint]; omega
  have key : ∀ l : KPoly, (∀ u ∈ l,
      List.Forall₂ (· ≤ ·) (u.1.take (j - 1)) degs ∧ (u.1.take (j - 1)).length = base.length) →
      ((l.map fun u => term θ (u.1.getD (j - 1) 0, LiteralSample.constZ u.2 *
          LiteralSample.termValue (LiteralSample.powerTables base degs) (u.1.take (j - 1)))).sum).eval t =
        clearing base degs * Kernel.evalPoly ((samplePoint cs θ).take (j - 1) ++ [t]) l := by
    intro l
    induction l with
    | nil => simp [Kernel.evalPoly]
    | cons u l ih =>
      intro hl
      obtain ⟨h1, h2⟩ := hl u (List.mem_cons_self ..)
      rw [List.map_cons, List.sum_cons, eval_add, ih (fun v hv ↦ hl v (List.mem_cons_of_mem _ hv)),
        term, eval_mul, eval_C, eval_pow, eval_X, toPolyℝ_mul, eval_mul,
        toPolyℝ_constZ, eval_C,
        eval_termValue θ hbase h1 h2.ge (by rw [← h2, List.drop_length]; simp), hy]
      obtain ⟨m, c⟩ := u
      simp only [Kernel.evalPoly, evalMono_append, hylen]
      ring
  have hd := le_degrees hf
  have hs := DegreeSort.sort_spec (f.map fun u => (u.1.getD (j - 1) 0, LiteralSample.constZ u.2 *
    LiteralSample.termValue (LiteralSample.powerTables base degs) (u.1.take (j - 1))))
  simp only [LiteralSample.specialize]
  rw [spec_collect θ hs.1, (hs.2.1.map (term θ)).sum_eq, List.map_map]
  exact key f (fun u hu ↦ ⟨List.forall₂_take _ (hd u hu), by simp [base, hf u hu]; omega⟩)

/-- A checked sign witness gives the sign at `θ` of an integer polynomial. -/
theorem LiteralSample.checkValue_sound {s : LiteralSample} {I : DyadicInterval}
    (hI : s.interval? = some I) {θ : ℝ} (hθ : rootsOf s I = {θ}) {F : ZPoly} {w : SignWitness}
    (h : s.checkValue F w = true) : w.sign = sgn ((toPolyℝ F).eval θ) := by
  simp only [LiteralSample.checkValue, Bool.and_eq_true, decide_eq_true_eq,
    DensePoly.beqCoeffs_iff_eq] at h
  obtain ⟨⟨hc, heq⟩, hrest⟩ := h
  have hroot : (toPolyℝ s.m).eval θ = 0 := by
    have hmem : θ ∈ rootsOf s I := by rw [hθ]; exact Finset.mem_singleton_self θ
    exact (Polynomial.mem_roots'.1 (Tarski.mem_rootsIn _ _ _ _ |>.1 hmem).1).2
  have hval := congrArg (fun p ↦ (toPolyℝ p).eval θ) heq
  simp only [toPolyℝ_scale, toPolyℝ_add, toPolyℝ_mul, eval_mul, eval_add, eval_C, hroot,
    zero_mul, zero_add] at hval
  have hpos : (0 : ℝ) < (w.scale : ℝ) := by exact_mod_cast hc
  have hsgn : sgn ((toPolyℝ w.remainder).eval θ) = sgn ((toPolyℝ F).eval θ) := by
    rw [← hval, sgn, sgn, sign_mul, sign_pos hpos, one_mul]
  rw [← hsgn]
  exact LiteralSample.remainderOK_sound hI hθ hrest

/-! ## Signed remainder chains -/

private theorem BPoly.eq_of_beq {p q : BPoly} (h : Hex.Coverings.BPoly.beq p q = true) : p = q :=
  Hex.Coverings.BPoly.beq_iff_eq.1 h

/-- If `θ` is the only root of the sample's defining polynomial `m` in the interval `I`, then
`m(θ) = 0`. -/
private theorem eval_m {s : LiteralSample} {I : DyadicInterval} {θ : ℝ} (hθ : rootsOf s I = {θ}) :
    (toPolyℝ s.m).eval θ = 0 := by
  have hmem : θ ∈ rootsOf s I := by rw [hθ]; exact Finset.mem_singleton_self θ
  exact (Polynomial.mem_roots'.1 (Tarski.mem_rootsIn _ _ _ _ |>.1 hmem).1).2

/-- A chain entry: nonzero at `θ`, of exact degree `size - 1`, with its leading sign. -/
def Entry (θ : ℝ) (e : BPoly × Int) : Prop :=
  BPoly.spec θ e.1 ≠ 0 ∧ (BPoly.spec θ e.1).natDegree = e.1.size - 1 ∧
    e.2 = sgn (BPoly.spec θ e.1).leadingCoeff

section Chain

variable {s : LiteralSample} {I : DyadicInterval} (hI : s.interval? = some I) {θ : ℝ}
  (hθ : rootsOf s I = {θ})
include hI hθ

/-- A passing nonzero sign witness for the leading coefficient of `p` at `θ` makes `p` with that
sign a chain entry: its specialization is nonzero, has degree `p.size - 1`, and has a leading
coefficient of the witnessed sign. -/
private theorem entry_of_check {p : BPoly} {w : SignWitness}
    (h : s.checkValue (Hex.Coverings.BPoly.lead p) w = true) (hw : w.sign ≠ 0) :
    Entry θ (p, w.sign) := by
  have hs := LiteralSample.checkValue_sound hI hθ h
  have hne : (toPolyℝ (Hex.Coverings.BPoly.lead p)).eval θ ≠ 0 := by
    intro h0; rw [h0] at hs; simp [sgn, hs] at hw
  obtain ⟨hd, hl⟩ := BPoly.natDegree_spec hne
  exact ⟨BPoly.spec_ne_zero hne, hd, by rw [hl]; exact hs⟩

omit hI in
/-- Let `θ` be the only root of the defining polynomial `m = s.m` in the isolating interval. If
the step identity `c · prev = q · cur - e · next + m · carry` holds between the polynomials with
coefficients in `ℤ[y]`, where `c` is `st.scale`, `q` is `st.quotient` and `e` is
`st.nextScale`, then specializing `y` to `θ` gives `c · prev = q · cur - e · next` over `ℝ`: the
carry term vanishes because `m(θ) = 0`. -/
private theorem step_spec {st : Step} {prev cur : BPoly}
    (h : Hex.Coverings.BPoly.beq (DensePoly.scale (LiteralSample.constZ st.scale) prev)
      (st.quotient * cur - DensePoly.scale (LiteralSample.constZ st.nextScale) st.next +
        Hex.Coverings.BPoly.scaleT s.m st.carry) = true) :
    C (st.scale : ℝ) * BPoly.spec θ prev =
      BPoly.spec θ st.quotient * BPoly.spec θ cur - C (st.nextScale : ℝ) * BPoly.spec θ st.next := by
  have := congrArg (BPoly.spec θ) (BPoly.eq_of_beq h)
  rwa [BPoly.spec_scale, BPoly.spec_add, BPoly.spec_sub, BPoly.spec_mul, BPoly.spec_scale,
    BPoly.spec_scaleT, eval_m hθ, C_0, zero_mul, add_zero, toPolyℝ_constZ, eval_C,
    toPolyℝ_constZ, eval_C] at this

/-- Invariant of `Chain.polys.go`: from a predecessor whose specialization is nonzero and an entry
`cur`, a successful run returns `acc.reverse ++ cur :: rest`, where every member of `rest` is an
entry and `prev :: cur :: rest` specializes to a signed remainder sequence. -/
private theorem polys_go :
    ∀ (steps : List Step) (prev cur : BPoly × Int) (acc out : List (BPoly × Int)),
    Chain.polys.go s steps prev cur acc = some out → BPoly.spec θ prev.1 ≠ 0 → Entry θ cur →
    ∃ rest, out = acc.reverse ++ cur :: rest ∧ (∀ e ∈ rest, Entry θ e) ∧
      TauCeti.Sturm.IsSignedRemainderSeq ((prev :: cur :: rest).map (BPoly.spec θ ·.1))
  | [], _, _, _, _, h, _, _ => by simp [Chain.polys.go] at h
  | st :: steps, prev, cur, acc, out, h, hprev, hcur => by
    simp only [Chain.polys.go] at h
    split at h
    · simp at h
    rename_i hchk
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt,
      not_or, Bool.not_eq_false] at hchk
    obtain ⟨hsc, hbeq⟩ := hchk
    have hid := step_spec hθ hbeq
    have hsc' : (0 : ℝ) < st.scale := Int.cast_pos.2 (by omega)
    split at h
    · rename_i hz
      have hnext : st.next.size = 0 := by simpa using hz
      split at h
      · rename_i hrest
        cases h
        refine ⟨[], by simp, by simp, ?_⟩
        rw [BPoly.spec_eq_zero hnext, mul_zero, sub_zero] at hid
        refine TauCeti.Sturm.IsSignedRemainderSeq.pair hprev ⟨C (st.scale : ℝ)⁻¹ *
          BPoly.spec θ st.quotient, ?_⟩
        calc BPoly.spec θ prev.1 = C (st.scale : ℝ)⁻¹ * (C (st.scale : ℝ) * BPoly.spec θ prev.1) := by
              rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hsc'.ne', C_1, one_mul]
          _ = _ := by rw [hid]; ring
      · simp at h
    · rename_i hz
      split at h
      · simp at h
      rename_i hchk
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt,
        not_or, Bool.not_eq_false, bne_iff_ne, ne_eq] at hchk
      obtain ⟨⟨⟨hns, -⟩, hlv⟩, hsg⟩ := hchk
      have hnext : Entry θ (st.next, st.nextLead.sign) := entry_of_check hI hθ hlv hsg
      obtain ⟨rest, hout, hrest, hseq⟩ := polys_go steps cur _ (cur :: acc) out h hcur.1 hnext
      refine ⟨(st.next, st.nextLead.sign) :: rest, by simp [hout], ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact hnext
        · exact hrest e he
      · have hns' : (0 : ℝ) < st.nextScale := Int.cast_pos.2 (by omega)
        exact TauCeti.Sturm.IsSignedRemainderSeq.cons hprev
          (TauCeti.Sturm.IsRemainder.of_identity _ _ _ hsc' hns' hid) hseq

omit hI hθ in
/-- The derivative of an entry of positive degree is an entry with the same leading sign. -/
private theorem entry_deriv {p : BPoly} {l : Int} (hp : Entry θ (p, l))
    (hd : (Hex.Coverings.BPoly.deriv p).size ≠ 0) : Entry θ (Hex.Coverings.BPoly.deriv p, l) := by
  obtain ⟨hne, hdeg, hl⟩ := hp
  set P := BPoly.spec θ p
  have hsz : (Hex.Coverings.BPoly.deriv p).size ≤ p.size - 1 := by
    rw [Hex.Coverings.BPoly.deriv_eq_impl]
    refine (DensePoly.size_ofCoeffs_le _).trans ?_
    simp
  have hn : 1 ≤ P.natDegree := by dsimp only at hdeg; omega
  have hc : (derivative P).coeff (P.natDegree - 1) = P.leadingCoeff * P.natDegree := by
    rw [coeff_derivative, Nat.sub_add_cancel hn, leadingCoeff]
    push_cast [Nat.cast_sub hn]
    ring
  have hc0 : (derivative P).coeff (P.natDegree - 1) ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (leadingCoeff_ne_zero.2 hne) (by exact_mod_cast (by omega : P.natDegree ≠ 0))
  have hdd : (derivative P).natDegree = P.natDegree - 1 :=
    le_antisymm (natDegree_derivative_le P) (le_natDegree_of_ne_zero hc0)
  have hle := BPoly.natDegree_spec_le (θ := θ) (Hex.Coverings.BPoly.deriv p)
  rw [BPoly.spec_deriv] at hle
  simp only [Entry, BPoly.spec_deriv]
  dsimp only at hdeg hl
  have hle' : P.natDegree - 1 ≤ (Hex.Coverings.BPoly.deriv p).size - 1 := hdd ▸ hle
  refine ⟨fun h ↦ hc0 (by rw [h, coeff_zero]), by
    change (derivative P).natDegree = _; rw [hdd]; omega, ?_⟩
  change l = sgn (derivative P).leadingCoeff
  rw [leadingCoeff, hdd, hc, hl, sgn, sgn, sign_mul, sign_pos (by exact_mod_cast (by omega :
    0 < P.natDegree) : (0 : ℝ) < P.natDegree), mul_one]

/-- A checked chain is a signed remainder sequence of a positive multiple of `F` at `θ`, seeded
by its derivative. -/
theorem polys_sound {F : BPoly} {c : Chain} {ps : List (BPoly × Int)}
    (h : c.polys s F = some ps) :
    (ps = [] → BPoly.spec θ F = 0) ∧
    ∀ hd tl, ps = hd :: tl → (∃ κ : ℝ, 0 < κ ∧ BPoly.spec θ hd.1 = C κ * BPoly.spec θ F) ∧
      (tl.map (BPoly.spec θ ·.1)).head?.getD 0 = derivative (BPoly.spec θ hd.1) ∧
      TauCeti.Sturm.IsSignedRemainderSeq (ps.map (BPoly.spec θ ·.1)) ∧ ∀ e ∈ ps, Entry θ e := by
  simp only [Chain.polys] at h
  split at h
  · cases h
  rename_i hchk
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt,
    not_or, not_le, Bool.not_eq_false] at hchk
  obtain ⟨hsc, hbeq⟩ := hchk
  have hκ : (0 : ℝ) < c.scale := Int.cast_pos.2 hsc
  have hid := congrArg (BPoly.spec θ) (BPoly.eq_of_beq hbeq)
  rw [BPoly.spec_scale, BPoly.spec_add, BPoly.spec_scaleT, eval_m hθ, C_0, zero_mul, add_zero,
    toPolyℝ_constZ, eval_C] at hid
  split at h
  · rename_i hz
    split at h
    · cases h
      refine ⟨fun _ ↦ ?_, by simp⟩
      rw [BPoly.spec_eq_zero (p := c.head) (by simpa using hz)] at hid
      exact (mul_eq_zero.1 hid).resolve_left (C_ne_zero.2 hκ.ne')
    · simp at h
  split at h
  · cases h
  rename_i hlead
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false, bne_iff_ne,
    ne_eq, not_or] at hlead
  have hhead : Entry θ (c.head, c.headLead.sign) := entry_of_check hI hθ hlead.1 hlead.2
  have hF : BPoly.spec θ c.head = C (c.scale : ℝ) * BPoly.spec θ F := hid.symm
  split at h
  · rename_i hd
    split at h
    · cases h
      refine ⟨by simp, fun hd' tl he ↦ ?_⟩
      cases he
      refine ⟨⟨_, hκ, hF⟩, ?_, by simpa using TauCeti.Sturm.IsSignedRemainderSeq.singleton hhead.1,
        by simpa using hhead⟩
      rw [← BPoly.spec_deriv, BPoly.spec_eq_zero (by simpa using hd)]
      rfl
    · simp at h
  · rename_i hd
    have hdE := entry_deriv hhead (by simpa using hd)
    obtain ⟨rest, hout, hrest, hseq⟩ := polys_go hI hθ _ _ _ _ _ h hhead.1 hdE
    subst hout
    refine ⟨by simp, fun hd' tl he ↦ ?_⟩
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨⟨_, hκ, hF⟩, by simp [BPoly.spec_deriv], by simpa using hseq, ?_⟩
    intro e he
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact hhead
    · exact hdE
    · exact hrest e he

end Chain

/-! ## Sign variations -/

/-- Counting sign changes, ignoring zeros, in the integer signs of `L` (`signVar`) gives Mathlib's
`List.signVariations L`. -/
theorem signVar_sgn (L : List ℝ) : signVar (L.map sgn) = L.signVariations := by
  have hcast : ∀ s : SignType, SignType.sign (s : Int) = s := by decide
  rw [signVar_eq_list]
  apply List.signVariations_congr
  simp [List.map_map, Function.comp_def, hcast]

/-- On chain entries, the signs at `-∞`, each leading sign times `(-1) ^ (size - 1)`, give the sign
variations of the specialized chain at `-∞`. -/
private theorem signVar_negInf {θ : ℝ} {ps : List (BPoly × Int)} (h : ∀ e ∈ ps, Entry θ e) :
    signVar (signsNegInf ps) = TauCeti.Sturm.signVariationsAtBot (ps.map (BPoly.spec θ ·.1)) := by
  rw [TauCeti.Sturm.signVariationsAtBot_def, ← signVar_sgn, List.map_map, List.map_map,
    signsNegInf]
  congr 1
  apply List.map_congr_left
  rintro ⟨p, l⟩ hp
  obtain ⟨-, hdeg, hl⟩ := h _ hp
  dsimp only at hdeg hl
  subst hl
  simp only [Function.comp_apply, hdeg]
  rcases Nat.even_or_odd (p.size - 1) with he | ho
  · rw [he.neg_one_pow, mul_one, ite_eq_left (by simpa [beq_iff_eq] using Nat.even_iff.1 he)]
  · rw [ho.neg_one_pow, ite_eq_right (by simpa [beq_iff_eq] using Nat.odd_iff.1 ho), mul_neg_one]
    simp only [sgn, Left.sign_neg, SignType.coe_neg]

/-- On chain entries, the leading signs give the sign variations of the specialized chain at
`+∞`. -/
private theorem signVar_posInf {θ : ℝ} {ps : List (BPoly × Int)} (h : ∀ e ∈ ps, Entry θ e) :
    signVar (ps.map (·.2)) = TauCeti.Sturm.signVariationsAtTop (ps.map (BPoly.spec θ ·.1)) := by
  rw [TauCeti.Sturm.signVariationsAtTop_def, ← signVar_sgn, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨p, l⟩ hp
  exact (h _ hp).2.2

/-- Checked sign witnesses at the point `a(θ) / d(θ)`, with `d(θ) > 0`, are the signs there of the
specializations of the chain's polynomials. -/
theorem signsAt_sound {s : LiteralSample} {I : DyadicInterval} (hI : s.interval? = some I)
    {θ : ℝ} (hθ : rootsOf s I = {θ}) {a d : ZPoly} (hd : 0 < (toPolyℝ d).eval θ) :
    ∀ {ps : List (BPoly × Int)} {ws : List SignWitness} {l : List Int},
      signsAt s ps a d ws = some l →
      l = ps.map fun e ↦ sgn ((BPoly.spec θ e.1).eval ((toPolyℝ a).eval θ / (toPolyℝ d).eval θ)) := by
  have key : ∀ (ps : List (BPoly × Int)) (ws : List SignWitness) (l : List Int),
      ps.length = ws.length →
      (ps.zip ws).mapM (fun x : (BPoly × Int) × SignWitness ↦
        if s.checkValue (Hex.Coverings.BPoly.evalAt x.1.1 a d) x.2 then some x.2.sign else none) =
          some l →
      l = ps.map fun e ↦ sgn ((BPoly.spec θ e.1).eval ((toPolyℝ a).eval θ / (toPolyℝ d).eval θ)) := by
    intro ps
    induction ps with
    | nil => intro ws l _ h; simp at h; simp [h]
    | cons e ps ih =>
      intro ws l hlen h
      cases ws with
      | nil => simp at hlen
      | cons w ws =>
        simp only [List.zip_cons_cons, List.mapM_cons, Option.bind_eq_bind] at h
        split at h
        · rename_i hc
          simp only [Option.bind_some, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨l', hl', rfl⟩ := h
          rw [ih ws l' (by simpa using hlen) hl', List.map_cons,
            LiteralSample.checkValue_sound hI hθ hc, BPoly.eval_evalAt _ _ _ hd.ne', sgn, sgn,
            sign_mul, sign_pos (pow_pos hd _), one_mul]
        · simp at h
  intro ps ws l h
  simp only [signsAt] at h
  split at h
  · cases h
  · rename_i hlen
    exact key ps ws l (by simpa using hlen) h

/-! ## Root counts -/

/-- If `lo < b < hi`, `lo ∉ R`, and every element of `R` in `(lo, hi)` equals `b`, then the elements
of `R` strictly below `b` are exactly those strictly below `lo`. -/
private theorem filter_lt_eq {R : Finset ℝ} {lo b hi : ℝ} (hlo : lo ∉ R) (hb : lo < b)
    (hbh : b < hi)
    (h : ∀ r ∈ R, lo < r → r < hi → r = b) : R.filter (· < b) = R.filter (· < lo) := by
  ext r
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hr
  refine ⟨fun hrb ↦ ?_, fun hrl ↦ hrl.trans hb⟩
  by_contra hrl
  have hne : r ≠ lo := fun he ↦ hlo (he ▸ hr)
  have := h r hr (lt_of_le_of_ne (not_lt.1 hrl) hne.symm) (hrb.trans hbh)
  exact hrb.ne this

/-- A dyadic as a cleared fraction with positive denominator. -/
theorem eval_dyadicFrac (q : Dyadic) (θ : ℝ) :
    (toPolyℝ (dyadicFrac q).1).eval θ / (toPolyℝ (dyadicFrac q).2).eval θ = (q.toRat : ℝ) ∧
      0 < (toPolyℝ (dyadicFrac q).2).eval θ := by
  simp only [dyadicFrac, toPolyℝ_constZ, eval_C]
  refine ⟨?_, by exact_mod_cast q.toRat.den_pos⟩
  push_cast
  rw [Rat.cast_def]

/-- **Counts from sign variations.** Let `P :: tl` be a signed remainder sequence seeded by the
derivative of `P`, a positive multiple of a nonzero `q`, and let `lo < b < hi` with `P` nonzero at
`lo` and `hi`. Write `V` for the sign variations of the sequence. Then `V(-∞) - V(+∞)` is the
number of distinct real roots of `q`. If `V(lo) - V(hi) = 0` (and `isRoot` is false), or
`V(lo) - V(hi) = 1`, `b` is a root of `q` and `isRoot` is true, then `V(-∞) - V(lo)` is the number
of roots below `b` and `isRoot` says whether `b` is a root. -/
theorem count_of_variations {P q : ℝ[X]} {tl : List ℝ[X]}
    (hseq : TauCeti.Sturm.IsSignedRemainderSeq (P :: tl)) (hseed : tl.head?.getD 0 = derivative P)
    {κ : ℝ} (hκ : 0 < κ) (hPq : P = C κ * q) (hq0 : q ≠ 0) {lr b hr : ℝ} (hlb : lr < b)
    (hbh : b < hr) (hPl : P.eval lr ≠ 0) (hPh : P.eval hr ≠ 0) {isRoot : Bool}
    (hroot : (Tarski.variations (P :: tl) (.finite lr) - Tarski.variations (P :: tl) (.finite hr) = 0 ∧
        isRoot = false) ∨
      (Tarski.variations (P :: tl) (.finite lr) - Tarski.variations (P :: tl) (.finite hr) = 1 ∧
        isRoot = true ∧ q.IsRoot b)) :
    Tarski.variations (P :: tl) .negInf - Tarski.variations (P :: tl) .posInf =
        q.roots.toFinset.card ∧
      Tarski.variations (P :: tl) .negInf - Tarski.variations (P :: tl) (.finite lr) =
        (q.roots.toFinset.filter (· < b)).card ∧ (isRoot = true ↔ q.IsRoot b) := by
  have hroots : P.roots.toFinset = q.roots.toFinset := by rw [hPq, roots_C_mul _ hκ.ne']
  have hP0 : P ≠ 0 := by rw [hPq]; exact mul_ne_zero (C_ne_zero.2 hκ.ne') hq0
  have hseed' : TauCeti.Sturm.IsTarskiSeed P 1 (tl.head?.getD 0) := by
    rw [hseed]
    exact TauCeti.Sturm.IsTarskiSeed.of_identity 1 1 0 one_pos one_pos (by simp)
  have hvar := Tarski.variation_eq P 1 _ hseq hseed'
  have h1 := hvar .negInf .posInf trivial (by simp) (by simp)
  have h2 := hvar .negInf (.finite lr) trivial (by simp) (by simpa using hPl)
  have h3 := hvar (.finite lr) (.finite hr) (hlb.trans hbh) (by simpa using hPl)
    (by simpa using hPh)
  rw [Tarski.rootSum_one] at h1 h2 h3
  have hR1 : (Tarski.rootsIn P .negInf .posInf).card = q.roots.toFinset.card := by
    rw [← hroots]
    congr 1
    ext r
    simp [Tarski.mem_rootsIn, Tarski.inInterval_iff]
  have hR2 : Tarski.rootsIn P .negInf (.finite lr) = q.roots.toFinset.filter (· < lr) := by
    rw [← hroots]
    ext r
    simp [Tarski.mem_rootsIn, Tarski.inInterval_iff]
  have hmem3 (r : ℝ) : r ∈ Tarski.rootsIn P (.finite lr) (.finite hr) ↔
      r ∈ q.roots.toFinset ∧ lr < r ∧ r < hr := by
    rw [← hroots]
    simp [Tarski.mem_rootsIn, Tarski.inInterval_iff]
  have hlR : lr ∉ q.roots.toFinset := by
    rw [← hroots, Multiset.mem_toFinset, mem_roots hP0]
    exact hPl
  have hbelow (hB : ∀ r ∈ q.roots.toFinset, lr < r → r < hr → r = b) :
      Tarski.variations (P :: tl) .negInf - Tarski.variations (P :: tl) (.finite lr) =
        (q.roots.toFinset.filter (· < b)).card := by
    rw [filter_lt_eq hlR hlb hbh hB, ← hR2]
    omega
  have htotal : Tarski.variations (P :: tl) .negInf - Tarski.variations (P :: tl) .posInf =
      q.roots.toFinset.card := by
    omega
  rcases hroot with ⟨h0, rfl⟩ | ⟨hone, rfl, hqb⟩
  · have hempty : Tarski.rootsIn P (.finite lr) (.finite hr) = ∅ := by
      rw [← Finset.card_eq_zero]
      omega
    have hB : ∀ r ∈ q.roots.toFinset, lr < r → r < hr → r = b := by
      intro r hr' h1 h2
      have : r ∈ Tarski.rootsIn P (.finite lr) (.finite hr) := (hmem3 r).2 ⟨hr', h1, h2⟩
      simp [hempty] at this
    refine ⟨htotal, hbelow hB, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    intro hroot
    have : b ∈ Tarski.rootsIn P (.finite lr) (.finite hr) :=
      (hmem3 b).2 ⟨Multiset.mem_toFinset.2 ((mem_roots hq0).2 hroot), hlb, hbh⟩
    simp [hempty] at this
  · have hcard : (Tarski.rootsIn P (.finite lr) (.finite hr)).card = 1 := by omega
    obtain ⟨x, hxs⟩ := Finset.card_eq_one.1 hcard
    have hB : ∀ r ∈ q.roots.toFinset, lr < r → r < hr → r = b := by
      intro r hr' h1 h2
      have hr3 : r ∈ Tarski.rootsIn P (.finite lr) (.finite hr) := (hmem3 r).2 ⟨hr', h1, h2⟩
      have hb3 : b ∈ Tarski.rootsIn P (.finite lr) (.finite hr) :=
        (hmem3 b).2 ⟨Multiset.mem_toFinset.2 ((mem_roots hq0).2 hqb), hlb, hbh⟩
      rw [hxs, Finset.mem_singleton] at hr3 hb3
      rw [hr3, hb3]
    exact ⟨htotal, hbelow hB, by simpa using hqb⟩

/-- A checked fact is about a member of level `j ≥ 1` with exponent lists of length `j`. -/
theorem Fact.check_arity {s : LiteralSample} {j : ℕ} {f : KPoly} {fact : Fact} {c : Count}
    (h : fact.check s j f = some c) : 1 ≤ j ∧ ∀ u ∈ f, u.1.length = j := by
  unfold Fact.check at h
  by_cases hg : (!(decide (j ≥ 1) && List.all f fun t => t.1.length == j)) = true
  · rw [ite_eq_left hg] at h
    cases h
  simp only [ge_iff_le, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    not_le, List.all_eq_false, beq_iff_eq, not_or, not_lt, not_exists, not_and,
    Decidable.not_not] at hg
  exact ⟨hg.1, fun u hu ↦ hg.2 u hu⟩

/-- **Root counts.** Let the sample `s` have isolating interval `I` in which `θ` is the only root of
its defining polynomial, and let every coordinate of `s` have a positive denominator. Let `q` be the
fibre of `f` over the first `j - 1` coordinates of the sample point: `q(t)` is `f` evaluated at
those coordinates followed by `t`. If `fact.check s j f` accepts with the count `c`, then the sample
point has a coordinate `b` at index `j - 1`, `c.zero` holds exactly when `q = 0`, and if `q ≠ 0`
then `c` gives the number of distinct real roots of `q`, the number of them strictly below `b`, and
whether `b` is a root of `q`. -/
theorem Fact.check_sound {s : LiteralSample} {I : DyadicInterval}
    (hI : s.interval? = some I) {θ : ℝ} (hθ : rootsOf s I = {θ}) (hcs : ∀ c ∈ s.coords, 0 < c.2)
    {j : ℕ} {f : KPoly} {fact : Fact} {c : Count} (h : fact.check s j f = some c)
    (q : ℝ[X]) (hq : ∀ t, q.eval t =
      Kernel.evalPoly ((samplePoint s.coords θ).take (j - 1) ++ [t]) f) :
    ∃ b, (samplePoint s.coords θ)[j - 1]? = some b ∧ (c.zero = true ↔ q = 0) ∧
      (q ≠ 0 → c.total = q.roots.toFinset.card ∧
        c.below = (q.roots.toFinset.filter (· < b)).card ∧ (c.isRoot = true ↔ q.IsRoot b)) := by
  have harity := Fact.check_arity h
  unfold Fact.check at h
  by_cases hg : (!(decide (j ≥ 1) && List.all f fun t => t.1.length == j)) = true
  · rw [ite_eq_left hg] at h
    cases h
  rw [ite_eq_right hg] at h
  dsimp only at h
  cases hx : s.coords[j - 1]? with
  | none => rw [hx] at h; cases h
  | some x =>
  obtain ⟨a, d⟩ := x
  rw [hx] at h
  dsimp only [Option.bind_eq_bind, Option.bind_some] at h
  cases hps : Chain.polys s (LiteralSample.specialize s.coords j f) fact.chain with
  | none => rw [hps] at h; cases h
  | some ps =>
  rw [hps] at h
  dsimp only [Option.bind_eq_bind, Option.bind_some] at h
  -- the sample coordinate and the specialization
  have hlen : j - 1 < s.coords.length := (List.getElem?_eq_some_iff.1 hx).1
  have hd : (0 : ℝ) < d := by exact_mod_cast hcs (a, d) (List.mem_of_getElem? hx)
  set b := (toPolyℝ a).eval θ / d
  have hb : (samplePoint s.coords θ)[j - 1]? = some b := by simp [samplePoint, hx, b]
  refine ⟨b, hb, ?_⟩
  set κ₁ := clearing (s.coords.take (j - 1)) ((LiteralSample.degrees f).take (j - 1))
  have hκ₁ : 0 < κ₁ := clearing_pos (fun c hc ↦ hcs c (List.mem_of_mem_take hc)) _
  have hF : BPoly.spec θ (LiteralSample.specialize s.coords j f) = C κ₁ * q := by
    apply Polynomial.funext
    intro t
    rw [eval_specialize θ hcs (by omega) harity.2, eval_mul, eval_C, hq]
  obtain ⟨hnil, hcons⟩ := polys_sound hI hθ hps
  by_cases hemp : ps.isEmpty = true
  · rw [ite_eq_left hemp] at h
    cases h
    have : q = 0 := by
      have := hnil (List.isEmpty_iff.1 hemp)
      rw [hF] at this
      exact (mul_eq_zero.1 this).resolve_left (C_ne_zero.2 hκ₁.ne')
    simp [this]
  rw [ite_eq_right hemp] at h
  obtain ⟨hd₀, tl, rfl⟩ := List.exists_cons_of_ne_nil (by simpa using hemp)
  obtain ⟨⟨κ, hκ, hP⟩, hseed, hseq, hentry⟩ := hcons hd₀ tl rfl
  set P := BPoly.spec θ hd₀.1
  have hPq : P = C (κ * κ₁) * q := by rw [hP, hF, C_mul, mul_assoc]
  have hκκ : (0 : ℝ) < κ * κ₁ := mul_pos hκ hκ₁
  have hq0 : q ≠ 0 := by
    intro h0
    exact (hentry _ (List.mem_cons_self ..)).1 (by change P = 0; rw [hPq, h0, mul_zero])
  have hroots : P.roots.toFinset = q.roots.toFinset := by rw [hPq, roots_C_mul _ hκκ.ne']
  have heval (t : ℝ) : P.eval t = (κ * κ₁) * q.eval t := by rw [hPq, eval_mul, eval_C]
  -- the bracket sides
  obtain ⟨hlo₁, hlo₂⟩ := eval_dyadicFrac fact.lo θ
  obtain ⟨hhi₁, hhi₂⟩ := eval_dyadicFrac fact.hi θ
  set lr : ℝ := (fact.lo.toRat : ℝ)
  set hr : ℝ := (fact.hi.toRat : ℝ)
  by_cases hside : (!(s.checkValue (a * (dyadicFrac fact.lo).2 - (dyadicFrac fact.lo).1 *
      LiteralSample.constZ ↑d) fact.loSide && fact.loSide.sign == 1 &&
      s.checkValue ((dyadicFrac fact.hi).1 * LiteralSample.constZ ↑d - a * (dyadicFrac fact.hi).2)
        fact.hiSide && fact.hiSide.sign == 1)) = true
  · rw [ite_eq_left hside] at h
    cases h
  rw [ite_eq_right hside] at h
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hside
  obtain ⟨⟨⟨hls, hls1⟩, hhs⟩, hhs1⟩ := hside
  have hlb : lr < b := by
    have := LiteralSample.checkValue_sound hI hθ hls
    rw [hls1] at this
    simp only [toPolyℝ_sub, toPolyℝ_mul, toPolyℝ_constZ, eval_sub, eval_mul, eval_C] at this
    have hpos : 0 < (toPolyℝ a).eval θ * (toPolyℝ (dyadicFrac fact.lo).2).eval θ -
        (toPolyℝ (dyadicFrac fact.lo).1).eval θ * d := by
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with hn | hn
      · simp [sgn, sign_neg hn] at this
      · simp [sgn, hn] at this
    rw [← hlo₁, div_lt_div_iff₀ hlo₂ hd]
    linarith
  have hbh : b < hr := by
    have := LiteralSample.checkValue_sound hI hθ hhs
    rw [hhs1] at this
    simp only [toPolyℝ_sub, toPolyℝ_mul, toPolyℝ_constZ, eval_sub, eval_mul, eval_C] at this
    have hpos : 0 < (toPolyℝ (dyadicFrac fact.hi).1).eval θ * d -
        (toPolyℝ a).eval θ * (toPolyℝ (dyadicFrac fact.hi).2).eval θ := by
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with hn | hn
      · simp [sgn, sign_neg hn] at this
      · simp [sgn, hn] at this
    rw [← hhi₁, div_lt_div_iff₀ hd hhi₂]
    linarith
  -- endpoint signs
  cases hlo : signsAt s (hd₀ :: tl) (dyadicFrac fact.lo).1 (dyadicFrac fact.lo).2 fact.loSigns with
  | none => rw [hlo] at h; cases h
  | some lo =>
  cases hhi : signsAt s (hd₀ :: tl) (dyadicFrac fact.hi).1 (dyadicFrac fact.hi).2 fact.hiSigns with
  | none => rw [hlo, hhi] at h; cases h
  | some hi =>
  rw [hlo, hhi] at h
  dsimp only [Option.bind_eq_bind, Option.bind_some] at h
  have hlo' := signsAt_sound hI hθ hlo₂ hlo
  have hhi' := signsAt_sound hI hθ hhi₂ hhi
  rw [hlo₁] at hlo'
  rw [hhi₁] at hhi'
  by_cases hz : (lo.headD 0 == 0 || hi.headD 0 == 0) = true
  · rw [ite_eq_left hz] at h
    cases h
  rw [ite_eq_right hz] at h
  simp only [hlo', hhi', List.map_cons, List.headD_cons, Bool.or_eq_true, beq_iff_eq,
    not_or] at hz
  have hPl : P.eval lr ≠ 0 := by intro h0; apply hz.1; simp [P, h0, sgn]
  have hPh : P.eval hr ≠ 0 := by intro h0; apply hz.2; simp [P, h0, sgn]
  by_cases hord : (decide (signVar (signsNegInf (hd₀ :: tl)) < signVar lo) ||
      decide (signVar lo < signVar hi) ||
      decide (signVar hi < signVar (List.map (fun x => x.2) (hd₀ :: tl)))) = true
  · rw [ite_eq_left hord] at h
    cases h
  rw [ite_eq_right hord] at h
  -- Sturm–Tarski
  have hcs' : (hd₀ :: tl).map (BPoly.spec θ ·.1) = P :: tl.map (BPoly.spec θ ·.1) := rfl
  rw [hcs'] at hseq
  have hNeg : signVar (signsNegInf (hd₀ :: tl)) =
      Tarski.variations (P :: tl.map (BPoly.spec θ ·.1)) .negInf := by
    rw [signVar_negInf hentry, hcs']; rfl
  have hPos : signVar ((hd₀ :: tl).map (·.2)) =
      Tarski.variations (P :: tl.map (BPoly.spec θ ·.1)) .posInf := by
    rw [signVar_posInf hentry, hcs']; rfl
  have hfin (x : ℝ) (l : List Int)
      (hl : l = (hd₀ :: tl).map fun e ↦ sgn ((BPoly.spec θ e.1).eval x)) :
      signVar l = Tarski.variations (P :: tl.map (BPoly.spec θ ·.1)) (.finite x) := by
    rw [hl, show ((hd₀ :: tl).map fun e ↦ sgn ((BPoly.spec θ e.1).eval x)) =
      ((P :: tl.map (BPoly.spec θ ·.1)).map (eval x)).map sgn by simp [P], signVar_sgn]
    change _ = TauCeti.Sturm.signVariationsAt _ x
    rw [TauCeti.Sturm.signVariationsAt_def]
  have hcount (isRoot : Bool) := count_of_variations (isRoot := isRoot) hseq
    (by simpa using hseed) hκκ hPq hq0 hlb hbh hPl hPh
  simp only [← hNeg, ← hPos, ← hfin lr lo hlo', ← hfin hr hi hhi'] at hcount
  by_cases h0 : (signVar lo - signVar hi == 0) = true
  · rw [ite_eq_left h0] at h
    cases h
    simp only [beq_iff_eq] at h0
    exact ⟨by simpa using hq0, fun _ ↦ hcount false (.inl ⟨h0, rfl⟩)⟩
  rw [ite_eq_right h0] at h
  by_cases h1' : (signVar lo - signVar hi == 1 &&
      s.checkValue (Hex.Coverings.BPoly.evalAt ((hd₀ :: tl).headD (0, 0)).1 a
        (LiteralSample.constZ ↑d)) fact.atPoint && fact.atPoint.sign == 0) = true
  · rw [ite_eq_left h1'] at h
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, List.headD_cons] at h1'
    obtain ⟨⟨hone, hat⟩, hat0⟩ := h1'
    have hvb := LiteralSample.checkValue_sound hI hθ hat
    rw [hat0, BPoly.eval_evalAt _ _ _ (by rw [toPolyℝ_constZ, eval_C]; exact_mod_cast hd.ne'),
      toPolyℝ_constZ, eval_C] at hvb
    have hPb : P.eval b = 0 := by
      have hv : sgn ((d : ℝ) ^ (hd₀.1.size - 1) * P.eval b) = 0 := by
        simpa [P, b] using hvb.symm
      have hs : SignType.sign ((d : ℝ) ^ (hd₀.1.size - 1) * P.eval b) = 0 := by
        have hv' : ((SignType.sign ((d : ℝ) ^ (hd₀.1.size - 1) * P.eval b) : SignType) : Int) = 0 :=
          hv
        have key : ∀ t : SignType, (t : Int) = 0 → t = 0 := by decide
        exact key _ hv'
      rw [sign_eq_zero_iff, mul_eq_zero] at hs
      exact hs.resolve_left (pow_pos hd _).ne'
    have hqb : q.IsRoot b := by
      rw [IsRoot, ← mul_right_inj' hκκ.ne', mul_zero, ← heval, hPb]
    exact ⟨by simpa using hq0, fun _ ↦ hcount true (.inr ⟨hone, rfl, hqb⟩)⟩
  · rw [ite_eq_right h1'] at h
    cases h

end HexCoveringsTheory
