/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Kron
public import HexCoveringsTheory.Chain
public import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section

/-!
Soundness of subresultant-chain certificates checked on integers (`Hex.Coverings.Chain.Kron`).

`check_start`: a certificate accepted by `Kron.check` establishes the same `Start` as one
accepted by the packed `Chain.check`, so `start_sound` applies to both.

* `l1`: the `ℓ¹` norm of an integer polynomial, subadditive and submultiplicative
  (`l1_add`, `l1_mul`); `norm_premWith` bounds the norm `premWith` reaches.
* `kronV`: the substitution `x_{vars[j]} ↦ X^(b₀ ⋯ b_{j-1})`, with `b` the radices, other
  variables `↦ 1`. It is injective on polynomials of degree below `bⱼ` in the `j`-th listed
  variable and free of the others (`kronV_eq_zero`, `Bd`).
* `eq_zero_of_eval`: an integer polynomial whose coefficients are below `B / 2` in absolute value
  and which vanishes at `B` is zero (balanced base-`B` digits).
* `ev_eq`: `Kron.ev` is the ring homomorphism `evalAt` (substitution, then evaluation at `2^W`)
  on the polynomial a kernel list denotes; `eq_of_evalAt` combines the two injectivity
  statements.
-/

namespace Hex.Coverings.Chain.Kron

open _root_.Polynomial

/-! # The `ℓ¹` norm -/

section Norm

variable {σ : Type}

/-- The sum of the absolute values of the coefficients. -/
noncomputable def l1 (p : MvPolynomial σ ℤ) : Nat := ∑ d ∈ p.support, (p.coeff d).natAbs

private theorem l1_eq_sum {p : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : p.support ⊆ s) :
    l1 p = ∑ d ∈ s, (p.coeff d).natAbs :=
  Finset.sum_subset h fun d _ hd => by simp [MvPolynomial.notMem_support_iff.mp hd]

/-- The `ℓ¹` norm of the monomial `c · x^d` is `|c|`. -/
theorem l1_monomial (d : σ →₀ ℕ) (c : ℤ) : l1 (MvPolynomial.monomial d c) = c.natAbs := by
  classical
  rw [l1_eq_sum (MvPolynomial.support_monomial_subset), Finset.sum_singleton,
    MvPolynomial.coeff_monomial, ite_eq_left rfl]

/-- The `ℓ¹` norm of the constant `c` is `|c|`. -/
theorem l1_C (c : ℤ) : l1 (MvPolynomial.C c : MvPolynomial σ ℤ) = c.natAbs := l1_monomial 0 c

/-- The `ℓ¹` norm is subadditive. -/
theorem l1_add (p q : MvPolynomial σ ℤ) : l1 (p + q) ≤ l1 p + l1 q := by
  classical
  rw [l1_eq_sum (s := p.support ∪ q.support) MvPolynomial.support_add,
    l1_eq_sum (s := p.support ∪ q.support) Finset.subset_union_left,
    l1_eq_sum (s := p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun d _ => by simpa using Int.natAbs_add_le (p.coeff d) (q.coeff d)

/-- Negation preserves the `ℓ¹` norm. -/
theorem l1_neg (p : MvPolynomial σ ℤ) : l1 (-p) = l1 p := by
  simp [l1, MvPolynomial.support_neg]

/-- The `ℓ¹` norm of a difference is at most the sum of the norms. -/
theorem l1_sub (p q : MvPolynomial σ ℤ) : l1 (p - q) ≤ l1 p + l1 q := by
  rw [sub_eq_add_neg, ← l1_neg q]; exact l1_add _ _

/-- The `ℓ¹` norm of a finite sum is at most the sum of the norms of its terms. -/
theorem l1_sum {ι : Type} (s : Finset ι) (F : ι → MvPolynomial σ ℤ) :
    l1 (∑ i ∈ s, F i) ≤ ∑ i ∈ s, l1 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1_add _ _).trans (Nat.add_le_add_left ih _)

/-- The `ℓ¹` norm of `(c · x^a) · q` is at most `|c|` times the `ℓ¹` norm of `q`. -/
private theorem l1_monomial_mul (a : σ →₀ ℕ) (c : ℤ) (q : MvPolynomial σ ℤ) :
    l1 (MvPolynomial.monomial a c * q) ≤ c.natAbs * l1 q := by
  conv_lhs => rw [q.as_sum, Finset.mul_sum]
  refine (l1_sum _ _).trans ?_
  rw [l1, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [MvPolynomial.monomial_mul_monomial, l1_monomial, Int.natAbs_mul]

/-- The `ℓ¹` norm is submultiplicative: expanding `p` into monomials, each contributes at most its
coefficient's absolute value times the norm of `q`. -/
theorem l1_mul (p q : MvPolynomial σ ℤ) : l1 (p * q) ≤ l1 p * l1 q := by
  conv_lhs => rw [p.as_sum, Finset.sum_mul]
  refine (l1_sum _ _).trans ?_
  rw [l1, Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => l1_monomial_mul a _ q

/-- The `ℓ¹` norm of `1` is `1`. -/
theorem l1_one : l1 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← MvPolynomial.C_1, l1_C]; rfl

/-- The `ℓ¹` norm of `pⁿ` is at most the `n`-th power of the norm of `p`. -/
theorem l1_pow (p : MvPolynomial σ ℤ) : ∀ n, l1 (p ^ n) ≤ l1 p ^ n
  | 0 => by rw [pow_zero, pow_zero, l1_one]
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact (l1_mul _ _).trans (Nat.mul_le_mul_right _ (l1_pow p n))

end Norm

/-! # Balanced digits -/

/-- **Balanced digits.** An integer polynomial whose coefficients are less than `B / 2` in
absolute value and which vanishes at `B` is zero. -/
theorem eq_zero_of_eval {B : ℤ} (q : ℤ[X]) (hc : ∀ m, 2 * (q.coeff m).natAbs < B.natAbs)
    (h : q.eval B = 0) : q = 0 := by
  have step : ∀ q : ℤ[X], (∀ m, 2 * (q.coeff m).natAbs < B.natAbs) → q.eval B = 0 →
      q.coeff 0 = 0 ∧ q.divX.eval B = 0 := by
    intro q hc h
    have e := congrArg (eval B) (X_mul_divX_add q)
    rw [h, eval_add, eval_mul, eval_X, eval_C] at e
    have ha : q.coeff 0 = -(B * q.divX.eval B) := by linarith
    have h0 := hc 0
    rw [ha, Int.natAbs_neg, Int.natAbs_mul] at h0
    have he : (q.divX.eval B).natAbs = 0 := by
      by_contra hne
      have := Nat.le_mul_of_pos_right B.natAbs (Nat.pos_of_ne_zero hne)
      omega
    have he' : q.divX.eval B = 0 := Int.natAbs_eq_zero.mp he
    exact ⟨by rw [ha, he', mul_zero, neg_zero], he'⟩
  have key : ∀ m (q : ℤ[X]), (∀ m, 2 * (q.coeff m).natAbs < B.natAbs) → q.eval B = 0 →
      q.coeff m = 0 := by
    intro m
    induction m with
    | zero => exact fun q hc h => (step q hc h).1
    | succ m ih =>
      intro q hc h
      rw [← coeff_divX]
      exact ih _ (fun m => by rw [coeff_divX]; exact hc _) (step q hc h).2
  ext m
  rw [coeff_zero]
  exact key m q hc h

/-! # The substitution -/

section Subst

variable {k : Nat}

/-- The exponent of `X` that the variable `i` maps to: `b₀ ⋯ b_{j-1}` if `i` is the `j`-th
listed variable, else `0`. -/
def pw : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | vb :: vs, i => if i = vb.1 then 1 else vb.2 * pw vs i

private theorem pw_of_not_mem : ∀ {vars : List (Nat × Nat)} {i : Nat}, i ∉ vars.map Prod.fst →
    pw vars i = 0
  | [], _, _ => rfl
  | vb :: vs, i, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [pw, ite_eq_right h.1, pw_of_not_mem h.2, Nat.mul_zero]

/-- The mixed-radix number with digits `g v` for the listed `(v, b)`. -/
def value : List (Nat × Nat) → (Nat → Nat) → Nat
  | [], _ => 0
  | vb :: vs, g => g vb.1 + vb.2 * value vs g

/-- Digits below their radices are determined by the number. -/
private theorem value_inj : ∀ {vars : List (Nat × Nat)} {g g' : Nat → Nat},
    (∀ vb ∈ vars, g vb.1 < vb.2) → (∀ vb ∈ vars, g' vb.1 < vb.2) →
    value vars g = value vars g' → ∀ vb ∈ vars, g vb.1 = g' vb.1
  | [], _, _, _, _, _ => by simp
  | vb :: vs, g, g', hg, hg', h => by
    have h1 := hg vb (by simp)
    have h2 := hg' vb (by simp)
    simp only [value] at h
    have hm := congrArg (· % vb.2) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
    have hv : value vs g = value vs g' := by
      have : vb.2 * value vs g = vb.2 * value vs g' := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hm
    · exact value_inj (fun y hy => hg y (by simp [hy])) (fun y hy => hg' y (by simp [hy])) hv x hx

/-- The exponent of `X` a monomial maps to. -/
def expoV (vars : List (Nat × Nat)) (d : Fin k → ℕ) : Nat := ∑ i, d i * pw vars i

/-- The entry of an exponent function at a natural number, `0` past the arity. -/
private def at' (d : Fin k → ℕ) (v : Nat) : Nat := if h : v < k then d ⟨v, h⟩ else 0

/-- For distinct listed variables, `expoV vars d` is the mixed-radix weighted sum of the listed
exponents in `d`, a listed index outside the arity reading as `0`. Exponents may be at or above
their radix. -/
private theorem expoV_eq : ∀ {vars : List (Nat × Nat)}, (vars.map Prod.fst).Nodup → ∀ d : Fin k → ℕ,
    expoV vars d = value vars (at' d)
  | [], _, d => by simp [expoV, pw, value]
  | vb :: vs, hn, d => by
    rw [List.map_cons, List.nodup_cons] at hn
    have ih := expoV_eq hn.2 d
    rw [value, ← ih, expoV, expoV, Finset.mul_sum]
    have hv : pw vs vb.1 = 0 := pw_of_not_mem hn.1
    have : ∀ i : Fin k, d i * pw (vb :: vs) i =
        (if i.val = vb.1 then d i else 0) + vb.2 * (d i * pw vs i) := by
      intro i
      by_cases h : i.val = vb.1
      · rw [pw, ite_eq_left h, ite_eq_left h, h, hv]; ring
      · rw [pw, ite_eq_right h, ite_eq_right h]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib]
    congr 1
    unfold at'
    split
    · next h =>
      rw [Finset.sum_eq_single ⟨vb.1, h⟩ (fun i _ hi => ite_eq_right fun e => hi (Fin.ext e))
        (by simp), ite_eq_left rfl]
    · next h =>
      exact Finset.sum_eq_zero fun i _ => ite_eq_right fun e => h (by rw [← e]; exact i.isLt)

/-- Exponent functions with each listed exponent below its radix and the others zero have
distinct `expoV`. -/
private theorem expoV_inj {vars : List (Nat × Nat)} (hn : (vars.map Prod.fst).Nodup)
    (hpos : ∀ vb ∈ vars, 0 < vb.2) {d e : Fin k → ℕ}
    (hd0 : ∀ i : Fin k, i.val ∉ vars.map Prod.fst → d i = 0)
    (he0 : ∀ i : Fin k, i.val ∉ vars.map Prod.fst → e i = 0)
    (hd : ∀ vb ∈ vars, ∀ i : Fin k, i.val = vb.1 → d i < vb.2)
    (he : ∀ vb ∈ vars, ∀ i : Fin k, i.val = vb.1 → e i < vb.2)
    (h : expoV vars d = expoV vars e) : d = e := by
  have hdig : ∀ f : Fin k → ℕ, (∀ vb ∈ vars, ∀ i : Fin k, i.val = vb.1 → f i < vb.2) →
      ∀ vb ∈ vars, at' f vb.1 < vb.2 := by
    intro f hf vb hvb
    unfold at'
    split
    · next h' => exact hf vb hvb ⟨vb.1, h'⟩ rfl
    · exact hpos vb hvb
  rw [expoV_eq hn, expoV_eq hn] at h
  have hv := value_inj (hdig d hd) (hdig e he) h
  funext i
  by_cases hi : i.val ∈ vars.map Prod.fst
  · obtain ⟨vb, hvb, hvi⟩ := List.mem_map.mp hi
    have := hv vb hvb
    rw [hvi] at this
    simpa [at', i.isLt] using this
  · rw [hd0 i hi, he0 i hi]

/-- The substitution `x_v ↦ X^(pw v)`, every unlisted variable `↦ 1`. -/
noncomputable def kronV (vars : List (Nat × Nat)) : MvPolynomial (Fin k) ℤ →+* ℤ[X] :=
  MvPolynomial.eval₂Hom C fun i : Fin k => X ^ pw vars i.val

/-- `kronV vars` sends the monomial `a · x^d` to `a · X^(expoV vars d)`, where
`expoV vars d = ∑ᵢ dᵢ · pw vars i`. -/
theorem kronV_monomial (vars : List (Nat × Nat)) (d : Fin k →₀ ℕ) (a : ℤ) :
    kronV vars (MvPolynomial.monomial d a) = C a * X ^ expoV vars d := by
  rw [kronV, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, expoV]
  simp only [Nat.mul_comm]

private theorem kronV_sum (vars : List (Nat × Nat)) (p : MvPolynomial (Fin k) ℤ) :
    kronV vars p = ∑ d ∈ p.support, C (p.coeff d) * X ^ expoV vars d := by
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [kronV_monomial]

/-- Each coefficient of `kronV vars p` is at most the `ℓ¹` norm of `p` in absolute value: the
coefficient of `X^m` is the sum of the coefficients of the monomials sent to `X^m`. -/
theorem natAbs_coeff_kronV (vars : List (Nat × Nat)) (p : MvPolynomial (Fin k) ℤ) (m : Nat) :
    ((kronV vars p).coeff m).natAbs ≤ l1 p := by
  rw [kronV_sum, finsetSum_coeff]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [coeff_C_mul_X_pow]
  split <;> simp

/-- **Injectivity of the substitution.** For distinct listed variables with positive radices, a
polynomial free of the unlisted variables and of degree below `bⱼ` in the `j`-th listed variable
is zero if `kronV` sends it to zero: its monomials go to distinct powers of `X`. -/
theorem kronV_eq_zero {vars : List (Nat × Nat)} (hn : (vars.map Prod.fst).Nodup)
    (hpos : ∀ vb ∈ vars, 0 < vb.2)
    {p : MvPolynomial (Fin k) ℤ}
    (h0 : ∀ i : Fin k, i.val ∉ vars.map Prod.fst → p.degreeOf i = 0)
    (hd : ∀ vb ∈ vars, ∀ i : Fin k, i.val = vb.1 → p.degreeOf i < vb.2)
    (h : kronV vars p = 0) : p = 0 := by
  by_contra hne
  obtain ⟨d, hd'⟩ := MvPolynomial.ne_zero_iff.mp hne
  have hle : ∀ e ∈ p.support, ∀ i, e i ≤ p.degreeOf i := fun e he i =>
    MvPolynomial.monomial_le_degreeOf i he
  have hz : ∀ e ∈ p.support, ∀ i : Fin k, i.val ∉ vars.map Prod.fst → e i = 0 :=
    fun e he i hi => by have := hle e he i; rw [h0 i hi] at this; omega
  have hb : ∀ e ∈ p.support, ∀ vb ∈ vars, ∀ i : Fin k, i.val = vb.1 → e i < vb.2 :=
    fun e he vb hvb i hi => lt_of_le_of_lt (hle e he i) (hd vb hvb i hi)
  have hdm : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hd'
  have hc := congrArg (fun q : ℤ[X] => q.coeff (expoV vars d)) h
  simp only [kronV_sum, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single d (fun e he hne' => by
      rw [ite_eq_right_iff]; intro heq
      exact absurd (DFunLike.coe_injective (expoV_inj hn hpos (hz d hdm) (hz e he) (hb d hdm)
        (hb e he) heq)) hne'.symm)
    (fun hnot => absurd hdm hnot), ite_eq_left rfl] at hc
  exact hd' hc

end Subst

/-! # Norms through `premWith` -/

section Generic

variable {α : Type} (ν : α → Nat)

/-- The sum of `ν` over a list. -/
def S (l : List α) : Nat := (l.map ν).sum

private theorem le_S {l : List α} {x : α} (hx : x ∈ l) : ν x ≤ S ν l :=
  List.le_sum_of_mem (List.mem_map_of_mem hx)

private theorem S_append (a b : List α) : S ν (a ++ b) = S ν a + S ν b := by simp [S]

private theorem S_dropLast (l : List α) : S ν l.dropLast ≤ S ν l := by
  rcases List.eq_nil_or_concat l with rfl | ⟨L, b, rfl⟩
  · simp
  · rw [List.concat_eq_append, List.dropLast_concat, S_append]; omega

private theorem S_addWith {add : α → α → α} (h : ∀ x y, ν (add x y) ≤ ν x + ν y) :
    ∀ a b : List α, S ν (addWith add a b) ≤ S ν a + S ν b
  | [], b => by simp [addWith, S]
  | _ :: _, [] => by simp [addWith, S]
  | x :: xs, y :: ys => by
    have := S_addWith h xs ys
    have := h x y
    simp only [addWith, S, List.map_cons, List.sum_cons] at *
    omega

private theorem S_map_mul {mul : α → α → α} (h : ∀ x y, ν (mul x y) ≤ ν x * ν y) (c : α) :
    ∀ l : List α, S ν (l.map (mul c)) ≤ ν c * S ν l
  | [] => by simp [S]
  | x :: xs => by
    have := S_map_mul h c xs
    have := h c x
    simp only [S, List.map_cons, List.sum_cons, Nat.mul_add] at *
    omega

private theorem S_replicate_append {z : α} (hz : ν z = 0) (n : Nat) (b : List α) :
    S ν (List.replicate n z ++ b) = S ν b := by
  simp [S, hz]

private theorem le_S_getLastD {z : α} (hz : ν z = 0) (a : List α) : ν (a.getLastD z) ≤ S ν a := by
  rw [List.getLastD_eq_getLast?]
  cases hl : a.getLast? with
  | none => simp [hz]
  | some t => exact le_S ν (List.mem_of_getLast? hl)

/-- **Norms through `premWith`.** For a subadditive, submultiplicative `ν` with `ν zero = 0`,
`r` rounds by `b` multiply the total of `a` by at most `(ν lb + total of b)^r`. -/
theorem norm_premWith {z : α} {add mul : α → α → α} {neg : α → α} (h0 : ν z = 0)
    (hadd : ∀ x y, ν (add x y) ≤ ν x + ν y) (hmul : ∀ x y, ν (mul x y) ≤ ν x * ν y)
    (hneg : ∀ x, ν (neg x) = ν x) (b : List α) (lb : α) :
    ∀ (r : Nat) (a : List α), S ν (premWith z add mul neg b lb r a) ≤ S ν a * (ν lb + S ν b) ^ r
  | 0, a => by simp [premWith]
  | r + 1, a => by
    simp only [premWith]
    refine (norm_premWith h0 hadd hmul hneg b lb r _).trans ?_
    rw [pow_succ', ← Nat.mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    refine (S_dropLast ν _).trans ((S_addWith ν hadd _ _).trans ?_)
    have h1 := S_map_mul ν hmul lb a
    have h2 := S_map_mul ν hmul (neg (a.getLastD z))
      (List.replicate (a.length - b.length) z ++ b)
    rw [S_replicate_append ν h0, hneg] at h2
    have h3 := Nat.mul_le_mul_right (S ν b) (le_S_getLastD ν h0 a)
    rw [Nat.mul_add, Nat.mul_comm (S ν a) (ν lb)]
    omega

end Generic

/-! # The point -/

section Point

variable {k : Nat}

/-- The ring equivalence with Mathlib's multivariate polynomials. -/
noncomputable abbrev toMv : RealFormula.Poly k ≃+* MvPolynomial (Fin k) ℤ :=
  HexMvPolyTheory.equiv (n := k) (R := ℤ) (cmp := Mono.lex)

/-- The value at the point: the substitution `kronV`, then evaluation at `2^W`. -/
noncomputable def evalAt (pt : Point) : RealFormula.Poly k →+* ℤ :=
  (Polynomial.evalRingHom ((2 : ℤ) ^ pt.W)).comp ((kronV pt.vars).comp toMv.toRingHom)

/-- The `ℓ¹` norm on `RealFormula.Poly k`. -/
noncomputable def norm (x : RealFormula.Poly k) : Nat := l1 (toMv x)

/-- Degree zero in the unlisted variables, and at most `n` in the variable `v`. -/
def Bd (vars : List Nat) (v n : Nat) (x : RealFormula.Poly k) : Prop :=
  (∀ i : Fin k, i.val ∉ vars → (toMv x).degreeOf i = 0) ∧
    ∀ i : Fin k, i.val = v → (toMv x).degreeOf i ≤ n

private theorem bd_zero (vars : List Nat) (v n : Nat) : Bd vars v n (0 : RealFormula.Poly k) := by
  constructor <;> intro i _ <;> simp

private theorem bd_add {vars : List Nat} {v n : Nat} {x y : RealFormula.Poly k} (hx : Bd vars v n x)
    (hy : Bd vars v n y) : Bd vars v n (x + y) := by
  constructor
  · intro i hi
    have := (MvPolynomial.degreeOf_add_le i (toMv x) (toMv y)).trans
      (max_le (hx.1 i hi).le (hy.1 i hi).le)
    rw [map_add]; omega
  · intro i hi
    rw [map_add]
    exact (MvPolynomial.degreeOf_add_le i _ _).trans (max_le (hx.2 i hi) (hy.2 i hi))

private theorem bd_mul {vars : List Nat} {v m n : Nat} {x y : RealFormula.Poly k}
    (hx : Bd vars v m x)
    (hy : Bd vars v n y) : Bd vars v (m + n) (x * y) := by
  constructor
  · intro i hi
    have := (MvPolynomial.degreeOf_mul_le i (toMv x) (toMv y))
    rw [hx.1 i hi, hy.1 i hi] at this
    rw [map_mul]; omega
  · intro i hi
    rw [map_mul]
    exact (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add (hx.2 i hi) (hy.2 i hi))

private theorem bd_neg {vars : List Nat} {v n : Nat} {x : RealFormula.Poly k} (hx : Bd vars v n x) :
    Bd vars v n (-x) := by
  constructor <;> intro i hi <;> rw [map_neg, MvPolynomial.degreeOf_neg]
  · exact hx.1 i hi
  · exact hx.2 i hi

private theorem bd_mono {vars : List Nat} {v m n : Nat} {x : RealFormula.Poly k} (h : m ≤ n)
    (hx : Bd vars v m x) : Bd vars v n x := ⟨hx.1, fun i hi => (hx.2 i hi).trans h⟩

private theorem bd_C (vars : List Nat) (v n : Nat) (c : ℤ) {x : RealFormula.Poly k}
    (hx : toMv x = MvPolynomial.C c) : Bd vars v n x := by
  constructor <;> intro i _ <;> rw [hx, MvPolynomial.degreeOf_C]
  exact Nat.zero_le _

private theorem bd_one (vars : List Nat) (v n : Nat) : Bd vars v n (1 : RealFormula.Poly k) :=
  bd_C vars v n 1 (by rw [map_one, MvPolynomial.C_1])

private theorem bd_pow {vars : List Nat} {v n : Nat} {x : RealFormula.Poly k} (hx : Bd vars v n x) :
    ∀ m, Bd vars v (m * n) (x ^ m)
  | 0 => by rw [pow_zero]; exact bd_one vars v _
  | m + 1 => by
    rw [pow_succ, Nat.succ_mul]; exact bd_mul (bd_pow hx m) hx

private theorem norm_add (x y : RealFormula.Poly k) : norm (x + y) ≤ norm x + norm y := by
  rw [norm, map_add]; exact l1_add _ _

private theorem norm_mul (x y : RealFormula.Poly k) : norm (x * y) ≤ norm x * norm y := by
  rw [norm, map_mul]; exact l1_mul _ _

private theorem norm_neg (x : RealFormula.Poly k) : norm (-x) = norm x := by
  rw [norm, map_neg, l1_neg]; rfl

private theorem norm_zero : norm (0 : RealFormula.Poly k) = 0 := by
  simp [norm, l1]

private theorem norm_pow (x : RealFormula.Poly k) (m : Nat) : norm (x ^ m) ≤ norm x ^ m := by
  rw [norm, map_pow]; exact l1_pow _ _

private theorem toMv_negOnePow (n : Nat) :
    toMv (DensePoly.negOnePow (R := RealFormula.Poly k) n) = MvPolynomial.C ((-1) ^ n) := by
  rw [DensePoly.negOnePow_eq_sign]
  unfold SubresultantMinor.sign
  split
  · next h => rw [(Nat.even_iff.mpr h).neg_one_pow, map_one, MvPolynomial.C_1]
  · next h =>
    rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow]
    change toMv (0 - 1) = _
    rw [map_sub, map_zero, map_one, zero_sub, map_neg, MvPolynomial.C_1]

private theorem norm_negOnePow (n : Nat) :
    norm (DensePoly.negOnePow (R := RealFormula.Poly k) n) = 1 := by
  rw [norm, toMv_negOnePow, l1_C, Int.natAbs_pow]; simp

/-- **Injectivity at the point.** Two polynomials free of the unlisted variables, of degree
below its radix in each listed variable, and with norms summing below `2^(W-1)` agree if their
values do. -/
theorem eq_of_evalAt {pt : Point} (hn : pt.listed.Nodup) {d : Nat → Nat}
    (hd : ∀ vb ∈ pt.vars, d vb.1 < vb.2)
    {x y : RealFormula.Poly k} (hx : ∀ v, Bd pt.listed v (d v) x)
    (hy : ∀ v, Bd pt.listed v (d v) y)
    (hl : 2 * (norm x + norm y) < 2 ^ pt.W) (h : evalAt pt x = evalAt pt y) : x = y := by
  apply toMv.injective
  rw [← sub_eq_zero]
  have hp0 : ∀ i : Fin k, i.val ∉ pt.listed → (toMv x - toMv y).degreeOf i = 0 := fun i hi => by
    have := (MvPolynomial.degreeOf_sub_le i (toMv x) (toMv y))
    rw [(hx 0).1 i hi, (hy 0).1 i hi] at this; omega
  have hpd : ∀ vb ∈ pt.vars, ∀ i : Fin k, i.val = vb.1 → (toMv x - toMv y).degreeOf i < vb.2 :=
    fun vb hvb i hi => lt_of_le_of_lt ((MvPolynomial.degreeOf_sub_le i _ _).trans
      (max_le ((hx vb.1).2 i hi) ((hy vb.1).2 i hi))) (hd vb hvb)
  refine kronV_eq_zero hn (fun vb hvb => by have := hd vb hvb; omega) hp0 hpd (eq_zero_of_eval (B := (2 : ℤ) ^ pt.W) _ (fun m => ?_) ?_)
  · have h1 := natAbs_coeff_kronV pt.vars (toMv x - toMv y) m
    have h2 := l1_sub (toMv x) (toMv y)
    rw [Int.natAbs_pow]
    change _ < (2 : Nat) ^ pt.W
    simp only [norm] at hl
    omega
  · rw [map_sub, eval_sub, sub_eq_zero]; exact h

/-- `place` is the mixed-radix number with the listed entries as digits. -/
private theorem place_eq (e : List Nat) :
    ∀ vars : List (Nat × Nat), place vars e = value vars (e.getD · 0)
  | [] => rfl
  | vb :: vs => by rw [place, place_eq e vs, value]

/-- For distinct listed variables and `e.length = k`, evaluation at `pt` sends the monomial with
exponent list `e` and coefficient `a` to `a · (2^pt.W)^(place pt.vars e)`. -/
private theorem evalAt_monomial {pt : Point} (hn : pt.listed.Nodup) {e : List Nat}
    (he : e.length = k)
    (a : ℤ) : evalAt pt (MvPoly.monomial (MvPoly.Kernel.mono k e) a : RealFormula.Poly k) =
      a * ((2 : ℤ) ^ pt.W) ^ place pt.vars e := by
  change ((kronV pt.vars) (toMv (MvPoly.monomial (MvPoly.Kernel.mono k e) a))).eval _ = _
  rw [toMv, HexMvPolyTheory.equiv_apply, HexMvPolyTheory.toMvPolynomial_monomial, kronV_monomial,
    eval_mul, eval_C, eval_pow, eval_X]
  congr 2
  rw [expoV_eq hn, place_eq]
  congr 1
  funext v
  unfold at'
  split
  · next h =>
    rw [HexMvPolyTheory.monoEquiv_apply, MvPoly.Kernel.get_mono]
  · next h =>
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-- `shiftI v s` is `v · 2^s`, for negative `v` as well as nonnegative. -/
theorem shiftI_eq (v : Int) (s : Nat) : shiftI v s = v * 2 ^ s := by
  have h1 : (1 : Nat) ≤ 2 ^ s := Nat.one_le_two_pow
  cases v with
  | ofNat n => simp [shiftI, Nat.shiftLeft_eq]
  | negSucc n =>
    show Int.negSucc (Nat.shiftLeft (n + 1) s - 1) = _
    rw [show Nat.shiftLeft (n + 1) s = (n + 1) * 2 ^ s from Nat.shiftLeft_eq (n + 1) s,
      Int.negSucc_eq, Int.negSucc_eq]
    have h2 : 1 ≤ (n + 1) * 2 ^ s := Nat.one_le_iff_ne_zero.mpr (by positivity)
    push_cast [Nat.cast_sub h2]
    ring

/-- The value of a list of `(place, coefficient)` pairs. -/
private def val (W : Nat) (l : List (Nat × Int)) : Int :=
  (l.map fun t => t.2 * ((2 : ℤ) ^ W) ^ t.1).sum

/-- Replacing adjacent pairs by one pair at their smaller place preserves the sum
`∑ (p, a), a · 2^(W·p)`. -/
private theorem mergeRound_val (W : Nat) : ∀ l, val W (mergeRound W l) = val W l
  | (p, a) :: (q, b) :: r => by
    have ih := mergeRound_val W r
    simp only [mergeRound, val, List.map_cons, List.sum_cons, iadd, shiftI_eq] at ih ⊢
    rw [ih]
    have hp : ((2 : ℤ) ^ W) ^ p = 2 ^ (W * (p - min p q)) * ((2 : ℤ) ^ W) ^ min p q := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1
      have := Nat.mul_sub W p (min p q)
      have : min p q ≤ p := Nat.min_le_left p q
      rw [Nat.mul_sub]; have := Nat.mul_le_mul_left W this; omega
    have hq : ((2 : ℤ) ^ W) ^ q = 2 ^ (W * (q - min p q)) * ((2 : ℤ) ^ W) ^ min p q := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1
      have : min p q ≤ q := Nat.min_le_right p q
      rw [Nat.mul_sub]; have := Nat.mul_le_mul_left W this; omega
    rw [hp, hq]; ring
  | [] => rfl
  | [_] => rfl

/-- Any number of rounds of `mergeAll` preserves the sum `∑ (p, a), a · 2^(W·p)`, also when the
fuel runs out with several pairs left. -/
private theorem mergeAll_val (W : Nat) : ∀ n l, val W (mergeAll W n l) = val W l
  | 0, _ => rfl
  | n + 1, l => by
    unfold mergeAll
    split
    · rfl
    · rw [mergeAll_val W n, mergeRound_val]

/-- Starting from `a`, the fold returns `a + ∑ (p, v), v · 2^(W·p)`, the sum taken over `l`. -/
private theorem foldl_shift (W : Nat) (l : List (Nat × Int)) :
    ∀ a, l.foldl (fun a t => Int.add a (shiftI t.2 (W * t.1))) a = a + val W l := by
  induction l with
  | nil => intro a; simp [val]
  | cons x xs ih =>
    intro a
    rw [List.foldl_cons, ih, iadd, shiftI_eq]
    simp only [val, List.map_cons, List.sum_cons, pow_mul]; ring

/-- For distinct listed variables and exponent lists of length `k`, the sum of `a · 2^(pt.W·p)`
over the pairs `(p, a)` of `places pt c` is the evaluation at `pt` of the polynomial `c` denotes. -/
private theorem val_places {pt : Point} (hn : pt.listed.Nodup) {c : KPoly}
    (hc : ∀ t ∈ c, t.1.length = k) :
    val pt.W (places pt c) = evalAt pt (MvPoly.Kernel.denote c : RealFormula.Poly k) := by
  induction c with
  | nil => simp [places, val, MvPoly.Kernel.denote]
  | cons t ts ih =>
    have ih' := ih fun u hu => hc u (by simp [hu])
    simp only [places, val, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih', denote_cons, map_add, evalAt_monomial hn (hc t (by simp))]

/-- `ev` is the value at the point of the polynomial a kernel list denotes. -/
theorem ev_eq {pt : Point} (hn : pt.listed.Nodup) {c : KPoly} (hc : ∀ t ∈ c, t.1.length = k) :
    ev pt c = evalAt pt (MvPoly.Kernel.denote c : RealFormula.Poly k) := by
  rw [ev, foldl_shift, zero_add, mergeAll_val, val_places hn hc]

/-- The `ℓ¹` norm of the polynomial `c` denotes is at most `nrm c`, the sum of the absolute values
of the coefficients of the terms of `c` before like terms are collected. -/
theorem norm_denote (c : KPoly) : norm (MvPoly.Kernel.denote c : RealFormula.Poly k) ≤ nrm c := by
  induction c with
  | nil => simp [MvPoly.Kernel.denote, nrm, norm, l1]
  | cons t ts ih =>
    rw [denote_cons, nrm]
    refine (norm_add _ _).trans (Nat.add_le_add ?_ ih)
    rw [norm, toMv, HexMvPolyTheory.equiv_apply, HexMvPolyTheory.toMvPolynomial_monomial,
      l1_monomial]

/-- An accepted `fits k vars c` means `c` is canonical in `k` variables and every exponent entry at
a variable outside `vars` is zero. -/
theorem fits_spec {vars : List Nat} {c : KPoly} (h : fits k vars c = true) :
    MvPoly.Kernel.Canonical k c ∧ ∀ t ∈ c, ∀ i < k, i ∉ vars → t.1.getD i 0 = 0 := by
  simp only [fits, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    List.contains_iff_mem, beq_iff_eq] at h
  refine ⟨MvPoly.Kernel.isCanonical_iff.mp h.1, fun t ht i hi hv => ?_⟩
  rcases h.2 t ht i hi with h' | h'
  · exact absurd h' hv
  · exact h'

/-- If every term of `c` has exponent zero at each variable outside `vars`, the polynomial `c`
denotes does not involve those variables, and its degree in `v` is at most `deg v c`, the
largest exponent at position `v` among the terms, a missing entry read as zero. -/
private theorem bd_denote {vars : List Nat} {c : KPoly}
    (hc : ∀ t ∈ c, ∀ i < k, i ∉ vars → t.1.getD i 0 = 0) (v : Nat) :
    Bd vars v (deg v c) (MvPoly.Kernel.denote c : RealFormula.Poly k) := by
  induction c with
  | nil => exact bd_zero _ _ _
  | cons t ts ih =>
    rw [denote_cons, deg]
    refine bd_add ?_ (bd_mono (le_max_right _ _) (ih fun u hu => hc u (by simp [hu])))
    have hmono : ∀ i : Fin k, (toMv (MvPoly.monomial (MvPoly.Kernel.mono k t.1) t.2 :
        RealFormula.Poly k)).degreeOf i ≤ t.1.getD i.val 0 := by
      intro i
      rw [toMv, HexMvPolyTheory.equiv_apply, HexMvPolyTheory.toMvPolynomial_monomial,
        MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun m hm => ?_
      rw [Finset.mem_coe.mp (MvPolynomial.support_monomial_subset hm) |> Finset.mem_singleton.mp,
        HexMvPolyTheory.monoEquiv_apply, MvPoly.Kernel.get_mono]
    constructor
    · intro i hi
      have := hmono i
      rw [hc t (by simp) i.val i.isLt hi] at this
      omega
    · intro i hi
      exact (hmono i).trans (by rw [hi]; exact le_max_left _ _)

end Point

/-! # The checker -/

section Run

variable {k : Nat}

/-- If `zeroI a` accepts, every entry of `a` is zero, and so is the default `0` past its end. -/
theorem zeroI_getD : ∀ {a : List Int}, zeroI a = true → ∀ n, a.getD n 0 = 0
  | [], _, n => by simp
  | x :: xs, h, n => by
    simp only [zeroI, Bool.and_eq_true, decide_eq_true_eq] at h
    cases n with
    | zero => simpa using h.1
    | succ n => simpa using zeroI_getD h.2 n

/-- The integer list test `eqI` is sound up to trailing zeros: if `eqI a b` accepts, `a` and `b`
agree at every index, a missing entry reading as `0`. -/
theorem eqI_getD : ∀ {a b : List Int}, eqI a b = true → ∀ n, a.getD n 0 = b.getD n 0
  | [], b, h, n => by rw [zeroI_getD h n]; simp
  | x :: xs, [], h, n => by
    simp only [eqI, Bool.and_eq_true, decide_eq_true_eq] at h
    cases n with
    | zero => simpa using h.1
    | succ n => simpa using zeroI_getD h.2 n
  | x :: xs, y :: ys, h, n => by
    simp only [eqI, Bool.and_eq_true, decide_eq_true_eq] at h
    cases n with
    | zero => simpa using h.1
    | succ n => simpa using eqI_getD h.2 n

/-- `powI c n` is the integer power `cⁿ`. -/
theorem powI_eq (c : Int) (n : Nat) : powI c n = c ^ n := by
  cases c with
  | ofNat m =>
    show ((m ^ n : Nat) : Int) = (m : Int) ^ n
    rw [Int.natCast_pow]
  | negSucc m =>
    show _ = (-((m + 1 : Nat) : Int)) ^ n
    simp only [powI]
    split
    · next h =>
      have he : Even n := Nat.even_iff.mpr (Nat.eq_of_beq_eq_true h)
      rw [he.neg_pow]
      show ((Nat.pow (m + 1) n : Nat) : Int) = _
      rw [Nat.pow_eq, Int.natCast_pow]
    · next h =>
      have ho : Odd n := Nat.odd_iff.mpr (by
        have := Nat.mod_two_eq_zero_or_one n
        have : n % 2 ≠ 0 := fun h' ↦ h (by rw [h']; rfl)
        omega)
      rw [ho.neg_pow]
      show -((Nat.pow (m + 1) n : Nat) : Int) = _
      rw [Nat.pow_eq, Int.natCast_pow]

/-- An accepted `inBox pt d` puts the degree bound `d v` of each listed variable below its radix. -/
theorem inBox_spec {pt : Point} {d : Nat → Nat} (h : inBox pt d = true) :
    ∀ vb ∈ pt.vars, d vb.1 < vb.2 := by
  simpa [inBox] using h

/-- If `inNorm pt n` accepts, then `2n < 2^pt.W`. When `n` bounds the sum of two `ℓ¹` norms, this
is the strict inequality `eq_of_evalAt` uses to infer equality from equal evaluations. -/
theorem inNorm_spec {pt : Point} {n : Nat} (h : inNorm pt n = true) : 2 * n < 2 ^ pt.W := by
  simp only [inNorm, Nat.blt_eq] at h
  exact lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) h)

/-- An accepted point lists each variable at most once. -/
theorem ok_nodup {pt : Point} (h : pt.ok = true) : pt.listed.Nodup := by
  simp only [Point.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem deg_le_degL (v : Nat) {L : List KPoly} {x : KPoly} (hx : x ∈ L) :
    deg v x ≤ degL v L := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    rw [degL]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

private theorem nrm_le_nrmL {L : List KPoly} {x : KPoly} (hx : x ∈ L) : nrm x ≤ nrmL L := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    rw [nrmL]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih hx; omega

/-- The sum of the `ℓ¹` norms of the polynomials the entries of `L` denote is at most `nrmL L`, the
sum of the absolute values of all term coefficients stored in `L`. -/
private theorem S_dl (L : List KPoly) : S norm (dl (k := k) L) ≤ nrmL L := by
  induction L with
  | nil => simp [S, dl, nrmL]
  | cons y ys ih =>
    have := norm_denote (k := k) y
    simp only [S, dl, List.map_cons, List.sum_cons, nrmL] at *
    omega

/-- If the checker's test `fits k vars c` accepts the term list `c`, its denotation is free of the
variables outside `vars` and has degree at most `deg v c` in the variable `v` (`Bd`). -/
private theorem bd_of_fits {vars : List Nat} {c : KPoly} (h : fits k vars c = true) (v : Nat) :
    Bd vars v (deg v c) (MvPoly.Kernel.denote c : RealFormula.Poly k) :=
  bd_denote (fits_spec h).2 v

/-- If `fits k vars` accepts every term list of `L`, each denoted coefficient in `dl L` is free
of the variables outside `vars` and has degree at most `degL v L` in the variable `v` (`Bd`). -/
private theorem bd_dl {vars : List Nat} {L : List KPoly} (hL : ∀ x ∈ L, fits k vars x = true)
    (v : Nat) :
    ∀ y ∈ dl (k := k) L, Bd vars v (degL v L) y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact bd_mono (deg_le_degL v hx) (bd_of_fits (hL x hx) v)

/-- If the point lists distinct variables and `fits` accepts every entry of `L`, then `ev pt` gives,
entry by entry, the evaluations at `pt` of the polynomials the entries denote. -/
private theorem ev_map {pt : Point} (hn : pt.listed.Nodup) {L : List KPoly}
    (hL : ∀ x ∈ L, fits k pt.listed x = true) :
    L.map (ev pt) = (dl (k := k) L).map (evalAt pt) := by
  simp only [dl, List.map_map]
  exact List.map_congr_left fun x hx => ev_eq hn (fits_spec (hL x hx)).1.1

private theorem getLastD_ev (pt : Point) (L : List KPoly) :
    (L.map (ev pt)).getLastD 0 = ev pt (L.getLastD []) := getLastD_map (ev pt) L []

private theorem getD_mem_or {α : Type} (l : List α) (n : Nat) (d : α) :
    l.getD n d ∈ l ∨ l.getD n d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases hn : l[n]? with
  | none => exact Or.inr rfl
  | some x => exact Or.inl (List.mem_of_getElem? hn)

/-- The constant polynomial `(-1)^n` evaluates to `sgnI n`, that is `1` for even `n` and `-1` for
odd `n`, at every point. -/
private theorem evalAt_negOnePow (pt : Point) (n : Nat) :
    evalAt pt (DensePoly.negOnePow (R := RealFormula.Poly k) n) = sgnI n := by
  change ((kronV pt.vars) (toMv _)).eval _ = _
  rw [toMv_negOnePow, kronV, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, eval_C, sgnI]
  split
  · next h => rw [(Nat.even_iff.mpr (by simpa using h)).neg_one_pow]
  · next h => rw [(Nat.odd_iff.mpr (by simp at h; omega)).neg_one_pow]

private theorem norm_negOnePow_le (n : Nat) :
    norm (DensePoly.negOnePow (R := RealFormula.Poly k) n) ≤ 1 := (norm_negOnePow n).le

private theorem bd_negOnePow (vars : List Nat) (v n : Nat) :
    Bd vars v 0 (DensePoly.negOnePow (R := RealFormula.Poly k) n) :=
  bd_C vars v 0 _ (toMv_negOnePow n)

/-- **One step.** If the values at the point of `prem(Lp, Lc)` and `D · next` agree, and their
degrees and norms are in range, their coefficients agree. -/
private theorem coeffs_of_eqI {pt : Point} (hn : pt.listed.Nodup) {Lp Lc next : List KPoly}
    {D : RealFormula.Poly k} {Dz : Int} {dD : Nat → Nat} {nD : Nat}
    (hp : ∀ x ∈ Lp, fits k pt.listed x = true) (hc : ∀ x ∈ Lc, fits k pt.listed x = true)
    (hnx : ∀ x ∈ next, fits k pt.listed x = true) (hctop : (Lc.getLastD []).isEmpty = false)
    (hDz : evalAt pt D = Dz) (hDb : ∀ v, Bd pt.listed v (dD v) D) (hDn : norm D ≤ nD)
    (hd : ∀ vb ∈ pt.vars, max (degL vb.1 Lp + (Lp.length - Lc.length + 1) * degL vb.1 Lc)
      (dD vb.1 + degL vb.1 next) < vb.2)
    (hN : 2 * (nrmL Lp * (nrm (Lc.getLastD []) + nrmL Lc) ^ (Lp.length - Lc.length + 1) +
      nD * nrmL next) < 2 ^ pt.W)
    (heq : eqI (premZ (Lp.map (ev pt)) (Lc.map (ev pt))) ((next.map (ev pt)).map (Int.mul Dz)) =
      true) :
    ∀ n, (premR (dl Lc) ((dl Lc).getLastD 0) (Lp.length - Lc.length + 1) (dl Lp)).getD n 0 =
      ((dl next).map (D * ·)).getD n 0 := by
  intro n
  set r := Lp.length - Lc.length + 1 with hr
  set lc : RealFormula.Poly k := (dl Lc).getLastD 0 with hlc
  set PS := premR (dl Lc) lc r (dl Lp) with hPS
  have hcm := mem_getLastD hctop
  have hlcm : lc ∈ dl (k := k) Lc := by rw [hlc, getLastD_dl]; exact List.mem_map_of_mem hcm
  have hlast : ((dl (k := k) Lc).map (evalAt pt)).getLastD 0 = evalAt pt lc := by
    have := getLastD_map (evalAt pt) (dl (k := k) Lc) 0
    rwa [map_zero] at this
  have hPZ : premZ (Lp.map (ev pt)) (Lc.map (ev pt)) = PS.map (evalAt pt) := by
    rw [hPS, map_premWith (evalAt pt) (z' := 0) (add' := Int.add) (mul' := Int.mul)
      (neg' := Int.neg) (map_zero _) (fun x y => map_add _ x y) (fun x y => map_mul _ x y)
      (fun x => map_neg _ x), ev_map hn hp, ev_map hn hc, premZ, hlast]
    simp [dl, hr]
  have hR : (next.map (ev pt)).map (Int.mul Dz) = ((dl next).map (D * ·)).map (evalAt pt) := by
    rw [ev_map hn hnx, List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => by simp [map_mul, hDz]
  have e := eqI_getD heq n
  rw [hPZ, hR] at e
  have e' : evalAt pt (PS.getD n 0) = evalAt pt (((dl next).map (D * ·)).getD n 0) := by
    rw [← getD_map' (evalAt pt) PS n 0, ← getD_map' (evalAt pt) _ n 0, map_zero]; exact e
  have hBPS : ∀ v, ∀ x ∈ PS, Bd pt.listed v (degL v Lp + r * degL v Lc) x := fun v =>
    bound_premWith (fun m => Bd (k := k) pt.listed v m) (bd_zero pt.listed v)
      (fun _ _ _ => bd_add) (fun _ _ _ _ => bd_mul) (fun _ _ => bd_neg) (dl Lc) lc (degL v Lc)
      (bd_dl hc v) (bd_dl hc v lc hlcm) r (dl Lp) (degL v Lp) (bd_dl hp v)
  have hNPS : S norm PS ≤ nrmL Lp * (nrm (Lc.getLastD []) + nrmL Lc) ^ r := by
    refine (norm_premWith norm norm_zero norm_add norm_mul norm_neg (dl Lc) lc r (dl Lp)).trans ?_
    have h1 : norm lc ≤ nrm (Lc.getLastD []) := by rw [hlc, getLastD_dl]; exact norm_denote _
    exact Nat.mul_le_mul (S_dl Lp) (Nat.pow_le_pow_left (Nat.add_le_add h1 (S_dl Lc)) r)
  refine eq_of_evalAt (d := fun v => max (degL v Lp + r * degL v Lc) (dD v + degL v next)) hn
    hd (fun v => ?_) (fun v => ?_) ?_ e'
  · rcases getD_mem_or PS n 0 with h | h
    · exact bd_mono (le_max_left _ _) (hBPS v _ h)
    · rw [h]; exact bd_zero _ _ _
  · rcases getD_mem_or ((dl next).map (D * ·)) n 0 with h | h
    · obtain ⟨y, hy, hy'⟩ := List.mem_map.mp h
      rw [← hy']
      exact bd_mono (le_max_right _ _) (bd_mul (hDb v) (bd_dl hnx v y hy))
    · rw [h]; exact bd_zero _ _ _
  · have h1 : norm (PS.getD n 0) ≤ nrmL Lp * (nrm (Lc.getLastD []) + nrmL Lc) ^ r := by
      rcases getD_mem_or PS n 0 with h | h
      · exact (le_S norm h).trans hNPS
      · rw [h, norm_zero]; exact Nat.zero_le _
    have h2 : norm (((dl next).map (D * ·)).getD n 0) ≤ nD * nrmL next := by
      rcases getD_mem_or ((dl next).map (D * ·)) n 0 with h | h
      · obtain ⟨y, hy, hy'⟩ := List.mem_map.mp h
        rw [← hy']
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact (norm_mul _ _).trans (Nat.mul_le_mul hDn ((norm_denote x).trans (nrm_le_nrmL hx)))
      · rw [h, norm_zero]; exact Nat.zero_le _
    omega

/-- **The scale identity.** Let the listed variables of `pt` be distinct and let `h`, `hv` and
`lc` be canonical term lists in which only listed variables occur. Suppose that in each listed
variable `v` the degree `max (deg h + (δ - 1) · deg hv) (δ · deg lc)` is below the radix of `v`
(`inBox`), and that twice the norm bound `nrm h · nrm hv ^ (δ - 1) + nrm lc ^ δ` is below
`2 ^ pt.W` (`inNorm`). If `ev h · (ev hv)^(δ - 1) = (ev lc)^δ` holds for the integer values at
the point, then `h · hv^(δ - 1) = lc^δ` holds for the polynomials they denote. -/
private theorem scale_of_eq {pt : Point} (hn : pt.listed.Nodup) {h hv lc : KPoly} {δ : Nat}
    (hh : fits k pt.listed h = true) (hhv : fits k pt.listed hv = true)
    (hlc : fits k pt.listed lc = true)
    (hd : inBox pt (fun v => max (deg v h + (δ - 1) * deg v hv) (δ * deg v lc)) = true)
    (hr : inNorm pt (nrm h * nrm hv ^ (δ - 1) + nrm lc ^ δ) = true)
    (he : Int.mul (ev pt h) (powI (ev pt hv) (δ - 1)) = powI (ev pt lc) δ) :
    (MvPoly.Kernel.denote h : RealFormula.Poly k) * MvPoly.Kernel.denote hv ^ (δ - 1) =
      MvPoly.Kernel.denote lc ^ δ := by
  have hN := inNorm_spec hr
  have hh' := fits_spec hh; have hhv' := fits_spec hhv; have hlc' := fits_spec hlc
  rw [powI_eq, powI_eq, imul, ev_eq hn hh'.1.1, ev_eq hn hhv'.1.1, ev_eq hn hlc'.1.1,
    ← map_pow, ← map_pow, ← map_mul] at he
  refine eq_of_evalAt hn (inBox_spec hd) (fun v => bd_mono (le_max_left _ _)
    (bd_mul (bd_of_fits hh v) (bd_pow (bd_of_fits hhv v) _)))
    (fun v => bd_mono (le_max_right _ _) (bd_pow (bd_of_fits hlc v) _)) ?_ he
  have h1 := (norm_mul (k := k) (MvPoly.Kernel.denote h) (MvPoly.Kernel.denote hv ^ (δ - 1))).trans
    (Nat.mul_le_mul (norm_denote h) ((norm_pow _ _).trans (Nat.pow_le_pow_left (norm_denote hv) _)))
  have h2 := (norm_pow (k := k) (MvPoly.Kernel.denote lc) δ).trans
    (Nat.pow_le_pow_left (norm_denote lc) δ)
  omega

/-- An accepted `walk` establishes the `Run` of its steps. -/
theorem walk_run {pt : Point} (hn : pt.listed.Nodup) :
    ∀ (steps : List Step) (Lp Lc : List KPoly) (hv r : KPoly),
    (∀ x ∈ Lp, fits k pt.listed x = true) → (∀ x ∈ Lc, fits k pt.listed x = true) →
    (Lp.getLastD []).isEmpty = false → (Lc.getLastD []).isEmpty = false →
    Lc.length < Lp.length → fits k pt.listed hv = true →
    walk k pt Lp Lc hv (Lp.map (ev pt)) (Lc.map (ev pt)) (ev pt hv) steps = some r →
    Run (k := k) Lp Lc hv steps r
  | [], _, _, _, _, _, _, _, _, _, _, h => by simp [walk] at h
  | s :: rest, Lp, Lc, hv, r, hp, hc, hptop, hctop, hlen, hhv, h => by
    have hcm := mem_getLastD hctop
    have hpm := mem_getLastD hptop
    unfold Run
    unfold walk at h
    dsimp only at h
    split at h
    · exact absurd h (by simp)
    next hcond =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨hsf, hd1⟩, hr1⟩, hid⟩ := hcond
    rw [getLastD_ev] at hid
    refine ⟨(fits_spec hsf).1, scale_of_eq hn hsf hhv (hc _ hcm) hd1 hr1 hid, ?_⟩
    split at h
    next hone =>
      rw [ite_eq_left (by simpa using hone)]
      split at h
      · exact (Option.some.inj h).symm
      · exact absurd h (by simp)
    next hone =>
    rw [ite_eq_right (by simpa using hone)]
    split at h
    next => exact absurd h (by simp)
    next hcond2 =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true,
      Nat.blt_eq] at hcond2
    obtain ⟨⟨⟨⟨hnf, hnl⟩, hntop⟩, hd2⟩, hr2⟩ := hcond2
    split at h
    next => exact absurd h (by simp)
    next heq =>
    simp only [Bool.not_eq_true', Bool.not_eq_false] at heq
    set δ := Lp.length - Lc.length with hδ
    have hpf := fits_spec (hp _ hpm)
    have hvf := fits_spec hhv
    set D : RealFormula.Poly k := DensePoly.negOnePow (δ + 1) *
      MvPoly.Kernel.denote (Lp.getLastD []) * MvPoly.Kernel.denote hv ^ δ with hD
    have hDz : evalAt pt D = Int.mul (sgnI (δ + 1))
        (Int.mul ((Lp.map (ev pt)).getLastD 0) (powI (ev pt hv) δ)) := by
      rw [hD, map_mul, map_mul, map_pow, evalAt_negOnePow, getLastD_ev, powI_eq,
        ev_eq hn hpf.1.1, ev_eq hn hvf.1.1, imul, imul, mul_assoc]
    have hDb : ∀ v, Bd pt.listed v (deg v (Lp.getLastD []) + δ * deg v hv) D := fun v =>
      bd_mono (by omega) (bd_mul (bd_mul (bd_negOnePow pt.listed v (δ + 1))
        (bd_of_fits (hp _ hpm) v)) (bd_pow (bd_of_fits hhv v) δ))
    have hDn : norm D ≤ nrm (Lp.getLastD []) * nrm hv ^ δ := by
      have h1 := norm_negOnePow_le (k := k) (δ + 1)
      have h3 := (norm_pow (k := k) (MvPoly.Kernel.denote hv) δ).trans
        (Nat.pow_le_pow_left (norm_denote hv) δ)
      refine (norm_mul _ _).trans (Nat.mul_le_mul ((norm_mul _ _).trans ?_) h3)
      calc _ ≤ 1 * norm (MvPoly.Kernel.denote (Lp.getLastD []) : RealFormula.Poly k) :=
            Nat.mul_le_mul_right _ h1
        _ ≤ _ := by have := norm_denote (k := k) (Lp.getLastD []); omega
    have hrem := rem_of_coeffs (fun x hx => (fits_spec (hp x hx)).1)
      (fun x hx => (fits_spec (hc x hx)).1) hptop hctop hlen.le
      (coeffs_of_eqI hn hp hc hnf hctop hDz hDb hDn (inBox_spec hd2) (inNorm_spec hr2) heq)
    refine ⟨hrem, hnl, fun x hx => (fits_spec (hnf x hx)).1, ?_⟩
    split at h
    · next hne =>
      rw [ite_eq_left (List.isEmpty_iff.mp hne)]
      split at h
      · exact (Option.some.inj h).symm
      · exact absurd h (by simp)
    next hne =>
    have hne' : s.next ≠ [] := by simpa using hne
    rw [ite_eq_right hne']
    have hntop' : (s.next.getLastD []).isEmpty = false := by simpa [hne] using hntop
    exact ⟨hntop', walk_run hn rest Lc s.next s.h r hc hnf hctop hntop' hnl hsf h⟩

/-- If `Kron.check k pt f g c` accepts at the evaluation point `pt` with result `r`, then
`Start f g c r` holds, the invariant that the packed `Chain.check` also establishes: the inputs are
canonical with nonzero leading coefficients and `deg f ≥ deg g ≥ 1`, `c.h₂` denotes `lc(g)^δ` with
`δ = deg f - deg g`, the first pseudo-remainder of `f` by `g` is `(-1)^(δ+1) · c.g₃`, and either
`c.g₃` is zero and `r = []`, or the later steps are a `Run` returning `r`. By `start_sound`, `r`
then denotes the principal subresultant coefficient of index `0` of the polynomials `f` and `g`
denote, that is, their resultant. -/
theorem check_start {pt : Point} {f g : List KPoly} {c : Cert} {r : KPoly}
    (h : check k pt f g c = some r) : Start (k := k) f g c r := by
  unfold check at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  next hcond =>
  simp only [Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true,
    Nat.blt_eq, Nat.ble_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hcond
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok, hf⟩, hg⟩, hh₂⟩, hg1⟩, hgf⟩, hftop⟩, hgtop⟩, hd1⟩, hr1⟩, hnf⟩,
    hnl⟩, hntop⟩, hd2⟩, hr2⟩ := hcond
  have hn := ok_nodup hok
  have hgm := mem_getLastD hgtop
  split at h
  · exact absurd h (by simp)
  next hcond2 =>
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hcond2
  obtain ⟨hid, heq⟩ := hcond2
  set δ := f.length - g.length with hδ
  rw [getLastD_ev] at hid
  have hh₂id : (MvPoly.Kernel.denote c.h₂ : RealFormula.Poly k) =
      MvPoly.Kernel.denote (g.getLastD []) ^ δ := by
    have hN := inNorm_spec hr1
    have hh' := fits_spec hh₂; have hg' := fits_spec (hg _ hgm)
    rw [powI_eq, ev_eq hn hh'.1.1, ev_eq hn hg'.1.1, ← map_pow] at hid
    refine eq_of_evalAt hn (inBox_spec hd1) (fun v => bd_mono (le_max_left _ _) (bd_of_fits hh₂ v))
      (fun v => bd_mono (le_max_right _ _) (bd_pow (bd_of_fits (hg _ hgm) v) _)) ?_ hid
    have h1 := norm_denote (k := k) c.h₂
    have h2 := (norm_pow (k := k) (MvPoly.Kernel.denote (g.getLastD [])) δ).trans
      (Nat.pow_le_pow_left (norm_denote _) δ)
    omega
  have hrem := rem_of_coeffs (D := DensePoly.negOnePow (R := RealFormula.Poly k) (δ + 1))
    (fun x hx => (fits_spec (hf x hx)).1) (fun x hx => (fits_spec (hg x hx)).1) hftop hgtop hgf
    (coeffs_of_eqI (dD := fun _ => 0) (nD := 1) hn hf hg hnf hgtop (evalAt_negOnePow pt (δ + 1))
      (fun v => bd_negOnePow pt.listed v _) (norm_negOnePow_le _)
      (by simpa using inBox_spec hd2) (by simpa using inNorm_spec hr2) heq)
  refine ⟨fun x hx => (fits_spec (hf x hx)).1, fun x hx => (fits_spec (hg x hx)).1,
    (fits_spec hh₂).1, hg1, hgf, hftop, hgtop, hh₂id, hrem, hnl,
    fun x hx => (fits_spec (hnf x hx)).1, ?_⟩
  split at h
  · next hne =>
    rw [ite_eq_left (List.isEmpty_iff.mp hne)]
    split at h
    · exact (Option.some.inj h).symm
    · exact absurd h (by simp)
  next hne =>
  have hne' : c.g₃ ≠ [] := by simpa using hne
  rw [ite_eq_right hne']
  have hntop' : (c.g₃.getLastD []).isEmpty = false := by simpa [hne] using hntop
  exact ⟨hntop', walk_run hn c.steps g c.g₃ c.h₂ r hg hnf hgtop hntop' hnl hh₂ h⟩

end Run

end Hex.Coverings.Chain.Kron
