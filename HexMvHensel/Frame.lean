/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHensel.Cert
public import HexMvGcd.Cert
import HexBasic.Fold

@[expose] public section

/-!
Coefficient calculus for the EEZ stage loop.

The stage invariant is a statement about individual coefficients: which
monomials a factor may contain, which coefficients agree modulo the working
modulus, and how the univariate image, leading coefficient, and degree in the
main variable are read off from coefficients.  This module collects those
coefficient formulas and the support and restriction laws they imply.
-/

namespace Hex.MvHensel.Frame

open Hex
open Hex.MvPoly

variable {k : Nat} {order : Mono k → Mono k → Ordering} [IsMonomialOrder order]

/-! # Supports -/

/-- Every monomial with a nonzero coefficient satisfies `S`. -/
def Supp (S : Mono k → Prop) (p : MvPoly k Int order) : Prop :=
  ∀ u, MvPoly.coeff u p ≠ 0 → S u

/-- The zero polynomial has every support, since it has no nonzero coefficient. -/
theorem supp_zero (S : Mono k → Prop) : Supp S (0 : MvPoly k Int order) := by
  intro u hu
  exact absurd (MvPoly.coeff_zero u) hu

/-- Support is monotone in the monomial predicate: a polynomial supported on `S`
is supported on any weaker predicate `T`. -/
theorem supp_mono {S T : Mono k → Prop} {p : MvPoly k Int order}
    (h : Supp S p) (hST : ∀ u, S u → T u) : Supp T p :=
  fun u hu => hST u (h u hu)

/-- Polynomials supported on `S` are closed under addition. -/
theorem supp_add {S : Mono k → Prop} {p q : MvPoly k Int order}
    (hp : Supp S p) (hq : Supp S q) : Supp S (p + q) := by
  intro u hu
  rw [MvPoly.coeff_add] at hu
  by_cases hpu : MvPoly.coeff u p = 0
  · apply hq u
    intro hqu
    rw [hpu, hqu] at hu
    exact hu rfl
  · exact hp u hpu

/-- Negation preserves the support of a polynomial. -/
theorem supp_neg {S : Mono k → Prop} {p : MvPoly k Int order}
    (hp : Supp S p) : Supp S (-p) := by
  intro u hu
  rw [MvPoly.coeff_neg] at hu
  apply hp u
  intro h
  rw [h] at hu
  exact hu rfl

/-- Polynomials supported on `S` are closed under subtraction. -/
theorem supp_sub {S : Mono k → Prop} {p q : MvPoly k Int order}
    (hp : Supp S p) (hq : Supp S q) : Supp S (p - q) := by
  intro u hu
  rw [MvPoly.coeff_sub] at hu
  by_cases hpu : MvPoly.coeff u p = 0
  · apply hq u
    intro hqu
    rw [hpu, hqu] at hu
    exact hu rfl
  · exact hp u hpu

/-- A nonzero product coefficient comes from a pair of nonzero factor
coefficients. -/
theorem exists_split_of_coeff_mul {p q : MvPoly k Int order} {u : Mono k}
    (hu : MvPoly.coeff u (p * q) ≠ 0) :
    ∃ a b, Mono.mul a b = u ∧ MvPoly.coeff a p ≠ 0 ∧ MvPoly.coeff b q ≠ 0 := by
  rw [MvPoly.coeff_mul] at hu
  apply Classical.byContradiction
  intro hno
  apply hu
  apply List.foldl_add_eq_self
  intro ab hab
  have hmul := (Mono.splits_mem_iff u ab.1 ab.2).mp hab
  by_cases ha : MvPoly.coeff ab.1 p = 0
  · rw [ha]
    exact Lean.Grind.Semiring.zero_mul _
  · by_cases hb : MvPoly.coeff ab.2 q = 0
    · rw [hb]
      exact Lean.Grind.Semiring.mul_zero _
    · exact absurd ⟨ab.1, ab.2, hmul, ha, hb⟩ hno

/-- If `p` is supported on `S`, `q` on `T`, and every product of an `S`-monomial
with a `T`-monomial satisfies `U`, then `p * q` is supported on `U`. -/
theorem supp_mul {S T U : Mono k → Prop} {p q : MvPoly k Int order}
    (hp : Supp S p) (hq : Supp T q)
    (h : ∀ a b, S a → T b → U (Mono.mul a b)) : Supp U (p * q) := by
  intro u hu
  obtain ⟨a, b, hab, ha, hb⟩ := exists_split_of_coeff_mul hu
  rw [← hab]
  exact h a b (hp a ha) (hq b hb)

/-- Every polynomial is supported on the trivially true predicate. -/
theorem supp_univ (p : MvPoly k Int order) : Supp (fun _ => True) p :=
  fun _ _ => trivial

/-! # Monomial arithmetic -/

/-- The constant monomial has exponent `0` in every variable. -/
theorem degreeOf_zero (j : Fin k) : Mono.degreeOf j (Mono.zero : Mono k) = 0 := by
  unfold Mono.degreeOf
  exact Mono.getElem_zero j

/-- Monomial multiplication is right cancellative: `a * v = a' * v` implies
`a = a'`. -/
theorem mul_right_cancel {a a' v : Mono k} (h : Mono.mul a v = Mono.mul a' v) :
    a = a' := by
  apply mono_ext
  intro j
  have := congrArg (Mono.degreeOf j) h
  rw [degreeOf_monoMul, degreeOf_monoMul] at this
  omega


/-! # Restrictions -/

/-- Restriction to a multiplicatively closed, divisor-closed set of monomials
is multiplicative. -/
theorem restrictBy_mul (keep : Mono k → Bool)
    (hkeep : ∀ a b, keep (Mono.mul a b) = (keep a && keep b))
    (p q : MvPoly k Int order) :
    MvPoly.restrictBy keep (p * q) =
      MvPoly.restrictBy keep p * MvPoly.restrictBy keep q := by
  apply MvPoly.ext
  intro u
  rw [MvPoly.coeff_restrictBy, MvPoly.coeff_mul, MvPoly.coeff_mul]
  by_cases hu : keep u = true
  · rw [ite_eq_left hu]
    apply List.foldl_congr
    intro acc ab hab
    have hmul := (Mono.splits_mem_iff u ab.1 ab.2).mp hab
    have hboth := hkeep ab.1 ab.2
    rw [hmul, hu] at hboth
    have h2 : (keep ab.1 && keep ab.2) = true := hboth.symm
    rw [Bool.and_eq_true] at h2
    rw [MvPoly.coeff_restrictBy, MvPoly.coeff_restrictBy, ite_eq_left h2.1,
      ite_eq_left h2.2]
  · rw [ite_eq_right hu]
    symm
    apply List.foldl_add_eq_self
    intro ab hab
    have hmul := (Mono.splits_mem_iff u ab.1 ab.2).mp hab
    have hboth := hkeep ab.1 ab.2
    rw [hmul] at hboth
    rw [MvPoly.coeff_restrictBy, MvPoly.coeff_restrictBy]
    cases ha : keep ab.1 with
    | false => exact Lean.Grind.Semiring.zero_mul _
    | true =>
        cases hb : keep ab.2 with
        | false => exact Lean.Grind.Semiring.mul_zero _
        | true =>
            rw [ha, hb] at hboth
            exact absurd hboth hu

/-- Restricting `1` to a set of monomials containing the constant monomial
leaves it unchanged. -/
theorem restrictBy_one (keep : Mono k → Bool) (hzero : keep Mono.zero = true) :
    MvPoly.restrictBy keep (1 : MvPoly k Int order) = 1 := by
  apply MvPoly.ext
  intro u
  rw [MvPoly.coeff_restrictBy, MvPoly.coeff_one]
  by_cases hu : u = Mono.zero
  · subst u
    simp [hzero]
  · simp [hu]

/-- Restriction to a set of monomials is additive. -/
theorem restrictBy_add (keep : Mono k → Bool) (p q : MvPoly k Int order) :
    MvPoly.restrictBy keep (p + q) =
      MvPoly.restrictBy keep p + MvPoly.restrictBy keep q := by
  apply MvPoly.ext
  intro u
  rw [MvPoly.coeff_add, MvPoly.coeff_restrictBy, MvPoly.coeff_restrictBy,
    MvPoly.coeff_restrictBy, MvPoly.coeff_add]
  split <;> simp

/-- Restriction to a set of monomials commutes with subtraction. -/
theorem restrictBy_sub (keep : Mono k → Bool) (p q : MvPoly k Int order) :
    MvPoly.restrictBy keep (p - q) =
      MvPoly.restrictBy keep p - MvPoly.restrictBy keep q := by
  apply MvPoly.ext
  intro u
  rw [MvPoly.coeff_sub, MvPoly.coeff_restrictBy, MvPoly.coeff_restrictBy,
    MvPoly.coeff_restrictBy, MvPoly.coeff_sub]
  split <;> simp

/-- Restriction to `keep` is the identity on a polynomial already supported on
`keep`. -/
theorem restrictBy_eq_self {keep : Mono k → Bool} {p : MvPoly k Int order}
    (h : Supp (fun u => keep u = true) p) : MvPoly.restrictBy keep p = p := by
  apply MvPoly.ext
  intro u
  rw [MvPoly.coeff_restrictBy]
  by_cases hu : keep u = true
  · rw [ite_eq_left hu]
  · rw [ite_eq_right hu]
    apply Eq.symm
    apply Classical.byContradiction
    intro hne
    exact hu (h u hne)

/-- The restriction of `p` to `keep` is supported on `keep`. -/
theorem supp_restrictBy (keep : Mono k → Bool) (p : MvPoly k Int order) :
    Supp (fun u => keep u = true) (MvPoly.restrictBy keep p) := by
  intro u hu
  rw [MvPoly.coeff_restrictBy] at hu
  by_cases h : keep u = true
  · exact h
  · rw [ite_eq_right h] at hu
    exact absurd rfl hu

/-- Restriction to any set of monomials preserves an existing support bound. -/
theorem supp_of_restrictBy {S : Mono k → Prop} (keep : Mono k → Bool)
    {p : MvPoly k Int order} (h : Supp S p) : Supp S (MvPoly.restrictBy keep p) := by
  intro u hu
  rw [MvPoly.coeff_restrictBy] at hu
  apply h u
  intro hz
  rw [hz] at hu
  split at hu <;> exact hu rfl

/-! # Monomial multiplication -/

/-- The power `X j ^ e` is the monomial `x_j ^ e` with coefficient `1`, so
multiplication by it can be computed coefficientwise. -/
theorem X_pow (j : Fin k) (e : Nat) :
    (MvPoly.X j : MvPoly k Int order) ^ e =
      MvPoly.monomial (Mono.scale e (Mono.unit j)) 1 := by
  induction e with
  | zero =>
      rw [MvPoly.pow_zero, Mono.zero_scale]
      rfl
  | succ e ih =>
      rw [MvPoly.pow_succ, ih]
      unfold MvPoly.X
      rw [MvPoly.monomial_mul_monomial]
      congr 1
      apply mono_ext
      intro l
      simp only [Mono.degreeOf, Mono.getElem_mul, Mono.getElem_scale]
      rw [Nat.succ_mul]

/-- Multiplying by the monomial `v` with coefficient `1` shifts coefficients: the
coefficient of `a * v` in `S * v` is the coefficient of `a` in `S`. -/
theorem coeff_mul_monomial (S : MvPoly k Int order) (a v : Mono k) :
    MvPoly.coeff (Mono.mul a v) (S * MvPoly.monomial v 1) = MvPoly.coeff a S := by
  rw [MvPoly.coeff_mul]
  have hmem : (a, v) ∈ Mono.splits (Mono.mul a v) :=
    (Mono.splits_mem_iff _ _ _).mpr rfl
  calc
    _ = (Mono.splits (Mono.mul a v)).foldl
          (fun acc ab => acc + if ab = (a, v) then MvPoly.coeff a S else 0) 0 := by
        apply List.foldl_congr
        intro acc ab hab
        have hmul := (Mono.splits_mem_iff _ ab.1 ab.2).mp hab
        rw [MvPoly.coeff_monomial]
        rcases ab with ⟨x, y⟩
        by_cases hy : y = v
        · subst y
          have hx : x = a := mul_right_cancel hmul
          subst x
          simp
        · have hne : (x, y) ≠ (a, v) := fun h => hy (Prod.mk.inj h).2
          rw [ite_eq_right hy, ite_eq_right hne]
          simp only
          rw [Lean.Grind.Semiring.mul_zero]
    _ = 0 + MvPoly.coeff a S := by
        have := List.foldl_add_single (Mono.splits (Mono.mul a v)) (0 : Int) (a, v)
          (fun _ => MvPoly.coeff a S) hmem (Mono.splits_nodup _)
        simpa using this
    _ = MvPoly.coeff a S := Int.zero_add _

/-- The coefficient of `u` in `S * v` vanishes when `u` is not a multiple of the
monomial `v`. -/
theorem coeff_mul_monomial_of_not (S : MvPoly k Int order) (v u : Mono k)
    (h : ∀ a, Mono.mul a v ≠ u) :
    MvPoly.coeff u (S * MvPoly.monomial v 1) = 0 := by
  rw [MvPoly.coeff_mul]
  apply List.foldl_add_eq_self
  intro ab hab
  have hmul := (Mono.splits_mem_iff _ ab.1 ab.2).mp hab
  rw [MvPoly.coeff_monomial]
  by_cases hy : ab.2 = v
  · rw [hy] at hmul
    exact absurd hmul (h ab.1)
  · rw [ite_eq_right hy, Lean.Grind.Semiring.mul_zero]


/-! # Degrees -/

/-- The exponent of `x_j` in any monomial with a nonzero coefficient is at most
`degreeOf j p`. -/
theorem le_degreeOf (j : Fin k) {p : MvPoly k Int order} {u : Mono k}
    (hu : MvPoly.coeff u p ≠ 0) : Mono.degreeOf j u ≤ MvPoly.degreeOf j p :=
  MvPoly.degreeOf_monomial_le j p ((MvPoly.mem_monomials_iff u p).mpr hu)

/-- A nonzero polynomial has a monomial with nonzero coefficient. -/
theorem exists_coeff_ne_zero {p : MvPoly k Int order} (hp : p ≠ 0) :
    ∃ u, MvPoly.coeff u p ≠ 0 := by
  apply Classical.byContradiction
  intro hno
  apply hp
  apply MvPoly.ext
  intro u
  rw [MvPoly.coeff_zero]
  apply Classical.byContradiction
  intro hu
  exact hno ⟨u, hu⟩

/-- The degree in `x_j` of a product is at most the sum of the degrees of the
factors. -/
theorem degreeOf_mul_le (j : Fin k) (p q : MvPoly k Int order) :
    MvPoly.degreeOf j (p * q) ≤ MvPoly.degreeOf j p + MvPoly.degreeOf j q := by
  apply degreeOf_le
  intro u hu
  obtain ⟨a, b, hab, ha, hb⟩ := exists_split_of_coeff_mul hu
  rw [← hab, degreeOf_monoMul]
  exact Nat.add_le_add (le_degreeOf j ha) (le_degreeOf j hb)

/-! # Evaluation at the origin -/

/-- A left fold of products starting from any accumulator is `0` as soon as one
factor `f x` vanishes for some `x` in the list. -/
theorem foldl_mul_zero_of_mem {α : Type} (xs : List α) (f : α → Int) (z : Int)
    (h : ∃ x ∈ xs, f x = 0) : xs.foldl (fun acc x => acc * f x) z = 0 := by
  have hzero : ∀ (ys : List α), ys.foldl (fun acc x => acc * f x) 0 = 0 := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
        simp only [List.foldl_cons, Int.zero_mul]
        exact ih
  induction xs generalizing z with
  | nil =>
      obtain ⟨x, hx, _⟩ := h
      simp at hx
  | cons y ys ih =>
      simp only [List.foldl_cons]
      by_cases hy : f y = 0
      · rw [hy, Int.mul_zero]
        exact hzero ys
      · obtain ⟨x, hx, hfx⟩ := h
        rcases List.mem_cons.mp hx with hxy | hxs
        · subst x
          exact absurd hfx hy
        · exact ih _ ⟨x, hxs, hfx⟩


/-! # Term folds -/

/-- A monomial with nonzero coefficient appears in the term list, paired with
that coefficient. -/
theorem mem_termsList {p : MvPoly k Int order} {u : Mono k}
    (hu : MvPoly.coeff u p ≠ 0) : (u, MvPoly.coeff u p) ∈ p.termsList := by
  unfold MvPoly.termsList
  apply Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr
  unfold MvPoly.coeff MvPoly.coeff? at *
  cases h : p.termsInternal[u]? with
  | none => rw [h] at hu; exact absurd rfl hu
  | some c => rfl

/-- The term list of a polynomial has no duplicate entries. -/
theorem termsList_nodup (p : MvPoly k Int order) : p.termsList.Nodup := by
  have h := MvPoly.monomials_nodup p
  unfold MvPoly.monomials at h
  unfold List.Nodup at *
  rw [List.pairwise_map] at h
  exact h.imp fun hne heq => hne (by rw [heq])

/-- Summing the coefficients of the term list entries whose monomial is `M`
recovers the coefficient of `M`. -/
theorem termsList_sum (p : MvPoly k Int order) (M : Mono k) :
    p.termsList.foldl (fun s t => s + if t.1 = M then t.2 else 0) 0 =
      MvPoly.coeff M p := by
  by_cases hM : MvPoly.coeff M p = 0
  · rw [hM]
    apply List.foldl_add_eq_self
    intro t ht
    by_cases htM : t.1 = M
    · rw [ite_eq_left htM]
      have hc := MvPoly.coeff_eq_of_mem_terms p (m := t.1) (c := t.2) ht
      rw [htM] at hc
      rw [← hc, hM]
    · rw [ite_eq_right htM]
  · have hmem := mem_termsList hM
    calc
      _ = p.termsList.foldl
            (fun s t => s + if t = (M, MvPoly.coeff M p) then t.2 else 0) 0 := by
          apply List.foldl_congr
          intro acc t ht
          congr 1
          by_cases htM : t.1 = M
          · have hc := MvPoly.coeff_eq_of_mem_terms p (m := t.1) (c := t.2) ht
            have ht' : t = (M, MvPoly.coeff M p) := by
              rcases t with ⟨a, b⟩
              simp only at htM hc
              subst a
              rw [hc]
            rw [ite_eq_left htM, ite_eq_left ht']
          · have ht' : t ≠ (M, MvPoly.coeff M p) := fun h => htM (by rw [h])
            rw [ite_eq_right htM, ite_eq_right ht']
      _ = 0 + MvPoly.coeff M p :=
          List.foldl_add_single p.termsList 0 (M, MvPoly.coeff M p) (fun t => t.2)
            hmem (termsList_nodup p)
      _ = MvPoly.coeff M p := Int.zero_add _

/-- Coefficient formula for a polynomial rebuilt by folding over the terms of `p`
and adding each term `(m, c)` with `P m` at the monomial `g m`: the coefficient
of `u` is the sum of the `c` with `P m` and `g m = u`. -/
theorem coeff_foldTerms_add (P : Mono k → Prop) [DecidablePred P]
    (g : Mono k → Mono k) (p : MvPoly k Int order) (u : Mono k) :
    MvPoly.coeff u
        (p.foldTerms
          (fun (acc : MvPoly k Int order) m c =>
            if P m then acc.addMonomial (g m) c else acc) 0) =
      p.termsList.foldl (fun s t => s + if P t.1 ∧ g t.1 = u then t.2 else 0) 0 := by
  unfold MvPoly.foldTerms
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  change MvPoly.coeff u (p.termsList.foldl
      (fun acc t => if P t.1 then acc.addMonomial (g t.1) t.2 else acc) 0) = _
  have hgen : ∀ (L : List (Mono k × Int)) (acc : MvPoly k Int order),
      MvPoly.coeff u (L.foldl
          (fun acc t => if P t.1 then acc.addMonomial (g t.1) t.2 else acc) acc) =
        L.foldl (fun s t => s + if P t.1 ∧ g t.1 = u then t.2 else 0)
          (MvPoly.coeff u acc) := by
    intro L
    induction L with
    | nil => intro acc; rfl
    | cons t L ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih]
        congr 1
        by_cases hP : P t.1
        · simp only [hP, ite_true, true_and, MvPoly.coeff_addMonomial]
          by_cases hg : g t.1 = u
          · subst hg
            simp
          · have hu : ¬ u = g t.1 := fun h => hg h.symm
            simp [hg, hu]
        · simp [hP]
  rw [hgen, MvPoly.coeff_zero]


/-- If a product of monomials is the constant monomial, both factors are the
constant monomial. -/
theorem mul_eq_zero_mono {a b : Mono k} (h : Mono.mul a b = Mono.zero) :
    a = Mono.zero ∧ b = Mono.zero := by
  constructor <;>
  · apply mono_ext
    intro j
    have := congrArg (Mono.degreeOf j) h
    rw [degreeOf_monoMul, degreeOf_zero] at this
    rw [degreeOf_zero]
    omega

/-! # Lists -/

/-- Keeping no variables leaves only the constant term of `L`, so `prefixVars 0 L`
is the evaluation of `L` at the origin. -/
theorem prefixVars_zero (L : MvPoly k Int order) :
    prefixVars 0 L = MvPoly.C (MvPoly.coeff Mono.zero L) := by
  apply MvPoly.ext
  intro u
  unfold prefixVars
  rw [MvPoly.coeff_restrictBy, MvPoly.coeff_C]
  simp only [decide_eq_true_eq, Nat.zero_le, true_implies]
  by_cases hu : u = Mono.zero
  · subst u
    rw [ite_eq_left (fun j => degreeOf_zero j), ite_eq_left rfl]
  · rw [ite_eq_right hu, ite_eq_right]
    intro hall
    exact hu (mono_ext fun j => by rw [hall j, degreeOf_zero])

/-! # Coordinates -/

section Coordinates

variable {n : Nat}

/-- Replacing the exponent of `x_j` by `e` changes only that exponent of the
monomial. -/
theorem degreeOf_setVar (j l : Fin (n + 1)) (e : Nat) (u : Mono (n + 1)) :
    Mono.degreeOf l (MvPoly.insertVar j e (MvPoly.removeVar j u)) =
      if l = j then e else Mono.degreeOf l u := by
  by_cases hl : l = j
  · subst l
    rw [ite_eq_left rfl, MvPoly.degreeOf_insertVar]
  · rw [ite_eq_right hl, degreeOf_insertVar_ne hl e (Mono.degreeOf j u),
      MvPoly.insertVar_removeVar]

/-- Inserting an exponent for `x_i` does not change the exponents of the remaining
variables, read through `remainingVar i`. -/
theorem degreeOf_insertVar_remaining (i : Fin (n + 1)) (e : Nat) (m : Mono n)
    (y : Fin n) :
    Mono.degreeOf (remainingVar i y) (MvPoly.insertVar i e m) = Mono.degreeOf y m := by
  have h := degreeOf_removeVar i (MvPoly.insertVar i e m) y
  rw [MvPoly.removeVar_insertVar] at h
  exact h.symm

end Coordinates

/-! # Coefficient formulas -/

section Formulas

variable {n : Nat}
  {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  {cmp' : Mono n → Mono n → Ordering}
  [IsMonomialOrder cmp] [IsMonomialOrder cmp']

/-- The coefficient of `x_i ^ e` in the univariate image at the origin is the
coefficient in `p` of the pure power `x_i ^ e`. -/
theorem imageAt0_coeff (i : Fin (n + 1)) (p : MvPoly (n + 1) Int cmp) (e : Nat) :
    (imageAt i cmp' (fun _ => 0) p).coeff e =
      MvPoly.coeff (MvPoly.insertVar i e Mono.zero) p := by
  rw [imageAt_coeff, MvPoly.evalHorner_eq, eval_zero_point, MvPoly.toUnivariate_coeff]

/-- The coefficient of `m` in the leading coefficient in `x_i` is the coefficient
of `x_i ^ d * m` in `p`, where `d` is the degree of `p` in `x_i`. -/
theorem lcIn_coeff (i : Fin (n + 1)) (p : MvPoly (n + 1) Int cmp) (m : Mono n) :
    MvPoly.coeff m (lcIn i cmp' p) =
      MvPoly.coeff (MvPoly.insertVar i (MvPoly.degreeOf i p) m) p := by
  unfold lcIn
  rw [← toUnivariate_coeff_degree, MvPoly.toUnivariate_coeff]


/-- Coefficients of `setLc i cmp' L p`: monomials at the top `x_i`-degree of `p`
take their coefficient from `L`, and all others keep their coefficient in `p`. -/
theorem coeff_setLc (i : Fin (n + 1)) (L : MvPoly n Int cmp')
    (p : MvPoly (n + 1) Int cmp) (u : Mono (n + 1)) :
    MvPoly.coeff u (setLc i cmp' L p) =
      if Mono.degreeOf i u = MvPoly.degreeOf i p then
        MvPoly.coeff (MvPoly.removeVar i u) L
      else MvPoly.coeff u p := by
  unfold setLc
  simp only
  rw [← MvPoly.insertVar_removeVar i u, MvPoly.ofUnivariate_coeff,
    DensePoly.coeff_ofCoeffs, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    MvPoly.degreeOf_insertVar, MvPoly.removeVar_insertVar]
  generalize hq : MvPoly.toUnivariate i cmp' p = q
  have hcoeff : ∀ e m, MvPoly.coeff m (q.coeff e) =
      MvPoly.coeff (MvPoly.insertVar i e m) p := by
    intro e m
    rw [← hq, MvPoly.toUnivariate_coeff]
  by_cases hlt : Mono.degreeOf i u < max q.size (MvPoly.degreeOf i p + 1)
  · rw [dite_eq_left hlt, Option.getD_some]
    by_cases hD : Mono.degreeOf i u = MvPoly.degreeOf i p
    · rw [ite_eq_left hD, ite_eq_left hD]
    · rw [ite_eq_right hD, ite_eq_right hD, hcoeff, MvPoly.insertVar_removeVar]
  · rw [dite_eq_right hlt, Option.getD_none]
    have hD : Mono.degreeOf i u ≠ MvPoly.degreeOf i p := by omega
    rw [ite_eq_right hD, ← hcoeff, DensePoly.coeff_eq_zero_of_size_le q (by omega)]

/-- A nonzero polynomial has a monomial with nonzero coefficient attaining its
degree in `x_i`. -/
theorem exists_degreeOf (i : Fin (n + 1)) {p : MvPoly (n + 1) Int cmp}
    (hp : p ≠ 0) :
    ∃ u, MvPoly.coeff u p ≠ 0 ∧ Mono.degreeOf i u = MvPoly.degreeOf i p := by
  let q := MvPoly.toUnivariate i Mono.lex p
  have hq : q ≠ 0 := by
    intro h
    apply hp
    rw [← MvPoly.ofUnivariate_toUnivariate (cmp' := (Mono.lex : Mono n → Mono n → Ordering)) i p]
    change MvPoly.ofUnivariate i Mono.lex q = 0
    rw [h]
    apply MvPoly.ext
    intro u
    rw [← MvPoly.insertVar_removeVar i u, MvPoly.ofUnivariate_coeff,
      DensePoly.coeff_zero]
    rfl
  have hpos : 0 < q.size := by
    apply Nat.pos_of_ne_zero
    intro h
    exact hq ((DensePoly.size_eq_zero_iff q).mp h)
  have htop : q.coeff (MvPoly.degreeOf i p) ≠ 0 := by
    have h1 : q.coeff (MvPoly.degreeOf i p) = q.leadingCoeff :=
      toUnivariate_coeff_degree i Mono.lex p
    rw [h1, DensePoly.leadingCoeff_eq_coeff_last q hpos]
    exact DensePoly.coeff_last_ne_zero_of_pos_size q hpos
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero htop
  refine ⟨MvPoly.insertVar i (MvPoly.degreeOf i p) m, ?_, MvPoly.degreeOf_insertVar ..⟩
  rw [← MvPoly.toUnivariate_coeff i p (cmp' := (Mono.lex : Mono n → Mono n → Ordering))]
  exact hm


/-- Each coefficient of `reduceMod m p` is the symmetric residue modulo `m` of the
corresponding coefficient of `p`. -/
theorem coeff_reduceMod (m : Nat) (p : MvPoly (n + 1) Int cmp) (u : Mono (n + 1)) :
    MvPoly.coeff u (reduceMod m p) = Hex.Modular.symMod (MvPoly.coeff u p) m := by
  unfold reduceMod
  rw [MvPoly.coeff_mapCoeffs (symMod_zero m)]

/-- Reduction modulo `m` preserves the support of a polynomial. -/
theorem supp_reduceMod {S : Mono (n + 1) → Prop} (m : Nat)
    {p : MvPoly (n + 1) Int cmp} (h : Supp S p) : Supp S (reduceMod m p) := by
  intro u hu
  rw [coeff_reduceMod] at hu
  apply h u
  intro hz
  rw [hz, symMod_zero] at hu
  exact hu rfl

/-- Truncation in the non-main variables preserves the support of a polynomial. -/
theorem supp_truncate {S : Mono (n + 1) → Prop} (i : Fin (n + 1)) (d : Fin n → Nat)
    {p : MvPoly (n + 1) Int cmp} (h : Supp S p) : Supp S (truncate i d p) := by
  unfold truncate
  exact supp_of_restrictBy _ h

/-- Every polynomial is supported on monomials whose `x_j`-exponent is at most its
degree in `x_j`. -/
theorem supp_degreeOf (j : Fin (n + 1)) (p : MvPoly (n + 1) Int cmp) :
    Supp (fun u => Mono.degreeOf j u ≤ MvPoly.degreeOf j p) p :=
  fun _ hu => le_degreeOf j hu

/-- The power `X j ^ e` is supported on the single monomial `x_j ^ e`. -/
theorem supp_X_pow (j : Fin (n + 1)) (e : Nat) :
    Supp (fun u => u = Mono.scale e (Mono.unit j))
      ((MvPoly.X j : MvPoly (n + 1) Int cmp) ^ e) := by
  intro u hu
  rw [X_pow, MvPoly.coeff_monomial] at hu
  by_cases h : u = Mono.scale e (Mono.unit j)
  · exact h
  · rw [ite_eq_right h] at hu
    exact absurd rfl hu

/-- The exponent of `x_l` in the monomial `x_j ^ e` is `e` if `l = j` and `0`
otherwise. -/
theorem degreeOf_scale_unit (l j : Fin (n + 1)) (e : Nat) :
    Mono.degreeOf l (Mono.scale e (Mono.unit j)) = if l = j then e else 0 := by
  unfold Mono.degreeOf
  rw [Mono.getElem_scale, Mono.getElem_unit]
  by_cases h : l = j <;> simp [h]

/-- The support of a raised correction: no new main-variable degree, and at
least the raised power of the selected variable. -/
theorem supp_embedPower {S : Mono (n + 1) → Prop} (j : Fin (n + 1)) (e : Nat)
    {p : MvPoly (n + 1) Int cmp} (h : Supp S p) :
    Supp (fun u => ∃ a, S a ∧ u = Mono.mul a (Mono.scale e (Mono.unit j)))
      (embedPower j e p) := by
  unfold embedPower
  exact supp_mul (U := fun u => ∃ a, S a ∧ u = Mono.mul a (Mono.scale e (Mono.unit j)))
    h (supp_X_pow j e) (fun a b ha hb => ⟨a, ha, by rw [hb]⟩)


/-- All non-main exponents vanish. -/
def MainOnly (i : Fin (n + 1)) (u : Mono (n + 1)) : Prop :=
  ∀ y : Fin n, Mono.degreeOf (remainingVar i y) u = 0

/-- A monomial involves only the main variable `x_i` exactly when removing `x_i`
leaves the constant monomial. -/
theorem mainOnly_iff (i : Fin (n + 1)) (u : Mono (n + 1)) :
    MainOnly i u ↔ MvPoly.removeVar i u = Mono.zero := by
  constructor
  · intro h
    apply mono_ext
    intro y
    rw [degreeOf_removeVar, degreeOf_zero]
    exact h y
  · intro h y
    rw [← degreeOf_removeVar, h, degreeOf_zero]

/-- Monomials involving only the main variable are closed under multiplication. -/
theorem mainOnly_mul {i : Fin (n + 1)} {a b : Mono (n + 1)}
    (ha : MainOnly i a) (hb : MainOnly i b) : MainOnly i (Mono.mul a b) := by
  intro y
  rw [degreeOf_monoMul, ha y, hb y]

/-- An embedded univariate polynomial involves only the main variable. -/
theorem supp_embedUni (i : Fin (n + 1)) (F : ZPoly) :
    Supp (MainOnly i) (embedUni (cmp := cmp) i cmp' F) := by
  intro u hu
  rw [coeff_embedUni] at hu
  by_cases h : MvPoly.removeVar i u = Mono.zero
  · exact (mainOnly_iff i u).mpr h
  · rw [ite_eq_right h] at hu
    exact absurd rfl hu

/-- The univariate image at the origin of an embedded univariate polynomial `F` is
`F` itself. -/
theorem imageAt0_embedUni (i : Fin (n + 1)) (F : ZPoly) :
    imageAt i cmp' (fun _ => 0) (embedUni (cmp := cmp) i cmp' F) = F := by
  apply DensePoly.ext_coeff
  intro e
  rw [imageAt0_coeff, coeff_embedUni, MvPoly.removeVar_insertVar, ite_eq_left rfl,
    MvPoly.degreeOf_insertVar]

/-- Coefficients of `prefixNonMain i count p`: a coefficient is kept exactly when
the monomial does not involve the remaining variables with index at least
`count`. -/
theorem coeff_prefixNonMain (i : Fin (n + 1)) (count : Nat)
    (p : MvPoly (n + 1) Int cmp) (u : Mono (n + 1)) :
    MvPoly.coeff u (prefixNonMain i count p) =
      if ∀ y : Fin n, count ≤ y.val → Mono.degreeOf (remainingVar i y) u = 0 then
        MvPoly.coeff u p
      else 0 := by
  unfold prefixNonMain
  rw [MvPoly.coeff_restrictBy]
  simp only [decide_eq_true_eq]

/-- Keeping none of the remaining variables gives the embedding of the univariate
image at the origin. -/
theorem prefixNonMain_zero (i : Fin (n + 1)) (p : MvPoly (n + 1) Int cmp) :
    prefixNonMain i 0 p = embedUni (cmp := cmp) i cmp' (imageAt i cmp' (fun _ => 0) p) := by
  apply MvPoly.ext
  intro u
  rw [coeff_prefixNonMain, coeff_embedUni]
  by_cases h : MvPoly.removeVar i u = Mono.zero
  · have hm := (mainOnly_iff i u).mpr h
    rw [ite_eq_left (fun y _ => hm y), ite_eq_left h, imageAt0_coeff, ← h,
      MvPoly.insertVar_removeVar]
  · have hm : ¬ MainOnly i u := fun hm => h ((mainOnly_iff i u).mp hm)
    rw [ite_eq_right h, ite_eq_right]
    intro hall
    exact hm (fun y => hall y (Nat.zero_le _))

/-- A polynomial involving only the main variable is the embedding of its
univariate image at the origin. -/
theorem eq_embedUni {i : Fin (n + 1)} {p : MvPoly (n + 1) Int cmp}
    (h : Supp (MainOnly i) p) :
    p = embedUni (cmp := cmp) i cmp' (imageAt i cmp' (fun _ => 0) p) := by
  rw [← prefixNonMain_zero]
  apply MvPoly.ext
  intro u
  rw [coeff_prefixNonMain]
  by_cases hu : MvPoly.coeff u p = 0
  · rw [hu]
    split <;> rfl
  · rw [ite_eq_left (fun y _ => h u hu y)]

/-- The univariate image at the origin takes the constant term of every
coefficient in the recursive view in `x_i`. -/
theorem imageAt0_eq (i : Fin (n + 1)) (p : MvPoly (n + 1) Int cmp) :
    imageAt i cmp' (fun _ => 0) p =
      MvPoly.denseMapCoeffs (MvPoly.coeff Mono.zero) (MvPoly.toUnivariate i cmp' p) := by
  apply DensePoly.ext_coeff
  intro e
  rw [imageAt0_coeff, MvPoly.coeff_denseMapCoeffs _ (MvPoly.coeff_zero _),
    MvPoly.toUnivariate_coeff]

/-- Taking the univariate image at the origin is multiplicative. -/
theorem imageAt0_mul (i : Fin (n + 1)) (p q : MvPoly (n + 1) Int cmp) :
    imageAt i cmp' (fun _ => 0) (p * q) =
      imageAt i cmp' (fun _ => 0) p * imageAt i cmp' (fun _ => 0) q := by
  rw [imageAt0_eq, imageAt0_eq, imageAt0_eq, MvPoly.toUnivariate_mul]
  exact MvPoly.denseMapCoeffs_mul (S := MvPoly n Int cmp') (T := Int)
    (fun c => MvPoly.coeff Mono.zero c) (MvPoly.coeff_zero _)
    (fun a b => MvPoly.coeff_add Mono.zero a b) (fun a b => coeff_zero_mul a b) _ _

/-- Taking the univariate image at the origin is additive. -/
theorem imageAt0_add (i : Fin (n + 1)) (p q : MvPoly (n + 1) Int cmp) :
    imageAt i cmp' (fun _ => 0) (p + q) =
      imageAt i cmp' (fun _ => 0) p + imageAt i cmp' (fun _ => 0) q := by
  apply DensePoly.ext_coeff
  intro e
  rw [imageAt0_coeff, MvPoly.coeff_add, DensePoly.coeff_add (R := Int) (hzero := rfl),
    imageAt0_coeff, imageAt0_coeff]

/-- Inserting exponent `0` into the constant monomial gives the constant monomial. -/
theorem insertVar_zero_zero {i : Fin (n + 1)} :
    MvPoly.insertVar i 0 (Mono.zero : Mono n) = Mono.zero := by
  apply mono_ext
  intro l
  rw [degreeOf_zero]
  by_cases hl : l = i
  · subst l
    rw [MvPoly.degreeOf_insertVar]
  · have h := degreeOf_insertVar_ne hl 0 0 (Mono.zero : Mono n)
    unfold Mono.degreeOf MvPoly.insertVar at *
    simp [Mono.zero]

/-- The univariate image at the origin of `1` is `1`. -/
theorem imageAt0_one (i : Fin (n + 1)) :
    imageAt i cmp' (fun _ => 0) (1 : MvPoly (n + 1) Int cmp) = 1 := by
  apply DensePoly.ext_coeff
  intro e
  rw [imageAt0_coeff, MvPoly.coeff_one]
  change _ = (DensePoly.C (1 : Int)).coeff e
  rw [DensePoly.coeff_C]
  cases e with
  | zero =>
      rw [ite_eq_left insertVar_zero_zero, ite_eq_left rfl]
  | succ e =>
      rw [ite_eq_right, ite_eq_right (Nat.succ_ne_zero e)]
      · rfl
      intro h
      have := congrArg (Mono.degreeOf i) h
      rw [MvPoly.degreeOf_insertVar, degreeOf_zero] at this
      exact Nat.succ_ne_zero e this


/-- Embedding univariate polynomials in the main variable is multiplicative. -/
theorem embedUni_mul (i : Fin (n + 1)) (F G : ZPoly) :
    embedUni (cmp := cmp) i cmp' (F * G) =
      embedUni (cmp := cmp) i cmp' F * embedUni (cmp := cmp) i cmp' G := by
  have hsupp : Supp (MainOnly i)
      (embedUni (cmp := cmp) i cmp' F * embedUni (cmp := cmp) i cmp' G) :=
    supp_mul (supp_embedUni i F) (supp_embedUni i G) (fun _ _ ha hb => mainOnly_mul ha hb)
  rw [eq_embedUni (cmp' := cmp') hsupp, imageAt0_mul, imageAt0_embedUni, imageAt0_embedUni]

/-- The embedding of the univariate polynomial `1` is `1`. -/
theorem embedUni_one (i : Fin (n + 1)) :
    embedUni (cmp := cmp) i cmp' (1 : ZPoly) = 1 := by
  have hsupp : Supp (MainOnly i) (1 : MvPoly (n + 1) Int cmp) := by
    intro u hu
    rw [MvPoly.coeff_one] at hu
    by_cases h : u = Mono.zero
    · subst u
      intro y
      exact degreeOf_zero _
    · rw [ite_eq_right h] at hu
      exact absurd rfl hu
  rw [eq_embedUni (cmp' := cmp') hsupp, imageAt0_one]

/-- The product of embedded univariate factors is the embedding of their
univariate product, so a univariate factorization lifts to the main variable. -/
theorem mvProduct_map_embedUni (i : Fin (n + 1)) (Fs : List ZPoly) :
    mvProduct (Fs.map (embedUni (cmp := cmp) i cmp')) =
      embedUni (cmp := cmp) i cmp' (uniProduct Fs) := by
  unfold mvProduct uniProduct
  have hgen : ∀ (acc : ZPoly),
      (Fs.map (embedUni (cmp := cmp) i cmp')).foldl (· * ·)
          (embedUni (cmp := cmp) i cmp' acc) =
        embedUni (cmp := cmp) i cmp' (Fs.foldl zMul acc) := by
    induction Fs with
    | nil => intro acc; rfl
    | cons F Fs ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons]
        rw [← embedUni_mul, ← ih, zMul_eq]
  rw [← hgen, embedUni_one]


/-- Seeding a nonzero univariate factor with its own integer leading coefficient
is the plain embedding of that factor. -/
theorem seed_eq_embedUni (i : Fin (n + 1)) (F : ZPoly) (hF : F.size ≠ 0) :
    seed (cmp := cmp) i cmp' (MvPoly.C F.leadingCoeff) F =
      embedUni (cmp := cmp) i cmp' F := by
  unfold seed embedUni
  rw [ite_eq_right hF]
  dsimp only
  congr 1
  apply DensePoly.ext_coeff
  intro e
  rw [DensePoly.coeff_ofCoeffs, DensePoly.coeff_ofCoeffs, Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  by_cases he : e < F.size
  · rw [dite_eq_left he, Option.getD_some]
    have hget : F.toArray[e]? = some (F.coeff e) := by
      rw [Array.getElem?_eq_getElem (by simpa using he)]
      congr 1
      rw [← DensePoly.toArray_getD, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by simpa using he)]
      rfl
    rw [hget, Option.map_some, Option.getD_some]
    by_cases htop : e + 1 = F.size
    · rw [ite_eq_left htop, DensePoly.leadingCoeff_eq_coeff_last F (by omega)]
      congr 2
      omega
    · rw [ite_eq_right htop]
  · rw [dite_eq_right he, Option.getD_none]
    have hget : F.toArray[e]? = none := by
      apply Array.getElem?_eq_none
      simp
      omega
    rw [hget, Option.map_none, Option.getD_none]

end Formulas

/-! # Consequences of the coordinate laws -/

section ShiftFacts

variable {n : Nat} {cmp' : Mono n → Mono n → Ordering} [IsMonomialOrder cmp']

/-- The constant term of a translated polynomial is its value at the
translation point. -/
theorem coeff_zero_shiftAll (a : Fin n → Int) (L : MvPoly n Int cmp') :
    MvPoly.coeff Mono.zero (shiftAll a L) = MvPoly.eval a L := by
  let i : Fin (n + 1) := 0
  let P : MvPoly (n + 1) Int Mono.lex :=
    MvPoly.ofUnivariate (cmp := Mono.lex) i cmp' (DensePoly.C L)
  have hlc : lcIn i cmp' P = L := by
    unfold lcIn P
    rw [MvPoly.toUnivariate_ofUnivariate, DensePoly.leadingCoeff_C]
  have hdeg : MvPoly.degreeOf i P = 0 := by
    unfold P
    rw [degreeOf_ofUnivariate, DensePoly.natDegree_C]
  have hdeg' : MvPoly.degreeOf i (shift i a P) = 0 := by
    rw [degreeOf_shift, hdeg]
  have h1 := lcIn_shift i cmp' a P
  rw [hlc] at h1
  rw [← h1, lcIn_coeff, hdeg', ← imageAt0_coeff (cmp' := cmp'), imageAt_shift,
    imageAt_coeff, MvPoly.evalHorner_eq]
  unfold P
  rw [MvPoly.toUnivariate_ofUnivariate, DensePoly.coeff_C, ite_eq_left rfl]

end ShiftFacts

end Hex.MvHensel.Frame
