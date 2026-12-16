/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import HexBasic.Fold
public import HexMvGcd.Cert

@[expose] public section

/-!
Ring-homomorphism tools for the coordinate laws of multivariate Hensel
lifting.

The dense half defines the Taylor translation `taylor z q = q(X + z)` through
Horner evaluation, so its ring laws are inherited from evaluation.  The
multivariate half proves that two ring homomorphisms out of `MvPoly n Int cmp`
agree once they agree on constants and variables, together with the
generator values of the recursive univariate view.
-/

namespace Hex.MvHensel

open Hex
open Hex.MvPoly

/-! # Dense polynomials -/

section Dense

variable {S : Type} [Lean.Grind.CommRing S] [DecidableEq S]

/-- Horner evaluation of a low-to-high coefficient list. -/
def horner : List S → S → S
  | [], _ => 0
  | c :: cs, y => c + y * horner cs y

/-- A dense constant is the degree-zero monomial with that coefficient. -/
theorem C_eq_monomial (c : S) : DensePoly.C c = DensePoly.monomial 0 c := by
  apply DensePoly.ext_coeff
  intro k
  rw [DensePoly.coeff_C, DensePoly.coeff_monomial]

/-- The dense constant embedding `c ↦ C c` is multiplicative. -/
theorem C_mul (a b : S) :
    DensePoly.C (a * b) = DensePoly.C a * DensePoly.C b := by
  rw [C_eq_monomial, C_eq_monomial, C_eq_monomial,
    DensePoly.monomial_mul_monomial]

/-- The dense constant embedding `c ↦ C c` is additive. -/
theorem C_add (a b : S) :
    DensePoly.C (a + b) = DensePoly.C a + DensePoly.C b := by
  apply DensePoly.ext_coeff
  intro k
  rw [DensePoly.coeff_add_semiring, DensePoly.coeff_C, DensePoly.coeff_C,
    DensePoly.coeff_C]
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ite_false]
    exact (Lean.Grind.Semiring.add_zero (0 : S)).symm

/-- The dense constant embedding sends `0` to the zero polynomial. -/
theorem C_zero : DensePoly.C (0 : S) = 0 := by
  apply DensePoly.ext_coeff
  intro k
  rw [DensePoly.coeff_C, DensePoly.coeff_zero]
  by_cases hk : k = 0 <;> simp [hk] <;> rfl

/-- The dense constant embedding sends `1` to the unit polynomial. -/
theorem C_one : DensePoly.C (1 : S) = 1 := rfl

/-- The dense variable `X`. -/
abbrev dX : DensePoly S := DensePoly.monomial 1 1

/-- Multiplying by the variable `X` shifts the coefficient array up by one place. -/
theorem dX_mul (q : DensePoly S) :
    dX * q = DensePoly.shift 1 q :=
  DensePoly.monomial_one_mul_poly_eq_shift 1 q

/-- Building a dense polynomial from `c :: cs` gives `C c + X * ofList cs`, the
Horner recursion on coefficient lists. -/
theorem ofList_cons (c : S) (cs : List S) :
    DensePoly.ofList (c :: cs) =
      DensePoly.C c + dX * DensePoly.ofList cs := by
  apply DensePoly.ext_coeff
  intro k
  rw [DensePoly.coeff_add_semiring, dX_mul, DensePoly.coeff_shift,
    DensePoly.coeff_C, DensePoly.coeff_ofList, DensePoly.coeff_ofList]
  cases k with
  | zero =>
      simp only [List.getD_cons_zero, ite_true]
      exact (Lean.Grind.Semiring.add_zero c).symm
  | succ k =>
      simp only [List.getD_cons_succ, Nat.succ_ne_zero, ite_false,
        Nat.add_sub_cancel]
      exact (by grind : ∀ x : S, x = 0 + x) _

/-- A dense polynomial built from a coefficient list is the Horner evaluation of the
constant coefficients at `X`. -/
theorem ofList_eq_horner (L : List S) :
    DensePoly.ofList L = horner (L.map DensePoly.C) dX := by
  induction L with
  | nil => rfl
  | cons c cs ih =>
      rw [ofList_cons, List.map_cons, horner, ih]

/-- Evaluating the dense polynomial of a coefficient list `L` at `y` is the Horner
evaluation of `L` at `y`. -/
theorem eval_ofList (L : List S) (y : S) :
    DensePoly.eval (DensePoly.ofList L) y = horner L y := by
  induction L with
  | nil => rfl
  | cons c cs ih =>
      rw [ofList_cons, DensePoly.eval_add_semiring,
        DensePoly.eval_mul_commring, DensePoly.eval_C_semiring,
        DensePoly.eval_monomial_semiring, ih, horner]
      grind

omit [DecidableEq S] in
/-- Horner evaluation of a concatenation splits as
`horner (A ++ B) y = horner A y + y ^ A.length * horner B y`. -/
theorem horner_append (A B : List S) (y : S) :
    horner (A ++ B) y = horner A y + y ^ A.length * horner B y := by
  induction A with
  | nil =>
      simp only [List.nil_append, horner, List.length_nil]
      grind
  | cons a A ih =>
      simp only [List.cons_append, horner, ih, List.length_cons]
      grind

/-- Coefficientwise constant embedding of a dense polynomial. -/
def liftC (q : DensePoly S) : DensePoly (DensePoly S) :=
  denseMapCoeffs DensePoly.C q

/-- The coefficientwise constant embedding `liftC q` is the dense polynomial on the
list of constants `C c` for the coefficients `c` of `q`. -/
theorem liftC_eq (q : DensePoly S) :
    liftC q = DensePoly.ofList (q.toList.map DensePoly.C) := by
  apply DensePoly.ext_coeff
  intro k
  rw [liftC, coeff_denseMapCoeffs _ C_zero, DensePoly.coeff_ofList]
  rw [← DensePoly.toList_getD_eq_coeff]
  generalize q.toList = L
  induction L generalizing k with
  | nil => exact C_zero
  | cons c cs ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih k

/-- The Taylor translation `q ↦ q(X + z)`. -/
noncomputable def taylor (z : S) (q : DensePoly S) : DensePoly S :=
  DensePoly.eval (liftC q) (dX + DensePoly.C z)

/-- The Taylor shift `taylor z q` is the Horner evaluation of the constant
coefficients of `q` at `X + C z`; this is the form its ring laws are proved from. -/
theorem taylor_eq_horner (z : S) (q : DensePoly S) :
    taylor z q = horner (q.toList.map DensePoly.C) (dX + DensePoly.C z) := by
  rw [taylor, liftC_eq, eval_ofList]

/-- The Taylor shift `q ↦ q(X + z)` is additive. -/
theorem taylor_add (z : S) (p q : DensePoly S) :
    taylor z (p + q) = taylor z p + taylor z q := by
  rw [taylor, liftC, denseMapCoeffs_add _ C_zero C_add,
    DensePoly.eval_add_semiring]
  rfl

/-- The Taylor shift `q ↦ q(X + z)` is multiplicative, so factorizations survive
translation of the main variable. -/
theorem taylor_mul (z : S) (p q : DensePoly S) :
    taylor z (p * q) = taylor z p * taylor z q := by
  rw [taylor, liftC, denseMapCoeffs_mul _ C_zero C_add C_mul,
    DensePoly.eval_mul_commring]
  rfl

/-- The coefficientwise constant embedding sends `C c` to `C (C c)`. -/
theorem liftC_C (c : S) : liftC (DensePoly.C c) = DensePoly.C (DensePoly.C c) := by
  apply DensePoly.ext_coeff
  intro k
  rw [liftC, coeff_denseMapCoeffs _ C_zero, DensePoly.coeff_C,
    DensePoly.coeff_C]
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ite_false]
    exact C_zero

/-- The Taylor shift fixes constants. -/
theorem taylor_C (z c : S) : taylor z (DensePoly.C c) = DensePoly.C c := by
  rw [taylor, liftC_C, DensePoly.eval_C_semiring]

/-- The Taylor shift of the zero polynomial is zero. -/
theorem taylor_zero (z : S) : taylor z (0 : DensePoly S) = 0 := by
  have h := taylor_C z 0
  rwa [C_zero] at h

/-- The Taylor shift by `z` sends the variable `X` to `X + C z`. -/
theorem taylor_dX (z : S) : taylor z dX = dX + DensePoly.C z := by
  have hlift : liftC (dX : DensePoly S) = DensePoly.monomial 1 1 := by
    apply DensePoly.ext_coeff
    intro k
    rw [liftC, coeff_denseMapCoeffs _ C_zero, DensePoly.coeff_monomial,
      DensePoly.coeff_monomial]
    by_cases hk : k = 1
    · simp [hk]
      rfl
    · simp only [hk, ite_false]
      exact C_zero
  rw [taylor, hlift, DensePoly.eval_monomial_semiring]
  grind

/-- Translation by zero is the identity. -/
theorem taylor_origin (q : DensePoly S) : taylor 0 q = q := by
  rw [taylor_eq_horner, C_zero]
  have h0 : (dX : DensePoly S) + 0 = dX := Lean.Grind.Semiring.add_zero _
  rw [h0, ← ofList_eq_horner, DensePoly.ofList_toList]

/-- A dense polynomial whose coefficients vanish from `m` on has at most `m`
stored coefficients. -/
theorem size_le_of_coeff {q : DensePoly S} {m : Nat}
    (h : ∀ k, m ≤ k → q.coeff k = 0) : q.size ≤ m := by
  by_cases hle : q.size ≤ m
  · exact hle
  · exfalso
    have hpos : 0 < q.size := by omega
    exact DensePoly.coeff_last_ne_zero_of_pos_size q hpos (h _ (by omega))

/-- The stored size of a dense sum is at most the larger of the two summands' sizes. -/
theorem size_add_le (p q : DensePoly S) :
    (p + q).size ≤ max p.size q.size := by
  apply size_le_of_coeff
  intro k hk
  rw [DensePoly.coeff_add_semiring,
    DensePoly.coeff_eq_zero_of_size_le p (by omega),
    DensePoly.coeff_eq_zero_of_size_le q (by omega)]
  exact Lean.Grind.Semiring.add_zero 0

/-- Horner evaluation of a list of constants at `X + C z` produces a dense polynomial
with at most `L.length` stored coefficients. -/
theorem size_horner_le (z : S) (L : List S) :
    (horner (L.map DensePoly.C) (dX + DensePoly.C z)).size ≤ L.length := by
  have hY : (dX + DensePoly.C z : DensePoly S).size ≤ 2 := by
    apply size_le_of_coeff
    intro k hk
    rw [DensePoly.coeff_add_semiring, DensePoly.coeff_monomial,
      DensePoly.coeff_C]
    have h1 : k ≠ 1 := by omega
    have h0 : k ≠ 0 := by omega
    simp only [h1, h0, ite_false]
    exact Lean.Grind.Semiring.add_zero 0
  induction L with
  | nil =>
      simp only [List.map_nil, horner, List.length_nil]
      exact Nat.le_of_eq DensePoly.size_zero
  | cons c cs ih =>
      simp only [List.map_cons, horner, List.length_cons]
      refine Nat.le_trans (size_add_le _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
      · exact Nat.le_trans (DensePoly.size_C_le_one c) (by omega)
      · refine Nat.le_trans (DensePoly.size_mul_le _ _) ?_
        omega

/-- The Taylor shift does not increase the stored size, so it preserves degree bounds. -/
theorem size_taylor_le (z : S) (q : DensePoly S) :
    (taylor z q).size ≤ q.size := by
  rw [taylor_eq_horner]
  have h := size_horner_le z q.toList
  rwa [DensePoly.length_toList] at h

end Dense


/-! # Coordinates of the recursive view -/

section Coordinates

variable {n : Nat}

/-- Remove the distinguished position `i` from an index `j ≠ i`.

This is the index-level inverse of `i.succAbove`.  Keeping it explicit avoids
making the coordinate transform depend on Mathlib's equivalence API. -/
def remainingIndex (i j : Fin (n + 1)) (h : j ≠ i) : Fin n :=
  if hlt : j.val < i.val then
    ⟨j.val, by omega⟩
  else
    ⟨j.val - 1, by omega⟩

/-- Insert a remaining-variable index around the distinguished position.  This
is the Mathlib-free coordinate map denoted `Fin.succAbove i` in the SPEC. -/
def remainingVar (i : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if j.val < i.val then
    ⟨j.val, by omega⟩
  else
    ⟨j.val + 1, by omega⟩

/-- Re-inserting a removed non-main index recovers the original index. -/
@[simp] theorem remainingVar_remainingIndex (i j : Fin (n + 1)) (h : j ≠ i) :
    remainingVar i (remainingIndex i j h) = j := by
  unfold remainingIndex
  split
  case isTrue hlt =>
    unfold remainingVar
    rw [ite_eq_left hlt]
  case isFalse hnlt =>
    have hval : j.val ≠ i.val := by
      intro hv
      exact h (Fin.ext hv)
    have hinsert : ¬ (j.val - 1 < i.val) := by omega
    unfold remainingVar
    rw [ite_eq_right hinsert]
    apply Fin.ext
    simp
    omega

/-- Removing the index produced by `remainingVar` recovers it. -/
@[simp] theorem remainingIndex_remainingVar (i : Fin (n + 1)) (k : Fin n)
    (h : remainingVar i k ≠ i) :
    remainingIndex i (remainingVar i k) h = k := by
  apply Fin.ext
  unfold remainingIndex remainingVar
  by_cases hk : k.val < i.val
  · simp [hk]
  · have hne : ¬ (k.val + 1 < i.val) := by omega
    simp [hk, hne]

/-- An index produced by `remainingVar i` is never the distinguished index `i`. -/
theorem remainingVar_ne (i : Fin (n + 1)) (k : Fin n) :
    remainingVar i k ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  unfold remainingVar at hv
  split at hv <;> simp at hv <;> omega

/-- Inserting exponent `e` at position `i` into `m` gives `u` exactly when `e` is the
`i`-th exponent of `u` and `m` is `u` with position `i` removed. -/
theorem insertVar_eq_iff (i : Fin (n + 1)) (e : Nat) (m : Mono n)
    (u : Mono (n + 1)) :
    insertVar i e m = u ↔ e = Mono.degreeOf i u ∧ m = removeVar i u := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨rfl, rfl⟩
    exact insertVar_removeVar i u

/-- The zero monomial has exponent `0` in every variable. -/
@[simp] theorem degreeOf_monoZero (i : Fin (n + 1)) :
    Mono.degreeOf i (Mono.zero : Mono (n + 1)) = 0 :=
  Mono.getElem_zero i

/-- Removing a variable from the zero monomial gives the zero monomial. -/
@[simp] theorem removeVar_monoZero (i : Fin (n + 1)) :
    removeVar i (Mono.zero : Mono (n + 1)) = Mono.zero := by
  apply Vector.ext
  intro k hk
  simp [removeVar, Mono.zero]

/-- The exponent of variable `i` in the unit monomial `X j` is `1` if `i = j` and `0`
otherwise. -/
theorem degreeOf_unit {k : Nat} (i j : Fin k) :
    Mono.degreeOf i (Mono.unit j : Mono k) = if i = j then 1 else 0 :=
  Mono.getElem_unit j i

/-- Removing the variable `i` from the unit monomial `X i` gives the zero monomial. -/
@[simp] theorem removeVar_unit_self (i : Fin (n + 1)) :
    removeVar i (Mono.unit i : Mono (n + 1)) = Mono.zero := by
  apply Vector.ext
  intro k hk
  by_cases hlt : k < i.val
  · have hne : k ≠ i.val := by omega
    simp [removeVar, Mono.zero, Mono.unit, hlt, Fin.ext_iff, hne]
  · have hne : k + 1 ≠ i.val := by omega
    simp [removeVar, Mono.zero, Mono.unit, hlt, Fin.ext_iff, hne]

/-- Removing the variable `i` from the unit monomial `X j` with `j ≠ i` gives the unit
monomial of the corresponding remaining variable. -/
theorem removeVar_unit_ne (i j : Fin (n + 1)) (h : j ≠ i) :
    removeVar i (Mono.unit j : Mono (n + 1)) =
      Mono.unit (remainingIndex i j h) := by
  apply Vector.ext
  intro k hk
  have hji : j.val ≠ i.val := fun hv => h (Fin.ext hv)
  unfold remainingIndex
  by_cases hlt : k < i.val
  · by_cases hj : j.val < i.val
    · simp [removeVar, Mono.unit, hlt, hj, Fin.ext_iff]
    · have hkj : k ≠ j.val := by omega
      have hkj' : k ≠ j.val - 1 := by omega
      simp [removeVar, Mono.unit, hlt, hj, Fin.ext_iff, hkj, hkj']
  · by_cases hj : j.val < i.val
    · have hkj : k + 1 ≠ j.val := by omega
      have hkj' : k ≠ j.val := by omega
      simp [removeVar, Mono.unit, hlt, hj, Fin.ext_iff, hkj, hkj']
    · by_cases hkj : k + 1 = j.val
      · have hkj' : k = j.val - 1 := by omega
        have h1 : ¬ (j.val - 1 < i.val) := by omega
        have h2 : j.val - 1 + 1 = j.val := by omega
        subst hkj'
        simp [removeVar, Mono.unit, hj, Fin.ext_iff, h1, h2]
      · have hkj' : k ≠ j.val - 1 := by omega
        simp [removeVar, Mono.unit, hlt, hj, Fin.ext_iff, hkj, hkj']

end Coordinates

/-! # Generators of the recursive view -/

section Views

variable {n : Nat}
  {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  {cmp' : Mono n → Mono n → Ordering}
  [IsMonomialOrder cmp] [IsMonomialOrder cmp']

/-- The recursive univariate view `toUnivariate i` is injective, since `ofUnivariate`
is a left inverse. -/
theorem toU_inj (i : Fin (n + 1)) {p q : MvPoly (n + 1) Int cmp}
    (h : toUnivariate i cmp' p = toUnivariate i cmp' q) : p = q := by
  rw [← ofUnivariate_toUnivariate (cmp := cmp) i (cmp' := cmp') p, h,
    ofUnivariate_toUnivariate]

/-- Reassembling the zero univariate polynomial gives the zero multivariate polynomial. -/
theorem ofU_zero (i : Fin (n + 1)) :
    ofUnivariate (cmp := cmp) i cmp' (0 : DensePoly (MvPoly n Int cmp')) = 0 :=
  toU_inj (cmp' := cmp') i (by
    rw [toUnivariate_ofUnivariate, toUnivariate_zero])

/-- Reassembly `ofUnivariate i` from the recursive view is additive. -/
theorem ofU_add (i : Fin (n + 1)) (A B : DensePoly (MvPoly n Int cmp')) :
    ofUnivariate (cmp := cmp) i cmp' (A + B) =
      ofUnivariate i cmp' A + ofUnivariate i cmp' B :=
  toU_inj (cmp' := cmp') i (by
    rw [toUnivariate_add, toUnivariate_ofUnivariate,
      toUnivariate_ofUnivariate, toUnivariate_ofUnivariate])

/-- Reassembly `ofUnivariate i` from the recursive view is multiplicative. -/
theorem ofU_mul (i : Fin (n + 1)) (A B : DensePoly (MvPoly n Int cmp')) :
    ofUnivariate (cmp := cmp) i cmp' (A * B) =
      ofUnivariate i cmp' A * ofUnivariate i cmp' B :=
  toU_inj (cmp' := cmp') i (by
    rw [toUnivariate_mul, toUnivariate_ofUnivariate,
      toUnivariate_ofUnivariate, toUnivariate_ofUnivariate])

/-- The recursive view in variable `i` sends an integer constant `C c` to the dense
constant `C (C c)`. -/
theorem toU_C (i : Fin (n + 1)) (c : Int) :
    toUnivariate i cmp' (C c : MvPoly (n + 1) Int cmp) =
      DensePoly.C (C c) := by
  apply DensePoly.ext_coeff
  intro e
  apply MvPoly.ext
  intro m
  rw [toUnivariate_coeff, coeff_C, DensePoly.coeff_C]
  simp only [insertVar_eq_iff, degreeOf_monoZero, removeVar_monoZero]
  by_cases he : e = 0
  · simp [he, coeff_C]
  · simp only [he, false_and, ite_false]
    exact (coeff_zero m).symm

/-- The recursive view in variable `i` sends `X i` to the dense variable `X`. -/
theorem toU_X_self (i : Fin (n + 1)) :
    toUnivariate i cmp' (X i : MvPoly (n + 1) Int cmp) = dX := by
  apply DensePoly.ext_coeff
  intro e
  apply MvPoly.ext
  intro m
  rw [toUnivariate_coeff, coeff_X, DensePoly.coeff_monomial]
  simp only [insertVar_eq_iff, degreeOf_unit, removeVar_unit_self]
  by_cases he : e = 1
  · simp [he]
  · simp only [he, ite_true, false_and, ite_false]
    exact (coeff_zero m).symm

/-- The recursive view in variable `i` sends `X j` with `j ≠ i` to the dense constant
whose coefficient is the corresponding remaining variable. -/
theorem toU_X_ne (i j : Fin (n + 1)) (h : j ≠ i) :
    toUnivariate i cmp' (X j : MvPoly (n + 1) Int cmp) =
      DensePoly.C (X (remainingIndex i j h)) := by
  apply DensePoly.ext_coeff
  intro e
  apply MvPoly.ext
  intro m
  have hij : i ≠ j := fun hij => h hij.symm
  rw [toUnivariate_coeff, coeff_X, DensePoly.coeff_C]
  simp only [insertVar_eq_iff, degreeOf_unit, removeVar_unit_ne i j h]
  by_cases he : e = 0
  · simp [he, hij, coeff_X]
  · simp only [he, hij, ite_false, false_and]
    exact (coeff_zero m).symm

/-- Reassembling the dense constant `C (C c)` gives the integer constant `C c`. -/
theorem ofU_C (i : Fin (n + 1)) (c : Int) :
    ofUnivariate (cmp := cmp) i cmp' (DensePoly.C (C c)) = C c :=
  toU_inj (cmp' := cmp') i (by rw [toUnivariate_ofUnivariate, toU_C])

/-- Reassembling the dense variable `X` in position `i` gives the variable `X i`. -/
theorem ofU_dX (i : Fin (n + 1)) :
    ofUnivariate (cmp := cmp) i cmp' (dX : DensePoly (MvPoly n Int cmp')) =
      X i :=
  toU_inj (cmp' := cmp') i (by rw [toUnivariate_ofUnivariate, toU_X_self])

/-- Reassembling the dense constant on a remaining variable gives the corresponding
variable `X j` of the full ring. -/
theorem ofU_C_X (i j : Fin (n + 1)) (h : j ≠ i) :
    ofUnivariate (cmp := cmp) i cmp'
        (DensePoly.C (X (remainingIndex i j h) : MvPoly n Int cmp')) =
      X j :=
  toU_inj (cmp' := cmp') i (by rw [toUnivariate_ofUnivariate, toU_X_ne])

end Views


/-! # Generated arrays and the view degree -/

/-- Reading index `k` of `Array.ofFn f` with default `0` gives `f k` in range and `0`
beyond the size. -/
theorem arrayOfFn_getD {R : Type} [Zero R] {size : Nat}
    (f : Fin size → R) (k : Nat) :
    (Array.ofFn f).getD k 0 = if h : k < size then f ⟨k, h⟩ else 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases h : k < size
  · rw [dite_eq_left h, dite_eq_left h]
    rfl
  · rw [dite_eq_right h, dite_eq_right h]
    rfl

/-- A generated dense polynomial with nonzero last coefficient retains the
full generated size. -/
theorem size_ofFn_last {R : Type} [Zero R] [DecidableEq R]
    {size : Nat} (hsize : 0 < size) (f : Fin size → R)
    (hlast : f ⟨size - 1, by omega⟩ ≠ Zero.zero) :
    (DensePoly.ofCoeffs (Array.ofFn f)).size = size := by
  let p := DensePoly.ofCoeffs (Array.ofFn f)
  change p.size = size
  have hindex : size - 1 < size := by omega
  have hcoeff : p.coeff (size - 1) = f ⟨size - 1, hindex⟩ := by
    unfold p
    rw [DensePoly.coeff_ofCoeffs]
    exact (arrayOfFn_getD f (size - 1)).trans (by
      rw [dite_eq_left hindex])
  have hupper : p.size ≤ size := by
    exact Nat.le_trans (DensePoly.size_ofCoeffs_le _) (by simp)
  have hlower : size ≤ p.size := by
    by_cases h : size ≤ p.size
    · exact h
    · exfalso
      have hle : p.size ≤ size - 1 := by omega
      have hzero := DensePoly.coeff_eq_zero_of_size_le p hle
      apply hlast
      exact hcoeff.symm.trans hzero
  exact Nat.le_antisymm hupper hlower

/-- A nonzero last generated coefficient survives dense normalization as the
leading coefficient. -/
theorem leadingCoeff_ofFn_last {R : Type} [Zero R] [DecidableEq R]
    {size : Nat} (hsize : 0 < size) (f : Fin size → R)
    (hlast : f ⟨size - 1, by omega⟩ ≠ Zero.zero) :
    (DensePoly.ofCoeffs (Array.ofFn f)).leadingCoeff =
      f ⟨size - 1, by omega⟩ := by
  let p := DensePoly.ofCoeffs (Array.ofFn f)
  have hpSize : p.size = size := size_ofFn_last hsize f hlast
  have hindex : size - 1 < size := by omega
  have hcoeff : p.coeff (size - 1) = f ⟨size - 1, hindex⟩ := by
    unfold p
    rw [DensePoly.coeff_ofCoeffs]
    exact (arrayOfFn_getD f (size - 1)).trans (by
      rw [dite_eq_left hindex])
  change p.leadingCoeff = f ⟨size - 1, by omega⟩
  rw [DensePoly.leadingCoeff_eq_coeff_last p (by omega), hpSize, hcoeff]


section ViewDegree

variable {n : Nat} {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  [IsMonomialOrder cmp]

/-- Reassembly preserves the degree in the reinserted variable. -/
theorem degreeOf_ofUnivariate (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (q : DensePoly (MvPoly n Int cmp')) :
    MvPoly.degreeOf i (MvPoly.ofUnivariate (cmp := cmp) i cmp' q) =
      q.natDegree := by
  let p := MvPoly.ofUnivariate (cmp := cmp) i cmp' q
  by_cases hqzero : q.size = 0
  · have hq : q = 0 := (DensePoly.size_eq_zero_iff q).mp hqzero
    subst q
    simp [MvPoly.ofUnivariate]
  · have hqpos : 0 < q.size := Nat.pos_of_ne_zero hqzero
    have hdegree : q.natDegree = q.size - 1 :=
      DensePoly.natDegree_eq_size_sub_one q
    rw [hdegree]
    apply Nat.le_antisymm
    · rw [MvPoly.degreeOf_eq]
      rw [MvPoly.foldTerms_eq_foldl_termsList]
      change p.termsList.foldl
        (fun d term => max d (Mono.degreeOf i term.1)) 0 ≤ q.size - 1
      have hterm : ∀ term ∈ p.termsList,
          Mono.degreeOf i term.1 ≤ q.size - 1 := by
        intro term hmem
        have hcoeff := MvPoly.coeff_eq_of_mem_terms p hmem
        have hnonzero : term.2 ≠ 0 := by
          intro hzero
          have hmono : term.1 ∈ p.monomials := by
            unfold MvPoly.monomials
            exact List.mem_map.mpr ⟨term, hmem, rfl⟩
          exact ((MvPoly.mem_monomials_iff term.1 p).mp hmono)
            (hcoeff.trans hzero)
        have hview := MvPoly.ofUnivariate_coeff (cmp := cmp) i q
          (Mono.degreeOf i term.1) (MvPoly.removeVar i term.1)
        rw [MvPoly.insertVar_removeVar] at hview
        have hqcoeff : MvPoly.coeff (MvPoly.removeVar i term.1)
            (q.coeff (Mono.degreeOf i term.1)) ≠ 0 := by
          intro hzero
          apply hnonzero
          rw [← hcoeff, hview, hzero]
        have hlt : Mono.degreeOf i term.1 < q.size := by
          by_cases hlt : Mono.degreeOf i term.1 < q.size
          · exact hlt
          · have hzero := DensePoly.coeff_eq_zero_of_size_le q
              (Nat.le_of_not_gt hlt)
            rw [hzero] at hqcoeff
            exact False.elim (hqcoeff (MvPoly.coeff_zero _))
        omega
      have fold_le : ∀ (terms : List (Mono (n + 1) × Int))
          (init : Nat), init ≤ q.size - 1 →
          (∀ term ∈ terms, Mono.degreeOf i term.1 ≤ q.size - 1) →
          terms.foldl
            (fun d term => max d (Mono.degreeOf i term.1)) init ≤
            q.size - 1 := by
        intro terms init hinit hterms
        induction terms generalizing init with
        | nil => exact hinit
        | cons term terms ih =>
            simp only [List.foldl_cons]
            apply ih
            · exact Nat.max_le.mpr ⟨hinit,
                hterms term (List.mem_cons_self ..)⟩
            · intro next hnext
              exact hterms next (List.mem_cons_of_mem term hnext)
      exact fold_le p.termsList 0 (by omega) hterm
    · have htop := DensePoly.coeff_last_ne_zero_of_pos_size q hqpos
      cases hlead : (q.coeff (q.size - 1)).leadingTerm with
      | none =>
          exact False.elim (htop
            ((MvPoly.leadingTerm_eq_none_iff _).mp hlead))
      | some term =>
          rcases term with ⟨m, c⟩
          have hsome :=
            ((MvPoly.leadingTerm_eq_some_iff _ m c).mp hlead).1
          have hm : m ∈ (q.coeff (q.size - 1)).monomials :=
            (MvPoly.mem_monomials_iff_isSome m _).mpr (by
              rw [hsome]
              rfl)
          have hpcoeff := MvPoly.ofUnivariate_coeff (cmp := cmp) i q
            (q.size - 1) m
          have hpmono : MvPoly.insertVar i (q.size - 1) m ∈ p.monomials :=
            (MvPoly.mem_monomials_iff _ p).mpr (by
              change MvPoly.coeff (MvPoly.insertVar i (q.size - 1) m) p ≠ 0
              rw [hpcoeff]
              exact (MvPoly.mem_monomials_iff m _).mp hm)
          unfold MvPoly.monomials at hpmono
          rcases List.mem_map.mp hpmono with ⟨entry, hentry, hfirst⟩
          have hle := List.le_foldl_max_of_mem p.termsList
            (fun term => Mono.degreeOf i term.1) (init := 0) hentry
          rw [hfirst] at hle
          rw [MvPoly.degreeOf_eq]
          rw [MvPoly.foldTerms_eq_foldl_termsList]
          unfold p at hle
          simpa only [MvPoly.degreeOf_insertVar] using hle


/-- The degree in a variable is the degree of the recursive view. -/
theorem degreeOf_eq_natDegree (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (p : MvPoly (n + 1) Int cmp) :
    MvPoly.degreeOf i p = (toUnivariate i cmp' p).natDegree := by
  have h := degreeOf_ofUnivariate (cmp := cmp) i cmp' (toUnivariate i cmp' p)
  rwa [ofUnivariate_toUnivariate] at h

end ViewDegree

/-! # Coefficientwise maps -/

section Maps

variable {A B : Type} [Lean.Grind.CommRing A] [DecidableEq A]
  [Lean.Grind.CommRing B] [DecidableEq B] [BEq B] [LawfulBEq B]

omit [LawfulBEq B] [BEq B] in
/-- Mapping a zero-preserving `f` over the coefficient list and rebuilding gives the
coefficientwise map `denseMapCoeffs f q`. -/
theorem ofList_map (f : A → B) (hzero : f 0 = 0) (q : DensePoly A) :
    DensePoly.ofList (q.toArray.toList.map f) = denseMapCoeffs f q := by
  apply DensePoly.ext_coeff
  intro k
  rw [DensePoly.coeff_ofList, coeff_denseMapCoeffs f hzero]
  rw [← DensePoly.toList_getD_eq_coeff]
  change (q.toList.map f).getD k Zero.zero = f (q.toList.getD k Zero.zero)
  generalize q.toList = L
  induction L generalizing k with
  | nil => exact hzero.symm
  | cons c cs ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih k

omit [LawfulBEq B] [BEq B] in
/-- A zero-preserving coefficient map sends the constant `C c` to `C (f c)`. -/
theorem denseMap_C (f : A → B) (hzero : f 0 = 0) (c : A) :
    denseMapCoeffs f (DensePoly.C c) = DensePoly.C (f c) := by
  apply DensePoly.ext_coeff
  intro k
  rw [coeff_denseMapCoeffs f hzero, DensePoly.coeff_C, DensePoly.coeff_C]
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ite_false]
    exact hzero

omit [LawfulBEq B] [BEq B] in
/-- A coefficient map preserving `0` and `1` fixes the variable `X`. -/
theorem denseMap_dX (f : A → B) (hzero : f 0 = 0) (hone : f 1 = 1) :
    denseMapCoeffs f (dX : DensePoly A) = dX := by
  apply DensePoly.ext_coeff
  intro k
  rw [coeff_denseMapCoeffs f hzero, DensePoly.coeff_monomial,
    DensePoly.coeff_monomial]
  by_cases hk : k = 1
  · simp [hk, hone]
  · simp only [hk, ite_false]
    exact hzero

omit [LawfulBEq B] [BEq B] in
/-- A coefficientwise map does not increase the stored size of a dense polynomial. -/
theorem size_denseMap_le (f : A → B) (q : DensePoly A) :
    (denseMapCoeffs f q).size ≤ q.size := by
  unfold denseMapCoeffs
  exact Nat.le_trans (DensePoly.size_ofCoeffs_le _) (by simp)

omit [LawfulBEq B] [BEq B] in
/-- A coefficient map reflecting zero preserves the leading coefficient. -/
theorem leadingCoeff_denseMap (f : A → B) (hzero : f 0 = 0)
    (hinj : ∀ x, f x = 0 → x = 0) (q : DensePoly A) :
    (denseMapCoeffs f q).leadingCoeff = f q.leadingCoeff := by
  by_cases hq : q.size = 0
  · have hq0 : q = 0 := (DensePoly.size_eq_zero_iff q).mp hq
    subst hq0
    rw [denseMapCoeffs_zero f hzero, DensePoly.leadingCoeff_zero,
      DensePoly.leadingCoeff_zero, hzero]
  · have hpos : 0 < q.size := Nat.pos_of_ne_zero hq
    have hlast : f (q.coeff (q.size - 1)) ≠ Zero.zero := by
      intro h
      exact DensePoly.coeff_last_ne_zero_of_pos_size q hpos (hinj _ h)
    unfold denseMapCoeffs
    rw [leadingCoeff_ofFn_last hpos (fun k => f (q.coeff k)) hlast,
      DensePoly.leadingCoeff_eq_coeff_last q hpos]

end Maps

/-! # Evaluation -/

section Eval

variable {k : Nat} {ord : Mono k → Mono k → Ordering} [IsMonomialOrder ord]

/-- A polynomial is the sum of its terms. -/
theorem sum_terms (p : MvPoly k Int ord) :
    p = p.termsList.foldl (fun acc t => acc + monomial t.1 t.2) 0 := by
  have hof : (ofTerms p.termsList : MvPoly k Int ord) = p := by
    apply MvPoly.ext
    intro m
    rw [coeff_ofTerms, coeff_terms]
  have hfold : ∀ (ts : List (Mono k × Int)) (acc : MvPoly k Int ord),
      ts.foldl (fun p t => addMonomial p t.1 t.2) acc =
        ts.foldl (fun acc t => acc + monomial t.1 t.2) acc := by
    intro ts
    induction ts with
    | nil => intro acc; rfl
    | cons t ts ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [addMonomial_eq, ih]
  calc
    p = ofTerms p.termsList := hof.symm
    _ = _ := hfold _ _

/-- Additive induction over the terms of a polynomial. -/
theorem sum_induction {P : MvPoly k Int ord → Prop} (h0 : P 0)
    (hm : ∀ m c, P (monomial m c)) (hadd : ∀ a b, P a → P b → P (a + b))
    (p : MvPoly k Int ord) : P p := by
  rw [sum_terms p]
  have hfold : ∀ (ts : List (Mono k × Int)) acc, P acc →
      P (ts.foldl (fun acc t => acc + monomial t.1 t.2) acc) := by
    intro ts
    induction ts with
    | nil => intro acc h; exact h
    | cons t ts ih => intro acc h; exact ih _ (hadd _ _ h (hm _ _))
  exact hfold _ _ h0

/-- Evaluating the zero polynomial at any point gives `0`. -/
theorem eval_zero (x : Fin k → Int) :
    MvPoly.eval x (0 : MvPoly k Int ord) = 0 :=
  eval₂_zero id x rfl

/-- Evaluation at a point `x : Fin k → Int` is additive. -/
theorem eval_add (x : Fin k → Int) (p q : MvPoly k Int ord) :
    MvPoly.eval x (p + q) = MvPoly.eval x p + MvPoly.eval x q :=
  eval₂_add id x rfl (fun _ _ => rfl) p q

/-- Evaluating the monomial `c * x^m` at `x` gives `c` times the product of the
powers `x j ^ m j`. -/
theorem eval_monomial (x : Fin k → Int) (m : Mono k) (c : Int) :
    MvPoly.eval x (monomial m c : MvPoly k Int ord) = c * Mono.prod x m := by
  rw [eval_eq, termsList_monomial]
  by_cases hc : c = 0
  · simp [hc]
  · simp [hc]

/-- Evaluation at a point `x : Fin k → Int` is multiplicative, so evaluation is a ring
homomorphism; this is what lets a factorization specialize to the evaluation point. -/
theorem eval_mul (x : Fin k → Int) (p q : MvPoly k Int ord) :
    MvPoly.eval x (p * q) = MvPoly.eval x p * MvPoly.eval x q := by
  have hmono : ∀ m c (q : MvPoly k Int ord),
      MvPoly.eval x ((monomial m c : MvPoly k Int ord) * q) =
        MvPoly.eval x (monomial m c : MvPoly k Int ord) *
          MvPoly.eval x q := by
    intro m c q
    induction q using sum_induction with
    | h0 => rw [MvPoly.mul_zero, eval_zero, Int.mul_zero]
    | hm m' c' =>
        rw [monomial_mul_monomial, eval_monomial, eval_monomial,
          eval_monomial, Mono.prod_mul]
        grind
    | hadd a b ha hb =>
        rw [MvPoly.mul_add, eval_add, eval_add, ha, hb, Int.mul_add]
  induction p using sum_induction with
  | h0 => rw [MvPoly.zero_mul, eval_zero, Int.zero_mul]
  | hm m c => exact hmono m c q
  | hadd a b ha hb =>
      rw [MvPoly.add_mul, eval_add, eval_add, ha, hb, Int.add_mul]

/-- Evaluating an integer constant gives the constant. -/
theorem eval_C (x : Fin k → Int) (c : Int) :
    MvPoly.eval x (C c : MvPoly k Int ord) = c := by
  rw [C, eval_monomial, Mono.prod_zero, Int.mul_one]

/-- Evaluating the variable `X j` at `x` gives the coordinate `x j`. -/
theorem eval_X (x : Fin k → Int) (j : Fin k) :
    MvPoly.eval x (X j : MvPoly k Int ord) = x j := by
  have h := Mono.prod_scale_unit x 1 j
  rw [Mono.one_scale] at h
  rw [X, eval_monomial, h, Int.one_mul, Int.pow_one]

end Eval

/-- The multivariate constant embedding `c ↦ C c` is additive. -/
theorem MvC_add {k : Nat} {ord : Mono k → Mono k → Ordering}
    [IsMonomialOrder ord] (x y : Int) :
    (C (x + y) : MvPoly k Int ord) = C x + C y := by
  apply MvPoly.ext
  intro m
  rw [coeff_add, coeff_C, coeff_C, coeff_C]
  by_cases hm : m = Mono.zero
  · simp [hm]
  · simp [hm]

/-! # Extension of ring homomorphisms -/

private theorem hom_zero {A T : Type} [Add A] [Zero A] [Lean.Grind.CommRing T]
    (f : A → T) (hadd : ∀ p q, f (p + q) = f p + f q) (h00 : (0 : A) + 0 = 0) :
    f 0 = 0 := by
  have h := hadd 0 0
  rw [h00] at h
  grind

/-- Two additive and multiplicative maps from integer multivariate polynomials to a commutative
ring that agree on constants and variables agree everywhere. -/
private theorem hom_ext_aux {T : Type} [Lean.Grind.CommRing T] (n : Nat) :
    ∀ {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
      (φ ψ : MvPoly n Int cmp → T),
      (∀ p q, φ (p + q) = φ p + φ q) → (∀ p q, ψ (p + q) = ψ p + ψ q) →
      (∀ p q, φ (p * q) = φ p * φ q) → (∀ p q, ψ (p * q) = ψ p * ψ q) →
      (∀ c, φ (C c) = ψ (C c)) → (∀ j, φ (X j) = ψ (X j)) →
      ∀ p, φ p = ψ p := by
  induction n with
  | zero =>
      intro cmp _ φ ψ _ _ _ _ hC _ p
      have hv : p.vars = [] := by
        cases hvars : p.vars with
        | nil => rfl
        | cons x _ => exact x.elim0
      rw [eq_C_of_vars_eq_nil p hv]
      exact hC _
  | succ n ih =>
      intro cmp _ φ ψ hφa hψa hφm hψm hC hX p
      let emb : MvPoly n Int Mono.lex → MvPoly (n + 1) Int cmp :=
        fun c => ofUnivariate (cmp := cmp) 0 Mono.lex (DensePoly.C c)
      have hemb_add : ∀ a b, emb (a + b) = emb a + emb b := by
        intro a b
        simp only [emb]
        rw [C_add, ofU_add]
      have hemb_mul : ∀ a b, emb (a * b) = emb a * emb b := by
        intro a b
        simp only [emb]
        rw [C_mul, ofU_mul]
      have hlow : ∀ c, φ (emb c) = ψ (emb c) := by
        apply ih (fun c => φ (emb c)) (fun c => ψ (emb c))
        · intro a b
          simp only [hemb_add, hφa]
        · intro a b
          simp only [hemb_add, hψa]
        · intro a b
          simp only [hemb_mul, hφm]
        · intro a b
          simp only [hemb_mul, hψm]
        · intro c
          simp only [emb]
          rw [ofU_C]
          exact hC c
        · intro k
          simp only [emb]
          have hne : k.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero k
          have hk : remainingIndex 0 k.succ hne = k := by
            apply Fin.ext
            simp [remainingIndex]
          have h := ofU_C_X (cmp := cmp) (cmp' := Mono.lex) 0 k.succ hne
          rw [hk] at h
          rw [h]
          exact hX _
      have hlist : ∀ L : List (MvPoly n Int Mono.lex),
          φ (ofUnivariate (cmp := cmp) 0 Mono.lex (DensePoly.ofList L)) =
            ψ (ofUnivariate (cmp := cmp) 0 Mono.lex (DensePoly.ofList L)) := by
        intro L
        induction L with
        | nil =>
            rw [DensePoly.ofList_nil, ofU_zero,
              hom_zero φ hφa (MvPoly.add_zero _),
              hom_zero ψ hψa (MvPoly.add_zero _)]
        | cons c cs ihL =>
            rw [ofList_cons, ofU_add, ofU_mul, ofU_dX, hφa, hψa, hφm, hψm,
              ihL, hX]
            exact congrArg (· + _) (hlow c)
      rw [← ofUnivariate_toUnivariate (cmp := cmp) 0 (cmp' := Mono.lex) p,
        ← DensePoly.ofList_toList (toUnivariate 0 Mono.lex p)]
      exact hlist _

/-- Two ring homomorphisms out of an integer multivariate polynomial ring
agree once they agree on constants and variables. -/
theorem hom_ext {T : Type} [Lean.Grind.CommRing T] {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    (φ ψ : MvPoly n Int cmp → T)
    (hφa : ∀ p q, φ (p + q) = φ p + φ q) (hψa : ∀ p q, ψ (p + q) = ψ p + ψ q)
    (hφm : ∀ p q, φ (p * q) = φ p * φ q) (hψm : ∀ p q, ψ (p * q) = ψ p * ψ q)
    (hC : ∀ c, φ (C c) = ψ (C c)) (hX : ∀ j, φ (X j) = ψ (X j))
    (p : MvPoly n Int cmp) : φ p = ψ p :=
  hom_ext_aux n φ ψ hφa hψa hφm hψm hC hX p


end Hex.MvHensel
