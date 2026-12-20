/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexPoly.Instances
public import HexPolyZ.IntegerPolynomial

public section

/-!
# Kernel-reduced polynomial identities on raw coefficient lists

The replay checkers validate supplied polynomial identities such as
`l·a = q·b − r·c`. Comparing `DensePoly` expressions makes the kernel unfold
generic instances, trim every intermediate result and index arrays. Here each
side is computed on raw ascending `List Int` coefficients, with no
normalization, and compared up to trailing zeros.

The kernel-facing operations are `List.rec`/`Int.rec` folds over raw `Int` and
`Nat` operations. Each has a match-compiled twin used by compiled code through
`@[csimp]`. `denote l = DensePoly.ofList l` interprets a list, and the
`denote_*` lemmas show that the operations agree with the `DensePoly`
operations, so `eq a b = true` proves `denote a = denote b`.
-/

namespace Hex.RCF

namespace CoeffList

/-! ## Kernel-facing operations -/

/-- Raw integer equality. -/
@[expose]
noncomputable def intEq (a b : Int) : Bool :=
  Int.rec (fun m => Int.rec (fun n => Nat.beq m n) (fun _ => false) b)
    (fun m => Int.rec (fun _ => false) (fun n => Nat.beq m n) b) a

/-- Every entry is zero. -/
@[expose]
noncomputable def allZero : List Int → Bool :=
  List.rec true fun a _ r => Bool.and (intEq a 0) r

/-- Equality up to trailing zeros. -/
@[expose]
noncomputable def eq : List Int → List Int → Bool :=
  List.rec allZero fun a as r b =>
    List.rec (motive := fun _ => Bool) (allZero (a :: as))
      (fun b0 bs _ => Bool.and (intEq a b0) (r bs)) b

/-- Coefficientwise sum. -/
@[expose]
noncomputable def add : List Int → List Int → List Int :=
  List.rec (fun b => b) fun a as r b =>
    List.rec (motive := fun _ => List Int) (a :: as)
      (fun b0 bs _ => Int.add a b0 :: r bs) b

/-- Scalar multiple. -/
@[expose]
noncomputable def scale (c : Int) : List Int → List Int :=
  List.rec [] fun a _ r => Int.mul c a :: r

/-- Coefficientwise difference. -/
@[expose]
noncomputable def sub (a b : List Int) : List Int :=
  add a (scale (Int.negSucc 0) b)

/-- Schoolbook product: `(a₀ + x·a') · b = a₀·b + x·(a'·b)`. -/
@[expose]
noncomputable def mul : List Int → List Int → List Int :=
  List.rec (fun _ => []) fun a _ r b => add (scale a b) (Int.ofNat 0 :: r b)

/-- Coefficients `i·cᵢ, (i+1)·cᵢ₊₁, …` of a list starting at degree `i`. -/
@[expose]
noncomputable def derivFrom : List Int → Nat → List Int :=
  List.rec (fun _ => []) fun c _ r i => Int.mul (Int.ofNat i) c :: r (Nat.succ i)

/-- Formal derivative. -/
@[expose]
noncomputable def deriv : List Int → List Int :=
  List.rec [] fun _ cs _ => derivFrom cs 1

/-- Product of a list of coefficient lists. -/
@[expose]
noncomputable def prod : List (List Int) → List Int :=
  List.rec [Int.ofNat 1] fun a _ r => mul a r

/-! ## Compiled twins -/

/-- Compiled twin of `allZero`. -/
@[expose]
def allZeroImpl : List Int → Bool
  | [] => true
  | a :: as => a == 0 && allZeroImpl as

/-- Compiled twin of `eq`. -/
@[expose]
def eqImpl : List Int → List Int → Bool
  | [], b => allZeroImpl b
  | a :: as, [] => allZeroImpl (a :: as)
  | a :: as, b :: bs => a == b && eqImpl as bs

/-- Compiled twin of `add`. -/
@[expose]
def addImpl : List Int → List Int → List Int
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: addImpl as bs

/-- Compiled twin of `scale`. -/
@[expose]
def scaleImpl (c : Int) (l : List Int) : List Int := l.map (c * ·)

/-- Compiled twin of `mul`. -/
@[expose]
def mulImpl : List Int → List Int → List Int
  | [], _ => []
  | a :: as, b => addImpl (scaleImpl a b) (0 :: mulImpl as b)

/-- Compiled twin of `derivFrom`. -/
@[expose]
def derivFromImpl : List Int → Nat → List Int
  | [], _ => []
  | c :: cs, i => (i : Int) * c :: derivFromImpl cs (i + 1)

/-- Compiled twin of `deriv`. -/
@[expose]
def derivImpl : List Int → List Int
  | [] => []
  | _ :: cs => derivFromImpl cs 1

/-- Compiled twin of `prod`. -/
@[expose]
def prodImpl : List (List Int) → List Int
  | [] => [1]
  | a :: as => mulImpl a (prodImpl as)

/-! ## Twin equalities -/

/-- Raw integer equality is `==`. -/
theorem intEq_eq_intEqImpl (a b : Int) : intEq a b = (a == b) := by
  rcases a with m | m <;> rcases b with n | n
  · show Nat.beq m n = _
    cases hb : Nat.beq m n
    · exact (beq_eq_false_iff_ne.mpr
        (fun e => Nat.ne_of_beq_eq_false hb (Int.ofNat.inj e))).symm
    · rw [Nat.eq_of_beq_eq_true hb]; simp
  · show false = _
    exact (beq_eq_false_iff_ne.mpr (fun e => Int.noConfusion e)).symm
  · show false = _
    exact (beq_eq_false_iff_ne.mpr (fun e => Int.noConfusion e)).symm
  · show Nat.beq m n = _
    cases hb : Nat.beq m n
    · exact (beq_eq_false_iff_ne.mpr
        (fun e => Nat.ne_of_beq_eq_false hb (Int.negSucc.inj e))).symm
    · rw [Nat.eq_of_beq_eq_true hb]; simp

/-- `allZero` equals its compiled twin. -/
theorem allZero_eq_allZeroImpl : ∀ l, allZero l = allZeroImpl l
  | [] => rfl
  | a :: as => by
      show Bool.and (intEq a 0) (allZero as) = _
      rw [intEq_eq_intEqImpl, allZero_eq_allZeroImpl as]; rfl

/-- `eq` equals its compiled twin. -/
theorem eq_eq_eqImpl : ∀ a b, eq a b = eqImpl a b
  | [], b => allZero_eq_allZeroImpl b
  | a :: as, [] => allZero_eq_allZeroImpl (a :: as)
  | a :: as, b :: bs => by
      show Bool.and (intEq a b) (eq as bs) = _
      rw [intEq_eq_intEqImpl, eq_eq_eqImpl as bs]; rfl

/-- `add` equals its compiled twin. -/
theorem add_eq_addImpl : ∀ a b, add a b = addImpl a b
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      show Int.add a b :: add as bs = _
      rw [add_eq_addImpl as bs]; rfl

/-- `scale` equals its compiled twin. -/
theorem scale_eq_scaleImpl (c : Int) : ∀ l, scale c l = scaleImpl c l
  | [] => rfl
  | a :: as => by
      show Int.mul c a :: scale c as = _
      rw [scale_eq_scaleImpl c as]; rfl

/-- `mul` equals its compiled twin. -/
theorem mul_eq_mulImpl : ∀ a b, mul a b = mulImpl a b
  | [], _ => rfl
  | a :: as, b => by
      show add (scale a b) (Int.ofNat 0 :: mul as b) = _
      rw [add_eq_addImpl, scale_eq_scaleImpl, mul_eq_mulImpl as b]; rfl

/-- `derivFrom` equals its compiled twin. -/
theorem derivFrom_eq_derivFromImpl : ∀ l i, derivFrom l i = derivFromImpl l i
  | [], _ => rfl
  | c :: cs, i => by
      show Int.mul (Int.ofNat i) c :: derivFrom cs (Nat.succ i) = _
      rw [derivFrom_eq_derivFromImpl cs]; rfl

/-- `deriv` equals its compiled twin. -/
theorem deriv_eq_derivImpl : ∀ l, deriv l = derivImpl l
  | [] => rfl
  | _ :: cs => derivFrom_eq_derivFromImpl cs 1

/-- `prod` equals its compiled twin. -/
theorem prod_eq_prodImpl : ∀ l, prod l = prodImpl l
  | [] => rfl
  | a :: as => by
      show mul a (prod as) = _
      rw [mul_eq_mulImpl, prod_eq_prodImpl as]; rfl

/-- Compiled twin of `sub`. -/
@[expose]
def subImpl (a b : List Int) : List Int := addImpl a (scaleImpl (-1) b)

/-- `sub` equals its compiled twin. -/
theorem sub_eq_subImpl (a b : List Int) : sub a b = subImpl a b := by
  show add a (scale _ b) = _
  rw [add_eq_addImpl, scale_eq_scaleImpl]; rfl

/-- Compiled `eq`. -/
@[csimp] theorem eq_eq_impl : @eq = @eqImpl := by funext a b; exact eq_eq_eqImpl a b
/-- Compiled `add`. -/
@[csimp] theorem add_eq_impl : @add = @addImpl := by funext a b; exact add_eq_addImpl a b
/-- Compiled `sub`. -/
@[csimp] theorem sub_eq_impl : @sub = @subImpl := by funext a b; exact sub_eq_subImpl a b
/-- Compiled `scale`. -/
@[csimp] theorem scale_eq_impl : @scale = @scaleImpl := by
  funext c a; exact scale_eq_scaleImpl c a
/-- Compiled `mul`. -/
@[csimp] theorem mul_eq_impl : @mul = @mulImpl := by funext a b; exact mul_eq_mulImpl a b
/-- Compiled `deriv`. -/
@[csimp] theorem deriv_eq_impl : @deriv = @derivImpl := by funext a; exact deriv_eq_derivImpl a
/-- Compiled `prod`. -/
@[csimp] theorem prod_eq_impl : @prod = @prodImpl := by funext l; exact prod_eq_prodImpl l

/-! ## Semantics -/

/-- The polynomial with ascending coefficients `l`. -/
@[expose]
def denote (l : List Int) : ZPoly := DensePoly.ofList l

private theorem coeff_denote (l : List Int) (n : Nat) : (denote l).coeff n = l.getD n 0 :=
  DensePoly.coeff_ofList l n

private theorem getD_addImpl : ∀ (a b : List Int) (n : Nat),
    (addImpl a b).getD n 0 = a.getD n 0 + b.getD n 0
  | [], b, n => by simp [addImpl]
  | a :: as, [], n => by simp [addImpl]
  | a :: as, b :: bs, 0 => by simp [addImpl]
  | a :: as, b :: bs, n + 1 => by
      simp only [addImpl, List.getD_cons_succ]
      exact getD_addImpl as bs n

private theorem getD_scaleImpl (c : Int) : ∀ (a : List Int) (n : Nat),
    (scaleImpl c a).getD n 0 = c * a.getD n 0
  | [], n => by simp [scaleImpl]
  | a :: as, 0 => by simp [scaleImpl]
  | a :: as, n + 1 => by simpa [scaleImpl] using getD_scaleImpl c as n

private theorem getD_derivFromImpl : ∀ (l : List Int) (i n : Nat),
    (derivFromImpl l i).getD n 0 = ((i + n : Nat) : Int) * l.getD n 0
  | [], i, n => by simp [derivFromImpl]
  | c :: cs, i, 0 => by simp [derivFromImpl]
  | c :: cs, i, n + 1 => by
      simp only [derivFromImpl, List.getD_cons_succ, getD_derivFromImpl cs (i + 1) n]
      congr 2
      omega

private theorem getD_derivImpl (l : List Int) (n : Nat) :
    (derivImpl l).getD n 0 = ((n + 1 : Nat) : Int) * l.getD (n + 1) 0 := by
  cases l with
  | nil => simp [derivImpl]
  | cons c cs =>
      simp only [derivImpl, getD_derivFromImpl, List.getD_cons_succ]
      congr 2
      omega

private theorem getD_of_allZeroImpl : ∀ {l : List Int}, allZeroImpl l = true →
    ∀ n, l.getD n 0 = 0
  | [], _, n => by simp
  | a :: as, h, n => by
      simp only [allZeroImpl, Bool.and_eq_true, beq_iff_eq] at h
      cases n with
      | zero => simpa using h.1
      | succ n => simpa using getD_of_allZeroImpl h.2 n

private theorem getD_of_eqImpl : ∀ {a b : List Int}, eqImpl a b = true →
    ∀ n, a.getD n 0 = b.getD n 0
  | [], b, h, n => by
      simp only [eqImpl] at h
      rw [getD_of_allZeroImpl h n]
      simp
  | a :: as, [], h, n => by
      simp only [eqImpl] at h
      rw [getD_of_allZeroImpl h n]
      simp
  | a :: as, b :: bs, h, n => by
      simp only [eqImpl, Bool.and_eq_true, beq_iff_eq] at h
      cases n with
      | zero => simpa using h.1
      | succ n => simpa using getD_of_eqImpl h.2 n

/-- Padded equality of coefficient lists proves equality of the polynomials. -/
theorem denote_eq_of_eq {a b : List Int} (h : eq a b = true) : denote a = denote b := by
  rw [eq_eq_impl] at h
  apply DensePoly.ext_coeff
  intro n
  rw [coeff_denote, coeff_denote, getD_of_eqImpl h n]

/-- `add` computes the polynomial sum. -/
theorem denote_add (a b : List Int) : denote (add a b) = denote a + denote b := by
  apply DensePoly.ext_coeff
  intro n
  rw [DensePoly.coeff_add _ _ n (by decide), coeff_denote, coeff_denote, coeff_denote,
    add_eq_impl, getD_addImpl]

/-- `scale` computes `DensePoly.scale`. -/
theorem denote_scale (c : Int) (a : List Int) :
    denote (scale c a) = DensePoly.scale c (denote a) := by
  apply DensePoly.ext_coeff
  intro n
  rw [DensePoly.coeff_scale _ _ n (Int.mul_zero c), coeff_denote, coeff_denote,
    scale_eq_impl, getD_scaleImpl]

/-- `sub` computes the polynomial difference. -/
theorem denote_sub (a b : List Int) : denote (sub a b) = denote a - denote b := by
  apply DensePoly.ext_coeff
  intro n
  rw [DensePoly.coeff_sub _ _ n (by decide), coeff_denote, coeff_denote, coeff_denote,
    sub_eq_impl, subImpl, getD_addImpl, getD_scaleImpl]
  omega

/-- `deriv` computes `DensePoly.derivative`. -/
theorem denote_deriv (a : List Int) :
    denote (deriv a) = DensePoly.derivative (denote a) := by
  apply DensePoly.ext_coeff
  intro n
  rw [DensePoly.coeff_derivative _ n (Int.mul_zero _), coeff_denote, coeff_denote,
    deriv_eq_impl, getD_derivImpl]

/-- Consing a coefficient adds a constant to the shifted tail. -/
theorem denote_cons (c : Int) (l : List Int) :
    denote (c :: l) = DensePoly.C c + DensePoly.shift 1 (denote l) := by
  apply DensePoly.ext_coeff
  intro n
  rw [DensePoly.coeff_add _ _ n (by decide), DensePoly.coeff_C, DensePoly.coeff_shift,
    coeff_denote, coeff_denote]
  cases n with
  | zero => show c = c + 0; omega
  | succ n => show l.getD n 0 = 0 + l.getD n 0; omega

private theorem shift_one_mul (p q : ZPoly) :
    DensePoly.shift 1 p * q = DensePoly.shift 1 (p * q) := by
  rw [← DensePoly.monomial_one_mul_poly_eq_shift, ← DensePoly.monomial_one_mul_poly_eq_shift,
    Lean.Grind.Semiring.mul_assoc]

private theorem C_mul (c : Int) (p : ZPoly) : DensePoly.C c * p = DensePoly.scale c p := by
  have h : DensePoly.scale c (1 : ZPoly) = DensePoly.C c := by
    apply DensePoly.ext_coeff
    intro n
    rw [DensePoly.coeff_scale _ _ n (Int.mul_zero c)]
    change c * (DensePoly.C 1).coeff n = (DensePoly.C c).coeff n
    simp only [DensePoly.coeff_C]
    split
    · exact Int.mul_one c
    · exact Int.mul_zero c
  rw [← h, ← DensePoly.scale_mul, Lean.Grind.Semiring.one_mul]

/-- `mul` computes the polynomial product. -/
theorem denote_mul : ∀ (a b : List Int), denote (mul a b) = denote a * denote b
  | [], b => by
      rw [mul_eq_impl, mulImpl]
      show (0 : ZPoly) = 0 * denote b
      exact (Lean.Grind.Semiring.zero_mul _).symm
  | a :: as, b => by
      have ih := denote_mul as b
      rw [mul_eq_impl] at ih ⊢
      rw [mulImpl, ← add_eq_impl, denote_add, ← scale_eq_impl, denote_scale, denote_cons,
        ih, denote_cons, Lean.Grind.Semiring.right_distrib, C_mul, shift_one_mul]
      congr 1
      show DensePoly.C 0 + DensePoly.shift 1 (denote as * denote b) =
        DensePoly.shift 1 (denote as * denote b)
      apply DensePoly.ext_coeff
      intro n
      rw [DensePoly.coeff_add _ _ n (by decide), DensePoly.coeff_C]
      split <;> exact Int.zero_add _

/-- The stored coefficient list denotes the polynomial. -/
theorem denote_coeffs (p : ZPoly) : denote (DensePoly.coeffs p).toList = p := by
  apply DensePoly.ext_coeff
  intro n
  rw [coeff_denote]
  exact DensePoly.toList_getD_eq_coeff p n

/-- The stored ascending coefficients of a polynomial. -/
@[expose]
def of (p : ZPoly) : List Int := (DensePoly.coeffs p).toList

/-- A polynomial's stored coefficients denote it. -/
theorem denote_of (p : ZPoly) : denote (of p) = p := denote_coeffs p

/-- An accepted identity between two coefficient expressions is an identity
between the polynomials they denote. -/
theorem eq_sound {x y : List Int} {p q : ZPoly} (hx : denote x = p) (hy : denote y = q)
    (h : eq x y = true) : p = q := by
  rw [← hx, ← hy]
  exact denote_eq_of_eq h

private theorem eqImpl_self : ∀ l : List Int, eqImpl l l = true
  | [] => rfl
  | a :: as => by simp [eqImpl, eqImpl_self as]

/-- Rewrite a coefficient-list expression to the `DensePoly` expression it
denotes. -/
macro (name := coeffListDenote) "coeff_list_denote" : tactic =>
  `(tactic| simp only [CoeffList.denote_scale, CoeffList.denote_sub, CoeffList.denote_add,
    CoeffList.denote_mul, CoeffList.denote_deriv, CoeffList.denote_of])

/-- Kernel-reduced polynomial equality on stored coefficients. -/
@[expose]
def beqPoly (p q : ZPoly) : Bool := eq (of p) (of q)

/-- `beqPoly` decides polynomial equality. -/
theorem beqPoly_iff {p q : ZPoly} : beqPoly p q = true ↔ p = q := by
  constructor
  · exact eq_sound (denote_of p) (denote_of q)
  · rintro rfl
    rw [beqPoly, eq_eq_impl]
    exact eqImpl_self _

/-- Compiled twin of `beqPoly`, which rejects a size mismatch without
converting the coefficient arrays to lists. -/
@[expose]
def beqPolyImpl (p q : ZPoly) : Bool := DensePoly.beqCoeffs p q

/-- Compiled `beqPoly`. -/
@[csimp] theorem beqPoly_eq_impl : @beqPoly = @beqPolyImpl := by
  funext p q
  exact Bool.eq_iff_iff.mpr (beqPoly_iff.trans DensePoly.beqCoeffs_iff_eq.symm)

/-- `prod` of stored coefficient lists computes `List.prod`. -/
theorem denote_prod : ∀ l : List ZPoly,
    denote (prod (l.map fun p => (DensePoly.coeffs p).toList)) = l.prod
  | [] => by
      rw [prod_eq_impl]
      apply DensePoly.ext_coeff
      intro n
      rw [coeff_denote]
      show _ = (DensePoly.C 1).coeff n
      rw [DensePoly.coeff_C]
      cases n with
      | zero => rfl
      | succ n => simp [prodImpl]; rfl
  | p :: ps => by
      have ih := denote_prod ps
      rw [prod_eq_impl] at ih ⊢
      rw [List.map_cons, prodImpl, ← mul_eq_impl, denote_mul, ih, denote_coeffs, List.prod_cons]

/-- Some coefficient above degree zero is nonzero. -/
@[expose]
noncomputable def posDegree : List Int → Bool :=
  List.rec false fun _ as _ => Bool.not (allZero as)

/-- Compiled twin of `posDegree`. -/
@[expose]
def posDegreeImpl : List Int → Bool
  | [] => false
  | _ :: as => !allZeroImpl as

/-- Compiled `posDegree`. -/
@[csimp] theorem posDegree_eq_impl : @posDegree = @posDegreeImpl := by
  funext l
  cases l with
  | nil => rfl
  | cons a as =>
      show Bool.not (allZero as) = _
      rw [allZero_eq_allZeroImpl]; rfl

private theorem allZeroImpl_of_getD : ∀ l : List Int, (∀ n, l.getD n 0 = 0) →
    allZeroImpl l = true
  | [], _ => rfl
  | a :: as, h => by
      simp only [allZeroImpl, Bool.and_eq_true, beq_iff_eq]
      exact ⟨by simpa using h 0, allZeroImpl_of_getD as fun n => by simpa using h (n + 1)⟩

/-- A list accepted by `posDegree` denotes a polynomial of positive degree. -/
theorem natDegree_pos_of_posDegree {l : List Int} (h : posDegree l = true) :
    0 < (denote l).natDegree := by
  rw [posDegree_eq_impl] at h
  cases l with
  | nil => exact absurd h Bool.false_ne_true
  | cons c as =>
      have h' : allZeroImpl as = false := by simpa [posDegreeImpl] using h
      have hex : ∃ n, as.getD n 0 ≠ 0 := Classical.byContradiction fun hne => by
        have hall := allZeroImpl_of_getD as fun n =>
          Classical.byContradiction fun hn => hne ⟨n, hn⟩
        rw [hall] at h'
        exact Bool.noConfusion h'
      obtain ⟨n, hn⟩ := hex
      have hcoeff : (denote (c :: as)).coeff (n + 1) ≠ 0 := by
        rw [coeff_denote]
        simpa using hn
      have hsize : n + 1 < (denote (c :: as)).size := Nat.lt_of_not_le fun hle =>
        hcoeff (DensePoly.coeff_eq_zero_of_size_le _ hle)
      rw [DensePoly.natDegree_eq_size_sub_one]
      omega

end CoeffList

end Hex.RCF
