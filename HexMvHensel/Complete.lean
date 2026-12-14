/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHensel.Lift
public import HexMvHensel.Unique
public import HexMvHensel.Fiber
public import HexMvHensel.Reduced
public import HexMvGcd.Gcd
public import HexPolyZ.Mignotte

@[expose] public section

/-!
Uniqueness and conditional completeness for multivariate Hensel lifting.

The executable coefficient bound uses the mixed-radix Kronecker substitution
from the SPEC, applied after translating the evaluation point to the origin.
It computes the univariate image degree and coefficient norm directly from the
sparse term list, without allocating a dense polynomial with potentially
astronomical gaps.
-/

namespace Hex.MvHensel

open Hex
open Hex.MvPoly

universe u

variable {n : Nat}
  {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  {cmp' : Mono n → Mono n → Ordering}
  [IsMonomialOrder cmp] [IsMonomialOrder cmp']

/-! # Rational coprimality and uniqueness -/

/-- The checked modular partial-fraction witness implies pairwise
coprimality of the integer images after extension to `Rat`.

The bounds on `j` and `k` are essential because `Input.images` is a list and
the total `getD` operation returns zero outside its range. -/
theorem coprimeRat_of_witness {inp : Input n cmp cmp'}
    (h : valid inp = true) (j k : Nat)
    (hj : j < inp.images.length) (hk : k < inp.images.length)
    (hjk : j ≠ k) :
    ∃ u v : DensePoly Rat,
      u * ZPoly.toRatPoly (inp.images.getD j 0) +
        v * ZPoly.toRatPoly (inp.images.getD k 0) = 1 :=
  images_coprime h j k hj hk hjk

/-- At most one exact factor tuple is compatible with a valid lift input. -/
theorem lift_unique {inp : Input n cmp cmp'}
    {fs gs : List (MvPoly (n + 1) Int cmp)}
    (h : valid inp = true) (h1 : IsLiftOf inp fs)
    (h2 : IsLiftOf inp gs) : fs = gs :=
  lifts_eq h h1 h2

/-! # Executable shifted coefficient bound -/

/-- Every compatible factor tuple has coefficients of its shifted factors
bounded in absolute value by `bound`. -/
def BoundsFactors (inp : Input n cmp cmp') (bound : Nat) : Prop :=
  ∀ fs, IsLiftOf inp fs → ∀ g, g ∈ fs → ∀ monomial,
    (MvPoly.coeff monomial
      (shift inp.setup.main inp.setup.point g)).natAbs ≤ bound

/-- Prefix-product weights for a list of degree bounds. -/
def weightScan : List Nat → Nat → List Nat
  | [], _ => []
  | bound :: bounds, weight =>
      weight :: weightScan bounds (weight * (bound + 1))

/-- Degree bounds in mixed-radix digit order: main variable first. -/
def kroneckerBounds (mainDegree : Nat)
    (sideDegrees : Fin n → Nat) : List Nat :=
  mainDegree :: (List.finRange n).map sideDegrees

/-- Monomial exponents in mixed-radix digit order: main variable first. -/
def kroneckerDigits (i : Fin (n + 1))
    (monomial : Mono (n + 1)) : List Nat :=
  Mono.degreeOf i monomial :: (List.finRange n).map fun j =>
    Mono.degreeOf (remainingVar i j) monomial

/-- All mixed-radix weights, computed in one left-to-right pass. -/
def kroneckerWeights (mainDegree : Nat)
    (sideDegrees : Fin n → Nat) : List Nat :=
  weightScan (kroneckerBounds mainDegree sideDegrees) 1

/-- Dot product of equal-shape digit and weight lists.  The total fallback
truncates only for malformed direct calls; `kroneckerWeights` and
`kroneckerDigits` always have the same length. -/
def weightedSum : List Nat → List Nat → Nat
  | weight :: weights, digit :: digits =>
      digit * weight + weightedSum weights digits
  | _, _ => 0

/-- Mixed-radix weight of side variable `j`.  The factor `mainDegree + 1`
is deliberately present: without it the main variable and the first side
variable would both map to the same univariate monomial. -/
def kroneckerWeight (mainDegree : Nat) (sideDegrees : Fin n → Nat)
    (j : Fin n) : Nat :=
  (kroneckerWeights mainDegree sideDegrees).getD (j.val + 1) 1

/-- Exponent of a monomial with the side-variable weights already tabulated. -/
def kroneckerExponentWith (i : Fin (n + 1)) (weights : List Nat)
    (monomial : Mono (n + 1)) : Nat :=
  weightedSum weights (kroneckerDigits i monomial)

/-- Exponent of a monomial under the mixed-radix Kronecker substitution. -/
def kroneckerExponent (i : Fin (n + 1)) (mainDegree : Nat)
    (sideDegrees : Fin n → Nat) (monomial : Mono (n + 1)) : Nat :=
  kroneckerExponentWith i (kroneckerWeights mainDegree sideDegrees) monomial

/-! # Mixed-radix injectivity -/

/-- Horner form of a mixed-radix digit string. -/
private def radixCode : List Nat → List Nat → Nat
  | bound :: bounds, digit :: digits =>
      digit + (bound + 1) * radixCode bounds digits
  | _, _ => 0

/-- The digit list has the same shape as its bounds and lies inside them. -/
private def DigitsBounded : List Nat → List Nat → Prop
  | [], [] => True
  | bound :: bounds, digit :: digits =>
      digit ≤ bound ∧ DigitsBounded bounds digits
  | _, _ => False

/-- The precomputed-weight dot product is the corresponding Horner code. -/
private theorem weightedSum_weightScan (bounds digits : List Nat)
    (weight : Nat) (hlen : bounds.length = digits.length) :
    weightedSum (weightScan bounds weight) digits =
      weight * radixCode bounds digits := by
  induction bounds generalizing digits weight with
  | nil =>
      cases digits <;> simp_all [weightScan, weightedSum, radixCode]
  | cons bound bounds ih =>
      cases digits with
      | nil => simp at hlen
      | cons digit digits =>
          have hlen' : bounds.length = digits.length := by
            simp only [List.length_cons] at hlen
            omega
          rw [weightScan, weightedSum, radixCode,
            ih digits (weight * (bound + 1)) hlen']
          simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]
          rw [← Nat.mul_assoc, Nat.mul_comm bound weight, Nat.mul_assoc]

/-- Horner mixed-radix coding is injective on bounded digit strings. -/
private theorem radixCode_inj {bounds xs ys : List Nat}
    (hx : DigitsBounded bounds xs) (hy : DigitsBounded bounds ys)
    (hcode : radixCode bounds xs = radixCode bounds ys) : xs = ys := by
  induction bounds generalizing xs ys with
  | nil =>
      cases xs <;> cases ys <;> simp_all [DigitsBounded]
  | cons bound bounds ih =>
      cases xs with
      | nil => simp [DigitsBounded] at hx
      | cons x xs =>
          cases ys with
          | nil => simp [DigitsBounded] at hy
          | cons y ys =>
              have hx' : x ≤ bound ∧ DigitsBounded bounds xs := hx
              have hy' : y ≤ bound ∧ DigitsBounded bounds ys := hy
              have hxlt : x < bound + 1 := by omega
              have hylt : y < bound + 1 := by omega
              have hmod := congrArg (fun value => value % (bound + 1)) hcode
              have hxy : x = y := by
                simpa [radixCode, Nat.mod_eq_of_lt hxlt,
                  Nat.mod_eq_of_lt hylt] using hmod
              subst y
              have hdiv := congrArg (fun value => value / (bound + 1)) hcode
              have htail : radixCode bounds xs = radixCode bounds ys := by
                simpa [radixCode, Nat.div_eq_of_lt hxlt,
                  Nat.add_mul_div_left, Nat.succ_pos] using hdiv
              rw [ih hx'.2 hy'.2 htail]

/-- Pointwise bounds give a bounded mapped digit string. -/
private theorem digitsBounded_map (js : List (Fin n))
    (bounds digits : Fin n → Nat)
    (h : ∀ j, j ∈ js → digits j ≤ bounds j) :
    DigitsBounded (js.map bounds) (js.map digits) := by
  induction js with
  | nil => simp [DigitsBounded]
  | cons j js ih =>
      simp only [List.map_cons, DigitsBounded]
      exact ⟨h j (by simp), ih fun k hk => h k (by simp [hk])⟩

/-- A monomial lies inside the degree box used by the Kronecker bound. -/
def InDegreeBox (i : Fin (n + 1)) (mainDegree : Nat)
    (sideDegrees : Fin n → Nat) (monomial : Mono (n + 1)) : Prop :=
  Mono.degreeOf i monomial ≤ mainDegree ∧
    ∀ j, Mono.degreeOf (remainingVar i j) monomial ≤ sideDegrees j

/-- Corrected mixed-radix substitution is injective on its degree box. -/
theorem kroneckerExponent_inj (i : Fin (n + 1)) (mainDegree : Nat)
    (sideDegrees : Fin n → Nat) {a b : Mono (n + 1)}
    (ha : InDegreeBox i mainDegree sideDegrees a)
    (hb : InDegreeBox i mainDegree sideDegrees b)
    (hcode : kroneckerExponent i mainDegree sideDegrees a =
      kroneckerExponent i mainDegree sideDegrees b) : a = b := by
  have hla :
      (kroneckerBounds mainDegree sideDegrees).length =
        (kroneckerDigits i a).length := by
    simp [kroneckerBounds, kroneckerDigits]
  have hlb :
      (kroneckerBounds mainDegree sideDegrees).length =
        (kroneckerDigits i b).length := by
    simp [kroneckerBounds, kroneckerDigits]
  have hcode' :
      radixCode (kroneckerBounds mainDegree sideDegrees)
          (kroneckerDigits i a) =
        radixCode (kroneckerBounds mainDegree sideDegrees)
          (kroneckerDigits i b) := by
    simpa [kroneckerExponent, kroneckerExponentWith, kroneckerWeights,
      weightedSum_weightScan _ _ 1 hla,
      weightedSum_weightScan _ _ 1 hlb] using hcode
  have hba : DigitsBounded (kroneckerBounds mainDegree sideDegrees)
      (kroneckerDigits i a) := by
    simp only [kroneckerBounds, kroneckerDigits, DigitsBounded]
    exact ⟨ha.1, digitsBounded_map _ _ _ fun j _ => ha.2 j⟩
  have hbb : DigitsBounded (kroneckerBounds mainDegree sideDegrees)
      (kroneckerDigits i b) := by
    simp only [kroneckerBounds, kroneckerDigits, DigitsBounded]
    exact ⟨hb.1, digitsBounded_map _ _ _ fun j _ => hb.2 j⟩
  have hdigits := radixCode_inj hba hbb hcode'
  have hmain : Mono.degreeOf i a = Mono.degreeOf i b :=
    (List.cons.inj hdigits).1
  have hsides :
      (List.finRange n).map
          (fun j => Mono.degreeOf (remainingVar i j) a) =
        (List.finRange n).map
          (fun j => Mono.degreeOf (remainingVar i j) b) :=
    (List.cons.inj hdigits).2
  have hside (j : Fin n) :
      Mono.degreeOf (remainingVar i j) a =
        Mono.degreeOf (remainingVar i j) b :=
    (List.map_inj_left.mp hsides) j (List.mem_finRange j)
  apply Vector.ext
  intro k hk
  let j : Fin (n + 1) := ⟨k, hk⟩
  change Mono.degreeOf j a = Mono.degreeOf j b
  by_cases hji : j = i
  · simpa [hji] using hmain
  · have h := hside (remainingIndex i j hji)
    simpa using h

/-- Degree of the sparse Kronecker image with its weights already tabulated. -/
def kroneckerDegreeWith (i : Fin (n + 1)) (weights : List Nat)
    (p : MvPoly (n + 1) Int cmp) : Nat :=
  p.foldTerms
    (fun degree monomial _ =>
      max degree (kroneckerExponentWith i weights monomial)) 0

/-- Degree of the sparse Kronecker image, computed without materialising its
dense zero gaps. -/
def kroneckerDegree (i : Fin (n + 1)) (mainDegree : Nat)
    (sideDegrees : Fin n → Nat) (p : MvPoly (n + 1) Int cmp) : Nat :=
  kroneckerDegreeWith i (kroneckerWeights mainDegree sideDegrees) p

/-- Squared Euclidean coefficient norm.  Mixed-radix injectivity means this is
also the coefficient norm of the Kronecker image. -/
def mvCoeffNormSq (p : MvPoly (n + 1) Int cmp) : Nat :=
  p.foldTerms (fun norm _ coefficient => norm + coefficient.natAbs ^ 2) 0

/-- A uniform factor-coefficient bound obtained by translating the target,
using the corrected mixed-radix Kronecker substitution, and applying the
closed-form univariate Mignotte bound. -/
def coeffBound (inp : Input n cmp cmp') : Nat :=
  let shifted := shift inp.setup.main inp.setup.point inp.target
  let mainDegree := MvPoly.degreeOf inp.setup.main shifted
  let sideDegrees : Fin n → Nat := fun j =>
    MvPoly.degreeOf (remainingVar inp.setup.main j) shifted
  let weights := kroneckerWeights mainDegree sideDegrees
  let degree := kroneckerDegreeWith inp.setup.main weights shifted
  Nat.binom degree (degree / 2) * ZPoly.ceilSqrt (mvCoeffNormSq shifted)

/-! # Lifting without a compatible factorization -/

/-- If no compatible factorization exists, progress forces the lift to end in
a reconstruction failure. -/
theorem lift_none {inp : Input n cmp cmp'}
    (h : valid inp = true) (hno : ¬ ∃ fs, IsLiftOf inp fs) :
    ∃ modulus, lift inp = .error (.reconstruct modulus) := by
  rcases lift_progress h with hsuccess | hfailure
  · rcases hsuccess with ⟨cert, hcert⟩
    exact False.elim (hno ⟨cert.factors,
      check_sound (lift_checks hcert)⟩)
  · exact hfailure

/-! # Mathlib-free irreducibility predicate -/

/-- No decomposition into two nonunits, stated without Mathlib so it applies
uniformly to dense and multivariate polynomials. -/
def Irred {α : Type u} [One α] [Mul α] (p : α) : Prop :=
  (¬ ∃ u, p * u = 1) ∧
    ∀ g h, p = g * h →
      (∃ u, g * u = 1) ∨ (∃ u, h * u = 1)

/-! # Specialization is a ring homomorphism -/

private theorem foldl_add_init {α : Type} (g : α → Int) (l : List α) (c : Int) :
    l.foldl (fun acc t => acc + g t) c =
      c + l.foldl (fun acc t => acc + g t) 0 := by
  induction l generalizing c with
  | nil => simp
  | cons t l ih =>
      simp only [List.foldl_cons]
      rw [ih (c + g t), ih (0 + g t)]
      omega

private theorem foldl_add_mul_left {α : Type} (g : α → Int) (l : List α)
    (c : Int) :
    l.foldl (fun acc t => acc + c * g t) 0 =
      c * l.foldl (fun acc t => acc + g t) 0 := by
  induction l with
  | nil => simp
  | cons t l ih =>
      simp only [List.foldl_cons]
      rw [foldl_add_init _ l (0 + c * g t), foldl_add_init _ l (0 + g t), ih]
      grind

private theorem foldl_add_flatMap {α β : Type} (xs : List α) (ys : List β)
    (g : α → Int) (h : β → Int) :
    (xs.flatMap fun x => ys.map fun y => (x, y)).foldl
        (fun acc t => acc + g t.1 * h t.2) 0 =
      xs.foldl (fun acc x => acc + g x) 0 *
        ys.foldl (fun acc y => acc + h y) 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.flatMap_cons, List.foldl_append, foldl_add_init _ _ _, ih,
        List.foldl_map, foldl_add_mul_left h ys (g x), List.foldl_cons,
        foldl_add_init _ xs (0 + g x)]
      grind

/-- Sparse Horner evaluation sends the zero polynomial to `0`. -/
theorem evalHorner_zero {k : Nat} {ord : Mono k → Mono k → Ordering}
    [IsMonomialOrder ord] (x : Fin k → Int) :
    MvPoly.evalHorner x (0 : MvPoly k Int ord) = 0 := by
  rw [MvPoly.evalHorner_eq, MvPoly.eval_eq]
  rfl

/-- Sparse Horner evaluation at `x` is additive, so it can be pushed through sums of
coefficients. -/
theorem evalHorner_add {k : Nat} {ord : Mono k → Mono k → Ordering}
    [IsMonomialOrder ord] (x : Fin k → Int) (p q : MvPoly k Int ord) :
    MvPoly.evalHorner x (p + q) =
      MvPoly.evalHorner x p + MvPoly.evalHorner x q := by
  rw [MvPoly.evalHorner_eq, MvPoly.evalHorner_eq, MvPoly.evalHorner_eq]
  exact MvPoly.eval₂_add id x rfl (fun _ _ => rfl) p q

/-- Sparse Horner evaluation at `x` is multiplicative, making it a ring homomorphism
together with `evalHorner_add`. -/
theorem evalHorner_mul {k : Nat} {ord : Mono k → Mono k → Ordering}
    [IsMonomialOrder ord] (x : Fin k → Int) (p q : MvPoly k Int ord) :
    MvPoly.evalHorner x (p * q) =
      MvPoly.evalHorner x p * MvPoly.evalHorner x q := by
  rw [MvPoly.evalHorner_eq, MvPoly.evalHorner_eq, MvPoly.evalHorner_eq]
  exact eval_mul x p q

/-- The univariate image maps every recursive coefficient by evaluation. -/
theorem imageAt_eq_map (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (a : Fin n → Int) (p : MvPoly (n + 1) Int cmp) :
    imageAt i cmp' a p =
      MvPoly.denseMapCoeffs (MvPoly.evalHorner a)
        (MvPoly.toUnivariate i cmp' p) := by
  apply DensePoly.ext_coeff
  intro k
  rw [imageAt_coeff, MvPoly.coeff_denseMapCoeffs _ (evalHorner_zero a)]

/-- Specialization of the non-main variables at `a` is multiplicative: the univariate image
of `p * q` is the product of the images. -/
theorem imageAt_mul (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (a : Fin n → Int) (p q : MvPoly (n + 1) Int cmp) :
    imageAt i cmp' a (p * q) = imageAt i cmp' a p * imageAt i cmp' a q := by
  rw [imageAt_eq_map, imageAt_eq_map, imageAt_eq_map,
    MvPoly.toUnivariate_mul]
  exact MvPoly.denseMapCoeffs_mul _ (evalHorner_zero a) (evalHorner_add a)
    (evalHorner_mul a) _ _

/-- Specialization of the non-main variables at `a` sends `1` to the constant
polynomial `1`. -/
theorem imageAt_one (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (a : Fin n → Int) :
    imageAt i cmp' a (1 : MvPoly (n + 1) Int cmp) = 1 := by
  rw [imageAt_eq_map, ← MvPoly.constIn_one (R := Int) (cmp := cmp) i
    (cmp' := cmp'), MvPoly.toUnivariate_constIn]
  apply DensePoly.ext_coeff
  intro k
  rw [MvPoly.coeff_denseMapCoeffs _ (evalHorner_zero a), DensePoly.coeff_C]
  cases k with
  | zero =>
      rw [ite_eq_left rfl, MvPoly.evalHorner_eq, MvPoly.eval_eq]
      change List.foldl _ 0 (MvPoly.termsList (MvPoly.C (1 : Int))) = 1
      rw [MvPoly.termsList_C]
      simp [Mono.prod_zero]
  | succ k =>
      rw [ite_eq_right (by omega)]
      exact (evalHorner_zero a).trans rfl

/-- Specialization of the non-main variables at `a` sends `0` to the zero univariate
polynomial. -/
theorem imageAt_zero (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (a : Fin n → Int) :
    imageAt i cmp' a (0 : MvPoly (n + 1) Int cmp) = 0 := by
  rw [imageAt_eq_map, MvPoly.toUnivariate_zero,
    MvPoly.denseMapCoeffs_zero _ (evalHorner_zero a)]

/-! # Degrees in the main variable -/

/-- A nonzero multivariate polynomial has a nonzero recursive view in variable `i`, since
the recursive view is injective. -/
theorem toUnivariate_ne_zero (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    {p : MvPoly (n + 1) Int cmp} (hp : p ≠ 0) :
    MvPoly.toUnivariate i cmp' p ≠ 0 := by
  intro h
  apply hp
  rw [← MvPoly.ofUnivariate_toUnivariate (cmp := cmp) i (cmp' := cmp') p, h]
  simp [MvPoly.ofUnivariate]

/-- Over the integers, degrees in one variable add under multiplication. -/
theorem degreeOf_mul (i : Fin (n + 1))
    {p q : MvPoly (n + 1) Int cmp} (hp : p ≠ 0) (hq : q ≠ 0) :
    MvPoly.degreeOf i (p * q) = MvPoly.degreeOf i p + MvPoly.degreeOf i q := by
  rw [degreeOf_eq_natDegree i Mono.lex, degreeOf_eq_natDegree i Mono.lex p,
    degreeOf_eq_natDegree i Mono.lex q, MvPoly.toUnivariate_mul]
  have hu : 0 < (MvPoly.toUnivariate i Mono.lex p).size :=
    Nat.pos_of_ne_zero fun h => toUnivariate_ne_zero i Mono.lex hp
      ((DensePoly.size_eq_zero_iff _).mp h)
  have hv : 0 < (MvPoly.toUnivariate i Mono.lex q).size :=
    Nat.pos_of_ne_zero fun h => toUnivariate_ne_zero i Mono.lex hq
      ((DensePoly.size_eq_zero_iff _).mp h)
  have hprod : (MvPoly.toUnivariate i Mono.lex p).leadingCoeff *
      (MvPoly.toUnivariate i Mono.lex q).leadingCoeff ≠ 0 := by
    intro hzero
    rcases GcdDomainLaws.no_zero_div _ _ hzero with h | h
    · exact DensePoly.leadingCoeff_ne_zero_of_pos_size _ hu h
    · exact DensePoly.leadingCoeff_ne_zero_of_pos_size _ hv h
  have hsize := DensePoly.size_mul_of_top_ne _ _ hu hv hprod
  rw [DensePoly.natDegree_eq_size_sub_one, DensePoly.natDegree_eq_size_sub_one,
    DensePoly.natDegree_eq_size_sub_one, hsize]
  omega

/-- Any index carrying a nonzero coefficient of `F` is at most `F.natDegree`. -/
theorem le_natDegree_of_coeff_ne {F : ZPoly} {k : Nat}
    (h : F.coeff k ≠ 0) : k ≤ F.natDegree := by
  rw [DensePoly.natDegree_eq_size_sub_one]
  have : k < F.size := by
    rcases Nat.lt_or_ge k F.size with hk | hk
    · exact hk
    · exact False.elim (h (DensePoly.coeff_eq_zero_of_size_le F hk))
  omega

/-- Specialization never increases the main-variable degree. -/
theorem natDegree_imageAt_le (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (a : Fin n → Int) (p : MvPoly (n + 1) Int cmp) :
    (imageAt i cmp' a p).natDegree ≤ MvPoly.degreeOf i p := by
  by_cases hF : (imageAt i cmp' a p).size = 0
  · rw [DensePoly.natDegree_eq_size_sub_one, hF]
    exact Nat.zero_le _
  · have hpos : 0 < (imageAt i cmp' a p).size := Nat.pos_of_ne_zero hF
    have hlast := DensePoly.coeff_last_ne_zero_of_pos_size _ hpos
    rw [DensePoly.natDegree_eq_size_sub_one]
    rcases Nat.lt_or_ge (MvPoly.degreeOf i p)
        ((imageAt i cmp' a p).size - 1) with hlt | hge
    · exfalso
      apply hlast
      rw [imageAt_coeff, DensePoly.coeff_eq_zero_of_size_le _
        (Nat.le_trans (toUnivariate_size_le_degree i cmp' p) (by omega))]
      exact evalHorner_zero a
    · exact hge

/-- The image coefficient at the main-variable degree is the evaluated
leading coefficient. -/
theorem imageAt_coeff_degreeOf (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (a : Fin n → Int) (p : MvPoly (n + 1) Int cmp) :
    (imageAt i cmp' a p).coeff (MvPoly.degreeOf i p) =
      MvPoly.eval a (lcIn i cmp' p) := by
  rw [imageAt_coeff, toUnivariate_coeff_degree, MvPoly.evalHorner_eq]
  rfl

/-! # Irreducibility through specialization -/

/-- A unit in `ZPoly` has degree zero: if `F * u = 1` then `F.natDegree = 0`. -/
theorem natDegree_eq_zero_of_unit {F u : ZPoly} (h : F * u = 1) :
    F.natDegree = 0 := by
  have hF : F ≠ 0 := by
    intro hF
    rw [hF, DensePoly.zero_mul] at h
    exact (by decide : (0 : ZPoly) ≠ 1) h
  have hu : u ≠ 0 := by
    intro hu
    rw [hu, DensePoly.mul_comm_poly F 0, DensePoly.zero_mul] at h
    exact (by decide : (0 : ZPoly) ≠ 1) h
  have hsize := ZPoly.mul_size_eq_top_succ_of_nonzero F u
    (ZPoly.size_pos_of_ne_zero F hF) (ZPoly.size_pos_of_ne_zero u hu)
  have hone : (1 : ZPoly).size = 1 := rfl
  rw [h, hone] at hsize
  have hupos := ZPoly.size_pos_of_ne_zero u hu
  rw [DensePoly.natDegree_eq_size_sub_one]
  omega

/-- A factor whose image is constant, inside a product whose image keeps its
degree, is constant in the main variable. -/
theorem degreeOf_eq_zero_of_image (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (a : Fin n → Int) {g h : MvPoly (n + 1) Int cmp}
    (hnz : imageAt i cmp' a (g * h) ≠ 0)
    (hdeg : (imageAt i cmp' a (g * h)).natDegree =
      MvPoly.degreeOf i (g * h))
    (hg0 : (imageAt i cmp' a g).natDegree = 0) :
    MvPoly.degreeOf i g = 0 := by
  have hg : g ≠ 0 := by
    intro hg
    apply hnz
    rw [hg, MvPoly.zero_mul, imageAt_zero]
  have hh : h ≠ 0 := by
    intro hh
    apply hnz
    rw [hh, MvPoly.mul_zero, imageAt_zero]
  rw [imageAt_mul] at hnz hdeg
  have himg : (imageAt i cmp' a g * imageAt i cmp' a h).size =
      (imageAt i cmp' a g).size + (imageAt i cmp' a h).size - 1 := by
    apply ZPoly.mul_size_eq_top_succ_of_nonzero
    · apply ZPoly.size_pos_of_ne_zero
      intro hz
      apply hnz
      rw [hz, DensePoly.zero_mul]
    · apply ZPoly.size_pos_of_ne_zero
      intro hz
      apply hnz
      rw [hz, DensePoly.mul_comm_poly _ 0, DensePoly.zero_mul]
  have hhle := natDegree_imageAt_le i cmp' a h
  rw [degreeOf_mul i hg hh] at hdeg
  rw [DensePoly.natDegree_eq_size_sub_one, himg] at hdeg
  rw [DensePoly.natDegree_eq_size_sub_one] at hg0 hhle
  omega

/-- A dense polynomial of degree zero is the constant polynomial of its coefficient at `0`. -/
theorem eq_C_of_natDegree_zero {R : Type} [Zero R] [DecidableEq R]
    {p : DensePoly R} (h : p.natDegree = 0) :
    p = DensePoly.C (p.coeff 0) := by
  apply DensePoly.ext_coeff
  intro k
  rw [DensePoly.coeff_C]
  cases k with
  | zero => simp
  | succ k =>
      rw [ite_eq_right (by omega)]
      apply DensePoly.coeff_eq_zero_of_size_le
      rw [DensePoly.natDegree_eq_size_sub_one] at h
      omega

/-- A polynomial of degree zero in the main variable is a constant
embedding. -/
theorem eq_constIn_of_degreeOf_eq_zero (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    {g : MvPoly (n + 1) Int cmp} (hdeg : MvPoly.degreeOf i g = 0) :
    ∃ c, g = MvPoly.constIn i cmp' c := by
  have hview : MvPoly.toUnivariate i cmp' g =
      DensePoly.C ((MvPoly.toUnivariate i cmp' g).coeff 0) :=
    eq_C_of_natDegree_zero ((degreeOf_eq_natDegree i cmp' g).symm.trans hdeg)
  refine ⟨(MvPoly.toUnivariate i cmp' g).coeff 0, ?_⟩
  conv => lhs; rw [← MvPoly.ofUnivariate_toUnivariate (cmp := cmp) i
    (cmp' := cmp') g, hview]
  rfl

/-- Every common divisor of the main-variable coefficients is a unit. -/
def PrimIn (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (p : MvPoly (n + 1) Int cmp) : Prop :=
  ∀ d : MvPoly n Int cmp',
    (∀ k, d ∣ (MvPoly.toUnivariate i cmp' p).coeff k) → d ∣ 1

/-- A polynomial whose content in variable `i` is `1` is primitive in that variable, i.e.
every common divisor of its main-variable coefficients is a unit. -/
theorem primIn_of_contentIn (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    {p : MvPoly (n + 1) Int cmp} (h : MvPoly.contentIn i cmp' p = 1) :
    PrimIn i cmp' p := fun d hd => h ▸ MvPoly.dvd_contentIn i cmp' p d hd

/-- A main-variable-constant divisor of a primitive polynomial is a unit. -/
theorem unit_of_degreeOf_eq_zero (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    {target g r : MvPoly (n + 1) Int cmp}
    (hprim : PrimIn i cmp' target)
    (htarget : target = g * r) (hdeg : MvPoly.degreeOf i g = 0) :
    ∃ u, g * u = 1 := by
  obtain ⟨c, hg⟩ := eq_constIn_of_degreeOf_eq_zero i cmp' hdeg
  subst hg
  have hdvd : c ∣ 1 := by
    apply hprim
    intro k
    rw [htarget, MvPoly.coeff_constIn_mul]
    exact (GcdDomainLaws.dvd_iff _ _).mpr ⟨_, rfl⟩
  rcases (GcdDomainLaws.dvd_iff _ _).mp hdvd with ⟨v, hv⟩
  refine ⟨MvPoly.constIn i cmp' v, ?_⟩
  rw [← MvPoly.constIn_mul, ← hv, MvPoly.constIn_one]

/-- Irreducibility of a degree-preserving image transfers to a divisor of a
polynomial with unit content. -/
theorem irred_of_image (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (a : Fin n → Int) {target f r : MvPoly (n + 1) Int cmp}
    (hprim : PrimIn i cmp' target)
    (htarget : target = f * r)
    (hdeg : (imageAt i cmp' a f).natDegree = MvPoly.degreeOf i f)
    (hirr : Irred (imageAt i cmp' a f)) : Irred f := by
  have hnz : imageAt i cmp' a f ≠ 0 := by
    intro hz
    have h00 : imageAt i cmp' a f = (0 : ZPoly) * 0 := by
      rw [hz, DensePoly.zero_mul]
    rcases hirr.2 0 0 h00 with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
      (rw [DensePoly.zero_mul] at hu; exact (by decide : (0 : ZPoly) ≠ 1) hu)
  constructor
  · rintro ⟨u, hu⟩
    apply hirr.1
    refine ⟨imageAt i cmp' a u, ?_⟩
    rw [← imageAt_mul, hu, imageAt_one]
  · intro g h hgh
    have hF : imageAt i cmp' a f =
        imageAt i cmp' a g * imageAt i cmp' a h := by
      rw [hgh, imageAt_mul]
    rw [hgh] at hnz hdeg
    rcases hirr.2 _ _ hF with hu | hu
    · left
      apply unit_of_degreeOf_eq_zero i cmp' hprim (r := h * r)
        (by rw [htarget, hgh, MvPoly.mul_assoc])
      exact degreeOf_eq_zero_of_image i cmp' a hnz hdeg
        (natDegree_eq_zero_of_unit hu.choose_spec)
    · right
      rw [MvPoly.mul_comm g h] at hnz hdeg
      apply unit_of_degreeOf_eq_zero i cmp' hprim (r := g * r)
        (by rw [htarget, hgh, MvPoly.mul_comm g h, MvPoly.mul_assoc])
      exact degreeOf_eq_zero_of_image i cmp' a hnz hdeg
        (natDegree_eq_zero_of_unit hu.choose_spec)

/-! # Extracting the input contract -/

private theorem foldl_mul_init {k : Nat} {ord : Mono k → Mono k → Ordering}
    [IsMonomialOrder ord] (l : List (MvPoly k Int ord)) (c : MvPoly k Int ord) :
    l.foldl (· * ·) c = c * l.foldl (· * ·) 1 := by
  induction l generalizing c with
  | nil => simp [MvPoly.mul_one]
  | cons x l ih =>
      simp only [List.foldl_cons]
      rw [ih (c * x), ih (1 * x), MvPoly.one_mul, MvPoly.mul_assoc]

private theorem mvProd_cons {k : Nat} {ord : Mono k → Mono k → Ordering}
    [IsMonomialOrder ord] (x : MvPoly k Int ord) (xs : List (MvPoly k Int ord)) :
    mvProduct (x :: xs) = x * mvProduct xs := by
  unfold mvProduct
  rw [List.foldl_cons, foldl_mul_init, MvPoly.one_mul]

/-- Every listed factor divides the ordered product. -/
theorem dvd_mvProduct {k : Nat} {ord : Mono k → Mono k → Ordering}
    [IsMonomialOrder ord] :
    ∀ (fs : List (MvPoly k Int ord)) (j : Nat), j < fs.length →
      ∃ r, mvProduct fs = fs.getD j 0 * r
  | [], _, hj => by simp at hj
  | x :: xs, 0, _ => ⟨mvProduct xs, by rw [mvProd_cons]; rfl⟩
  | x :: xs, j + 1, hj => by
      obtain ⟨r, hr⟩ := dvd_mvProduct xs j (by simpa using hj)
      refine ⟨x * r, ?_⟩
      rw [mvProd_cons, hr, List.getD_cons_succ, ← MvPoly.mul_assoc,
        MvPoly.mul_comm x, MvPoly.mul_assoc]

private theorem imagesPositive_spec : ∀ {Fs : List ZPoly},
    imagesPositive Fs = true →
      ∀ j, j < Fs.length → 0 < (Fs.getD j 0).natDegree
  | [], _, j, hj => by simp at hj
  | F :: Fs, h, j, hj => by
      simp only [imagesPositive, Bool.and_eq_true] at h
      cases j with
      | zero =>
          rw [List.getD_cons_zero, DensePoly.natDegree_eq_degree?_getD]
          cases hd : F.degree? with
          | none => rw [hd] at h; exact absurd h.1 (by simp)
          | some d =>
              rw [hd] at h
              simpa using h.1
      | succ j =>
          rw [List.getD_cons_succ]
          exact imagesPositive_spec h.2 j (by simpa using hj)

private theorem firstLeadingImage_spec (point : Fin n → Int) :
    ∀ (j : Nat) (Fs : List ZPoly) (Ls : List (MvPoly n Int cmp')),
      firstLeadingImage? point j Fs Ls = none →
      ∀ k, k < Fs.length →
        MvPoly.eval point (Ls.getD k 0) = (Fs.getD k 0).leadingCoeff
  | _, [], [], _, k, hk => by simp at hk
  | _, [], _ :: _, h, _, _ => by simp [firstLeadingImage?] at h
  | _, _ :: _, [], h, _, _ => by simp [firstLeadingImage?] at h
  | j, F :: Fs, L :: Ls, h, k, hk => by
      unfold firstLeadingImage? at h
      split at h
      · contradiction
      · rename_i hne
        cases k with
        | zero => simpa using hne
        | succ k =>
            exact firstLeadingImage_spec point (j + 1) Fs Ls h k
              (by simpa using hk)

/-- The input facts consumed by irreducibility transfer. -/
private theorem valid_degree_lc {inp : Input n cmp cmp'} (h : valid inp = true) :
    (∀ j, j < inp.images.length → 0 < (inp.images.getD j 0).natDegree) ∧
    (∀ j, j < inp.images.length →
      MvPoly.eval inp.setup.point (inp.leading.getD j 0) =
        (inp.images.getD j 0).leadingCoeff) := by
  have hnone : failure? inp = none := Option.isNone_iff_eq_none.mp h
  unfold failure? at hnone
  simp only at hnone
  split at hnone
  · contradiction
  rename_i harity
  split at hnone
  · contradiction
  split at hnone
  · contradiction
  split at hnone
  · contradiction
  split at hnone
  · contradiction
  rename_i hlead
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true'] at harity
  exact ⟨imagesPositive_spec (by simpa using harity.2),
    firstLeadingImage_spec inp.setup.point 0 _ _ hlead⟩

/-- With a valid primitive input and irreducible integer images, every factor
in a checked lift is irreducible.  Primitivity is measured by the actual
named-variable content operation supplied by `HexMvGcd`. -/
theorem irreducible_of_image_irreducible
    {inp : Input n cmp cmp'} {cert : Cert n cmp}
    (hv : valid inp = true) (h : check inp cert = true)
    (hprim : MvPoly.contentIn inp.setup.main cmp' inp.target = 1)
    (hirr : ∀ j, j < inp.images.length →
      Irred (inp.images.getD j 0)) :
    ∀ j, j < cert.factors.length →
      Irred (cert.factors.getD j 0) := by
  obtain ⟨hlen, hprod, himage, hlead⟩ := check_sound h
  obtain ⟨hpos, hlc⟩ := valid_degree_lc hv
  intro j hj
  have hj' : j < inp.images.length := hlen ▸ hj
  obtain ⟨r, hr⟩ := dvd_mvProduct cert.factors j hj
  have hF := himage j hj'
  apply irred_of_image inp.setup.main cmp' inp.setup.point
    (primIn_of_contentIn _ cmp' hprim) (r := r)
    (by rw [← hprod]; exact hr) ?_ (hF ▸ hirr j hj')
  apply Nat.le_antisymm (natDegree_imageAt_le _ _ _ _)
  apply le_natDegree_of_coeff_ne
  rw [imageAt_coeff_degreeOf, hlead j hj', hlc j hj']
  have hFpos := hpos j hj'
  intro hzero
  apply DensePoly.leadingCoeff_ne_zero_of_pos_size (inp.images.getD j 0)
    (by rw [DensePoly.natDegree_eq_size_sub_one] at hFpos; omega)
  exact hzero


/-! # Conditional completeness -/

/-- Integers congruent modulo `q` whose doubles lie in `(-q, q]` and `(-q, q)`
coincide. -/
theorem eq_of_dvd_sym {q : Nat} {a b : Int} (hdvd : (q : Int) ∣ a - b)
    (ha : -(q : Int) < 2 * a ∧ 2 * a ≤ (q : Int))
    (hb : -(q : Int) < 2 * b ∧ 2 * b < (q : Int)) : a = b := by
  obtain ⟨c, hc⟩ := hdvd
  rcases Int.lt_trichotomy c 0 with hc0 | hc0 | hc0
  · have : (q : Int) * c ≤ (q : Int) * (-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · subst hc0
    rw [Int.mul_zero] at hc
    omega
  · have : (q : Int) * 1 ≤ (q : Int) * c :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- Above twice the coefficient bound, the computed shifted factors are the
shifted exact factors. -/
theorem shifted_eq {inp : Input n cmp cmp'} {bound : Nat}
    {fs shifted : List (MvPoly (n + 1) Int cmp)}
    (h : valid inp = true) (hB : BoundsFactors inp bound)
    (hq : 2 * bound < inp.setup.modulus) (hfs : IsLiftOf inp fs)
    (hstage : IsStage inp n shifted)
    (hred : Reduced inp.setup.modulus inp.setup.main
      (fun j => MvPoly.degreeOf (remainingVar inp.setup.main j)
        (shift inp.setup.main inp.setup.point inp.target)) inp.images shifted) :
    shifted = fs.map (shift inp.setup.main inp.setup.point) := by
  have hv := valid_spec h
  have huni := uniValid_of hv
  have hpos := positive_spec inp.images hv.positive
  have hlead := leadImage_spec inp.setup.point 0 inp.images inp.leading hv.leadImage
  have hlift := hfs
  obtain ⟨hflen, hfprod, hfimg, hflc⟩ := hfs
  obtain ⟨hslen, hsimg, hslc, hsdeg, -, hsbox⟩ := hstage
  have hpv : ∀ p : MvPoly n Int cmp', prefixVars n p = p := fun p =>
    Frame.restrictBy_eq_self (fun _ _ => decide_eq_true (fun j hj => absurd j.isLt (by omega)))
  have hpn : prefixNonMain inp.setup.main n (shift inp.setup.main inp.setup.point inp.target) =
      shift inp.setup.main inp.setup.point inp.target :=
    Frame.restrictBy_eq_self (fun _ _ => decide_eq_true (fun j hj => absurd j.isLt (by omega)))
  have hglen : (fs.map (shift inp.setup.main inp.setup.point)).length = inp.images.length := by
    rw [List.length_map, hflen]
  have hgget : ∀ j, j < inp.images.length →
      (fs.map (shift inp.setup.main inp.setup.point)).getD j 0 =
        shift inp.setup.main inp.setup.point (fs.getD j 0) :=
    fun j hj => getD_map_of_lt _ _ _ (by rw [hflen]; exact hj)
  have hgimg : ∀ j, j < inp.images.length →
      imageAt inp.setup.main cmp' (fun _ => 0)
        ((fs.map (shift inp.setup.main inp.setup.point)).getD j 0) = inp.images.getD j 0 := by
    intro j hj
    rw [hgget j hj, imageAt_shift, hfimg j hj]
  have hfdeg : ∀ j, j < inp.images.length →
      MvPoly.degreeOf inp.setup.main (fs.getD j 0) = (inp.images.getD j 0).natDegree := by
    intro j hj
    rw [degreeOf_eq_of_image (hfimg j hj) (by rw [hflc j hj]; exact hlead j hj)
      (by have := (hpos j hj).2; omega), DensePoly.natDegree_eq_size_sub_one]
  have hglc : ∀ j, j < inp.images.length →
      lcIn inp.setup.main cmp' ((fs.map (shift inp.setup.main inp.setup.point)).getD j 0) =
        lcIn inp.setup.main cmp' (shifted.getD j 0) := by
    intro j hj
    rw [hgget j hj, lcIn_shift, hflc j hj, hslc j hj, hpv,
      getD_map_of_lt _ _ _ (by rw [← hv.leadLen]; exact hj)]
  have htop : ∀ j, j < inp.images.length → ∀ u,
      (inp.images.getD j 0).natDegree ≤ Mono.degreeOf inp.setup.main u →
        MvPoly.coeff u (shifted.getD j 0) =
          MvPoly.coeff u ((fs.map (shift inp.setup.main inp.setup.point)).getD j 0) := by
    intro j hj u hu
    exact coeff_eq_of_top (hsdeg j hj) (by rw [hgget j hj, degreeOf_shift, hfdeg j hj])
      (hglc j hj).symm u hu
  have hprod : BoxCongr inp.setup.main
      (fun j => MvPoly.degreeOf (remainingVar inp.setup.main j)
        (shift inp.setup.main inp.setup.point inp.target)) inp.setup.modulus
      (mvProduct shifted) (mvProduct (fs.map (shift inp.setup.main inp.setup.point))) := by
    rw [mvProduct_map_shift, hfprod]
    rw [hpn] at hsbox
    exact hsbox
  have hcongr := boxCongr_of_lifts huni hslen hglen hsimg hgimg htop hprod
  have hT : inp.target ≠ 0 := by
    intro h0
    apply hv.mainDeg
    rw [h0, MvPoly.degreeOf_zero]
  have hgbox : ∀ j, j < inp.images.length → ∀ u,
      MvPoly.coeff u ((fs.map (shift inp.setup.main inp.setup.point)).getD j 0) ≠ 0 →
        ∀ z, Mono.degreeOf (remainingVar inp.setup.main z) u ≤
          MvPoly.degreeOf (remainingVar inp.setup.main z)
            (shift inp.setup.main inp.setup.point inp.target) := by
    intro j hj u hu z
    have h1 := Frame.le_degreeOf (remainingVar inp.setup.main z) hu
    rw [hgget j hj, degreeOf_shift] at h1
    rw [degreeOf_shift]
    obtain ⟨r, hr⟩ := dvd_mvProduct fs j (by rw [hflen]; exact hj)
    rw [hfprod] at hr
    have hf0 : fs.getD j 0 ≠ 0 := by
      intro h0
      apply hT
      rw [hr, h0, MvPoly.zero_mul]
    have hr0 : r ≠ 0 := by
      intro h0
      apply hT
      rw [hr, h0, MvPoly.mul_zero]
    rw [hr, degreeOf_mul _ hf0 hr0]
    omega
  apply list_ext_getD (by rw [hslen, hglen])
  intro j hj
  rw [hslen] at hj
  apply MvPoly.ext
  intro u
  by_cases hrem : MvPoly.removeVar inp.setup.main u = Mono.zero
  · have hu : u = MvPoly.insertVar inp.setup.main (Mono.degreeOf inp.setup.main u) Mono.zero := by
      rw [← hrem, MvPoly.insertVar_removeVar]
    rw [hu, ← Frame.imageAt0_coeff (cmp' := cmp'), ← Frame.imageAt0_coeff (cmp' := cmp'),
      hsimg j hj, hgimg j hj]
  by_cases hhi : (inp.images.getD j 0).natDegree ≤ Mono.degreeOf inp.setup.main u
  · exact htop j hj u hhi
  have hres := hred j hj u hrem (by omega)
  by_cases hbox : ∀ z, Mono.degreeOf (remainingVar inp.setup.main z) u ≤
      MvPoly.degreeOf (remainingVar inp.setup.main z)
        (shift inp.setup.main inp.setup.point inp.target)
  · have hdvd := Int.dvd_of_emod_eq_zero (hcongr j hj u hbox)
    have hbnd := hB fs hlift (fs.getD j 0) (getD_mem (by rw [hflen]; exact hj)) u
    rw [← hgget j hj] at hbnd
    apply eq_of_dvd_sym hdvd
    · rcases hres with h0 | ⟨_, _, h1, h2⟩
      · rw [h0]
        omega
      · exact ⟨h1, h2⟩
    · omega
  · have hg0 : MvPoly.coeff u ((fs.map (shift inp.setup.main inp.setup.point)).getD j 0) = 0 :=
      Classical.byContradiction fun hne => hbox (hgbox j hj u hne)
    have hs0 : MvPoly.coeff u (shifted.getD j 0) = 0 := by
      rcases hres with h0 | ⟨hb, _⟩
      · exact h0
      · exact absurd hb hbox
    rw [hs0, hg0]

/-- Above twice a valid coefficient bound, every compatible factorization is
found by the concrete lift. -/
theorem lift_complete {inp : Input n cmp cmp'} {bound : Nat}
    (h : valid inp = true) (hB : BoundsFactors inp bound)
    (hq : 2 * bound < inp.setup.modulus)
    (hex : ∃ fs, IsLiftOf inp fs) :
    ∃ cert, lift inp = .ok cert := by
  obtain ⟨fs, hfs⟩ := hex
  obtain ⟨shifted, hshift, hstage, hred⟩ := liftShifted_reduced h
  have heq := shifted_eq h hB hq hfs hstage hred
  have hrec : reconstruct inp.setup.main inp.setup.point shifted = fs := by
    rw [heq]
    unfold reconstruct
    rw [List.map_map]
    conv => rhs; rw [← List.map_id fs]
    apply List.map_congr_left
    intro f _
    exact shift_unshift _ _ f
  have hcheck : check inp { factors := reconstruct inp.setup.main inp.setup.point shifted } =
      true := by
    obtain ⟨hlen, hprod, himg, hlc⟩ := hfs
    simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      hrec]
    exact ⟨⟨⟨hlen, hprod⟩, fun j hj => himg j hj⟩, fun j hj => hlc j hj⟩
  cases hfailure : failure? inp with
  | some failure => simp [valid, hfailure] at h
  | none =>
      exact ⟨{ factors := reconstruct inp.setup.main inp.setup.point shifted },
        by simp [lift, hfailure, hshift, hcheck]⟩

/-- Past the coefficient bound, reconstruction failure proves that the point
admits no compatible factorization. -/
theorem no_lift_of_reconstruct {inp : Input n cmp cmp'} {bound modulus : Nat}
    (h : valid inp = true) (hB : BoundsFactors inp bound)
    (hq : 2 * bound < inp.setup.modulus)
    (hfail : lift inp = .error (.reconstruct modulus)) :
    ¬ ∃ fs, IsLiftOf inp fs := by
  intro hex
  rcases lift_complete h hB hq hex with ⟨cert, hcert⟩
  rw [hcert] at hfail
  cases hfail

end Hex.MvHensel
