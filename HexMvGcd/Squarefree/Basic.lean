/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvGcd.Gcd

@[expose] public section
set_option backward.proofsInPublic true

/-!
Squarefree decision and characteristic-zero decomposition.

The exact Boolean decision works over perfect coefficient fraction fields,
including bounded prime fields.  The executable decomposition remains
characteristic-zero: it follows the named-variable recursive form of Yun's
algorithm.  Coefficient content is decomposed one arity down; the primitive
part is split into its multiplicity layers using one selected main variable,
and equal-multiplicity factors are merged.  Scalar content is kept separately,
matching the computer-algebra convention over `Int`.
-/

namespace Hex.MvPoly

universe u

attribute [local instance] Lean.Grind.Semiring.natCast
attribute [local instance] Lean.Grind.Ring.intCast

/-- Mathlib-free characteristic zero for the coefficient ring's own natural cast. -/
class NatNoZero (R : Type u) [Lean.Grind.CommRing R] : Prop where
  /-- Every positive natural number casts to a nonzero element. -/
  natCast_ne_zero : ∀ m : Nat, 0 < m → (m : R) ≠ 0

/-- `Int` has characteristic zero. -/
instance instNatNoZeroInt : NatNoZero Int := by
  constructor
  intro m hm
  omega

/-- `Rat` has characteristic zero. -/
instance instNatNoZeroRat : NatNoZero Rat := by
  constructor
  intro m hm
  change ((m : Int) : Rat) ≠ 0
  intro h
  have : (m : Int) = 0 := Rat.intCast_eq_zero_iff.mp h
  omega

/-- `Int` is nontrivial, as the fraction-field construction requires. -/
instance instFractionNonzeroOneInt : Hex.Fraction.NonzeroOne Int :=
  ⟨by decide⟩

/-- `Rat` is nontrivial, as the fraction-field construction requires. -/
instance instFractionNonzeroOneRat : Hex.Fraction.NonzeroOne Rat :=
  ⟨by decide⟩

/-- Bounded prime residues are nontrivial.  The lower priority retains a
coherent instance for the carrier's direct ring operations while allowing the
generic field bridge below to serve inherited field-operation diamonds. -/
instance (priority := 50) instFractionNonzeroOneZMod64 {p : Nat}
    [hp : ZMod64.Bounds p] [ZMod64.PrimeModulus p] :
    Hex.Fraction.NonzeroOne (@ZMod64 p hp) :=
  ⟨ZMod64.one_ne_zero_of_prime (ZMod64.PrimeModulus.prime (p := p))⟩

/-- Every lightweight field supplies the nontriviality needed by the fraction
construction.  Keeping this bridge generic also makes the inherited field
operations coherent when a carrier has a separately declared ring instance. -/
instance instFractionNonzeroOneField {K : Type u} [Lean.Grind.Field K] :
    Hex.Fraction.NonzeroOne K :=
  ⟨fun h => Lean.Grind.Field.zero_ne_one h.symm⟩

/-- The coefficient fraction field is perfect.  This is used only by the
semantic decision theorem; the Boolean checker itself uses gcd replay. -/
class PerfectFrac (R : Type u) [Lean.Grind.CommRing R] [Div R]
    [ExactDivLaws R] [Hex.Fraction.NonzeroOne R] : Prop where
  /-- The fraction field has characteristic zero, or has prime characteristic `p` with every element
  a `p`th power. -/
  charZeroOrPerfect :
    (∀ m : Nat, 0 < m → (m : Hex.Fraction R) ≠ 0) ∨
    ∃ p : Nat, Hex.Nat.Prime p ∧ (p : Hex.Fraction R) = 0 ∧
      ∀ a : Hex.Fraction R, ∃ b : Hex.Fraction R, b ^ p = a

/-- The fraction field of `Int` has characteristic zero, hence is perfect. -/
instance instPerfectFracInt : PerfectFrac Int := by
  constructor
  left
  intro m hm
  change Hex.Fraction.ofCoeff (m : Int) ≠ 0
  intro h
  have : (m : Int) = 0 := (Hex.Fraction.ofCoeff_eq_zero_iff _).mp h
  omega

/-- The fraction field of `Rat` has characteristic zero, hence is perfect. -/
instance instPerfectFracRat : PerfectFrac Rat := by
  constructor
  left
  intro m hm
  change Hex.Fraction.ofCoeff (m : Rat) ≠ 0
  intro h
  have hrat : (m : Rat) = 0 := (Hex.Fraction.ofCoeff_eq_zero_iff _).mp h
  exact NatNoZero.natCast_ne_zero m hm hrat

/-- The fraction field of a bounded prime field is perfect.  Every fraction is
represented by a coefficient because its denominator is invertible, and
Fermat's theorem makes the `p`th-power map the identity on those coefficients.
-/
instance instPerfectFracZMod64 {p : Nat} [hp : ZMod64.Bounds p]
    [ZMod64.PrimeModulus p] :
    PerfectFrac (@ZMod64 p hp) := by
  constructor
  right
  refine ⟨p, ZMod64.PrimeModulus.prime (p := p), ?_, ?_⟩
  · change Hex.Fraction.ofCoeff (p : ZMod64 p) = 0
    rw [ZMod64.natCast_self]
    exact Hex.Fraction.ofCoeff_zero
  · intro a
    induction a using Quotient.inductionOn with
    | _ a =>
        let q := a.num / a.den
        refine ⟨Hex.Fraction.ofCoeff q, ?_⟩
        rw [← Hex.Fraction.ofCoeff_pow, ZMod64.pow_prime_of_prime_modulus]
        apply Quotient.sound
        change (a.num / a.den) * a.den = a.num * 1
        rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Semiring.mul_assoc,
          Lean.Grind.Field.inv_mul_cancel a.den_ne,
          Lean.Grind.Semiring.mul_one]

/-- A polynomial has no variable in its support. -/
def IsConst {n : Nat} {R : Type u} [Zero R]
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (p : MvPoly n R cmp) : Prop :=
  p.vars = []

/-- Relative squarefreeness: repeated divisors must be constant. -/
def Squarefree {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    (p : MvPoly n R cmp) : Prop :=
  p ≠ 0 ∧ ∀ d, d * d ∣ p → IsConst d

/-- One factor of a squarefree decomposition, tagged with its multiplicity. -/
structure SqfFactor (n : Nat) (R : Type u) [Zero R]
    (cmp : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] where
  /-- The squarefree factor. -/
  factor : MvPoly n R cmp
  /-- The exponent with which `factor` divides the input. -/
  multiplicity : Nat

/-- Scalar content and the multiplicity-tagged square-free polynomial factors. -/
structure SqfDecomp (n : Nat) (R : Type u) [Zero R]
    (cmp : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] where
  /-- Scalar content separated from the polynomial factors. -/
  content : R
  /-- Distinct square-free factors paired with their multiplicities. -/
  factors : List (SqfFactor n R cmp)

variable {n : Nat} {R : Type u} {cmp : Mono n → Mono n → Ordering}
  [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
  [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
  [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
  [GcdProducer R]

/-- All partial derivatives, in variable-index order, using the coefficient
ring's natural cast. -/
def derivatives (p : MvPoly n R cmp) : List (MvPoly n R cmp) :=
  (List.finRange n).map fun i => derivative i p

omit [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R] in
/-- Differentiation commutes with the recursive univariate view in the
selected variable. -/
theorem toUnivariate_derivative {m : Nat}
    {cmp0 : Mono (m + 1) → Mono (m + 1) → Ordering}
    {cmp' : Mono m → Mono m → Ordering}
    [Std.TransCmp cmp0] [Std.LawfulEqCmp cmp0]
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    (i : Fin (m + 1)) (p : MvPoly (m + 1) R cmp0) :
    toUnivariate i cmp' (derivative i p) =
      DensePoly.derivative (toUnivariate i cmp' p) := by
  apply DensePoly.ext_coeff
  intro e
  apply MvPoly.ext
  intro a
  have hsucc : Mono.succAt i (insertVar i e a) =
      insertVar i (e + 1) a := by
    apply Vector.ext
    intro j hj
    by_cases hjval : j = i.val
    · simp [Mono.succAt, Mono.mul, Mono.unit, insertVar, hjval]
    · have hfin : (⟨j, hj⟩ : Fin (m + 1)) ≠ i := by
        intro h
        exact hjval (congrArg Fin.val h)
      simp [Mono.succAt, Mono.mul, Mono.unit, insertVar, hjval, hfin]
  have hcast : ((e + 1 : Nat) : MvPoly m R cmp') =
      C ((e + 1 : Nat) : R) := by
    apply MvPoly.ext
    intro b
    simp only [coeff_natCast, coeff_C]
  rw [toUnivariate_coeff, coeff_derivative,
    DensePoly.coeff_derivative_semiring, degreeOf_insertVar, hsucc,
    hcast, coeff_C_mul, toUnivariate_coeff]

omit [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R] in
/-- Formal partial differentiation satisfies the product rule. -/
theorem derivative_mul (i : Fin n) (p q : MvPoly n R cmp) :
    derivative i (p * q) =
      derivative i p * q + p * derivative i q := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
      have hview :
          toUnivariate i Mono.lex (derivative i (p * q)) =
            toUnivariate i Mono.lex
              (derivative i p * q + p * derivative i q) := by
        rw [toUnivariate_derivative, toUnivariate_mul,
          DensePoly.derivative_mul, toUnivariate_add,
          toUnivariate_mul, toUnivariate_mul,
          toUnivariate_derivative, toUnivariate_derivative]
      calc
        derivative i (p * q) =
            ofUnivariate i Mono.lex
              (toUnivariate i Mono.lex (derivative i (p * q))) :=
          (ofUnivariate_toUnivariate i _).symm
        _ = ofUnivariate i Mono.lex
              (toUnivariate i Mono.lex
                (derivative i p * q + p * derivative i q)) := by rw [hview]
        _ = derivative i p * q + p * derivative i q :=
          ofUnivariate_toUnivariate i _

omit [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R] in
/-- The derivative of `0` is `0`. -/
@[simp] private theorem mvDerivative_zero (i : Fin n) :
    derivative i (0 : MvPoly n R cmp) = 0 := by
  apply MvPoly.ext
  intro m
  rw [coeff_derivative, coeff_zero, Lean.Grind.Semiring.mul_zero, coeff_zero]

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- A nonzero polynomial cannot divide a nonzero partial derivative of
itself: the selected-variable degree drops strictly. -/
theorem derivative_eq_zero_of_dvd (i : Fin n)
    (p : MvPoly n R cmp) (hp : p ≠ 0) (hdiv : p ∣ derivative i p) :
    derivative i p = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
      by_cases hderiv : derivative i p = 0
      · exact hderiv
      exfalso
      rcases hdiv with ⟨q, hq⟩
      have hq0 : q ≠ 0 := by
        intro hzero
        apply hderiv
        rw [hq, hzero, MvPoly.zero_mul]
      let pv := toUnivariate i Mono.lex p
      let qv := toUnivariate i Mono.lex q
      have hpv0 : pv ≠ 0 := by
        intro hzero
        apply hp
        calc
          p = ofUnivariate i Mono.lex pv :=
            (ofUnivariate_toUnivariate i p).symm
          _ = 0 := by rw [hzero]; rfl
      have hqv0 : qv ≠ 0 := by
        intro hzero
        apply hq0
        calc
          q = ofUnivariate i Mono.lex qv :=
            (ofUnivariate_toUnivariate i q).symm
          _ = 0 := by rw [hzero]; rfl
      have hpvPos : 0 < pv.size := by
        exact Nat.pos_of_ne_zero (fun h => hpv0 ((DensePoly.size_eq_zero_iff pv).mp h))
      have hqvPos : 0 < qv.size := by
        exact Nat.pos_of_ne_zero (fun h => hqv0 ((DensePoly.size_eq_zero_iff qv).mp h))
      have htop : qv.leadingCoeff * pv.leadingCoeff ≠
          (0 : MvPoly m R Mono.lex) := by
        intro hzero
        rcases MvPoly.zero_product GcdDomainLaws.no_zero_div hzero with
          hqlead | hplead
        · exact (DensePoly.leadingCoeff_ne_zero_of_pos_size qv hqvPos) hqlead
        · exact (DensePoly.leadingCoeff_ne_zero_of_pos_size pv hpvPos) hplead
      have hproduct :
          (toUnivariate i Mono.lex (derivative i p)).size =
            qv.size + pv.size - 1 := by
        rw [hq, toUnivariate_mul]
        exact DensePoly.size_mul_of_top_ne qv pv hqvPos hpvPos htop
      have hdrop :
          (toUnivariate i Mono.lex (derivative i p)).size ≤ pv.size - 1 := by
        rw [toUnivariate_derivative]
        exact DensePoly.size_derivative_le pv
      omega

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- In characteristic zero, vanishing of every partial derivative forces a
polynomial to be constant. -/
private theorem isConst_of_derivatives_zero [NatNoZero R]
    (p : MvPoly n R cmp) (hderiv : ∀ i, derivative i p = 0) :
    IsConst p := by
  have hmono : ∀ m ∈ p.monomials, m = Mono.zero := by
    intro m hm
    apply Vector.ext
    intro j hj
    let i : Fin n := ⟨j, hj⟩
    change m[i] = (Mono.zero : Mono n)[i]
    rw [Mono.getElem_zero]
    change Mono.degreeOf i m = 0
    by_cases he : Mono.degreeOf i m = 0
    · exact he
    exfalso
    have hsucc : Mono.succAt i (predAt i m) = m := by
      exact ((predAt_eq_iff i (predAt i m) m he).mp rfl).symm
    have hdegree := congrArg (Mono.degreeOf i) hsucc
    rw [degreeOf_succAt] at hdegree
    have hcoeff := congrArg (coeff (predAt i m)) (hderiv i)
    rw [coeff_derivative, coeff_zero, hsucc] at hcoeff
    have hcast : ((Mono.degreeOf i (predAt i m) + 1 : Nat) : R) ≠ 0 :=
      NatNoZero.natCast_ne_zero _ (by omega)
    have hmcoeff : coeff m p ≠ 0 := (mem_monomials_iff m p).mp hm
    rcases LawfulGcdOps.no_zero_div
        (((Mono.degreeOf i (predAt i m) + 1 : Nat) : R))
        (coeff m p) hcoeff with hzero | hzero
    · exact hcast hzero
    · exact hmcoeff hzero
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  have hdegree : degreeOf i p = 0 := by
    rw [degreeOf_eq]
    rw [foldTerms_eq_foldl_termsList]
    have hterm : ∀ term ∈ p.termsList, Mono.degreeOf i term.1 = 0 := by
      intro term ht
      have hm : term.1 ∈ p.monomials := by
        exact List.mem_map.mpr ⟨term, ht, rfl⟩
      rw [hmono term.1 hm]
      exact Mono.getElem_zero i
    have fold_zero : ∀ (terms : List (Mono n × R)),
        (∀ term ∈ terms, Mono.degreeOf i term.1 = 0) →
          terms.foldl (fun d term => max d (Mono.degreeOf i term.1)) 0 = 0 := by
      intro terms hall
      induction terms with
      | nil => rfl
      | cons head tail ih =>
          rw [List.foldl_cons, hall head (by simp), Nat.max_zero]
          apply ih
          intro term ht
          exact hall term (by simp [ht])
    exact fold_zero p.termsList hterm
  exact ((mem_vars_iff i p).mp hi) hdegree

omit [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R] in
/-- A constant polynomial has no variables. -/
theorem isConst_C (c : R) : IsConst (C c : MvPoly n R cmp) := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  have hne := (mem_vars_iff i (C c : MvPoly n R cmp)).mp hi
  apply hne
  change degreeOf i (monomial Mono.zero c : MvPoly n R cmp) = 0
  rw [degreeOf_monomial]
  split
  · rfl
  · exact Mono.getElem_zero i

omit [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R] in
/-- Multiplication of constants is multiplication of coefficients. -/
theorem C_mul_C (a b : R) :
    (C a : MvPoly n R cmp) * C b = C (a * b) := by
  apply MvPoly.ext
  intro m
  rw [coeff_C_mul, coeff_C, coeff_C]
  by_cases hm : m = Mono.zero
  · simp [hm]
  · rw [ite_eq_right hm, ite_eq_right hm,
      Lean.Grind.Semiring.mul_zero]

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- Removing scalar content preserves the relative squarefree predicate. -/
theorem squarefree_primPart (p : MvPoly n R cmp) :
    Squarefree (primPart p) ↔ Squarefree p := by
  constructor
  · intro hq
    refine ⟨?_, ?_⟩
    · intro hp0
      subst p
      exact hq.1 primPart_zero
    · intro d hd
      rcases hd with ⟨a, ha⟩
      have hparts := congrArg primPart ha
      rw [primPart_mul a (d * d), primPart_mul d d] at hparts
      have hsquare : primPart d * primPart d ∣ primPart p :=
        ⟨primPart a, hparts⟩
      have hconst := hq.2 (primPart d) hsquare
      have hdrec := content_mul_primPart d
      have hpartC := eq_C_of_vars_eq_nil (primPart d) hconst
      rw [hpartC, C_mul_C] at hdrec
      rw [← hdrec]
      exact isConst_C _
  · intro hp
    refine ⟨?_, ?_⟩
    · intro hq0
      apply hp.1
      rw [← content_mul_primPart p, hq0, MvPoly.mul_zero]
    · intro d hd
      apply hp.2 d
      rcases hd with ⟨a, ha⟩
      refine ⟨C (content p) * a, ?_⟩
      calc
        p = C (content p) * primPart p := (content_mul_primPart p).symm
        _ = C (content p) * (a * (d * d)) :=
          congrArg (fun q => C (content p) * q) ha
        _ = (C (content p) * a) * (d * d) :=
          (MvPoly.mul_assoc ..).symm

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- A unit polynomial is constant. -/
theorem isConst_of_unit
    (d : MvPoly n R cmp)
    (hd : polyIsUnit d = true) : IsConst d := by
  rcases (polyIsUnit_iff d).mp hd with ⟨u, hu⟩
  rcases unit_eq_C LawfulGcdOps.one_ne_zero LawfulGcdOps.no_zero_div hu with
    ⟨c, _, hc, _⟩
  rw [hc]
  exact isConst_C c

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- A constant divisor of a primitive polynomial is a unit. -/
theorem unit_of_const_dvd_primitive
    {q d : MvPoly n R cmp} (hq : Primitive q)
    (hdconst : IsConst d) (hdq : d ∣ q) : polyIsUnit d = true := by
  let c := coeff Mono.zero d
  have hdc : d = C c := eq_C_of_vars_eq_nil d hdconst
  rcases hdq with ⟨a, ha⟩
  have hcommon : ∀ x, x ∈ coefficientList q → c ∣ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨term, hterm, rfl⟩
    rcases term with ⟨m, x⟩
    have hcoeff : coeff m q = x := coeff_eq_of_mem_terms q hterm
    apply (LawfulGcdOps.dvd_iff c x).mpr
    refine ⟨coeff m a, ?_⟩
    calc
      x = coeff m q := hcoeff.symm
      _ = coeff m (a * d) := congrArg (coeff m) ha
      _ = coeff m (C c * a) := by rw [hdc, MvPoly.mul_comm]
      _ = c * coeff m a := coeff_C_mul c a m
  rcases hq c hcommon with ⟨v, hv⟩
  apply (polyIsUnit_iff d).mpr
  refine ⟨C v, ?_⟩
  rw [hdc, C_mul_C, hv]
  rfl

omit [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R] in
/-- If `d * d` divides `q`, then `d` divides every partial derivative of `q`, by the product rule;
this is the classical reason why a squarefree test may use derivatives. -/
theorem derivative_dvd_of_square_dvd (i : Fin n)
    {d q : MvPoly n R cmp} (h : d * d ∣ q) : d ∣ derivative i q := by
  rcases h with ⟨a, ha⟩
  refine ⟨derivative i a * d + a * (derivative i d + derivative i d), ?_⟩
  rw [ha, derivative_mul, derivative_mul]
  grind

omit [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R] in
/-- A common divisor of two polynomials divides their sum. -/
theorem dvd_add_poly {a b d : MvPoly n R cmp}
    (ha : d ∣ a) (hb : d ∣ b) : d ∣ a + b := by
  rcases ha with ⟨x, hx⟩
  rcases hb with ⟨y, hy⟩
  refine ⟨x + y, ?_⟩
  rw [hx, hy]
  grind

omit [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R] in
/-- A common divisor of `a` and `b` divides `a - b`. -/
private theorem dvd_sub_poly {a b d : MvPoly n R cmp}
    (ha : d ∣ a) (hb : d ∣ b) : d ∣ a - b := by
  rcases ha with ⟨x, hx⟩
  rcases hb with ⟨y, hy⟩
  refine ⟨x - y, ?_⟩
  rw [hx, hy]
  grind

omit [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R] in
/-- A divisor of `a` divides `a * b`. -/
theorem dvd_mul_right_poly {a d : MvPoly n R cmp}
    (b : MvPoly n R cmp) (h : d ∣ a) : d ∣ a * b := by
  rcases h with ⟨x, hx⟩
  refine ⟨x * b, ?_⟩
  rw [hx]
  grind

omit [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R] in
/-- A divisor of `a` divides `b * a`. -/
theorem dvd_mul_left_poly {a d : MvPoly n R cmp}
    (b : MvPoly n R cmp) (h : d ∣ a) : d ∣ b * a := by
  rw [MvPoly.mul_comm b a]
  exact dvd_mul_right_poly b h

omit [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R] in
/-- If `d` divides `a · ∂ᵢ d`, then every power `d ^ (k + 1)` divides `a · ∂ᵢ (d ^ (k + 1))`. -/
private theorem pow_succ_dvd_mul_derivative (i : Fin n)
    {d a : MvPoly n R cmp} (h : d ∣ a * derivative i d) :
    ∀ k : Nat, d ^ (k + 1) ∣
      a * derivative i (d ^ (k + 1)) := by
  intro k
  induction k with
  | zero =>
      simpa only [MvPoly.pow_succ, MvPoly.pow_zero,
        MvPoly.one_mul] using h
  | succ k ih =>
      rw [show d ^ (k + 1 + 1) = d ^ (k + 1) * d from
        MvPoly.pow_succ d (k + 1), derivative_mul]
      rw [MvPoly.mul_add]
      apply dvd_add_poly
      · rcases ih with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        calc
          a * (derivative i (d ^ (k + 1)) * d) =
              (a * derivative i (d ^ (k + 1))) * d := by grind
          _ = (x * d ^ (k + 1)) * d := by rw [hx]
          _ = x * (d ^ (k + 1) * d) := by grind
      · rcases h with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        calc
          a * (d ^ (k + 1) * derivative i d) =
              d ^ (k + 1) * (a * derivative i d) := by grind
          _ = d ^ (k + 1) * (x * d) := by rw [hx]
          _ = x * (d ^ (k + 1) * d) := by grind

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- In characteristic zero, the derivative in `x_i` of a polynomial in which `x_i` occurs is
nonzero. -/
private theorem derivative_ne_zero_of_mem_vars [NatNoZero R]
    {m : Nat} {order : Mono (m + 1) → Mono (m + 1) → Ordering}
    [Std.TransCmp order] [Std.LawfulEqCmp order]
    (i : Fin (m + 1)) (p : MvPoly (m + 1) R order)
    (hi : i ∈ p.vars) : derivative i p ≠ 0 := by
  intro hderiv
  have hterm : ∀ term ∈ p.termsList,
      Mono.degreeOf i term.1 = 0 := by
    intro term hterm
    rcases term with ⟨monomial, coefficient⟩
    have hcoeff : coeff monomial p = coefficient :=
      coeff_eq_of_mem_terms p hterm
    by_cases hdegree : Mono.degreeOf i monomial = 0
    · exact hdegree
    · have hsucc : Mono.succAt i (predAt i monomial) = monomial :=
        ((predAt_eq_iff i (predAt i monomial) monomial hdegree).mp rfl).symm
      have hzero := congrArg (coeff (predAt i monomial)) hderiv
      rw [coeff_derivative, coeff_zero, hsucc, hcoeff] at hzero
      have hcast :
          ((Mono.degreeOf i (predAt i monomial) + 1 : Nat) : R) ≠ 0 :=
        NatNoZero.natCast_ne_zero _ (by omega)
      have hcoefficient : coefficient ≠ 0 := by
        have hmonomial : monomial ∈ p.monomials :=
          List.mem_map.mpr ⟨(monomial, coefficient), hterm, rfl⟩
        simpa only [hcoeff] using (mem_monomials_iff monomial p).mp hmonomial
      rcases LawfulGcdOps.no_zero_div
          (((Mono.degreeOf i (predAt i monomial) + 1 : Nat) : R))
          coefficient hzero with hzeroCast | hzeroCoeff
      · exact False.elim (hcast hzeroCast)
      · exact False.elim (hcoefficient hzeroCoeff)
  have hdegree : degreeOf i p = 0 := by
    rw [degreeOf_eq]
    rw [foldTerms_eq_foldl_termsList]
    have fold_zero : ∀ (terms : List (Mono (m + 1) × R)),
        (∀ term ∈ terms, Mono.degreeOf i term.1 = 0) →
          terms.foldl
            (fun degree term => max degree (Mono.degreeOf i term.1)) 0 = 0 := by
      intro terms hall
      induction terms with
      | nil => rfl
      | cons head tail ih =>
          rw [List.foldl_cons, hall head (by simp), Nat.max_zero]
          apply ih
          intro term ht
          exact hall term (by simp [ht])
    exact fold_zero p.termsList hterm
  exact (mem_vars_iff i p).mp hi hdegree

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- If variable `i` occurs in `p`, the univariate view of `p` in `i` has positive degree. -/
theorem view_size_gt_one_of_mem_vars [NatNoZero R]
    {m : Nat} {order : Mono (m + 1) → Mono (m + 1) → Ordering}
    [Std.TransCmp order] [Std.LawfulEqCmp order]
    (i : Fin (m + 1)) (p : MvPoly (m + 1) R order)
    (hi : i ∈ p.vars) : 1 < (toUnivariate i Mono.lex p).size := by
  have hderiv : derivative i p ≠ 0 :=
    derivative_ne_zero_of_mem_vars i p hi
  have hviewDeriv : toUnivariate i Mono.lex (derivative i p) ≠ 0 := by
    intro hzero
    apply hderiv
    calc
      derivative i p = ofUnivariate i Mono.lex
          (toUnivariate i Mono.lex (derivative i p)) :=
        (ofUnivariate_toUnivariate i _).symm
      _ = 0 := by rw [hzero]; rfl
  have hsizePos :
      0 < (toUnivariate i Mono.lex (derivative i p)).size :=
    Nat.pos_of_ne_zero (fun h => hviewDeriv ((DensePoly.size_eq_zero_iff _).mp h))
  have hdrop := DensePoly.size_derivative_le (toUnivariate i Mono.lex p)
  rw [← toUnivariate_derivative] at hdrop
  omega

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- If variable `i` occurs in `p`, then `p ^ (k + 1)` has degree at least `k + 1` in `i`. -/
theorem view_pow_size_lower [NatNoZero R]
    {m : Nat} {order : Mono (m + 1) → Mono (m + 1) → Ordering}
    [Std.TransCmp order] [Std.LawfulEqCmp order]
    (i : Fin (m + 1)) (p : MvPoly (m + 1) R order)
    (hi : i ∈ p.vars) :
    ∀ k : Nat, k + 2 ≤
      (toUnivariate i Mono.lex (p ^ (k + 1))).size := by
  intro k
  have hpSize : 1 < (toUnivariate i Mono.lex p).size :=
    view_size_gt_one_of_mem_vars i p hi
  induction k with
  | zero =>
      simpa only [MvPoly.pow_succ, MvPoly.pow_zero, MvPoly.one_mul] using
        (show 2 ≤ (toUnivariate i Mono.lex p).size by omega)
  | succ k ih =>
      rw [show p ^ (k + 1 + 1) = p ^ (k + 1) * p from
        MvPoly.pow_succ p (k + 1), toUnivariate_mul]
      let left := toUnivariate i Mono.lex (p ^ (k + 1))
      let right := toUnivariate i Mono.lex p
      have hleftPos : 0 < left.size := by
        change 0 < (toUnivariate i Mono.lex (p ^ (k + 1))).size
        omega
      have hrightPos : 0 < right.size := by
        change 0 < (toUnivariate i Mono.lex p).size
        omega
      have htop : left.leadingCoeff * right.leadingCoeff ≠
          (0 : MvPoly m R Mono.lex) := by
        intro hzero
        rcases GcdDomainLaws.no_zero_div
            left.leadingCoeff right.leadingCoeff hzero with hl | hr
        · exact (DensePoly.leadingCoeff_ne_zero_of_pos_size left hleftPos) hl
        · exact (DensePoly.leadingCoeff_ne_zero_of_pos_size right hrightPos) hr
      have hsize := DensePoly.size_mul_of_top_ne
        left right hleftPos hrightPos htop
      change k + 1 + 2 ≤ (left * right).size
      rw [hsize]
      change k + 2 ≤ left.size at ih
      change 1 < right.size at hpSize
      omega

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- Over a ring of characteristic zero, a polynomial all of whose powers divide a fixed nonzero
polynomial is constant, since the degrees of the powers grow without bound. -/
theorem isConst_of_all_powers_dvd [NatNoZero R]
    {p d : MvPoly n R cmp} (hp : p ≠ 0)
    (hall : ∀ k : Nat, d ^ (k + 1) ∣ p) : IsConst d := by
  cases n with
  | zero =>
      unfold IsConst
      rw [vars_eq]
      simp [Mono.support]
  | succ m =>
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      have hlower := view_pow_size_lower i d hi
        (toUnivariate i Mono.lex p).size
      rcases hall (toUnivariate i Mono.lex p).size with ⟨q, hq⟩
      have hviewP : toUnivariate i Mono.lex p ≠ 0 := by
        intro hzero
        apply hp
        calc
          p = ofUnivariate i Mono.lex (toUnivariate i Mono.lex p) :=
            (ofUnivariate_toUnivariate i p).symm
          _ = 0 := by rw [hzero]; rfl
      have hpowView :
          toUnivariate i Mono.lex
              (d ^ ((toUnivariate i Mono.lex p).size + 1)) ≠ 0 := by
        intro hzero
        have hsize := congrArg DensePoly.size hzero
        rw [DensePoly.size_zero] at hsize
        omega
      have hqView : toUnivariate i Mono.lex q ≠ 0 := by
        intro hzero
        apply hviewP
        rw [hq, toUnivariate_mul, hzero, DensePoly.zero_mul]
      have hqPos : 0 < (toUnivariate i Mono.lex q).size :=
        Nat.pos_of_ne_zero
          (fun h => hqView ((DensePoly.size_eq_zero_iff _).mp h))
      have hpowPos : 0 < (toUnivariate i Mono.lex
          (d ^ ((toUnivariate i Mono.lex p).size + 1))).size :=
        Nat.pos_of_ne_zero
          (fun h => hpowView ((DensePoly.size_eq_zero_iff _).mp h))
      have htop :
          (toUnivariate i Mono.lex q).leadingCoeff *
              (toUnivariate i Mono.lex
                (d ^ ((toUnivariate i Mono.lex p).size + 1))).leadingCoeff ≠
            (0 : MvPoly m R Mono.lex) := by
        intro hzero
        rcases GcdDomainLaws.no_zero_div _ _ hzero with hl | hr
        · exact (DensePoly.leadingCoeff_ne_zero_of_pos_size _ hqPos) hl
        · exact (DensePoly.leadingCoeff_ne_zero_of_pos_size _ hpowPos) hr
      have hproduct := DensePoly.size_mul_of_top_ne _ _ hqPos hpowPos htop
      have hviewEq := congrArg (fun f => (toUnivariate i Mono.lex f).size) hq
      rw [toUnivariate_mul, hproduct] at hviewEq
      omega

/-- The gcd of the zero polynomial and its derivatives is zero. -/
@[simp] theorem gcdList_derivatives_zero [IsMonomialOrder cmp] :
    gcdList ((0 : MvPoly n R cmp) :: derivatives 0) = 0 := by
  unfold gcdList derivatives
  simp only [mvDerivative_zero, List.foldl_cons, gcd_zero_zero]
  have fold_zero : ∀ (xs : List (MvPoly n R cmp)),
      (∀ x ∈ xs, x = 0) → xs.foldl gcd 0 = 0 := by
    intro xs hall
    induction xs with
    | nil => rfl
    | cons head tail ih =>
        rw [List.foldl_cons, hall head (by simp), gcd_zero_zero]
        apply ih
        intro x hx
        exact hall x (by simp [hx])
  apply fold_zero
  intro x hx
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
  exact mvDerivative_zero i

omit [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R] in
/-- Interior binomial coefficients vanish in a ring of prime
characteristic. -/
private theorem natCast_choose_prime_eq_zero {S : Type u}
    [Lean.Grind.CommRing S] {prime : Nat} (hprime : Hex.Nat.Prime prime)
    (hchar : (prime : S) = 0) {k : Nat} (hk0 : 0 < k)
    (hkp : k < prime) : (Hex.Nat.choose prime k : S) = 0 := by
  rcases Hex.Nat.choose_prime_dvd hprime hk0 hkp with ⟨a, ha⟩
  have hcast := congrArg (fun m : Nat => (m : S)) ha
  rw [Lean.Grind.Semiring.natCast_mul, hchar,
    Lean.Grind.Semiring.zero_mul] at hcast
  exact hcast

/-- In a nontrivial ring where the prime `prime` is zero, a natural number that is zero in the
ring is divisible by `prime`. -/
private theorem prime_dvd_of_natCast_eq_zero {S : Type u}
    [Lean.Grind.CommRing S] {prime value : Nat}
    (hprime : Hex.Nat.Prime prime) (hchar : (prime : S) = 0)
    (hone : (1 : S) ≠ 0) (hvalue : (value : S) = 0) :
    prime ∣ value := by
  by_cases hdiv : prime ∣ value
  · exact hdiv
  exfalso
  let hnot := hdiv
  have hcop := Hex.Nat.Prime.coprime_of_not_dvd hprime hnot
  have hbez := HexArith.extGcd_bezout_gcd prime value
  rw [show Nat.gcd prime value = 1 from hcop] at hbez
  have hcast := congrArg (fun z : Int => (z : S)) hbez
  simp only [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul,
    Lean.Grind.Ring.intCast_natCast,
    hchar, hvalue, Lean.Grind.Semiring.mul_zero,
    Lean.Grind.AddCommMonoid.add_zero] at hcast
  apply hone
  calc
    (1 : S) = ((1 : Nat) : S) := Lean.Grind.Semiring.natCast_one.symm
    _ = 0 := hcast.symm

/-- The power `a ^ k`, computed by repeated multiplication on the right. -/
private def sqfPow {S : Type u} [One S] [Mul S] (a : S) : Nat → S
  | 0 => 1
  | k + 1 => sqfPow a k * a

/-- `sqfPow` peels a factor on the left: `a ^ (k + 1) = a * a ^ k`. -/
private theorem sqfPow_succ_left {S : Type u} [Lean.Grind.CommRing S]
    (a : S) (k : Nat) : sqfPow a (k + 1) = a * sqfPow a k := by
  rw [sqfPow, Lean.Grind.CommSemiring.mul_comm]

/-- `sqfPow a 0 = 1`. -/
private theorem sqfPow_zero {S : Type u} [Lean.Grind.CommRing S]
    (a : S) : sqfPow a 0 = 1 := rfl

/-- The binomial term `choose degree k * a ^ (degree - k) * b ^ k`. -/
private def sqfBinomTerm {S : Type u} [Lean.Grind.CommRing S]
    (a b : S) (degree k : Nat) : S :=
  (Hex.Nat.choose degree k : S) *
    (sqfPow a (degree - k) * sqfPow b k)

/-- The partial binomial sum of the terms `sqfBinomTerm a b degree j` for `j < k`. -/
private def sqfBinomSum {S : Type u} [Lean.Grind.CommRing S]
    (a b : S) (degree : Nat) : Nat → S
  | 0 => 0
  | k + 1 => sqfBinomSum a b degree k + sqfBinomTerm a b degree k

/-- The `0`-th binomial term of degree `degree + 1` is `a` times the `0`-th term of degree
`degree`. -/
private theorem sqfBinomTerm_succ_zero {S : Type u}
    [Lean.Grind.CommRing S] (a b : S) (degree : Nat) :
    sqfBinomTerm a b (degree + 1) 0 = a * sqfBinomTerm a b degree 0 := by
  unfold sqfBinomTerm
  simp only [Hex.Nat.choose_zero_right, Lean.Grind.Semiring.natCast_one,
    Nat.sub_zero, sqfPow_zero, Lean.Grind.Semiring.mul_one,
    Lean.Grind.Semiring.one_mul, sqfPow_succ_left]

/-- Pascal's rule for binomial terms: for `k ≤ degree`, the `(k + 1)`-th term of degree
`degree + 1` is `a` times the `(k + 1)`-th term plus `b` times the `k`-th term of degree
`degree`. -/
private theorem sqfBinomTerm_succ_succ {S : Type u}
    [Lean.Grind.CommRing S] (a b : S) {degree k : Nat} (hk : k ≤ degree) :
    sqfBinomTerm a b (degree + 1) (k + 1) =
      a * sqfBinomTerm a b degree (k + 1) +
        b * sqfBinomTerm a b degree k := by
  unfold sqfBinomTerm
  rw [Hex.Nat.choose_succ_succ]
  rw [Lean.Grind.Semiring.natCast_add]
  by_cases htop : k = degree
  · subst k
    rw [Hex.Nat.choose_self degree,
      Hex.Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Lean.Grind.Semiring.natCast_zero,
      Lean.Grind.Semiring.natCast_one]
    have hsub1 : degree + 1 - (degree + 1) = 0 := by omega
    have hsub2 : degree - (degree + 1) = 0 := by omega
    have hsub3 : degree - degree = 0 := by omega
    rw [hsub1, hsub2, hsub3, sqfPow_zero, sqfPow_succ_left]
    grind
  · have hlt : k < degree := by omega
    have hsub1 : degree + 1 - (k + 1) = degree - k := by omega
    have hsub2 : degree - k = degree - (k + 1) + 1 := by omega
    rw [hsub1, hsub2, sqfPow_succ_left, sqfPow_succ_left]
    grind

/-- Pascal's rule for partial binomial sums: for `count ≤ degree + 1`, the sum of the first
`count + 1` terms of degree `degree + 1` is `a` times the corresponding sum of degree
`degree` plus `b` times the sum of its first `count` terms. -/
private theorem sqfBinomSum_succ_row {S : Type u}
    [Lean.Grind.CommRing S] (a b : S) (degree count : Nat)
    (hcount : count ≤ degree + 1) :
    sqfBinomSum a b (degree + 1) (count + 1) =
      a * sqfBinomSum a b degree (count + 1) +
        b * sqfBinomSum a b degree count := by
  induction count with
  | zero =>
      change 0 + sqfBinomTerm a b (degree + 1) 0 =
        a * (0 + sqfBinomTerm a b degree 0) + b * 0
      rw [sqfBinomTerm_succ_zero]
      grind
  | succ count ih =>
      rw [sqfBinomSum, ih (by omega), sqfBinomSum, sqfBinomSum,
        sqfBinomTerm_succ_succ a b (by omega)]
      have hsum : sqfBinomSum a b degree (count + 1) =
          sqfBinomSum a b degree count + sqfBinomTerm a b degree count := rfl
      rw [hsum]
      grind

/-- The binomial sum of degree `degree` gains nothing past its last term `degree`. -/
private theorem sqfBinomSum_top_succ {S : Type u}
    [Lean.Grind.CommRing S] (a b : S) (degree : Nat) :
    sqfBinomSum a b degree (degree + 1 + 1) =
      sqfBinomSum a b degree (degree + 1) := by
  rw [sqfBinomSum]
  have htop : sqfBinomTerm a b degree (degree + 1) = 0 := by
    unfold sqfBinomTerm
    rw [Hex.Nat.choose_eq_zero_of_lt (by omega),
      Lean.Grind.Semiring.natCast_zero, Lean.Grind.Semiring.zero_mul]
  rw [htop]
  exact Lean.Grind.AddCommMonoid.add_zero _

/-- The binomial theorem for `sqfPow`: `(a + b) ^ degree` is the sum of the terms
`choose degree k * a ^ (degree - k) * b ^ k` for `k ≤ degree`. -/
private theorem sqfPow_add_binom {S : Type u} [Lean.Grind.CommRing S]
    (a b : S) (degree : Nat) :
    sqfPow (a + b) degree = sqfBinomSum a b degree (degree + 1) := by
  induction degree with
  | zero =>
      simp only [sqfPow, sqfBinomSum, sqfBinomTerm,
        Hex.Nat.choose_zero_right, Lean.Grind.Semiring.natCast_one,
        Nat.zero_sub, Lean.Grind.Semiring.one_mul]
      grind
  | succ degree ih =>
      rw [sqfPow_succ_left, ih,
        sqfBinomSum_succ_row a b degree (degree + 1) (by omega),
        sqfBinomSum_top_succ a b degree]
      grind

/-- The `0`-th binomial term of degree `prime` is `a ^ prime`. -/
private theorem sqfBinomTerm_prime_zero {S : Type u}
    [Lean.Grind.CommRing S] (a b : S) (prime : Nat) :
    sqfBinomTerm a b prime 0 = sqfPow a prime := by
  unfold sqfBinomTerm
  rw [Hex.Nat.choose_zero_right, Lean.Grind.Semiring.natCast_one,
    Nat.sub_zero, sqfPow_zero]
  grind

/-- The last binomial term of degree `prime` is `b ^ prime`. -/
private theorem sqfBinomTerm_prime_top {S : Type u}
    [Lean.Grind.CommRing S] (a b : S) (prime : Nat) :
    sqfBinomTerm a b prime prime = sqfPow b prime := by
  unfold sqfBinomTerm
  rw [Hex.Nat.choose_self, Lean.Grind.Semiring.natCast_one,
    Nat.sub_self, sqfPow_zero]
  grind

/-- In characteristic `prime`, every binomial term of degree `prime` strictly between the first
and the last vanishes, since `prime` divides the binomial coefficient. -/
private theorem sqfBinomTerm_prime_middle {S : Type u}
    [Lean.Grind.CommRing S] {prime : Nat} (hprime : Hex.Nat.Prime prime)
    (hchar : (prime : S) = 0) (a b : S) {k : Nat}
    (hk0 : 0 < k) (hkp : k < prime) :
    sqfBinomTerm a b prime k = 0 := by
  unfold sqfBinomTerm
  rw [natCast_choose_prime_eq_zero hprime hchar hk0 hkp]
  exact Lean.Grind.Semiring.zero_mul _

/-- In characteristic `prime`, any partial binomial sum of degree `prime` that stops before the
last term is `a ^ prime`. -/
private theorem sqfBinomSum_prime_middle {S : Type u}
    [Lean.Grind.CommRing S] {prime : Nat} (hprime : Hex.Nat.Prime prime)
    (hchar : (prime : S) = 0) (a b : S) {count : Nat}
    (hcount : count < prime) :
    sqfBinomSum a b prime (count + 1) = sqfPow a prime := by
  induction count with
  | zero =>
      change 0 + sqfBinomTerm a b prime 0 = sqfPow a prime
      rw [sqfBinomTerm_prime_zero]
      grind
  | succ count ih =>
      rw [sqfBinomSum, ih (by omega),
        sqfBinomTerm_prime_middle hprime hchar a b
          (by omega : 0 < count + 1) (by omega)]
      grind

/-- The Frobenius identity `(a + b) ^ p = a ^ p + b ^ p` in characteristic `p`, for `sqfPow`. -/
private theorem sqfPow_add_prime {S : Type u} [Lean.Grind.CommRing S]
    {prime : Nat} (hprime : Hex.Nat.Prime prime)
    (hchar : (prime : S) = 0) (a b : S) :
    sqfPow (a + b) prime = sqfPow a prime + sqfPow b prime := by
  have hprimePos : 0 < prime := Hex.Nat.Prime.pos hprime
  rw [sqfPow_add_binom, sqfBinomSum]
  have hmiddle : sqfBinomSum a b prime prime = sqfPow a prime := by
    have h := sqfBinomSum_prime_middle hprime hchar a b
      (count := prime - 1) (by omega)
    simpa [Nat.sub_add_cancel hprimePos] using h
  rw [hmiddle, sqfBinomTerm_prime_top]

/-- `sqfPow` agrees with the ring power. -/
private theorem sqfPow_eq_pow {S : Type u} [Lean.Grind.CommRing S]
    (a : S) (k : Nat) : sqfPow a k = a ^ k := by
  induction k with
  | zero => rw [sqfPow, Lean.Grind.Semiring.pow_zero]
  | succ k ih =>
      rw [sqfPow, ih, Lean.Grind.Semiring.pow_succ]

/-- The Frobenius identity `(a + b) ^ p = a ^ p + b ^ p` in characteristic `p`. -/
private theorem pow_add_prime {S : Type u} [Lean.Grind.CommRing S]
    {prime : Nat} (hprime : Hex.Nat.Prime prime)
    (hchar : (prime : S) = 0) (a b : S) :
    (a + b) ^ prime = a ^ prime + b ^ prime := by
  rw [← sqfPow_eq_pow, ← sqfPow_eq_pow, ← sqfPow_eq_pow]
  exact sqfPow_add_prime hprime hchar a b

/-- The `k`-th power of the term `c · m` is `c ^ k · m ^ k`. -/
private theorem mvMonomial_pow {S : Type u} [Lean.Grind.CommRing S]
    [DecidableEq S] [BEq S] [LawfulBEq S]
    (m : Mono n) (c : S) (k : Nat) :
    (monomial m c : MvPoly n S cmp) ^ k =
      monomial (Mono.scale k m) (c ^ k) := by
  induction k with
  | zero =>
      rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero,
        Mono.zero_scale]
      rfl
  | succ k ih =>
      rw [MvPoly.pow_succ, ih, monomial_mul_monomial,
        Lean.Grind.Semiring.pow_succ]
      congr 1
      calc
        Mono.mul (Mono.scale k m) m =
            Mono.mul (Mono.scale k m) (Mono.scale 1 m) := by
          rw [Mono.one_scale]
        _ = Mono.scale (k + 1) m := (Mono.add_scale k 1 m).symm

/-- The monomial whose exponents are those of `m` divided by `prime`, rounding down. -/
private def monoDiv (prime : Nat) (m : Mono n) : Mono n :=
  Hex.Vector.ofFn' fun i => m[i] / prime

/-- Each exponent of `monoDiv prime m` is the corresponding exponent of `m` divided by `prime`. -/
private theorem get_monoDiv (prime : Nat) (m : Mono n)
    (i : Fin n) : (monoDiv prime m)[i] = m[i] / prime := by
  unfold monoDiv
  change (Hex.Vector.ofFn' fun i : Fin n => m[i] / prime)[i.val] =
    m[i] / prime
  rw [Hex.Vector.getElem_ofFn' _ i.val i.isLt]

/-- If `prime` divides every exponent of `m`, then `m` is the `prime`-th power of
`monoDiv prime m`. -/
private theorem scale_monoDiv {prime : Nat}
    (m : Mono n) (hdiv : ∀ i : Fin n, prime ∣ m[i]) :
    Mono.scale prime (monoDiv prime m) = m := by
  apply Vector.ext
  intro i hi
  let j : Fin n := ⟨i, hi⟩
  have hgoal :
      (Mono.scale prime (monoDiv prime m))[j] = m[j] := by
    rw [Mono.getElem_scale, get_monoDiv, Nat.mul_comm]
    exact Nat.div_mul_cancel (hdiv j)
  exact hgoal

/-- The polynomial `Σ c * x^m` over a list of `(m, c)` terms. -/
private def termSum {S : Type u} [Lean.Grind.CommRing S]
    [DecidableEq S] [BEq S] [LawfulBEq S]
    (terms : List (Mono n × S)) : MvPoly n S cmp :=
  match terms with
  | [] => 0
  | term :: rest => monomial term.1 term.2 + termSum rest

/-- Folding `addMonomial` over `terms` from `acc` gives `acc` plus the sum of the terms. -/
private theorem foldTerms_eq_add_sum {S : Type u} [Lean.Grind.CommRing S]
    [DecidableEq S] [BEq S] [LawfulBEq S]
    (terms : List (Mono n × S)) (acc : MvPoly n S cmp) :
    terms.foldl (fun p term => addMonomial p term.1 term.2) acc =
      acc + termSum terms := by
  induction terms generalizing acc with
  | nil => exact (add_zero acc).symm
  | cons term rest ih =>
      rw [List.foldl_cons, ih, addMonomial_eq, termSum, add_assoc]

/-- A polynomial is the sum of its own terms. -/
private theorem termSum_termsList {S : Type u} [Lean.Grind.CommRing S]
    [DecidableEq S] [BEq S] [LawfulBEq S]
    (p : MvPoly n S cmp) : termSum p.termsList = p := by
  calc
    termSum p.termsList = ofTerms p.termsList := by
      unfold ofTerms
      rw [foldTerms_eq_add_sum, zero_add]
    _ = p := by
      apply MvPoly.ext
      intro m
      rw [coeff_ofTerms, coeff_terms]

/-- Frobenius on a sum of terms: in characteristic `prime`, the `prime`-th power of
`Σ c · m` is `Σ c ^ prime · m ^ prime`. -/
private theorem termSum_map_add_prime {S : Type u}
    [Lean.Grind.CommRing S] [DecidableEq S] [BEq S] [LawfulBEq S]
    {prime : Nat} (hprime : Hex.Nat.Prime prime)
    (hchar : (prime : S) = 0) (terms : List (Mono n × S)) :
    (termSum terms : MvPoly n S cmp) ^ prime =
      termSum (terms.map fun term =>
        (Mono.scale prime term.1, term.2 ^ prime)) := by
  have hcharPoly :
      (prime : MvPoly n S cmp) = (0 : MvPoly n S cmp) := by
    apply MvPoly.ext
    intro m
    rw [coeff_natCast, coeff_zero]
    by_cases hm : m = Mono.zero
    · rw [ite_eq_left hm, hchar]
    · rw [ite_eq_right hm]
  induction terms with
  | nil =>
      change (0 : MvPoly n S cmp) ^ prime = 0
      have hprimePos := Hex.Nat.Prime.pos hprime
      cases prime with
      | zero => contradiction
      | succ k => rw [MvPoly.pow_succ, MvPoly.mul_zero]
  | cons term rest ih =>
      change (monomial term.1 term.2 + termSum rest) ^ prime =
        monomial (Mono.scale prime term.1) (term.2 ^ prime) +
          termSum (rest.map fun term =>
            (Mono.scale prime term.1, term.2 ^ prime))
      rw [pow_add_prime hprime hcharPoly, mvMonomial_pow, ih]

/-- A chosen `prime`-th root of `a` in a ring where every element has a `prime`-th root. -/
private noncomputable def perfectCoeffRoot {S : Type u}
    [Lean.Grind.CommRing S] {prime : Nat}
    (hperfect : ∀ a : S, ∃ b : S, b ^ prime = a) (a : S) : S :=
  Classical.choose (hperfect a)

/-- The chosen root `perfectCoeffRoot hperfect a` is a `prime`-th root of `a`. -/
private theorem perfectCoeffRoot_pow {S : Type u}
    [Lean.Grind.CommRing S] {prime : Nat}
    (hperfect : ∀ a : S, ∃ b : S, b ^ prime = a) (a : S) :
    (perfectCoeffRoot hperfect a) ^ prime = a :=
  Classical.choose_spec (hperfect a)

/-- The term-by-term `prime`-th root of `p` over the fraction field: each term `c * x^m` becomes
a chosen `prime`-th root of `c` times `x^(m / prime)`. -/
private noncomputable def perfectPolyRoot
    [Div R] [ExactDivLaws R] [Hex.Fraction.NonzeroOne R]
    {prime : Nat}
    (hperfect : ∀ a : Hex.Fraction R,
      ∃ b : Hex.Fraction R, b ^ prime = a)
    (p : MvPoly n R cmp) : MvPoly n (Hex.Fraction R) cmp :=
  termSum (p.termsList.map fun term =>
    (monoDiv prime term.1,
      perfectCoeffRoot hperfect (Hex.Fraction.ofCoeff term.2)))

omit [LawfulBezoutOps R] [GcdProducer R] [LawfulGcdOps R] [Dvd R] [BezoutOps R] in
/-- The embedding into the fraction field sends the term `c · m` to the term `c · m` with `c`
embedded. -/
private theorem fractionMap_monomial
    [Div R] [ExactDivLaws R] [Hex.Fraction.NonzeroOne R]
    (m : Mono n) (c : R) :
    fractionMap (monomial m c : MvPoly n R cmp) =
      (monomial m (Hex.Fraction.ofCoeff c) :
        MvPoly n (Hex.Fraction R) cmp) := by
  apply MvPoly.ext
  intro k
  rw [fractionMap, coeff_mapCoeffs Hex.Fraction.ofCoeff_zero,
    coeff_monomial, coeff_monomial]
  by_cases hkm : k = m
  · rw [ite_eq_left hkm, ite_eq_left hkm]
  · rw [ite_eq_right hkm, ite_eq_right hkm]
    exact (Hex.Fraction.ofCoeff_eq_zero_iff _).mpr rfl

omit [LawfulBezoutOps R] [GcdProducer R] [LawfulGcdOps R] [Dvd R] [BezoutOps R] in
/-- The embedding into the fraction field commutes with sums of terms. -/
private theorem fractionMap_termSum
    [Div R] [ExactDivLaws R] [Hex.Fraction.NonzeroOne R]
    (terms : List (Mono n × R)) :
    fractionMap (termSum terms : MvPoly n R cmp) =
      termSum (terms.map fun term =>
        (term.1, Hex.Fraction.ofCoeff term.2)) := by
  induction terms with
  | nil =>
      change fractionMap (0 : MvPoly n R cmp) =
        (0 : MvPoly n (Hex.Fraction R) cmp)
      exact fractionMap_zero
  | cons term rest ih =>
      change fractionMap
          (monomial term.1 term.2 + termSum rest) =
        monomial term.1 (Hex.Fraction.ofCoeff term.2) +
          termSum (rest.map fun term =>
            (term.1, Hex.Fraction.ofCoeff term.2))
      rw [fractionMap_add, fractionMap_monomial, ih]

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- When `prime` is a prime that vanishes in the fraction field and every partial derivative of
`p` is zero, every exponent of every term of `p` is divisible by `prime`. -/
private theorem exponent_dvd_of_derivatives_zero
    [Div R] [ExactDivLaws R] [Hex.Fraction.NonzeroOne R]
    {prime : Nat} (hprime : Hex.Nat.Prime prime)
    (hchar : (prime : Hex.Fraction R) = 0)
    (p : MvPoly n R cmp) (hderiv : ∀ i, derivative i p = 0) :
    ∀ term ∈ p.termsList, ∀ i : Fin n, prime ∣ term.1[i] := by
  intro term hterm i
  rcases term with ⟨m, c⟩
  by_cases he : m[i] = 0
  · rw [he]
    exact Nat.dvd_zero prime
  have hsucc : Mono.succAt i (predAt i m) = m :=
    ((predAt_eq_iff i (predAt i m) m he).mp rfl).symm
  have hdegree := congrArg (Mono.degreeOf i) hsucc
  rw [degreeOf_succAt] at hdegree
  have hcoeff := congrArg (coeff (predAt i m)) (hderiv i)
  rw [coeff_derivative, coeff_zero, hsucc] at hcoeff
  have hc : c ≠ 0 := by
    intro hzero
    subst c
    exact coeff?_ne_zero p m (mem_termsList_iff.mp hterm)
  have hcoeffTerm : coeff m p = c := coeff_eq_of_mem_terms p hterm
  rw [hcoeffTerm] at hcoeff
  change ((Mono.degreeOf i (predAt i m) + 1 : Nat) : R) * c = 0 at hcoeff
  rw [hdegree] at hcoeff
  have hcastR : ((m[i] : Nat) : R) = 0 := by
    rcases LawfulGcdOps.no_zero_div ((m[i] : Nat) : R) c hcoeff with
      hzero | hzero
    · exact hzero
    · exact False.elim (hc hzero)
  have hcastF : ((m[i] : Nat) : Hex.Fraction R) = 0 := by
    change Hex.Fraction.ofCoeff ((m[i] : Nat) : R) = 0
    exact (Hex.Fraction.ofCoeff_eq_zero_iff _).mpr hcastR
  exact prime_dvd_of_natCast_eq_zero hprime hchar
    (fun h => Lean.Grind.Field.zero_ne_one h.symm) hcastF

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- If `prime` is a prime vanishing in the fraction field, every element of the fraction field
has a `prime`-th root, and every partial derivative of `p` is zero, then
`perfectPolyRoot hperfect p` is a `prime`-th root of `fractionMap p`. -/
private theorem perfectPolyRoot_pow
    [Div R] [ExactDivLaws R] [Hex.Fraction.NonzeroOne R]
    {prime : Nat} (hprime : Hex.Nat.Prime prime)
    (hchar : (prime : Hex.Fraction R) = 0)
    (hperfect : ∀ a : Hex.Fraction R,
      ∃ b : Hex.Fraction R, b ^ prime = a)
    (p : MvPoly n R cmp) (hderiv : ∀ i, derivative i p = 0) :
    (perfectPolyRoot hperfect p) ^ prime = fractionMap p := by
  let rootTerms := p.termsList.map fun term =>
    (monoDiv prime term.1,
      perfectCoeffRoot hperfect (Hex.Fraction.ofCoeff term.2))
  have hpowered :
      rootTerms.map (fun term =>
        (Mono.scale prime term.1, term.2 ^ prime)) =
        p.termsList.map fun term =>
          (term.1, Hex.Fraction.ofCoeff term.2) := by
    unfold rootTerms
    rw [List.map_map]
    apply List.map_congr_left
    intro term hterm
    apply Prod.ext
    · exact scale_monoDiv term.1
        (exponent_dvd_of_derivatives_zero hprime hchar p hderiv term hterm)
    · exact perfectCoeffRoot_pow hperfect _
  calc
    (perfectPolyRoot hperfect p) ^ prime =
        termSum (rootTerms.map fun term =>
          (Mono.scale prime term.1, term.2 ^ prime)) := by
      unfold perfectPolyRoot
      exact termSum_map_add_prime hprime hchar rootTerms
    _ = termSum (p.termsList.map fun term =>
          (term.1, Hex.Fraction.ofCoeff term.2)) := by rw [hpowered]
    _ = fractionMap (termSum p.termsList : MvPoly n R cmp) :=
      (fractionMap_termSum p.termsList).symm
    _ = fractionMap p := by rw [termSum_termsList]

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- A primitive polynomial has executable content `1`. -/
theorem content_eq_one_of_primitive
    {p : MvPoly n R cmp} (hprimitive : Primitive p) : content p = 1 := by
  have hcommon : ∀ c, c ∈ coefficientList p → content p ∣ c := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨term, hterm, rfl⟩
    rcases term with ⟨m, c⟩
    rw [← coeff_eq_of_mem_terms p hterm]
    exact scalarContent_dvd_coeff p m
  rcases hprimitive (content p) hcommon with ⟨u, hu⟩
  have hunit : GcdOps.isUnit (content p) = true :=
    (LawfulGcdOps.isUnit_iff _).mpr ⟨u, hu⟩
  have hnormalize : normalize (content p) = content p :=
    normalize_scalarContent p
  calc
    content p = normalize (content p) := hnormalize.symm
    _ = 1 := LawfulGcdOps.normalize_unit _ hunit

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- A divisor of a primitive polynomial is primitive. -/
theorem primitive_of_dvd_primitive
    {p q : MvPoly n R cmp} (hp : Primitive p) (hqp : q ∣ p) :
    Primitive q := by
  rcases hqp with ⟨a, ha⟩
  intro d hd
  have hdContent : d ∣ content q := by
    apply dvd_scalarContent q d
    intro m
    by_cases hm : m ∈ q.monomials
    · rcases List.mem_map.mp hm with ⟨term, hterm, hmono⟩
      rcases term with ⟨termMono, termCoeff⟩
      simp only at hmono
      subst termMono
      rw [coeff_eq_of_mem_terms q hterm]
      apply hd termCoeff
      exact List.mem_map.mpr ⟨(m, termCoeff), hterm, rfl⟩
    · rw [coeff_eq_zero_of_not_mem m q hm]
      apply (LawfulGcdOps.dvd_iff d 0).mpr
      exact ⟨0, by grind⟩
  rcases (LawfulGcdOps.dvd_iff d (content q)).mp hdContent with ⟨u, hu⟩
  have hcontent := congrArg content ha
  rw [content_mul] at hcontent
  have hpContent : content p = 1 := content_eq_one_of_primitive hp
  refine ⟨content a * u, ?_⟩
  calc
    d * (content a * u) = content a * (u * d) := by grind
    _ = content a * content q := by rw [hu]; grind
    _ = content p := hcontent.symm
    _ = 1 := hpContent

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- If `q * r = p` with `p` and `r` normalized and `r` nonzero, then `q` is normalized. -/
theorem normalized_left_factor [IsMonomialOrder cmp]
    {p q r : MvPoly n R cmp} (hp : polyNormalize p = p)
    (hr : polyNormalize r = r) (hr0 : r ≠ 0)
    (hproduct : q * r = p) : polyNormalize q = q := by
  have hnormProduct := polyNormalize_mul q r
  rw [hproduct, hp, hr] at hnormProduct
  have hzero : (polyNormalize q - q) * r = 0 := by
    calc
      (polyNormalize q - q) * r =
          polyNormalize q * r - q * r := by grind
      _ = p - p := by rw [← hnormProduct, hproduct]
      _ = 0 := by grind
  rcases GcdDomainLaws.no_zero_div (polyNormalize q - q) r hzero with
    hcancel | hzero
  · grind
  · exact False.elim (hr0 hzero)

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- A primitive, constant, normalized polynomial is `1`. -/
theorem primitive_const_normalized_eq_one [IsMonomialOrder cmp]
    {p : MvPoly n R cmp} (hp : Primitive p)
    (hconst : IsConst p) (hnormalized : polyNormalize p = p) : p = 1 := by
  have hunit := unit_of_const_dvd_primitive hp hconst
    (show p ∣ p from ⟨1, (MvPoly.one_mul p).symm⟩)
  calc
    p = polyNormalize p := hnormalized.symm
    _ = 1 := polyNormalize_unit p hunit

/-- A divisor of a polynomial whose content in variable `i` is `1` also has content `1` in that
variable. -/
theorem contentIn_one_of_dvd
    {m : Nat} {order : Mono (m + 1) → Mono (m + 1) → Ordering}
    [Std.TransCmp order] [Std.LawfulEqCmp order]
    [IsMonomialOrder order]
    (i : Fin (m + 1)) {p d : MvPoly (m + 1) R order}
    (hp : contentIn i Mono.lex p = 1) (hdp : d ∣ p) :
    contentIn i Mono.lex d = 1 := by
  rcases hdp with ⟨a, ha⟩
  have hcontent := congrArg (contentIn i Mono.lex) ha
  rw [contentIn_mul, hp] at hcontent
  have hunit : polyIsUnit (contentIn i Mono.lex d) = true := by
    apply (polyIsUnit_iff _).mpr
    refine ⟨contentIn i Mono.lex a, ?_⟩
    rw [MvPoly.mul_comm]
    exact hcontent.symm
  calc
    contentIn i Mono.lex d =
        polyNormalize (contentIn i Mono.lex d) :=
      (contentIn_normalized i Mono.lex d).symm
    _ = 1 := polyNormalize_unit _ hunit

/-- Dividing two polynomials by their gcd leaves exact quotients that are coprime; this is the step
Yun's squarefree decomposition iterates. -/
theorem gcd_quotients [IsMonomialOrder cmp]
    {b d : MvPoly n R cmp} (hb0 : b ≠ 0) :
    let factor := gcd b d
    let nextB := quotient b factor
    let nextC := quotient d factor
    factor ≠ 0 ∧ nextB * factor = b ∧ nextC * factor = d ∧
      (∀ e, e ∣ nextB → e ∣ nextC → polyIsUnit e = true) := by
  let factor := gcd b d
  let nextB := quotient b factor
  let nextC := quotient d factor
  have hfactorB : factor ∣ b := gcd_dvd_left b d
  have hfactorD : factor ∣ d := gcd_dvd_right b d
  have hfactor0 : factor ≠ 0 := by
    intro hzero
    rcases hfactorB with ⟨a, ha⟩
    rw [hzero, MvPoly.mul_zero] at ha
    exact hb0 ha
  have hnextB : nextB * factor = b :=
    quotient_mul_of_dvd hfactor0 hfactorB
  have hnextC : nextC * factor = d :=
    quotient_mul_of_dvd hfactor0 hfactorD
  refine ⟨hfactor0, hnextB, hnextC, ?_⟩
  intro e heB heC
  have hcommonB : factor * e ∣ b := by
    rcases heB with ⟨a, ha⟩
    change nextB = a * e at ha
    refine ⟨a, ?_⟩
    calc
      b = nextB * factor := hnextB.symm
      _ = (a * e) * factor := by rw [ha]
      _ = a * (factor * e) := by grind
  have hcommonD : factor * e ∣ d := by
    rcases heC with ⟨a, ha⟩
    change nextC = a * e at ha
    refine ⟨a, ?_⟩
    calc
      d = nextC * factor := hnextC.symm
      _ = (a * e) * factor := by rw [ha]
      _ = a * (factor * e) := by grind
  rcases dvd_gcd b d (factor * e) hcommonB hcommonD with ⟨a, ha⟩
  have hzero : factor * (1 - a * e) = 0 := by
    calc
      factor * (1 - a * e) = factor - a * (factor * e) := by grind
      _ = 0 := by rw [← ha]; grind
  rcases GcdDomainLaws.no_zero_div factor (1 - a * e) hzero with
    hzero | hcancel
  · exact False.elim (hfactor0 hzero)
  · apply (polyIsUnit_iff e).mpr
    refine ⟨a, ?_⟩
    grind

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- A power of a normalized polynomial is normalized. -/
theorem polyNormalize_pow [IsMonomialOrder cmp]
    {p : MvPoly n R cmp} (hp : polyNormalize p = p) :
    ∀ k : Nat, polyNormalize (p ^ k) = p ^ k := by
  intro k
  induction k with
  | zero =>
      rw [MvPoly.pow_zero]
      exact polyNormalize_unit 1 (by
        apply (polyIsUnit_iff (1 : MvPoly n R cmp)).mpr
        exact ⟨1, MvPoly.mul_one 1⟩)
  | succ k ih =>
      rw [MvPoly.pow_succ, polyNormalize_mul, ih, hp]

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- A power of a nonzero polynomial is nonzero. -/
theorem mv_pow_ne_zero {p : MvPoly n R cmp} (hp : p ≠ 0) :
    ∀ k : Nat, p ^ k ≠ 0 := by
  intro k
  induction k with
  | zero =>
      rw [MvPoly.pow_zero]
      exact GcdDomainLaws.one_ne_zero
  | succ k ih =>
      rw [MvPoly.pow_succ]
      intro hzero
      rcases GcdDomainLaws.no_zero_div (p ^ k) p hzero with h | h
      · exact ih h
      · exact hp h

omit [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R] in
/-- Every power of `1` is `1`. -/
theorem mv_one_pow :
    ∀ k : Nat, (1 : MvPoly n R cmp) ^ k = 1 := by
  intro k
  induction k with
  | zero => exact MvPoly.pow_zero 1
  | succ k ih => rw [MvPoly.pow_succ, ih, MvPoly.one_mul]

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- The square of a primitive polynomial is primitive. -/
private theorem primitive_mul_self
    {p : MvPoly n R cmp} (hprimitive : Primitive p) :
    Primitive (p * p) := by
  apply primitive_of_scalarContent_one
  change content (p * p) = 1
  rw [content_mul, content_eq_one_of_primitive hprimitive,
    Lean.Grind.Semiring.one_mul]

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- Gauss's lemma: the product of primitive polynomials is primitive. -/
theorem primitive_mul
    {p q : MvPoly n R cmp} (hp : Primitive p) (hq : Primitive q) :
    Primitive (p * q) := by
  apply primitive_of_scalarContent_one
  change content (p * q) = 1
  rw [content_mul, content_eq_one_of_primitive hp,
    content_eq_one_of_primitive hq, Lean.Grind.Semiring.one_mul]

omit [LawfulBezoutOps R] [GcdProducer R] [LawfulGcdOps R] [Dvd R] [BezoutOps R] in
/-- A polynomial that becomes a unit over the fraction field is a constant. -/
private theorem isConst_of_fractionMap_unit
    [Div R] [ExactDivLaws R] [Hex.Fraction.NonzeroOne R]
    (p : MvPoly n R cmp)
    (hunit : ∃ u : MvPoly n (Hex.Fraction R) cmp,
      fractionMap p * u = 1) : IsConst p := by
  rcases hunit with ⟨u, hu⟩
  rcases unit_eq_C
      (fun h => Lean.Grind.Field.zero_ne_one h.symm)
      (fun a b hab => by
        by_cases ha : a = 0
        · exact Or.inl ha
        · exact Or.inr (by
            by_cases hb : b = 0
            · exact hb
            · exact False.elim ((ExactDivLaws.mul_ne_zero ha hb) hab)))
      hu with ⟨c, _, hpC, _⟩
  have hpC' : p = C (coeff Mono.zero p) := by
    apply MvPoly.ext
    intro m
    rw [coeff_C]
    by_cases hm : m = Mono.zero
    · rw [ite_eq_left hm]
      subst m
      rfl
    · rw [ite_eq_right hm]
      have hc := congrArg (coeff m) hpC
      rw [fractionMap, coeff_mapCoeffs Hex.Fraction.ofCoeff_zero,
        coeff_C, ite_eq_right hm] at hc
      exact (Hex.Fraction.ofCoeff_eq_zero_iff _).mp hc
  rw [hpC']
  exact isConst_C _

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- Over a ring whose fraction field is perfect of prime characteristic, a nonzero divisor of a
squarefree polynomial whose partial derivatives all vanish is constant: such a divisor would be a
`p`th power and hence not squarefree. -/
theorem isConst_of_derivatives_zero_perfect
    [Div R] [ExactDivLaws R] [Hex.Fraction.NonzeroOne R]
    {prime : Nat} (hprime : Hex.Nat.Prime prime)
    (hchar : (prime : Hex.Fraction R) = 0)
    (hperfect : ∀ a : Hex.Fraction R,
      ∃ b : Hex.Fraction R, b ^ prime = a)
    {q g : MvPoly n R cmp} (hsquarefree : Squarefree q)
    (hgq : g ∣ q) (hg0 : g ≠ 0)
    (hderiv : ∀ i, derivative i g = 0) : IsConst g := by
  let H := perfectPolyRoot hperfect g
  have hpow : H ^ prime = fractionMap g :=
    perfectPolyRoot_pow hprime hchar hperfect g hderiv
  have hmapG0 : fractionMap g ≠ 0 := by
    intro hzero
    apply hg0
    apply fractionMap_injective
    rw [fractionMap_zero, hzero]
  have hH0 : H ≠ 0 := by
    intro hzero
    apply hmapG0
    rw [← hpow, hzero]
    have hp : 0 < prime := Hex.Nat.Prime.pos hprime
    cases prime with
    | zero => contradiction
    | succ k => rw [MvPoly.pow_succ, MvPoly.mul_zero]
  rcases fraction_primitive_rep hH0 with
    ⟨h, hprimitive, hHMap, hMapH⟩
  rcases hMapH with ⟨b, hHb⟩
  have hsquareFraction : fractionMap (h * h) ∣ fractionMap g := by
    refine ⟨H ^ (prime - 2) * b * b, ?_⟩
    rw [fractionMap_mul, ← hpow]
    calc
      H ^ prime = H ^ ((prime - 2) + 2) := by
        congr 1
        have := Hex.Nat.Prime.two_le hprime
        omega
      _ = H ^ (prime - 2) * H ^ 2 :=
        Lean.Grind.Semiring.pow_add H (prime - 2) 2
      _ = H ^ (prime - 2) * (H * H) := by
        rw [show 2 = 1 + 1 by omega, Lean.Grind.Semiring.pow_add,
          Lean.Grind.Semiring.pow_one]
      _ = (H ^ (prime - 2) * b * b) *
          (fractionMap h * fractionMap h) := by
        rw [hHb]
        grind
  have hsquareIntegral : h * h ∣ g :=
    primitive_dvd_fraction (primitive_mul_self hprimitive) hsquareFraction
  have hsquareQ : h * h ∣ q := Hex.dvdTrans hsquareIntegral hgq
  have hconst : IsConst h := hsquarefree.2 h hsquareQ
  have hunitH : ∃ u : MvPoly n (Hex.Fraction R) cmp, H * u = 1 := by
    have hunitBase := unit_of_const_dvd_primitive hprimitive hconst
      (show h ∣ h from ⟨1, (MvPoly.one_mul h).symm⟩)
    rcases (polyIsUnit_iff h).mp hunitBase with ⟨v, hv⟩
    have hmapUnit : fractionMap h * fractionMap v = 1 := by
      calc
        fractionMap h * fractionMap v = fractionMap (h * v) :=
          (fractionMap_mul h v).symm
        _ = fractionMap 1 := by rw [hv]
        _ = 1 := fractionMap_one
    rcases hHMap with ⟨a, ha⟩
    refine ⟨a * fractionMap v, ?_⟩
    calc
      H * (a * fractionMap v) = (a * H) * fractionMap v := by grind
      _ = fractionMap h * fractionMap v := by rw [← ha]
      _ = 1 := hmapUnit
  rcases hunitH with ⟨u, hu⟩
  apply isConst_of_fractionMap_unit g
  refine ⟨u ^ prime, ?_⟩
  calc
    fractionMap g * u ^ prime = H ^ prime * u ^ prime := by rw [hpow]
    _ = (H * u) ^ prime :=
      (Lean.Grind.CommSemiring.mul_pow H u prime).symm
    _ = 1 ^ prime := by rw [hu]
    _ = 1 := Lean.Grind.Semiring.one_pow prime

/-- For a primitive polynomial, the gcd with all partial derivatives is a unit exactly when the
polynomial is squarefree, provided divisors with vanishing derivatives are constant; the hypothesis
isolates the only place where the characteristic matters. -/
theorem gcdList_unit_iff_squarefree_of_kernel [IsMonomialOrder cmp]
    (q : MvPoly n R cmp) (hprimitive : Primitive q)
    (hkernel : Squarefree q → ∀ g : MvPoly n R cmp, g ∣ q → g ≠ 0 →
      (∀ i, derivative i g = 0) → IsConst g) :
    polyIsUnit (gcdList (q :: derivatives q)) = true ↔ Squarefree q := by
  constructor
  · intro hunit
    refine ⟨?_, ?_⟩
    · intro hq0
      subst q
      rw [gcdList_derivatives_zero] at hunit
      rcases (polyIsUnit_iff (0 : MvPoly n R cmp)).mp hunit with ⟨u, hu⟩
      rw [MvPoly.zero_mul] at hu
      exact LawfulGcdOps.one_ne_zero hu.symm
    · intro d hd
      have hdq : d ∣ q := by
        rcases hd with ⟨a, ha⟩
        refine ⟨a * d, ?_⟩
        calc
          q = a * (d * d) := ha
          _ = (a * d) * d := (MvPoly.mul_assoc ..).symm
      have hdall : ∀ p ∈ q :: derivatives q, d ∣ p := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hdq
        · rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
          exact derivative_dvd_of_square_dvd i hd
      have hdg : d ∣ gcdList (q :: derivatives q) := dvd_gcdList hdall
      rcases hdg with ⟨a, ha⟩
      rcases (polyIsUnit_iff _).mp hunit with ⟨u, hu⟩
      apply isConst_of_unit d
      apply (polyIsUnit_iff d).mpr
      refine ⟨a * u, ?_⟩
      calc
        d * (a * u) = (a * d) * u := by grind
        _ = gcdList (q :: derivatives q) * u := by rw [← ha]
        _ = 1 := hu
  · intro hsq
    let g := gcdList (q :: derivatives q)
    have hgq : g ∣ q := gcdList_dvd (by simp)
    by_cases hq0 : q = 0
    · exact False.elim (hsq.1 hq0)
    have hg0 : g ≠ 0 := by
      intro hgzero
      rcases hgq with ⟨a, ha⟩
      rw [hgzero, MvPoly.mul_zero] at ha
      exact hq0 ha
    have hgq' := hgq
    rcases hgq with ⟨e, hqe⟩
    have hcop : ∀ k, k ∣ e → k ∣ g → ∃ u, k * u = 1 := by
      intro k hke hkg
      rcases hke with ⟨a, hea⟩
      rcases hkg with ⟨b, hgb⟩
      have hsqdiv : k * k ∣ q := by
        refine ⟨a * b, ?_⟩
        rw [hqe, hea, hgb]
        grind
      have hkconst := hsq.2 k hsqdiv
      have hkq : k ∣ q := by
        refine ⟨g * a, ?_⟩
        rw [hqe, hea]
        grind
      have hkunit := unit_of_const_dvd_primitive hprimitive hkconst hkq
      exact (polyIsUnit_iff k).mp hkunit
    have hgd : ∀ i, g ∣ derivative i g := by
      intro i
      have hgDerivQ : g ∣ derivative i q := by
        apply gcdList_dvd
        apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      rcases hgDerivQ with ⟨x, hx⟩
      have hged : g ∣ derivative i g * e := by
        refine ⟨x - derivative i e, ?_⟩
        rw [hqe, derivative_mul] at hx
        grind
      exact CoprimeCancelLaws.cancel_coprime (derivative i g) e g g hcop hged
        ⟨derivative i g, by grind⟩
    have hgDeriv : ∀ i, derivative i g = 0 :=
      fun i => derivative_eq_zero_of_dvd i g hg0 (hgd i)
    exact unit_of_const_dvd_primitive hprimitive
      (hkernel hsq g hgq' hg0 hgDeriv)
      (gcdList_dvd (by simp))

/-- In characteristic zero, the all-partials gcd criterion is equivalent to
relative squarefreeness for a primitive polynomial. -/
theorem gcdList_unit_iff_squarefree_charZero [IsMonomialOrder cmp]
    [NatNoZero R]
    (q : MvPoly n R cmp) (hprimitive : Primitive q) :
    polyIsUnit (gcdList (q :: derivatives q)) = true ↔ Squarefree q := by
  apply gcdList_unit_iff_squarefree_of_kernel q hprimitive
  intro _ g _ _ hderiv
  exact isConst_of_derivatives_zero g hderiv

/-- If `q = r * g` with `g` the gcd of `q` and its derivatives, and `d` divides `r` and all
derivatives of `r`, then every power of `d` divides `g`. -/
theorem powers_dvd_derivative_gcd [IsMonomialOrder cmp]
    {q g r d : MvPoly n R cmp}
    (hg : g = gcdList (q :: derivatives q))
    (hreconstruct : r * g = q)
    (hdr : d ∣ r) (hdderiv : ∀ i, d ∣ derivative i r) :
    ∀ k : Nat, d ^ (k + 1) ∣ g := by
  intro k
  induction k with
  | zero =>
      rw [MvPoly.pow_succ, MvPoly.pow_zero, MvPoly.one_mul]
      rw [hg]
      apply dvd_gcdList
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · rw [← hreconstruct]
        exact dvd_mul_right_poly g hdr
      · rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
        rw [← hreconstruct, derivative_mul]
        apply dvd_add_poly
        · exact dvd_mul_right_poly g (hdderiv i)
        · exact dvd_mul_right_poly (derivative i g) hdr
  | succ k ih =>
      rcases hdr with ⟨a, ha⟩
      rcases ih with ⟨b, hb⟩
      have hcofactor : ∀ i, d ∣ a * derivative i d := by
        intro i
        have hfirst : d ∣ derivative i a * d :=
          ⟨derivative i a, by grind⟩
        have hdiff := dvd_sub_poly (hdderiv i) hfirst
        have heq : derivative i r - derivative i a * d =
            a * derivative i d := by
          rw [ha, derivative_mul]
          grind
        rw [heq] at hdiff
        exact hdiff
      have hq : d ^ (k + 1 + 1) ∣ q := by
        refine ⟨a * b, ?_⟩
        calc
          q = r * g := hreconstruct.symm
          _ = (a * d) * (b * d ^ (k + 1)) := by rw [ha, hb]
          _ = (a * b) * (d ^ (k + 1) * d) := by grind
          _ = (a * b) * d ^ (k + 1 + 1) :=
            congrArg (fun x => (a * b) * x)
              (MvPoly.pow_succ d (k + 1)).symm
      have hderivative : ∀ i, d ^ (k + 1 + 1) ∣ derivative i q := by
        intro i
        rw [← hreconstruct, derivative_mul]
        apply dvd_add_poly
        · rcases hdderiv i with ⟨c, hc⟩
          refine ⟨c * b, ?_⟩
          calc
            derivative i r * g = (c * d) * (b * d ^ (k + 1)) := by
              rw [hc, hb]
            _ = (c * b) * (d ^ (k + 1) * d) := by grind
            _ = (c * b) * d ^ (k + 1 + 1) :=
              congrArg (fun x => (c * b) * x)
                (MvPoly.pow_succ d (k + 1)).symm
        · rw [hb, derivative_mul]
          rw [MvPoly.mul_add]
          apply dvd_add_poly
          · refine ⟨a * derivative i b, ?_⟩
            calc
              r * (derivative i b * d ^ (k + 1)) =
                  (a * d) * (derivative i b * d ^ (k + 1)) := by rw [ha]
              _ = (a * derivative i b) * (d ^ (k + 1) * d) := by grind
              _ = (a * derivative i b) * d ^ (k + 1 + 1) :=
                congrArg (fun x => (a * derivative i b) * x)
                  (MvPoly.pow_succ d (k + 1)).symm
          · have hpower := pow_succ_dvd_mul_derivative i (hcofactor i) k
            rcases hpower with ⟨c, hc⟩
            refine ⟨b * c, ?_⟩
            calc
              r * (b * derivative i (d ^ (k + 1))) =
                  (a * d) * (b * derivative i (d ^ (k + 1))) := by rw [ha]
              _ = b * d * (a * derivative i (d ^ (k + 1))) := by grind
              _ = b * d * (c * d ^ (k + 1)) := by rw [hc]
              _ = (b * c) * (d ^ (k + 1) * d) := by grind
              _ = (b * c) * d ^ (k + 1 + 1) :=
                congrArg (fun x => (b * c) * x)
                  (MvPoly.pow_succ d (k + 1)).symm
      rw [hg]
      apply dvd_gcdList
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hq
      · rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
        exact hderivative i


end Hex.MvPoly
