/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoverings.McCallum
public import HexCoveringsTheory.Cover
public import TauCeti.RingTheory.MvPolynomial.OrderAt

/-!
# Kernel polynomials as real polynomials, and constant order

McCallum's lifting theorem is stated for real polynomials and their order of vanishing
(`MvPolynomial.orderAt`). This file reads the certificate's kernel term lists as real
polynomials and transfers constant order through the checked product witnesses.

* `kpoly k f`: a term list as a real polynomial in `k` variables; it evaluates as the term list
  (`eval_kpoly`).
* `rmember k f`: a level member as a real polynomial in its main variable, the form of Tau Ceti's
  lifting theorem. It is the image of the checker's dense view (`rmember_eq`), so its
  coefficients and resultants are the images of the checker's (`coeff_rmember`,
  `resultant_map_toReal`).
* `OrderConst S p`: `p` has constant order on `S`. A checked product witness over path factors of
  constant order has constant order (`orderConst_of_check`).
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula TauCeti Set HexCoveringsTheory

namespace HexCoveringsTheory

variable {k : ℕ}

/-! ## Kernel polynomials over `ℝ` -/

/-- The real image of an integer polynomial in `k` variables. -/
noncomputable def toReal (k : ℕ) : RealFormula.Poly k →+* MvPolynomial (Fin k) ℝ :=
  (MvPolynomial.map (Int.castRingHom ℝ)).comp
    (HexMvPolyTheory.equiv (n := k) (R := ℤ) (cmp := Mono.lex)).toRingHom

/-- `toReal k p` is the Mathlib polynomial of `p` with its integer coefficients cast to `ℝ`. -/
theorem toReal_apply (p : RealFormula.Poly k) :
    toReal k p = MvPolynomial.map (Int.castRingHom ℝ) (HexMvPolyTheory.toMvPolynomial p) := by
  simp [toReal]

/-- Casting coefficients from `ℤ` to `ℝ` loses nothing: distinct Hex polynomials have distinct real
images. Equalities between real images therefore transfer back to the checker's polynomials. -/
theorem toReal_injective : Function.Injective (toReal k) :=
  (MvPolynomial.map_injective _ (RingHom.injective_int _)).comp
    (HexMvPolyTheory.equiv (n := k) (R := ℤ) (cmp := Mono.lex)).injective

private theorem length_pad {f : KPoly} (hf : ∀ u ∈ f, u.1.length ≤ k) :
    ∀ u ∈ Cert.pad k f, u.1.length = k := by
  intro u hu
  simp only [Cert.pad, List.mem_map] at hu
  obtain ⟨⟨e, c⟩, he, rfl⟩ := hu
  simp only [List.length_append, List.length_replicate]
  have := hf _ he
  simp only at this
  omega

/-- Padding a term list whose exponent lists already have length `k` leaves it unchanged. -/
theorem pad_of_arity {f : KPoly} (hf : ∀ u ∈ f, u.1.length = k) : Cert.pad k f = f := by
  simp only [Cert.pad]
  conv_rhs => rw [← List.map_id f]
  refine List.map_congr_left fun u hu ↦ ?_
  simp [hf u hu]

/-- A term list as a real polynomial in `k` variables, its exponent lists padded to `k`
coordinates. -/
noncomputable def kpoly (k : ℕ) (f : KPoly) : MvPolynomial (Fin k) ℝ :=
  toReal k (MvPoly.Kernel.denote (Cert.pad k f))

/-- Evaluating `kpoly k f` at `z ∈ ℝ^k` agrees with evaluating the term list `f` at the coordinates
of `z`, provided no exponent list of `f` is longer than `k`. -/
theorem eval_kpoly {f : KPoly} (hf : ∀ u ∈ f, u.1.length ≤ k) (z : Fin k → ℝ) :
    MvPolynomial.eval z (kpoly k f) = Kernel.evalPoly (List.ofFn z) f := by
  rw [kpoly, toReal_apply, MvPolynomial.eval_map, HexMvPolyTheory.eval₂_toMvPolynomial,
    ← evalPoly_pad (List.ofFn z) k f]
  exact (evalPoly_ofFn (length_pad hf) z).symm

/-- The canonical term list of a Hex polynomial in `k` variables reads back as its real image. -/
theorem kpoly_toList (p : RealFormula.Poly k) : kpoly k (MvPoly.Kernel.toList p) = toReal k p := by
  rw [kpoly, pad_of_arity (MvPoly.Kernel.toList_canonical p).1, MvPoly.Kernel.denote_toList]

/-- A Hex polynomial with an empty canonical term list is zero. -/
theorem eq_zero_of_toList_eq_nil {p : RealFormula.Poly k} (h : MvPoly.Kernel.toList p = []) :
    p = 0 := by
  rw [← MvPoly.Kernel.denote_toList p, h]
  rfl

/-- The checker's dense view of a level member, in its main variable. -/
abbrev view (k : ℕ) (f : KPoly) : DensePoly (RealFormula.Poly k) :=
  MvPoly.toUnivariate 0 Mono.lex
    (MvPoly.rename Mono.lex (Cert.toFront k) (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1)))

/-- A level member as a real polynomial in its main variable over the base coordinates: the
form of the members of Tau Ceti's lifting theorem. -/
noncomputable def rmember (k : ℕ) (f : KPoly) : (MvPolynomial (Fin k) ℝ)[X] :=
  (member k f).map (MvPolynomial.map (Int.castRingHom ℝ))

/-- The real member is the checker's dense view with `toReal` applied to each coefficient. -/
theorem rmember_eq (f : KPoly) :
    rmember k f = (HexPolyTheory.toPolynomial (view k f)).map (toReal k) := by
  rw [rmember, member, ← DensePoly.map_toPolynomial_toUnivariate (cmp' := Mono.lex),
    Polynomial.map_map]
  rfl

/-- The coefficient of `x_k ^ i` in the real member is the real image of the dense view's `i`-th
coefficient. -/
theorem coeff_rmember (f : KPoly) (i : ℕ) :
    (rmember k f).coeff i = toReal k ((view k f).coeff i) := by
  rw [rmember_eq, coeff_map, HexPolyTheory.coeff_toPolynomial]

/-- The real member has the same natural degree in its main variable as the checker's dense view,
since `toReal` is injective and so maps no nonzero coefficient to zero. -/
theorem natDegree_rmember (f : KPoly) : (rmember k f).natDegree = (view k f).natDegree := by
  rw [rmember_eq, natDegree_map_eq_of_injective toReal_injective,
    HexPolyTheory.natDegree_toPolynomial]

/-- The derivative of the real member in its main variable is the real image of the derivative of
the dense view. -/
theorem derivative_rmember (f : KPoly) :
    derivative (rmember k f) =
      (HexPolyTheory.toPolynomial (view k f).derivative).map (toReal k) := by
  rw [rmember_eq, derivative_map, HexPolyTheory.toPolynomial_derivative]

/-- The checker's resultant, at the degrees of the dense views, is the resultant of the real
images. -/
theorem resultant_map_toReal (P Q : DensePoly (RealFormula.Poly k)) :
    resultant ((HexPolyTheory.toPolynomial P).map (toReal k))
        ((HexPolyTheory.toPolynomial Q).map (toReal k)) =
      toReal k (DensePoly.Subresultant.pscWith Poly.detSquare P.natDegree Q.natDegree 0 P Q) := by
  rw [DensePoly.Subresultant.pscWith_eq_psc lawfulDet_detSquare P Q (Nat.zero_le _),
    Polynomial.psc_zero, ← resultant_map_map,
    natDegree_map_eq_of_injective toReal_injective,
    natDegree_map_eq_of_injective toReal_injective]

/-- For a term list `f` of arity `k + 1`, evaluating every coefficient of `rmember k f` at the base
point `x` gives the univariate fibre `fibre f (List.ofFn x)` that the checker computes. -/
theorem fibre_rmember {f : KPoly} (hf : ∀ u ∈ f, u.1.length = k + 1) (x : Fin k → ℝ) :
    (rmember k f).map (MvPolynomial.eval x) = fibre f (List.ofFn x) := by
  rw [rmember, Polynomial.map_map, ← map_finSuccEquiv_eq_fibre hf x, member]
  congr 1
  ext <;> simp

/-! ## Constant order -/

/-- `p` has constant order of vanishing on `S`. -/
def OrderConst (S : Set (Fin k → ℝ)) (p : MvPolynomial (Fin k) ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, p.orderAt x = p.orderAt y

variable {S : Set (Fin k → ℝ)} {p q : MvPolynomial (Fin k) ℝ}

/-- Order of vanishing is additive under multiplication, so a product of polynomials of constant
order on `S` has constant order on `S`. -/
theorem OrderConst.mul (hp : OrderConst S p) (hq : OrderConst S q) : OrderConst S (p * q) :=
  fun x hx y hy ↦ by rw [MvPolynomial.orderAt_mul, MvPolynomial.orderAt_mul, hp x hx y hy,
    hq x hx y hy]

/-- The order of vanishing of `p ^ n` at each point is `n` times that of `p`, so it is constant on
`S` whenever the order of vanishing of `p` is. -/
theorem OrderConst.pow (hp : OrderConst S p) (n : ℕ) : OrderConst S (p ^ n) :=
  fun x hx y hy ↦ by rw [MvPolynomial.orderAt_pow, MvPolynomial.orderAt_pow, hp x hx y hy]

/-- A constant polynomial has constant order on every set: order `0` everywhere if it is nonzero,
`⊤` everywhere if it is zero. -/
theorem orderConst_C (c : ℝ) : OrderConst S (MvPolynomial.C c) := by
  intro x _ y _
  by_cases hc : c = 0
  · simp [hc, MvPolynomial.orderAt_zero]
  · rw [MvPolynomial.orderAt_C_of_ne_zero hc, MvPolynomial.orderAt_C_of_ne_zero hc]

/-- The zero polynomial has order `⊤` at every point, so its order is constant. -/
theorem orderConst_zero : OrderConst S 0 := by
  simpa using orderConst_C (S := S) 0

/-- The polynomial `1` has order `0` at every point, so its order is constant. -/
theorem orderConst_one : OrderConst S 1 := by
  simpa using orderConst_C (S := S) 1

/-- Associated polynomials differ by a unit factor and so have the same order at every point:
constant order passes from `q` to `p`. -/
theorem OrderConst.of_associated (h : Associated p q) (hq : OrderConst S q) : OrderConst S p :=
  fun x hx y hy ↦ by
    rw [MvPolynomial.orderAt_eq_of_associated h, MvPolynomial.orderAt_eq_of_associated h,
      hq x hx y hy]

private theorem OrderConst.of_C_mul {c : ℝ} (hc : c ≠ 0) (h : OrderConst S (MvPolynomial.C c * p)) :
    OrderConst S p :=
  OrderConst.of_associated (associated_unit_mul_left _ _ (hc.isUnit.map MvPolynomial.C)).symm h

/-- The order of `p` is constant where those of `q` and `q * p` are, when `q ≠ 0`. -/
theorem OrderConst.of_mul_left (hq0 : q ≠ 0) (hq : OrderConst S q)
    (h : OrderConst S (q * p)) : OrderConst S p := by
  intro x hx y hy
  have e := h x hx y hy
  rw [MvPolynomial.orderAt_mul, MvPolynomial.orderAt_mul, hq x hx y hy] at e
  have htop : q.orderAt y ≠ ⊤ := fun h ↦ hq0 (MvPolynomial.orderAt_eq_top_iff.1 h)
  exact WithTop.add_left_cancel htop e

/-- If every factor `kpoly k f` of the list `fs` has constant order on `S`, so does the product
`∏ (kpoly k f) ^ e` over `(f, e) ∈ fs`, the shape of a checked product witness. -/
private theorem orderConst_prod {fs : List (KPoly × ℕ)} (h : ∀ x ∈ fs, OrderConst S (kpoly k x.1)) :
    OrderConst S (fs.map fun x ↦ kpoly k x.1 ^ x.2).prod := by
  induction fs with
  | nil => simpa using orderConst_one
  | cons x fs ih =>
    rw [List.map_cons, List.prod_cons]
    exact ((h x (List.mem_cons_self ..)).pow _).mul (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

/-- **Order through a product witness.** A term list with a checked product witness over path
factors of constant order has constant order. -/
theorem orderConst_of_check {path : Cert.Path} {q : KPoly} {pr : Cert.Prod}
    (h : pr.check path k q = true) (hpath : ∀ l ∈ path, ∀ f ∈ l.family, ∀ t ∈ f, t.1.length ≤ k)
    (hq : Arity k q) (hord : ∀ x, IsFactor path x → OrderConst S (kpoly k x.1)) :
    OrderConst S (kpoly k q) := by
  obtain ⟨hc, -, fs, hfs, hid⟩ := Prod.check_sound h hpath hq
  have hfar (x : KPoly × ℕ) (hx : x ∈ fs) : ∀ t ∈ x.1, t.1.length ≤ k := by
    obtain ⟨l, hl, hf⟩ := (hfs x hx).mem
    exact hpath l hl x.1 hf
  have e : MvPolynomial.C (pr.c : ℝ) * kpoly k q =
      MvPolynomial.C (pr.d : ℝ) * (fs.map fun x ↦ kpoly k x.1 ^ x.2).prod := by
    apply MvPolynomial.funext
    intro z
    simp only [map_mul, MvPolynomial.eval_C, map_list_prod, List.map_map]
    rw [eval_kpoly (fun t ht ↦ (hq t ht).le) z, hid _ List.length_ofFn]
    congr 2
    refine List.map_congr_left fun x hx ↦ ?_
    simp only [Function.comp_apply, map_pow, eval_kpoly (hfar x hx) z]
  refine OrderConst.of_C_mul (Int.cast_ne_zero.2 hc) ?_
  rw [e]
  exact (orderConst_C _).mul (orderConst_prod fun x hx ↦ hord x (hfs x hx))

end HexCoveringsTheory
