/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CertificatePair
public import HexGroebnerTheory.CertificateLeading
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

public section

namespace HexGroebnerTheory.Certificate
open Hex.Groebner.Certificate
open scoped HexMvPolyTheory

variable {C : Hex.Groebner.Coefficients} {K : Type*} [Field K] [DecidableEq K]
  (L : Presentation C K)

private theorem difference_length {n : Nat} {a b : List Nat}
    (ha : a.length = n) (hb : b.length = n) : (difference a b).length = n := by
  simp [difference, ha, hb]

/-- Serialized pointwise differences transport to truncated exponent subtraction. -/
theorem difference_eq {n : Nat} {a b : List Nat}
    (ha : a.length = n) (hb : b.length = n) :
    HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono n (difference a b)) =
      HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono n a) -
        HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono n b) := by
  ext i
  simp only [HexMvPolyTheory.monoEquiv_apply, Finsupp.tsub_apply,
    Hex.MvPoly.Kernel.get_mono]
  have hia : i.val < a.length := by omega
  have hib : i.val < b.length := by omega
  simp [List.getD_eq_getElem?_getD, hia, hib,
    difference, List.getElem_zipWith]

private theorem singleton_canonical {n c : Nat} {e : List Nat}
    (he : e.length = n) (hc : c ≠ 0) (hb : c < C.size) :
    C.Canonical n [(e, c)] := by
  simp [Hex.Groebner.Coefficients.Canonical, Hex.MvPoly.Kernel.Canonical, he, hc, hb]

private theorem leading_none {order : Hex.Groebner.TermOrder} {f : Polynomial}
    (h : leading order f = none) : f = [] := by
  cases f <;> simp_all [leading]

include L in
/-- Exact S-polynomial construction preserves canonical code serialization. -/
theorem sPolynomial_canonical {n : Nat} (order : Hex.Groebner.TermOrder)
    {f g : Polynomial} (hf : C.Canonical n f)
    (hg : C.Canonical n g) :
    C.Canonical n (sPolynomial C order f g) := by
  unfold sPolynomial
  split
  · rename_i a b ha hb
    have af := leading_mem ha
    have bg := leading_mem hb
    exact L.subPoly_canonical
      (L.mulPoly_canonical
        (singleton_canonical (difference_length (hg.1.1 _ bg) (hf.1.1 _ af))
          (hg.1.2.2 _ bg) (hg.2 _ bg)) hf)
      (L.mulPoly_canonical
        (singleton_canonical (difference_length (hf.1.1 _ af) (hg.1.1 _ bg))
          (hf.1.2.2 _ af) (hf.2 _ af)) hg)
  · simp [Hex.Groebner.Coefficients.Canonical, Hex.MvPoly.Kernel.Canonical]

/-- Certificate S-polynomials use the actual leading exponents and coefficients
of the existing residue polynomial interpretation. -/
theorem sPolynomial_eq {n : Nat}
    (order : Hex.Groebner.TermOrder) {f g : Polynomial}
    (hf : C.Canonical n f)
    (hg : C.Canonical n g) :
    L.denote (cmp := order.cmp n) (sPolynomial C order f g) =
      (toMonomialOrder (order.cmp n)).sPolynomial
        (L.denote (cmp := order.cmp n) f)
        (L.denote (cmp := order.cmp n) g) := by
  cases ha : leading order f with
  | none =>
    have hz := leading_none ha
    subst f
    simp [sPolynomial, leading, MonomialOrder.sPolynomial_left_zero]
  | some a =>
    cases hb : leading order g with
    | none =>
      have hz := leading_none hb
      subst g
      simp [sPolynomial, leading, MonomialOrder.sPolynomial_right_zero]
    | some b =>
      have af := leading_mem ha
      have bg := leading_mem hb
      have ca := singleton_canonical (difference_length (hg.1.1 _ bg) (hf.1.1 _ af))
        (hg.1.2.2 _ bg) (hg.2 _ bg)
      have cb := singleton_canonical (difference_length (hf.1.1 _ af) (hg.1.1 _ bg))
        (hf.1.2.2 _ af) (hf.2 _ af)
      rw [sPolynomial, ha, hb,
        L.denote_subPoly (L.mulPoly_canonical ca hf) (L.mulPoly_canonical cb hg),
        L.denote_mulPoly ca hf,
        L.denote_mulPoly cb hg]
      simp only [Presentation.denote_cons, Presentation.denote_nil,
        add_zero, difference_eq (hg.1.1 _ bg) (hf.1.1 _ af),
        difference_eq (hf.1.1 _ af) (hg.1.1 _ bg)]
      rw [MonomialOrder.sPolynomial, leading_degree L order hf ha, leading_degree L order hg hb,
        leading_coefficient L order hf ha, leading_coefficient L order hg hb]

end HexGroebnerTheory.Certificate
