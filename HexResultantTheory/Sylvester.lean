/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexResultantTheory.Basic
public import Mathlib.Data.Fin.Rev
public import TauCeti.RingTheory.Polynomial.Subresultant.Basic

public section

/-!
Full-value correspondence between Brown's executable recurrence and Mathlib's
Sylvester-determinant resultant.

Hex's coefficient minor `coeffMinorAt m n j j f g` is Tau Ceti's fixed-bound
principal subresultant coefficient `Polynomial.psc f g m n j`, with no sign
change, at every index `j ≤ min m n`, provided the bounds dominate the dense
sizes (`f.size ≤ m + 1`, `g.size ≤ n + 1`): Tau Ceti's matrix only reads
coefficients up to the bound, Hex's reads all of them. The two square matrices
agree after reversing both their rows and their columns: Hex lists the
`f`-columns first and reads rows from the top degree down, while Tau Ceti
lists the `g`-columns first and reads rows from degree `j` up. The double
reversal has determinant one. Index zero is the resultant.
-/
namespace Hex

universe u

variable {R : Type u}

namespace SubresultantMinor

/-- The parity sign used by the proof-only Laplace recursion is the usual
power of `-1`. -/
theorem sign_eq_pow [CommRing R] (j : Nat) :
    Hex.SubresultantMinor.sign (R := R) j = (-1 : R) ^ j := by
  induction j with
  | zero => simp [Hex.SubresultantMinor.sign]
  | succ j ih =>
      rw [Hex.SubresultantMinor.sign_succ, ih, pow_succ]
      ring

/-- The dependency-free Laplace determinant used by `hex-resultant` agrees
with Mathlib's determinant on the same finite square matrix. -/
theorem det_eq_matrixDet [CommRing R] {n : Nat}
    (M : Hex.SubresultantMinor.Square R n) :
    Hex.SubresultantMinor.det M = _root_.Matrix.det (_root_.Matrix.of M) := by
  induction n with
  | zero => simp [Hex.SubresultantMinor.det]
  | succ n ih =>
      let term := fun j : Fin (n + 1) =>
        Hex.SubresultantMinor.sign (R := R) j.val * M 0 j *
          Hex.SubresultantMinor.det (Hex.SubresultantMinor.deleteFirst M j)
      have hfold (xs : List (Fin (n + 1))) (acc : R) :
          xs.foldl (fun a j => a + term j) acc = acc + (xs.map term).sum := by
        induction xs generalizing acc with
        | nil => simp
        | cons j js hjs =>
            simp only [List.foldl_cons, List.map_cons, List.sum_cons, hjs]
            ring
      have hfold0 :
          (List.finRange (n + 1)).foldl (fun a j => a + term j) 0 =
            ∑ j, term j := by
        rw [hfold]
        calc
          0 + (List.map term (List.finRange (n + 1))).sum =
              (List.map term (List.finRange (n + 1))).sum := by ring
          _ = ∑ j, term j := by
            rw [← List.sum_toFinset term (List.nodup_finRange _),
              List.toFinset_finRange]
      rw [Hex.SubresultantMinor.det]
      change (List.finRange (n + 1)).foldl (fun a j => a + term j) 0 = _
      rw [hfold0]
      rw [_root_.Matrix.det_succ_row_zero]
      apply Finset.sum_congr rfl
      intro j _
      simp only [term, _root_.Matrix.of_apply]
      rw [sign_eq_pow, ih]
      congr 3

end SubresultantMinor

namespace DensePoly
namespace Subresultant

/-- Integer coefficient lookup is the bounded coefficient selected by one
reversed Sylvester block. -/
private theorem coeffInt_eq_ite [CommRing R] [DecidableEq R]
    (p : DensePoly R) (d i j : Nat) (hp : p.size ≤ d + 1) :
    coeffInt p ((d : Int) - (i : Int) + (j : Int)) =
      if j ≤ i ∧ i ≤ d + j then p.coeff (d + j - i) else 0 := by
  unfold coeffInt
  by_cases hnonneg : 0 ≤ (d : Int) - (i : Int) + (j : Int)
  · rw [ite_eq_right (by omega)]
    have hnat : ((d : Int) - (i : Int) + (j : Int)).toNat = d + j - i := by
      omega
    rw [hnat]
    by_cases hji : j ≤ i
    · have hidj : i ≤ d + j := by omega
      rw [ite_eq_left ⟨hji, hidj⟩]
    · rw [ite_eq_right (by omega)]
      exact coeff_eq_zero_of_size_le p (by omega)
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]

/-- A value-indexed presentation of Tau Ceti's principal subresultant matrix. -/
private def subresultantByVal [CommRing R] (f g : Polynomial R) (m n j : Nat) :
    _root_.Matrix (Fin ((m - j) + (n - j))) (Fin ((m - j) + (n - j))) R :=
  _root_.Matrix.of fun i c =>
    if _ : c.val < m - j then
      if c.val ≤ i.val + j ∧ i.val + j ≤ c.val + n then
        g.coeff (i.val + j - c.val)
      else 0
    else
      let k := c.val - (m - j)
      if k ≤ i.val + j ∧ i.val + j ≤ k + m then
        f.coeff (i.val + j - k)
      else 0

private theorem subresultantMatrix_eq_byVal [CommRing R] (f g : Polynomial R)
    (m n j : Nat) :
    Polynomial.subresultantMatrix f g m n j = subresultantByVal f g m n j := by
  ext i c
  induction c using Fin.addCases with
  | left c =>
      simp [subresultantByVal]
  | right c =>
      simp only [subresultantByVal, Polynomial.subresultantMatrix_natAdd,
        _root_.Matrix.of_apply, Fin.val_natAdd]
      rw [dite_eq_right (by omega)]
      exact if_congr (by simp only [Nat.add_sub_cancel_left])
        (by simp only [Nat.add_sub_cancel_left]) rfl

/-- At index `j = l ≤ min m n`, Hex's coefficient matrix is Tau Ceti's principal
subresultant matrix with both axes reversed. -/
theorem coeffMatrixAt_eq_subresultantMatrix [CommRing R] [DecidableEq R]
    (m n j : Nat) (f g : DensePoly R) (hf : f.size ≤ m + 1)
    (hg : g.size ≤ n + 1) (hjm : j ≤ m) (hjn : j ≤ n) :
    _root_.Matrix.of (coeffMatrixAt m n j j f g) =
      (Polynomial.subresultantMatrix (HexPolyTheory.toPolynomial f)
        (HexPolyTheory.toPolynomial g) m n j).submatrix
          Fin.revPerm Fin.revPerm := by
  rw [subresultantMatrix_eq_byVal]
  ext i c
  simp only [_root_.Matrix.of_apply, _root_.Matrix.submatrix_apply, Fin.revPerm_apply]
  unfold coeffMatrixAt subresultantByVal
  simp only [_root_.Matrix.of_apply, HexPolyTheory.coeff_toPolynomial,
    Int.ofNat_eq_natCast]
  have hiBound : i.val < (m - j) + (n - j) := i.isLt
  have hcBound : c.val < (m - j) + (n - j) := c.isLt
  by_cases hc : c.val < n - j
  · rw [ite_eq_left hc]
    have hrow :
        (if i.val = (m - j) + (n - j) - 1 then
            coeffInt f ((j : Int) - ((n - j - 1 : Nat) : Int) + c.val)
          else coeffInt f ((m : Int) - i.val + c.val)) =
          coeffInt f ((m : Int) - i.val + c.val) := by
      by_cases hi : i.val = (m - j) + (n - j) - 1
      · rw [ite_eq_left hi]
        congr 1
        omega
      · rw [ite_eq_right hi]
    rw [hrow, coeffInt_eq_ite f m i.val c.val hf]
    have hcrev : ¬(Fin.rev c).val < m - j := by
      simp [Fin.rev]
      omega
    rw [dite_eq_right hcrev]
    by_cases hci : c.val ≤ i.val ∧ i.val ≤ m + c.val
    · rw [ite_eq_left hci]
      have hraw :
          (Fin.rev c).val - (m - j) ≤ (Fin.rev i).val + j ∧
            (Fin.rev i).val + j ≤ (Fin.rev c).val - (m - j) + m := by
        simp [Fin.rev]
        omega
      rw [ite_eq_left hraw]
      congr 1
      simp [Fin.rev]
      omega
    · rw [ite_eq_right hci, ite_eq_right]
      simp [Fin.rev] at hci ⊢
      omega
  · rw [ite_eq_right hc]
    have hrow :
        (if i.val = (m - j) + (n - j) - 1 then
            coeffInt g ((j : Int) - ((m - j - 1 : Nat) : Int) +
              ((c.val - (n - j) : Nat) : Int))
          else coeffInt g ((n : Int) - i.val + ((c.val - (n - j) : Nat) : Int))) =
          coeffInt g ((n : Int) - i.val + ((c.val - (n - j) : Nat) : Int)) := by
      by_cases hi : i.val = (m - j) + (n - j) - 1
      · rw [ite_eq_left hi]
        congr 1
        omega
      · rw [ite_eq_right hi]
    rw [hrow, coeffInt_eq_ite g n i.val (c.val - (n - j)) hg]
    have hcrev : (Fin.rev c).val < m - j := by
      simp [Fin.rev]
      omega
    rw [dite_eq_left hcrev]
    by_cases hci : c.val - (n - j) ≤ i.val ∧ i.val ≤ n + (c.val - (n - j))
    · rw [ite_eq_left hci]
      have hraw :
          (Fin.rev c).val ≤ (Fin.rev i).val + j ∧
            (Fin.rev i).val + j ≤ (Fin.rev c).val + n := by
        simp [Fin.rev]
        omega
      rw [ite_eq_left hraw]
      congr 1
      simp [Fin.rev]
      omega
    · rw [ite_eq_right hci, ite_eq_right]
      simp [Fin.rev] at hci ⊢
      omega

/-- **Principal subresultant coefficients.** At explicit formal degree bounds
`m, n` dominating the dense sizes and any index `j ≤ min m n`, Hex's
coefficient minor `coeffMinorAt m n j j f g` is Tau Ceti's principal
subresultant coefficient `psc f g m n j`, with no sign change. -/
theorem coeffMinorAt_eq_psc [CommRing R] [DecidableEq R]
    (m n j : Nat) (f g : DensePoly R) (hf : f.size ≤ m + 1)
    (hg : g.size ≤ n + 1) (hj : j ≤ min m n) :
    coeffMinorAt m n j j f g =
      Polynomial.psc (HexPolyTheory.toPolynomial f)
        (HexPolyTheory.toPolynomial g) m n j := by
  unfold coeffMinorAt
  rw [Hex.SubresultantMinor.det_eq_matrixDet,
    coeffMatrixAt_eq_subresultantMatrix m n j f g hf hg
      (le_trans hj (min_le_left _ _)) (le_trans hj (min_le_right _ _)),
    Polynomial.psc_def]
  exact _root_.Matrix.det_submatrix_equiv_self Fin.revPerm _

/-- The zeroth generalized coefficient minor at explicit degree bounds is
Mathlib's Sylvester determinant at those same bounds. -/
theorem coeffMinorAt_zero_eq_resultant [CommRing R] [DecidableEq R]
    (df dg : Nat) (f g : DensePoly R)
    (hf : f.size ≤ df + 1) (hg : g.size ≤ dg + 1) :
    coeffMinorAt df dg 0 0 f g =
      Polynomial.resultant (HexPolyTheory.toPolynomial f)
        (HexPolyTheory.toPolynomial g)
        (m := df) (n := dg) := by
  rw [← Polynomial.psc_zero]
  exact coeffMinorAt_eq_psc df dg 0 f g hf hg (Nat.zero_le _)

/-- The zeroth generalized coefficient minor is Mathlib's Sylvester
determinant at the same formal degrees. -/
theorem coeffMinor_zero_eq_resultant [CommRing R] [DecidableEq R]
    (f g : DensePoly R) :
    coeffMinor 0 0 f g =
      Polynomial.resultant (HexPolyTheory.toPolynomial f)
        (HexPolyTheory.toPolynomial g)
        (m := formalDegree f) (n := formalDegree g) := by
  have hf : f.size ≤ formalDegree f + 1 := by
    unfold formalDegree
    omega
  have hg : g.size ≤ formalDegree g + 1 := by
    unfold formalDegree
    omega
  unfold coeffMinor
  exact coeffMinorAt_zero_eq_resultant _ _ f g hf hg

/-- The principal coefficient of Hex's `J`-th generalized subresultant, at the
default formal degrees, is Tau Ceti's principal subresultant coefficient at
those degrees. -/
theorem coeffMinor_eq_psc [CommRing R] [DecidableEq R]
    (J : Nat) (f g : DensePoly R)
    (hJ : J ≤ min (formalDegree f) (formalDegree g)) :
    coeffMinor J J f g =
      Polynomial.psc (HexPolyTheory.toPolynomial f)
        (HexPolyTheory.toPolynomial g) (formalDegree f) (formalDegree g) J := by
  unfold coeffMinor
  exact coeffMinorAt_eq_psc _ _ _ f g (by unfold formalDegree; omega)
    (by unfold formalDegree; omega) hJ

/-- The degree-`J` coefficient of Hex's `J`-th generalized subresultant is
Tau Ceti's principal subresultant coefficient at the default formal
degrees. -/
theorem coeff_poly_self_eq_psc [CommRing R] [DecidableEq R]
    (J : Nat) (f g : DensePoly R)
    (hJ : J ≤ min (formalDegree f) (formalDegree g)) :
    (poly J f g).coeff J =
      Polynomial.psc (HexPolyTheory.toPolynomial f)
        (HexPolyTheory.toPolynomial g) (formalDegree f) (formalDegree g) J := by
  rw [coeff_poly, ite_eq_left (Nat.lt_succ_self J), coeffMinor_eq_psc J f g hJ]

end Subresultant

/-- The executable and Mathlib resultants agree under dense-polynomial
correspondence, with the executable default formal degrees made explicit. -/
theorem toPolynomial_resultant [CommRing R] [DecidableEq R]
    [Div R] [Hex.ExactDivLaws R] (f g : DensePoly R) :
    resultant f g =
      Polynomial.resultant (HexPolyTheory.toPolynomial f)
        (HexPolyTheory.toPolynomial g)
        (m := f.natDegree) (n := g.natDegree) := by
  by_cases hf : f = 0
  · subst f
    have hz : (0 : DensePoly R).isZero = true :=
      (isZero_eq_true_iff (0 : DensePoly R)).2 rfl
    have hzdeg : (0 : DensePoly R).natDegree = 0 := by simp
    by_cases hgsmall : g.size ≤ 1
    · have hgdeg : g.natDegree = 0 := by
        by_cases hg : g = 0
        · subst g
          simp
        · have hgpos : 0 < g.size := by
            by_contra h
            apply hg
            exact (size_eq_zero_iff g).mp (by omega)
          rw [natDegree_eq_size_sub_one]
          omega
      unfold resultant
      rw [hz]
      simp only [↓reduceIte]
      rw [ite_eq_left hgsmall, HexPolyTheory.toPolynomial_zero, hzdeg, hgdeg]
      simp [Polynomial.resultant]
    · have hgdeg : 0 < g.natDegree := by
        have hgpos : 0 < g.size := by omega
        rw [natDegree_eq_size_sub_one]
        omega
      unfold resultant
      rw [hz]
      simp only [↓reduceIte]
      rw [ite_eq_right hgsmall, HexPolyTheory.toPolynomial_zero, hzdeg,
        Polynomial.resultant_zero_left]
      simp [hgdeg.ne']
  · by_cases hg : g = 0
    · subst g
      have hz : (0 : DensePoly R).isZero = true :=
        (isZero_eq_true_iff (0 : DensePoly R)).2 rfl
      have hzdeg : (0 : DensePoly R).natDegree = 0 := by simp
      have hfpos : 0 < f.size := by
        by_contra h
        apply hf
        exact (size_eq_zero_iff f).mp (by omega)
      have hfz : f.isZero = false := (isZero_eq_false_iff f).2 hfpos
      by_cases hfsmall : f.size ≤ 1
      · have hfdeg : f.natDegree = 0 := by
          rw [natDegree_eq_size_sub_one]
          omega
        unfold resultant
        rw [hfz, hz]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left hfsmall, HexPolyTheory.toPolynomial_zero, hzdeg, hfdeg]
        simp [Polynomial.resultant]
      · have hfdeg : 0 < f.natDegree := by
          rw [natDegree_eq_size_sub_one]
          omega
        unfold resultant
        rw [hfz, hz]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_right hfsmall, HexPolyTheory.toPolynomial_zero, hzdeg,
          Polynomial.resultant_zero_right]
        simp [hfdeg.ne']
    · have hfpos : 0 < f.size := by
        by_contra h
        apply hf
        exact (size_eq_zero_iff f).mp (by omega)
      have hgpos : 0 < g.size := by
        by_contra h
        apply hg
        exact (size_eq_zero_iff g).mp (by omega)
      have hfz : f.isZero = false := (isZero_eq_false_iff f).2 hfpos
      have hgz : g.isZero = false := (isZero_eq_false_iff g).2 hgpos
      have hdf : f.natDegree = Subresultant.formalDegree f := by
        rw [natDegree_eq_size_sub_one]
        rfl
      have hdg : g.natDegree = Subresultant.formalDegree g := by
        rw [natDegree_eq_size_sub_one]
        rfl
      unfold resultant
      simp only [hfz, hgz, Bool.false_eq_true, ↓reduceIte]
      by_cases hfg : f.size < g.size
      · rw [ite_eq_left hfg]
        rw [resultantOrdered_eq_coeffMinor g f hg hf (by omega)]
        rw [Subresultant.coeffMinor_zero_eq_resultant]
        rw [hdf, hdg]
        rw [negOnePow_eq_sign,
          Hex.SubresultantMinor.sign_eq_pow]
        exact (Polynomial.resultant_comm
          (HexPolyTheory.toPolynomial f) (HexPolyTheory.toPolynomial g)
          (Subresultant.formalDegree f) (Subresultant.formalDegree g)).symm
      · rw [ite_eq_right hfg]
        rw [resultantOrdered_eq_coeffMinor f g hf hg (by omega)]
        rw [Subresultant.coeffMinor_zero_eq_resultant, hdf, hdg]

/-- Each Brown scale `hᵢ` is the principal subresultant coefficient, at the
index `deg Gᵢ` and the default formal degrees, of the pair `(f, g)` recorded
by the invariant. For a `subresultantRun` that is the degree-ordered pair, not
necessarily the caller's order; `Polynomial.psc_comm` gives the swap sign. -/
theorem BrownInv.nextScale_eq_psc [CommRing R] [DecidableEq R] [Div R]
    [ExactDivLaws R] (f g prev curr : DensePoly R) (hPrev : R)
    (hinv : BrownInv f g prev curr hPrev)
    (hdeg : curr.size - 1 ≤
      min (Subresultant.formalDegree f) (Subresultant.formalDegree g)) :
    divExp curr.leadingCoeff hPrev (prev.size - curr.size) =
      Polynomial.psc (HexPolyTheory.toPolynomial f)
        (HexPolyTheory.toPolynomial g) (Subresultant.formalDegree f)
        (Subresultant.formalDegree g) (curr.size - 1) := by
  rw [(BrownInv.nextScale f g prev curr hPrev hinv).1]
  exact Subresultant.coeff_poly_self_eq_psc _ f g hdeg

/-! Trust-surface regression check for the headline resultant correspondence. -/

/--
info: 'Hex.DensePoly.toPolynomial_resultant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms toPolynomial_resultant

end DensePoly
end Hex
