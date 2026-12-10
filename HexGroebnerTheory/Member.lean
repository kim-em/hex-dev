/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Member
public import HexGroebnerTheory.Certificate
public import HexGroebnerTheory.CertificateContainment
public import HexGroebnerTheory.CertificateDivision

public section

namespace HexGroebnerTheory
open scoped HexMvPolyTheory

namespace Setting
variable {K : Type*} [Field K] [DecidableEq K]

/-- Both positive certificate encodings prove membership in the original
input ideal, in any field presented by the setting's codes, independently of
the producer and without assuming a Gröbner basis. -/
theorem checkMember_sound (s : Hex.Groebner.Setting) (L : Presentation s.coefficients K)
    (generators : Array Hex.Groebner.Certificate.Polynomial)
    (target : Hex.Groebner.Certificate.Polynomial)
    (certificate : Hex.Groebner.Certificate.Member)
    (h : s.checkMember generators target certificate = true) :
    denote s L target ∈ Ideal.span
      (Set.range fun i : Fin generators.size => denote s L generators[i]) := by
  cases certificate with
  | derivation value => exact checkDerivation_sound s L generators target value h
  | combination value =>
    simp only [Hex.Groebner.Setting.checkMember, Bool.and_eq_true] at h
    have containment := Certificate.checkContainment_sound L s.variables
      (cmp := s.order.cmp s.variables) generators value.basis value.forward h.1.1
    obtain ⟨_,_,_,reconstruction,_⟩ :=
      Certificate.checkDivision_sound L s.order value.basis target value.division h.1.2
    have empty : value.division.remainder = [] := by
      cases hr : value.division.remainder with
      | nil => rfl
      | cons t ts => simp [hr, Hex.MvPoly.Kernel.isZero] at h
    change denote s L target = (∑ i : Fin value.basis.size,
      denote s L (value.division.quotients[i.val]?.getD []) * denote s L value.basis[i]) +
        denote s L value.division.remainder at reconstruction
    rw [empty] at reconstruction
    have nilZero : denote s L [] = 0 := by simp [denote]
    rw [nilZero, add_zero] at reconstruction
    rw [reconstruction]
    apply Ideal.sum_mem
    intro i _
    exact Ideal.mul_mem_left _ _ (containment.2.2 i)

end Setting

/-- Both positive certificate encodings prove membership in the original
input ideal independently of the producer and without assuming a Gröbner basis. -/
theorem checkMember_sound (context : Hex.Groebner.Context)
    (generators : Array Hex.Groebner.Certificate.Polynomial)
    (target : Hex.Groebner.Certificate.Polynomial)
    (certificate : Hex.Groebner.Certificate.Member)
    (h : Hex.Groebner.checkMember context generators target certificate = true) :
    denote context target ∈ Ideal.span
      (Set.range fun i : Fin generators.size => denote context generators[i]) :=
  let : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
  Setting.checkMember_sound context.setting _ generators target certificate h

end HexGroebnerTheory
