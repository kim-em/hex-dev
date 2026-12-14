/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Resultant
public import HexCoveringsTheory.Kron

@[expose] public section

/-!
The certified resultant is the Laplace resultant (`resultant_eq`), whichever witness is supplied:
both representations of the check establish the same `Start` (`check_start`,
`Kron.check_start`), which returns the resultant (`start_psc`).
-/

namespace Hex.Coverings.Chain

variable {k : Nat}

/-- An accepted `Witness.run` establishes the `Start` of its certificate. -/
theorem Witness.run_start (w : Witness) {a b : List KPoly} {r : KPoly}
    (h : w.run k a b = some r) : Start (k := k) a b w.cert r := by
  unfold Witness.run at h
  split at h
  · exact Kron.check_start h
  · exact check_start h

/-- Exchanging the inputs of the resultant contributes the sign `(-1)^(deg f · deg g)`. -/
theorem psc_swap (f g : DensePoly (RealFormula.Poly k)) :
    Poly.psc f g f.natDegree g.natDegree 0 =
      SubresultantMinor.sign (f.natDegree * g.natDegree) *
        Poly.psc g f g.natDegree f.natDegree 0 := by
  have e (v w : DensePoly (RealFormula.Poly k)) : Poly.psc v w v.natDegree w.natDegree 0 =
      DensePoly.Subresultant.coeffMinor 0 0 v w := by
    rw [Poly.psc, DensePoly.Subresultant.pscWith, DensePoly.natDegree_eq_size_sub_one,
      DensePoly.natDegree_eq_size_sub_one]
    rfl
  rw [e, e, DensePoly.Subresultant.coeffMinor_swap]
  simp only [DensePoly.Subresultant.formalDegree, Nat.sub_zero,
    DensePoly.natDegree_eq_size_sub_one]

theorem eq_of_eqLists {a b : List KPoly} (h : eqLists a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [eqLists]
  | cons x xs ih =>
    cases b with
    | nil => simp [eqLists] at h
    | cons y ys =>
      simp only [eqLists, Bool.and_eq_true] at h
      rw [MvPoly.Kernel.beq_eq_true_iff.mp h.1, ih h.2]

theorem length_coeffLists (v : DensePoly (RealFormula.Poly k)) :
    (coeffLists v).length = v.size := by
  simp [coeffLists, DensePoly.size]

/-- An accepted certificate gives the Laplace resultant. -/
theorem checkFor_eq {w : Witness} {f g : DensePoly (RealFormula.Poly k)} {r : KPoly}
    (h : checkFor w f g = some r) : r = laplace f g := by
  unfold checkFor at h
  split at h
  · contradiction
  next hw =>
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hw
  obtain ⟨hf, hg⟩ := hw
  rw [← eq_of_eqLists hf, ← eq_of_eqLists hg, length_coeffLists, length_coeffLists] at h
  by_cases hs : g.size ≤ f.size
  · rw [ite_eq_left hs] at h
    have hs := start_psc (w.run_start h)
    rw [laplace, ← hs, MvPoly.Kernel.toList_denote (start_canonical (w.run_start h))]
  · rw [ite_eq_right hs, Option.map_eq_some_iff] at h
    obtain ⟨r, h, rfl⟩ := h
    have hc := start_canonical (w.run_start h)
    have hs := start_psc (w.run_start h)
    unfold laplace
    rw [psc_swap, ← hs, DensePoly.natDegree_eq_size_sub_one f,
      DensePoly.natDegree_eq_size_sub_one g]
    by_cases he : (f.size - 1) * (g.size - 1) % 2 = 0
    · rw [ite_eq_left (by simpa using he), SubresultantMinor.sign, ite_eq_left he, one_mul,
        MvPoly.Kernel.toList_denote hc]
    · rw [ite_eq_right (by simpa using he), SubresultantMinor.sign, ite_eq_right he]
      have : (0 - 1 : RealFormula.Poly k) * MvPoly.Kernel.denote r =
          MvPoly.Kernel.denote (cmp := Mono.lex) (MvPoly.Kernel.neg r) := by
        rw [MvPoly.Kernel.denote_neg]; grind
      rw [this, MvPoly.Kernel.toList_denote (MvPoly.Kernel.neg_canonical hc)]

/-- **The certified resultant is the Laplace resultant**, whatever certificate is supplied. -/
theorem resultant_eq (c : Option Witness) (f g : DensePoly (RealFormula.Poly k)) :
    resultant c f g = laplace f g := by
  cases c with
  | none => rfl
  | some c =>
    simp only [resultant]
    cases h : checkFor c f g with
    | none => rfl
    | some r => exact checkFor_eq h


end Hex.Coverings.Chain
