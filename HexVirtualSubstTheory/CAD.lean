/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCADTheory.Cert
public import HexVirtualSubstTheory.Soundness

public section

/-! A residual of prenex elimination on a sentence, checked by a cylindrical
algebraic decomposition certificate. The residual is the `Hex.CAD.Cert.Statement`
with no free coordinates, the residual prefix and matrix, and the answer `True`. -/

namespace Hex.VirtualSubst.CAD

open Hex.RealFormula

/-- The residual of prenex elimination is the quantified matrix of the CAD
checker. -/
theorem holds_iff (qs : List Quantifier) (ψ : Formula) {k : Nat} (ρ : Fin k → ℝ) :
    Kernel.prenexToProp k qs ψ ρ ↔
      HexCADTheory.Holds (k + qs.length) ψ qs (List.ofFn ρ) := by
  induction qs generalizing k with
  | nil =>
    have hbx : HexCoveringsTheory.bx k (List.ofFn ρ) = ρ := by
      funext i
      simp [HexCoveringsTheory.bx, List.getD_eq_getElem?_getD]
    simp only [Kernel.prenexToProp, List.length_nil, Nat.add_zero, HexCADTheory.Holds, hbx]
  | cons q qs ih =>
    have hN : k + (q :: qs).length = k + 1 + qs.length := by simp; omega
    rw [hN]
    cases q <;>
      simp only [Kernel.prenexToProp, HexCADTheory.Holds, ih, HexCADTheory.ofFn_append]

/-- The largest total degree of an atom polynomial. The tactic refuses a
residual above CAD's factor degree budget before factoring it, because the
factorizer allocates dense coefficient arrays. -/
@[expose] def degree (ψ : Formula) : Nat :=
  ψ.polys.foldl (fun d p => p.foldl (fun d t => max d t.1.sum) d) 0

/-- Check a CAD certificate for the residual of prenex elimination on a
sentence: the certificate must show that the residual is true. -/
@[expose] def check (qs : List Quantifier) (φ : Formula) (budget : Budget)
    (cert : Hex.CAD.Cert.QECert) : Bool :=
  match Kernel.qe 0 qs φ budget with
  | .residual pre ψ _ => Hex.CAD.Cert.checkQE ⟨0, pre, ψ, .tt⟩ cert
  | .success _ => false

/-- An accepted residual certificate proves the sentence. -/
theorem check_sound {p : Sentence} {budget : Budget} {cert : Hex.CAD.Cert.QECert}
    (h : check (kernelParts p).1 (kernelParts p).2 budget cert = true)
    (ρ : Fin 0 → ℝ) : p.toProp ρ := by
  unfold check at h
  split at h
  · rename_i pre ψ r hqe
    have hc := (HexCADTheory.checkQE_sound h ρ).mpr trivial
    have hk : Kernel.prenexToProp 0 pre ψ ρ :=
      (holds_iff pre ψ ρ).mpr (by simpa [Hex.CAD.Cert.Statement.arity] using hc)
    exact (qeParts_residual hqe ρ).mp hk
  · cases h

end Hex.VirtualSubst.CAD
