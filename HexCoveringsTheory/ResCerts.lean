/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoverings.McCallum
public import HexCoveringsTheory.Resultant

/-!
The chain certificates of McCallum's and Lazard's projections (`Hex.CAD.Cert.ResCerts`) do not
change what is checked: by `nonzeroRes_eq` and `anyNonzero_eq`, the resultants computed with
them equal the Laplace determinants (`Hex.Coverings.Chain.resultant_eq`), whatever certificate is
supplied, so McCallum's projection does not depend on them (`mcProjection_certs`).
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula

namespace HexCADTheory

theorem exists_of_mapM {α β : Type*} {g : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM g = some l' → ∀ a ∈ l, ∃ b ∈ l', g a = some b
  | [], _, _ => by simp
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases hb₀ : g a with
    | none => simp [hb₀] at h
    | some b₀ =>
    cases hl₀ : l.mapM g with
    | none => simp [hb₀, hl₀] at h
    | some l₀ =>
    have h' : b₀ :: l₀ = l' := by simpa [hb₀, hl₀] using h
    subst h'
    intro a' ha'
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact ⟨b₀, List.mem_cons_self .., hb₀⟩
    · obtain ⟨b, hb, h'⟩ := exists_of_mapM hl₀ a' ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

theorem nonzeroRes_eq {k : ℕ} (args : List (DensePoly (RealFormula.Poly k) ×
      DensePoly (RealFormula.Poly k))) (cs : List (Option Chain.Witness)) :
    Hex.CAD.Cert.nonzeroRes args cs = args.mapM fun fg ↦
      if (Chain.laplace fg.1 fg.2).isEmpty then none else some (Chain.laplace fg.1 fg.2) := by
  induction args generalizing cs with
  | nil => rfl
  | cons fg rest ih =>
    obtain ⟨f, g⟩ := fg
    simp only [Hex.CAD.Cert.nonzeroRes, Chain.resultant_eq, ih, List.mapM_cons]
    split <;> simp [Option.map_eq_bind]

theorem anyNonzero_eq {k : ℕ} (ps : List (DensePoly (RealFormula.Poly k) ×
      DensePoly (RealFormula.Poly k))) (cs : List (Option Chain.Witness)) :
    Hex.CAD.Cert.anyNonzero ps cs = ps.any fun p ↦ !(Chain.laplace p.1 p.2).isEmpty := by
  induction ps generalizing cs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨v, w⟩ := p
    simp only [Hex.CAD.Cert.anyNonzero, Chain.resultant_eq, ih, List.any_cons]

/-- The chain certificates do not change McCallum's projection. -/
theorem mcProjection_certs (k : ℕ) (fam : List KPoly) (rc : Hex.CAD.Cert.ResCerts) :
    Hex.CAD.Cert.mcProjection k fam rc = Hex.CAD.Cert.mcProjection k fam := by
  simp only [Hex.CAD.Cert.mcProjection, Hex.CAD.Cert.primIn, nonzeroRes_eq, anyNonzero_eq]

end HexCADTheory
