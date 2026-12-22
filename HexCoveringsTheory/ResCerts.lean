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
change what is checked: the resultants computed with them are those computed without
(`nonzeroRes_none`, `anyNonzero_none`), and on the coefficient lists of dense polynomials they
equal the Laplace determinants (`nonzeroRes_eq`, `anyNonzero_eq`, from
`Hex.Coverings.Chain.resultant_eq`), whatever certificate is supplied, so McCallum's projection does not depend on them
(`mcProjection_certs`).
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula

namespace HexCoveringsTheory

/-- If `mapM g` succeeds on `l` with result `l'`, every `a ∈ l` has `g a = some b` for some
`b ∈ l'`. -/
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

/-- The resultants of `nonzeroRes` do not depend on the certificates. -/
theorem nonzeroRes_none {k : ℕ} (args : List (List KPoly × List KPoly))
    (cs : List (Option Chain.Witness)) :
    Hex.CAD.Cert.nonzeroRes k args cs = args.mapM fun fg ↦
      if (Chain.resultant k none fg.1 fg.2).isEmpty then none
      else some (Chain.resultant k none fg.1 fg.2) := by
  induction args generalizing cs with
  | nil => rfl
  | cons fg rest ih =>
    obtain ⟨f, g⟩ := fg
    simp only [Hex.CAD.Cert.nonzeroRes, Chain.resultant_none _ f g, ih, List.mapM_cons]
    split <;> simp [Option.map_eq_bind]

/-- On the coefficient lists of dense polynomials, the resultants of `nonzeroRes` are the Laplace
determinants. -/
theorem nonzeroRes_eq {k : ℕ} (args : List (DensePoly (RealFormula.Poly k) ×
      DensePoly (RealFormula.Poly k))) (cs : List (Option Chain.Witness)) :
    Hex.CAD.Cert.nonzeroRes k (args.map fun fg ↦ (Chain.coeffLists fg.1, Chain.coeffLists fg.2))
      cs = args.mapM fun fg ↦
      if (Chain.laplace fg.1 fg.2).isEmpty then none else some (Chain.laplace fg.1 fg.2) := by
  rw [nonzeroRes_none]
  induction args with
  | nil => rfl
  | cons fg rest ih =>
    simp only [List.map_cons, List.mapM_cons, Chain.resultant_eq, ih]

/-- `anyNonzero` does not depend on the certificates. -/
theorem anyNonzero_none {k : ℕ} (ps : List (List KPoly × List KPoly))
    (cs : List (Option Chain.Witness)) :
    Hex.CAD.Cert.anyNonzero k ps cs = ps.any fun p ↦ !(Chain.resultant k none p.1 p.2).isEmpty := by
  induction ps generalizing cs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨v, w⟩ := p
    simp only [Hex.CAD.Cert.anyNonzero, Chain.resultant_none _ v w, ih, List.any_cons]

/-- On the coefficient lists of dense polynomials, `anyNonzero` reads the Laplace
determinants. -/
theorem anyNonzero_eq {k : ℕ} (ps : List (DensePoly (RealFormula.Poly k) ×
      DensePoly (RealFormula.Poly k))) (cs : List (Option Chain.Witness)) :
    Hex.CAD.Cert.anyNonzero k (ps.map fun p ↦ (Chain.coeffLists p.1, Chain.coeffLists p.2)) cs =
      ps.any fun p ↦ !(Chain.laplace p.1 p.2).isEmpty := by
  rw [anyNonzero_none, List.any_map]
  congr 1
  funext p
  simp only [Function.comp_apply, Chain.resultant_eq]

/-- The chain certificates do not change McCallum's projection. -/
theorem mcProjection_certs (k : ℕ) (fam : List KPoly) (rc : Hex.CAD.Cert.ResCerts) :
    Hex.CAD.Cert.mcProjection k fam rc = Hex.CAD.Cert.mcProjection k fam := by
  simp only [Hex.CAD.Cert.mcProjection, Hex.CAD.Cert.basisOK, Hex.CAD.Cert.primIn, nonzeroRes_none,
    anyNonzero_none]

end HexCoveringsTheory
