/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Cover
public import TauCeti.Analysis.Analytic.Submanifold.Transport
public import TauCeti.Geometry.RealAlgebraic.Stack.Basic

/-!
# Cells of a path as analytic submanifolds

McCallum's and Lazard's lifting theorems take a base that is an analytic submanifold
(`TauCeti.IsAnalyticSubmanifold`) and conclude that every cell of the stack over it is one again.
Tau Ceti's stacks split off the first coordinate (`TauCeti.cylinder`), where a certificate path
appends the last (`HexCoveringsTheory.snocCylinder`); the two differ by the linear rotation of
coordinates `consToSnoc`, which preserves analytic submanifolds.

* `isAnalyticSubmanifold_pathSet_nil`: the empty path's set, the point `ℝ⁰`, is one.
* `exists_stackCell_pathSet_append`: a child cell valid for a family delineated by `D` (over
  ordinary fibres) extends a path to the rotated image of a stack cell of `D`, so every property
  that the lifting theorem gives the stack cells (analytic, order- or sign-invariant) transfers.
  A Lazard stack, cut at the roots of Lazard evaluations, needs its own form of this equality.
* `isAnalyticSubmanifold_consToSnoc_image`: rotating an analytic submanifold.
-/

@[expose] public section

open Set TauCeti HexCoveringsTheory Hex Hex.Coverings

namespace HexCADTheory

/-- Moving the first of `n + 1` coordinates to the last: `Fin.cons t x ↦ Fin.snoc x t`. -/
noncomputable def consToSnoc (n : ℕ) : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finRotate (n + 1))).toContinuousLinearEquiv

theorem consToSnoc_apply {n : ℕ} (v : Fin (n + 1) → ℝ) :
    consToSnoc n v = v ∘ finRotate (n + 1) := rfl

variable {n : ℕ} {S : Set (Fin n → ℝ)}

theorem consToSnoc_cylinder (z : S × ℝ) : consToSnoc n (cylinder S z) = snocCylinder S z := by
  rw [consToSnoc_apply, cylinder_def, snocCylinder, Fin.snoc_eq_cons_rotate]
  rfl

theorem snocCylinder_image (E : Set (S × ℝ)) :
    snocCylinder S '' E = consToSnoc n '' (cylinder S '' E) := by
  rw [image_image]
  simp only [consToSnoc_cylinder]

theorem isAnalyticSubmanifold_consToSnoc_image {d : ℕ} {E : Set (Fin (n + 1) → ℝ)}
    (h : IsAnalyticSubmanifold d E) : IsAnalyticSubmanifold d (consToSnoc n '' E) :=
  h.image_continuousLinearEquiv _

/-- The empty path's set, the single point of `ℝ⁰`, is a `0`-dimensional analytic
submanifold. -/
theorem isAnalyticSubmanifold_pathSet_nil : IsAnalyticSubmanifold 0 (pathSet [] 0) := by
  have : pathSet [] 0 = univ := eq_univ_of_forall fun _ _ hj ↦ by simp at hj
  rw [this]
  exact isOpen_univ.isAnalyticSubmanifold univ_nonempty

variable {path : Cert.Path} {k : ℕ} {fam : List KPoly} {members : List ℕ} {cell : Cert.Cell}

/-- **Children are stack cells.** A child cell valid at one point for a subfamily delineated by
`D` over a path's set extends the path to the rotated image of a stack cell of `D`. -/
theorem exists_stackCell_pathSet_append (hk : path.length = k)
    (hbounds : ∀ g ∈ cell.bounds, g ∈ members)
    (D : Delineation (subBase fam members (pathSet path k))) {x₀ : pathSet path k}
    (hvalid : cell.toCell.Valid (subBase fam members _) x₀) :
    ∃ E ∈ stackCells (pathSet path k) D.root,
      pathSet (path ++ [⟨cell, fam, members⟩]) (k + 1) = consToSnoc k '' E := by
  rw [pathSet_append_eq_image hk hbounds, snocCylinder_image]
  rcases Cell.isStackCell D hvalid with ⟨i, hE⟩ | ⟨j, hE⟩
  · exact ⟨_, mem_stackCells.2 (Or.inl ⟨i, rfl⟩), by rw [hE]⟩
  · exact ⟨_, mem_stackCells.2 (Or.inr ⟨j, rfl⟩), by rw [hE]⟩

end HexCADTheory
