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
* `exists_stackCell_pathSet_append`: a child cell valid for a family whose roots form a stack
  (`RootStack`: a delineation, or the real-root parts of a Lazard delineation) extends a path to
  the rotated image of a stack cell, so every property that the lifting theorem gives the stack
  cells (analytic, order-, valuation- or sign-invariant) transfers.
* `isAnalyticSubmanifold_consToSnoc_image`: rotating an analytic submanifold.
-/

@[expose] public section

open Set TauCeti HexCoveringsTheory Hex Hex.Coverings

namespace HexCoveringsTheory

/-- Moving the first of `n + 1` coordinates to the last: `Fin.cons t x ↦ Fin.snoc x t`. -/
noncomputable def consToSnoc (n : ℕ) : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finRotate (n + 1))).toContinuousLinearEquiv

/-- `consToSnoc n v` is `v ∘ finRotate (n + 1)`: for `i < n` its coordinate `i` is coordinate
`i + 1` of `v`, and its last coordinate is coordinate `0` of `v`. -/
theorem consToSnoc_apply {n : ℕ} (v : Fin (n + 1) → ℝ) :
    consToSnoc n v = v ∘ finRotate (n + 1) := rfl

variable {n : ℕ} {S : Set (Fin n → ℝ)}

/-- Rotating a point of Tau Ceti's cylinder over `S`, which puts the new coordinate first, gives the
same point of the cylinder in Hex order, which puts it last. -/
theorem consToSnoc_cylinder (z : S × ℝ) : consToSnoc n (cylinder S z) = snocCylinder S z := by
  rw [consToSnoc_apply, cylinder_def, snocCylinder, Fin.snoc_eq_cons_rotate]
  rfl

/-- The image of `E ⊆ S × ℝ` in `ℝ^(n + 1)` with the new coordinate last is the rotation by
`consToSnoc` of its image with the new coordinate first (Tau Ceti's `cylinder`). This identifies a
cell of a stack in the two coordinate conventions. -/
theorem snocCylinder_image (E : Set (S × ℝ)) :
    snocCylinder S '' E = consToSnoc n '' (cylinder S '' E) := by
  rw [image_image]
  simp only [consToSnoc_cylinder]

/-- The coordinate rotation `consToSnoc` is a linear isomorphism, so it carries a `d`-dimensional
analytic submanifold of `ℝ^(n + 1)` to one of the same dimension. -/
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

/-- **Children are stack cells.** Let `path` have length `k`, let every boundary polynomial of
`cell` belong to `members`, and let `R` be a `RootStack` over `pathSet path k` of the subfamily
of `fam` indexed by `members` (other indices padded by `0`). If `cell` is valid for that
subfamily at one sample `x₀`, then the set of the extended path `path ++ [⟨cell, fam, members⟩]`
is `consToSnoc k '' E` for a cell `E` of the stack of `R`: the image of `E` under the coordinate
permutation that moves the first coordinate, the stack coordinate, to the end. -/
theorem exists_stackCell_pathSet_append (hk : path.length = k)
    (hbounds : ∀ g ∈ cell.bounds, g ∈ members)
    (R : RootStack (subBase fam members (pathSet path k))) {x₀ : pathSet path k}
    (hvalid : cell.toCell.Valid (subBase fam members _) x₀) :
    ∃ E ∈ stackCells (pathSet path k) R.root,
      pathSet (path ++ [⟨cell, fam, members⟩]) (k + 1) = consToSnoc k '' E := by
  rw [pathSet_append_eq_image hk hbounds, snocCylinder_image]
  rcases R.isStackCell hvalid with ⟨i, hE⟩ | ⟨j, hE⟩
  · exact ⟨_, mem_stackCells.2 (Or.inl ⟨i, rfl⟩), by rw [hE]⟩
  · exact ⟨_, mem_stackCells.2 (Or.inr ⟨j, rfl⟩), by rw [hE]⟩

end HexCoveringsTheory
