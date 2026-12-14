/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.CoveringDelineation

/-!
Children of a covering-characterization certificate.

A child cell of the covering characterization is bounded by defining polynomials that need not
be in its subfamily, so the path extension `PathGood.snoc` of `Cert` certificates, which reads
the cell off a delineation of the subfamily, does not apply. `PathGood.snoc_of` extends a good
path by any cell of the level family over the base that is preconnected and on which every
member of the subfamily is sign-invariant.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula TauCeti Set

namespace HexCoveringsTheory

variable {path : Cert.Path} {k : ℕ} {fam : List KPoly}

/-- The set of a path extended by a cell is the image of the cell over the path's set,
appending the new coordinate. -/
theorem pathSet_append_eq_image_onBase (hk : path.length = k) {members : List ℕ}
    {cell : Cert.Cell} :
    pathSet (path ++ [⟨cell, fam, members⟩]) (k + 1) =
      snocCylinder (pathSet path k) '' cell.toCell.set (onBase fam (pathSet path k)) := by
  ext ρ
  constructor
  · intro h
    obtain ⟨hx, ht⟩ := init_mem_pathSet hk h
    refine ⟨(⟨Fin.init ρ, hx⟩, ρ (Fin.last k)), ?_, by simp [snocCylinder, Fin.snoc_init_self]⟩
    rw [mem_set_onBase]
    exact ht
  · rintro ⟨z, hz, rfl⟩
    rw [mem_set_onBase] at hz
    exact mem_pathSet_snoc hk z.1.2 hz

/-- **Extending a path.** A cell of the level family over a good path that is preconnected, and
on which every member of the subfamily is sign-invariant, extends it to a good path. -/
theorem PathGood.snoc_of (hgood : PathGood path k)
    (hfam : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) {members : List ℕ} {cell : Cert.Cell}
    (hconn : IsPreconnected (cell.toCell.set (onBase fam (pathSet path k))))
    (hsign : ∀ m ∈ members, SignInvariant (fun z : pathSet path k × ℝ ↦
      (onBase fam (pathSet path k) m z.1).eval z.2) (cell.toCell.set (onBase fam (pathSet path k)))) :
    PathGood (path ++ [⟨cell, fam, members⟩]) (k + 1) := by
  set S := pathSet path k
  have himage := pathSet_append_eq_image_onBase (fam := fam) (members := members) (cell := cell)
    hgood.length
  refine ⟨by simp [hgood.length], fun l hl f hf u hu ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · rcases List.mem_append.1 hl with hl | hl
    · exact (hgood.arity l hl f hf u hu).trans (Nat.le_succ k)
    · rw [List.mem_singleton] at hl
      subst hl
      exact (hfam f hf u hu).le
  · rw [himage]
    exact hconn.image _ (continuous_snocCylinder S).continuousOn
  · obtain ⟨j, l, m, hj, hl, hm, hf⟩ := hx
    rcases Nat.lt_or_ge (j - 1) path.length with hjl | hjl
    · rw [List.getElem?_append_left hjl] at hl
      have hold := hgood.sign x ⟨j, l, m, hj, hl, hm, hf⟩
      have harity : ∀ u ∈ x.1, u.1.length ≤ k :=
        hgood.arity l (List.mem_of_getElem? hl) x.1 (List.mem_of_getElem? hf)
      rw [signInvariant_def] at hold ⊢
      intro ρ hρ ρ' hρ'
      have e (ρ : Fin (k + 1) → ℝ) :
          Kernel.evalPoly (List.ofFn ρ) x.1 = Kernel.evalPoly (List.ofFn (Fin.init ρ)) x.1 := by
        rw [← evalPoly_take _ harity, ofFn_take ρ (Nat.le_succ k)]
        rfl
      simp only [e]
      exact hold _ (init_mem_pathSet hgood.length hρ).1 _ (init_mem_pathSet hgood.length hρ').1
    · have hjl' : j - 1 = path.length := by
        by_contra hne
        rw [List.getElem?_eq_none (by simp; omega)] at hl
        contradiction
      rw [hjl', List.getElem?_append_right le_rfl, Nat.sub_self] at hl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
      subst hl
      have hnew := hsign m hm
      rw [himage, signInvariant_image]
      convert hnew using 2 with z
      have hf' : fam.getD m [] = x.1 := by simp [List.getD_eq_getElem?_getD, hf]
      simp only [Function.comp_apply, snocCylinder, ofFn_snoc, onBase, famFibre, hf']
      rw [eval_fibre (by simpa using fun u hu ↦ (hfam _ (List.mem_of_getElem? hf) u hu).le)]

end HexCoveringsTheory
