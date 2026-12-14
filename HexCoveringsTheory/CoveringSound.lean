/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.CoveringCell

/-!
Soundness of covering-characterization certificates.

`Covering.checkRefutation` is sound (`Covering.checkRefutation_sound`). Over a good path, the
checked identities make the Collins projection of every required family sign-invariant on the
base, so each required singleton and pair is delineated there (`PairOK`). The defining polynomial
of each chain point then gives a continuous bound function, the chain points are ordered over the
whole base, and the counts of every child member at the chain points bounding its cell show that
the member is sign-invariant on the cell. So each child extends the path to a good path, and the
chain cells, each contained in an assigned child, cover the cylinder.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula TauCeti Set

namespace HexCoveringsTheory

namespace Covering

open Hex.Coverings.Covering

section Required

variable {k : ℕ} {fam : List KPoly} {pts : List (Covering.Bound × Cert.Counts)}
  {children : List Node}

/-- The chain points of a checked covering are its chain. -/
theorem map_fst_of_mapM {chain : List Covering.Bound} :
    ∀ {pts : List (Covering.Bound × Cert.Counts)},
      chain.mapM (fun b ↦ b.point.counts.map (b, ·)) = some pts → pts.map Prod.fst = chain := by
  induction chain with
  | nil => intro pts h; simp at h; subst h; rfl
  | cons b chain ih =>
    intro pts h
    rw [List.mapM_cons] at h
    cases hb : b.point.counts with
    | none => simp [hb] at h
    | some cs =>
    cases hl : chain.mapM (fun b ↦ b.point.counts.map (b, ·)) with
    | none => simp [hb, hl] at h
    | some l =>
    have h' : (b, cs) :: l = pts := by simpa [hb, hl] using h
    subst h'
    simp [ih hl]

theorem mem_required_member {c : Node} (hc : c ∈ children) {q : ℕ} (hq : q ∈ c.head.2.1) :
    [q] ∈ required k fam pts children := by
  simp only [required]
  refine List.mem_append_left _ (List.mem_map.2 ⟨q, List.mem_eraseDups.2 ?_, rfl⟩)
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, hq⟩)

theorem mem_required_def {i : ℕ} (hi : i < pts.length) :
    [pts[i].1.member] ∈ required k fam pts children := by
  simp only [required]
  refine List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_eraseDups.2 ?_, rfl⟩)
  exact List.mem_append_right _ (List.mem_map.2 ⟨pts[i], List.getElem_mem hi, rfl⟩)

/-- The family of indices `{a, b}`, in order. -/
def pairOf (a b : ℕ) : List ℕ := if a ≤ b then [a, b] else [b, a]

theorem mem_required_within {c : Node} (hc : c ∈ children) {cell : Covering.Cell}
    {members : List ℕ} {point : Cert.Point} (hhead : c.head = (cell, members, point)) {q : ℕ}
    (hq : q ∈ members) {f : KPoly} (hf : fam[q]? = some f) {i : ℕ}
    {p : Covering.Bound × Cert.Counts} (hp : pts[i]? = some p)
    (hi : (cell = .section i ∧ (rootAtOrBelow (Cert.lookup p.2 (k + 1) f) ||
          rootAtOrAbove (Cert.lookup p.2 (k + 1) f)) = true) ∨
      (∃ hi, cell = .sector (some i) hi ∧ rootAtOrBelow (Cert.lookup p.2 (k + 1) f) = true) ∨
      (∃ lo, cell = .sector lo (some i) ∧ rootAtOrAbove (Cert.lookup p.2 (k + 1) f) = true))
    (hne : p.1.member ≠ q) :
    pairOf q p.1.member ∈ required k fam pts children := by
  simp only [required]
  refine List.mem_append_right _ (List.mem_eraseDups.2 (List.mem_append_left _ ?_))
  refine List.mem_flatMap.2 ⟨c, hc, ?_⟩
  rw [hhead]
  refine List.mem_flatMap.2 ⟨q, hq, List.mem_filterMap.2 ⟨i, ?_, ?_⟩⟩
  · rcases hi with ⟨rfl, h⟩ | ⟨_, rfl, h⟩ | ⟨_, rfl, h⟩ <;> simp [hp, hf, h]
  · simp [hp, hne, pairOf]

theorem mem_required_chained {i : ℕ} (hi : i + 1 < pts.length)
    (hne : pts[i].1.member ≠ pts[i + 1].1.member) :
    pairOf pts[i].1.member pts[i + 1].1.member ∈ required k fam pts children := by
  simp only [required]
  refine List.mem_append_right _ (List.mem_eraseDups.2 (List.mem_append_right _ ?_))
  refine List.mem_filterMap.2 ⟨(pts[i].1.member, pts[i + 1].1.member), ?_, by simp [hne, pairOf]⟩
  rw [List.mem_iff_getElem?]
  exact ⟨i, by simp [List.getElem?_zip_eq_some, List.getElem?_eq_getElem (by omega : i < pts.length),
    List.getElem?_eq_getElem hi]⟩

end Required

end Covering

end HexCoveringsTheory
