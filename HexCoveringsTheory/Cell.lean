/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.RootIndex

/-!
# Index-interval cells and the stack of a delineation

A covering certificate describes a cell of the cylinder `X × ℝ` over a base `X` by root indices
of members of a family `P : ι → X → ℝ[X]`: either the section through the root of index `a` of
member `k`, or the sector strictly between two such boundaries, either of which may be
infinite (`HexCoveringsTheory.Cell`). Its meaning is `Cell.set P`.

`Cell.Valid P x₀ c` is the condition a checker verifies at one sample `x₀` of the base: the
fibre of the cell over `x₀` is nonempty, and for a sector it contains no real root of any
member that is nonzero at `x₀`.

Given a delineation `D` of `P`:

* `Cell.isStackCell` (glue C): a cell valid at one sample is a section or a sector of the
  stack of `D`, over the whole base. Hence every member is sign-invariant on it
  (`Cell.signInvariant`) and it is connected over a connected base (`Cell.isConnected`).
* `Cell.cover` (glue V): if cells valid at `x₀` cover the fibre over `x₀`, they cover the
  whole cylinder `X × ℝ`.
-/

@[expose] public section

open Polynomial Set TauCeti

namespace HexCoveringsTheory

variable {X ι : Type*}

/-- A cell of the cylinder over a base, described by root indices of members of a family.
A boundary `(k, a)` is the root of index `a` of member `k`. -/
inductive Cell (ι : Type*) where
  /-- The section through the root of index `a` of member `k`. -/
  | root (k : ι) (a : ℕ)
  /-- The sector strictly above `lo` and strictly below `hi`. `none` is `-∞` as a lower
  boundary and `+∞` as an upper boundary. -/
  | sector (lo hi : Option (ι × ℕ))

variable (P : ι → X → ℝ[X])

/-- `t` lies strictly above the lower boundary `lo` over `x`. -/
def Below : Option (ι × ℕ) → X → ℝ → Prop
  | none, _, _ => True
  | some (k, a), x, t => ∃ s, IsIndexedRoot (P k x) a s ∧ s < t

/-- `t` lies strictly below the upper boundary `hi` over `x`. -/
def Above : Option (ι × ℕ) → X → ℝ → Prop
  | none, _, _ => True
  | some (k, a), x, t => ∃ s, IsIndexedRoot (P k x) a s ∧ t < s

/-- The points of the cylinder `X × ℝ` described by a cell. -/
def Cell.set : Cell ι → Set (X × ℝ)
  | .root k a => {z | IsIndexedRoot (P k z.1) a z.2}
  | .sector lo hi => {z | Below P lo z.1 z.2 ∧ Above P hi z.1 z.2}

/-- The checkable condition at a sample `x₀`: the fibre of the cell over `x₀` is nonempty, and
the fibre of a sector contains no real root of a member that is nonzero at `x₀`. -/
def Cell.Valid (x₀ : X) : Cell ι → Prop
  | .root k a => ∃ t, IsIndexedRoot (P k x₀) a t
  | .sector lo hi => (∃ t, Below P lo x₀ t ∧ Above P hi x₀ t) ∧
      ∀ k t, P k x₀ ≠ 0 → (P k x₀).IsRoot t → ¬(Below P lo x₀ t ∧ Above P hi x₀ t)

variable {P}

/-- The section `root k a` contains `(x, t)` exactly when `P k x` is nonzero, vanishes at `t`, and
has exactly `a` distinct real roots strictly below `t`. -/
@[simp] theorem Cell.mem_set_root {k : ι} {a : ℕ} {z : X × ℝ} :
    z ∈ (Cell.root k a).set P ↔ IsIndexedRoot (P k z.1) a z.2 :=
  Iff.rfl

/-- The sector `sector lo hi` contains `(x, t)` exactly when, over `x`, `t` lies strictly above the
indexed root `lo` and strictly below the indexed root `hi`; an absent boundary (`none`) imposes no
constraint on its side. -/
@[simp] theorem Cell.mem_set_sector {lo hi : Option (ι × ℕ)} {z : X × ℝ} :
    z ∈ (Cell.sector lo hi).set P ↔ Below P lo z.1 z.2 ∧ Above P hi z.1 z.2 :=
  Iff.rfl

/-- Lying strictly above a lower boundary persists when the height `t` increases. -/
theorem Below.mono {lo : Option (ι × ℕ)} {x : X} {t t' : ℝ} (h : Below P lo x t)
    (ht : t ≤ t') : Below P lo x t' := by
  match lo, h with
  | none, _ => trivial
  | some _, ⟨s, hs, hst⟩ => exact ⟨s, hs, hst.trans_le ht⟩

/-- Lying strictly below an upper boundary persists when the height `t` decreases. -/
theorem Above.mono {hi : Option (ι × ℕ)} {x : X} {t t' : ℝ} (h : Above P hi x t)
    (ht : t' ≤ t) : Above P hi x t' := by
  match hi, h with
  | none, _ => trivial
  | some _, ⟨s, hs, hst⟩ => exact ⟨s, hs, ht.trans_lt hst⟩

/-- A set of the cylinder is a section or a sector of the stack of `D`. -/
def IsStackCell [TopologicalSpace X] (D : Delineation P) (E : Set (X × ℝ)) : Prop :=
  (∃ i, E = sectionSet D.root i) ∨ ∃ j, E = sectorSet D.root j

namespace Delineation

variable [TopologicalSpace X] (D : TauCeti.Delineation P)

/-- Every root function value is a root of a member that is nonzero there. -/
private theorem exists_isRoot (i : Fin D.count) (x : X) :
    ∃ k, P k x ≠ 0 ∧ (P k x).IsRoot (D.root i x) := by
  obtain ⟨k, hk⟩ := D.exists_multiplicity_pos i
  exact ⟨k, (D.multiplicity_pos_iff x).1 hk⟩

/-- The boundary `(k, a)` lies at a fixed stack position, read off at one sample. -/
theorem exists_root_eq_of_isIndexedRoot {k : ι} {a : ℕ} {x₀ : X} {s : ℝ}
    (hs : IsIndexedRoot (P k x₀) a s) :
    ∃ i, D.root i x₀ = s ∧ ∀ x t, IsIndexedRoot (P k x) a t ↔ D.root i x = t := by
  obtain ⟨h, hi⟩ := (Delineation.isIndexedRoot_iff D hs.1).1 hs
  refine ⟨Delineation.rootEmb D k ⟨a, h⟩, hi, fun x t ↦ ?_⟩
  rw [Delineation.isIndexedRoot_iff D (Delineation.ne_zero_of_ne_zero D hs.1 x)]
  exact ⟨fun ⟨_, h'⟩ ↦ h', fun h' ↦ ⟨h, h'⟩⟩

end Delineation

section Sector

variable [TopologicalSpace X] (D : TauCeti.Delineation P) {lo hi : Option (ι × ℕ)} {x₀ : X}
  {t₀ : ℝ}

/-- Suppose the sample height `t₀` lies strictly above `lo` and strictly below `hi` over `x₀`, and
no stack root `D.root i x₀` lies strictly between `lo` and `hi` over `x₀`. Then for every base
point `x` and height `t`, `t` lies strictly above `lo` over `x` if and only if `D.root i x < t`
for every stack index `i` with `D.root i x₀ < t₀`. -/
private theorem below_iff (hlo : Below P lo x₀ t₀) (hhi : Above P hi x₀ t₀)
    (hno : ∀ i, ¬(Below P lo x₀ (D.root i x₀) ∧ Above P hi x₀ (D.root i x₀))) (x : X) (t : ℝ) :
    Below P lo x t ↔ ∀ i, D.root i x₀ < t₀ → D.root i x < t := by
  match lo, hlo with
  | none, _ =>
    refine ⟨fun _ i hi ↦ absurd ⟨trivial, hhi.mono hi.le⟩ (hno i), fun _ ↦ trivial⟩
  | some (k, a), ⟨s, hs, hst⟩ =>
    obtain ⟨i₀, hi₀, hdesc⟩ := Delineation.exists_root_eq_of_isIndexedRoot D hs
    have hbelow (x : X) (t : ℝ) : Below P (some (k, a)) x t ↔ D.root i₀ x < t :=
      ⟨fun ⟨u, hu, hut⟩ ↦ ((hdesc x u).1 hu).symm ▸ hut, fun h ↦ ⟨_, (hdesc x _).2 rfl, h⟩⟩
    rw [hbelow]
    refine ⟨fun h i hi ↦ ?_, fun h ↦ h i₀ (hi₀ ▸ hst)⟩
    have hle : i ≤ i₀ := by
      by_contra hlt
      refine hno i ⟨(hbelow x₀ _).2 ((D.strictMono_root x₀) (not_le.1 hlt)), hhi.mono hi.le⟩
    exact ((D.strictMono_root x).monotone hle).trans_lt h

/-- Over the base of a valid sector, the upper boundary is described by the stack roots lying
above the sample point `t₀`. -/
private theorem above_iff (hlo : Below P lo x₀ t₀) (hhi : Above P hi x₀ t₀)
    (hno : ∀ i, ¬(Below P lo x₀ (D.root i x₀) ∧ Above P hi x₀ (D.root i x₀))) (x : X) (t : ℝ) :
    Above P hi x t ↔ ∀ i, t₀ < D.root i x₀ → t < D.root i x := by
  match hi, hhi with
  | none, _ =>
    refine ⟨fun _ i hi ↦ absurd ⟨hlo.mono hi.le, trivial⟩ (hno i), fun _ ↦ trivial⟩
  | some (k, a), ⟨s, hs, hst⟩ =>
    obtain ⟨i₀, hi₀, hdesc⟩ := Delineation.exists_root_eq_of_isIndexedRoot D hs
    have habove (x : X) (t : ℝ) : Above P (some (k, a)) x t ↔ t < D.root i₀ x :=
      ⟨fun ⟨u, hu, hut⟩ ↦ ((hdesc x u).1 hu).symm ▸ hut, fun h ↦ ⟨_, (hdesc x _).2 rfl, h⟩⟩
    rw [habove]
    refine ⟨fun h i hi ↦ ?_, fun h ↦ h i₀ (hi₀ ▸ hst)⟩
    have hle : i₀ ≤ i := by
      by_contra hlt
      refine hno i ⟨hlo.mono hi.le, (habove x₀ _).2 ((D.strictMono_root x₀) (not_le.1 hlt))⟩
    exact h.trans_le ((D.strictMono_root x).monotone hle)

end Sector

namespace Cell

variable [TopologicalSpace X] (D : TauCeti.Delineation P) {x₀ : X} {c : Cell ι}

/-- Every point of the cylinder lies in a section or a sector of the stack. -/
theorem _root_.HexCoveringsTheory.exists_isStackCell_mem (z : X × ℝ) :
    ∃ E, IsStackCell D E ∧ z ∈ E := by
  have hz : z ∈ (⋃ i, sectionSet D.root i) ∪ ⋃ j, sectorSet D.root j := by
    rw [iUnion_sectionSet_union_iUnion_sectorSet fun x ↦ (D.strictMono_root x).monotone]
    trivial
  rcases hz with hz | hz
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact ⟨_, Or.inl ⟨i, rfl⟩, hi⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    exact ⟨_, Or.inr ⟨j, rfl⟩, hj⟩

/-- **Cell identification.** A cell valid at one sample of the base is a section or a sector of
the stack of `D`, over the whole base. -/
theorem isStackCell (hc : c.Valid P x₀) : IsStackCell D (c.set P) := by
  match c, hc with
  | .root k a, ⟨s, hs⟩ =>
    obtain ⟨i, -, hdesc⟩ := Delineation.exists_root_eq_of_isIndexedRoot D hs
    exact Or.inl ⟨i, Set.ext fun z ↦ (hdesc z.1 z.2).trans mem_sectionSet.symm⟩
  | .sector lo hi, ⟨⟨t₀, hlo, hhi⟩, hroot⟩ =>
    have hno (i : Fin D.count) :
        ¬(Below P lo x₀ (D.root i x₀) ∧ Above P hi x₀ (D.root i x₀)) := by
      obtain ⟨k, hk, hroot'⟩ := Delineation.exists_isRoot D i x₀
      exact hroot k _ hk hroot'
    -- the sample point lies in a sector of the stack, since it is not a stack root
    obtain ⟨E, ⟨i, rfl⟩ | ⟨j, rfl⟩, hj⟩ := exists_isStackCell_mem D (x₀, t₀)
    · rw [mem_sectionSet] at hj
      exact absurd (hj ▸ ⟨hlo, hhi⟩) (hno i)
    rw [mem_sectorSet] at hj
    have hlt (i : Fin D.count) : D.root i x₀ < t₀ ↔ i.castSucc < j := by
      refine ⟨fun h ↦ not_le.1 fun hji ↦ (hj.2 i hji).not_gt h, hj.1 i⟩
    have hgt (i : Fin D.count) : t₀ < D.root i x₀ ↔ j ≤ i.castSucc := by
      refine ⟨fun h ↦ not_lt.1 fun hij ↦ (hj.1 i hij).not_gt h, hj.2 i⟩
    refine Or.inr ⟨j, Set.ext fun z ↦ ?_⟩
    rw [mem_set_sector, below_iff D hlo hhi hno, above_iff D hlo hhi hno, mem_sectorSet]
    simp only [hlt, hgt]

/-- Every member of the family is sign-invariant on a cell valid at one sample. -/
theorem signInvariant (D : TauCeti.Delineation P) (hc : c.Valid P x₀) (m : ι) :
    SignInvariant (fun z : X × ℝ ↦ (P m z.1).eval z.2) (c.set P) := by
  rcases c.isStackCell D hc with ⟨i, hi⟩ | ⟨j, hj⟩
  · rw [hi]; exact D.signInvariant_sectionSet m i
  · rw [hj]; exact D.signInvariant_sectorSet m j

/-- Over a connected base, a cell valid at one sample is connected. -/
theorem isConnected [ConnectedSpace X] (D : TauCeti.Delineation P) (hc : c.Valid P x₀) : IsConnected (c.set P) := by
  rcases c.isStackCell D hc with ⟨i, hi⟩ | ⟨j, hj⟩
  · rw [hi]; exact isConnected_sectionSet (D.continuous_root i)
  · rw [hj]; exact isConnected_sectorSet D.continuous_root D.strictMono_root j

/-- Two stack cells meeting in a point are equal. -/
theorem _root_.HexCoveringsTheory.IsStackCell.eq_of_mem {E E' : Set (X × ℝ)}
    (hE : IsStackCell D E) (hE' : IsStackCell D E') {z : X × ℝ} (hz : z ∈ E) (hz' : z ∈ E') :
    E = E' := by
  rcases hE with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rcases hE' with ⟨i', rfl⟩ | ⟨j', rfl⟩
  · rw [mem_sectionSet] at hz hz'
    rw [(D.strictMono_root z.1).injective (hz.trans hz'.symm)]
  · exact absurd hz' (disjoint_left.1 (disjoint_sectionSet_sectorSet _ i j') hz)
  · exact absurd hz (disjoint_left.1 (disjoint_sectionSet_sectorSet _ i' j) hz')
  · by_contra hne
    exact disjoint_left.1 (pairwise_disjoint_sectorSet _ fun h : j = j' ↦ hne (h ▸ rfl)) hz hz'

/-- Every stack cell meets the fibre over each point of the base. -/
theorem _root_.HexCoveringsTheory.IsStackCell.exists_mem {E : Set (X × ℝ)}
    (hE : IsStackCell D E) (x : X) : ∃ t, (x, t) ∈ E := by
  rcases hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨D.root i x, mem_sectionSet.2 rfl⟩
  · obtain ⟨z, hz, hzx⟩ := (fst_image_sectorSet D.strictMono_root j).symm ▸ mem_univ x
    exact ⟨z.2, hzx ▸ hz⟩

/-- **Fibre coverage.** Let `D` be a delineation of the family `P` over the base `X`. If every
cell of `cells` is valid at the sample `x₀` and the cells cover the fibre `{x₀} × ℝ`, then they
cover the whole cylinder `X × ℝ`. -/
theorem cover (D : TauCeti.Delineation P) {cells : Set (Cell ι)} (hvalid : ∀ c ∈ cells, c.Valid P x₀)
    (hcover : ∀ t, ∃ c ∈ cells, (x₀, t) ∈ c.set P) (z : X × ℝ) :
    ∃ c ∈ cells, z ∈ c.set P := by
  -- `z` lies in a stack cell `E`, which meets the fibre over `x₀`
  obtain ⟨E, hE, hzE⟩ := exists_isStackCell_mem D z
  obtain ⟨t, ht⟩ := hE.exists_mem D x₀
  obtain ⟨c, hc, htc⟩ := hcover t
  exact ⟨c, hc, (hE.eq_of_mem D ((c.isStackCell D (hvalid c hc))) ht htc) ▸ hzE⟩

end Cell

end HexCoveringsTheory
