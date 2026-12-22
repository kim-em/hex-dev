/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Path
public import TauCeti.Geometry.RealAlgebraic.Projection.Delineability

/-!
# The stack of one covering level

A covering of coordinate `k` over a base `S ⊆ ℝᵏ` has a family `fam` of term lists in `k + 1`
variables. `nonempty_delineation` provides a delineation over `S` of the family, or of any
subfamily padded by zeros, from sign-invariance of the Collins projection of
`(fam.map (member k)).toFinset`, the form in which `HexResultantTheory`'s projection
correspondence concludes.

Over such a delineation, counts read at a stack root are counts of stack positions
(`CountOK.stack`), so they hold over the whole base; `not_root_between` and its two ray forms turn
equal counts at two stack roots into the absence of roots between them.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings TauCeti Set

namespace HexCoveringsTheory

/-- A level member in Tau Ceti's form: its last coordinate moved to the front, split at
coordinate `0`. -/
noncomputable def member (k : ℕ) (f : KPoly) : (MvPolynomial (Fin k) ℤ)[X] :=
  MvPolynomial.finSuccEquiv ℤ k (HexMvPolyTheory.toMvPolynomial
    (MvPoly.rename Mono.lex (Cert.toFront k) (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1))))

/-- The level family over the base `S`. -/
noncomputable abbrev onBase {k : ℕ} (fam : List KPoly) (S : Set (Fin k → ℝ)) : ℕ → S → ℝ[X] :=
  fun i x ↦ famFibre fam i (List.ofFn x.1)

/-- For `x ∈ S`, `(x, t)` lies in a cell over the level family on `S` exactly when
`(List.ofFn x, t)` lies in the same cell over the family `famFibre fam` of fibres over coordinate
lists. -/
theorem mem_set_onBase {k : ℕ} {fam : List KPoly} {S : Set (Fin k → ℝ)} {c : Cell ℕ} {x : S}
    {t : ℝ} : (x, t) ∈ c.set (onBase fam S) ↔ (List.ofFn x.1, t) ∈ c.set (famFibre fam) := by
  rcases c with _ | ⟨_ | _, _ | _⟩ <;> rfl

/-- A subfamily, or the whole family, of a level whose projection is sign-invariant on a
preconnected base is delineated over the base. -/
theorem nonempty_delineation {k : ℕ} {S : Set (Fin k → ℝ)} [Nonempty S] (hS : IsPreconnected S)
    {fam : List KPoly} (harity : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1)
    (hproj : ∀ q ∈ (fam.map (member k)).toFinset.collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x q) S)
    (M : ℕ → Prop) [DecidablePred M] :
    Nonempty (Delineation fun i (x : S) ↦ if M i then famFibre fam i (List.ofFn x.1) else 0) := by
  classical
  let F := (((List.range fam.length).filter fun i ↦ decide (M i)).map
    fun i ↦ member k (fam.getD i [])).toFinset
  have hget {i : ℕ} (hi : i < fam.length) : fam.getD i [] = fam[i] := by
    simp [List.getD_eq_getElem?_getD, hi]
  have hsub : F ⊆ (fam.map (member k)).toFinset := by
    intro p hp
    simp only [F, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range] at hp ⊢
    obtain ⟨i, ⟨hi, -⟩, rfl⟩ := hp
    exact ⟨fam[i], List.getElem_mem hi, by rw [hget hi]⟩
  obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsProjection hS
    fun q hq ↦ hproj q (Finset.collinsProjection_mono hsub hq)
  have hfib {i : ℕ} (hi : i < fam.length) (x : S) :
      (member k (fam.getD i [])).map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x.1) =
        famFibre fam i (List.ofFn x.1) := by
    rw [famFibre, hget hi]
    exact map_finSuccEquiv_eq_fibre (harity _ (List.getElem_mem hi)) x.1
  refine ⟨Delineation.ofMembers D _ (fun i ↦ ?_) (fun p ↦ ?_)⟩
  · by_cases hi : M i ∧ i < fam.length
    · refine Or.inr ⟨⟨member k (fam.getD i []), ?_⟩, funext fun x ↦ ?_⟩
      · simp only [F, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        exact ⟨i, ⟨hi.2, hi.1⟩, rfl⟩
      · simp only [hi.1, ite_true]
        exact (hfib hi.2 x).symm
    · refine Or.inl (funext fun x ↦ ?_)
      split
      · have : fam.length ≤ i := not_lt.1 fun h' ↦ hi ⟨‹_›, h'⟩
        simp [famFibre, List.getD_eq_getElem?_getD, List.getElem?_eq_none this]
      · rfl
  · obtain ⟨p, hp⟩ := p
    simp only [F, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hp
    obtain ⟨i, ⟨hi, hMi⟩, rfl⟩ := hp
    exact ⟨i, funext fun x ↦ by simp only [hMi, ite_true]; exact (hfib hi x).symm⟩

section Stack

variable {X : Type*} [TopologicalSpace X] {P : ℕ → X → ℝ[X]} (D : Delineation P)

/-- Counts at a stack root are counts of stack positions. -/
theorem CountOK.stack {g : ℕ} {i : Fin D.count} {x : X} {c : Count}
    (hc : CountOK c (P g x) (D.root i x)) (hz : c.zero = false) :
    c.total = (Delineation.rootIndices D g).card ∧
      c.below = ((Delineation.rootIndices D g).filter (· < i)).card ∧
      c.below + (if c.isRoot then 1 else 0) =
        ((Delineation.rootIndices D g).filter (· ≤ i)).card := by
  obtain ⟨htotal, hbelow, -⟩ := hc.2 (hc.ne_zero hz)
  refine ⟨htotal.trans (Delineation.card_roots_toFinset_eq D g x),
    hbelow.trans (Delineation.card_filter_lt_root D g i x), ?_⟩
  rw [← hc.card_le hz, Delineation.card_filter_le_root D]

/-- If member `g` occupies at most as many stack positions strictly below `j` as at or below `i`,
then over any base point `x` at which `g` is not the zero polynomial, `g` has no real root `t`
with `D.root i x < t < D.root j x`. -/
theorem not_root_between {g : ℕ} {i j : Fin D.count}
    (hcard : ((Delineation.rootIndices D g).filter (· < j)).card ≤
      ((Delineation.rootIndices D g).filter (· ≤ i)).card)
    {x : X} {t : ℝ} (hg : P g x ≠ 0) (ht : (P g x).IsRoot t) (hlo : D.root i x < t)
    (hhi : t < D.root j x) : False := by
  obtain ⟨i', rfl, hi'⟩ := (D.isRoot_iff hg t).1 ht
  rw [Delineation.root_lt_root_iff D] at hlo hhi
  have hmem := (Delineation.mem_rootIndices D).2 hi'
  have hsub : insert i' ((Delineation.rootIndices D g).filter (· ≤ i)) ⊆
      (Delineation.rootIndices D g).filter (· < j) := by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact Finset.mem_filter.2 ⟨hmem, hhi⟩
    · obtain ⟨hu, hle⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_filter.2 ⟨hu, hle.trans_lt (hlo.trans hhi)⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [not_le.2 hlo])] at this
  omega

/-- If member `g` occupies no stack position strictly below `j`, then over any base point at
which `g` is not the zero polynomial, `g` has no real root below the `j`-th root function. -/
theorem not_root_below {g : ℕ} {j : Fin D.count}
    (hcard : ((Delineation.rootIndices D g).filter (· < j)).card = 0) {x : X} {t : ℝ}
    (hg : P g x ≠ 0)
    (ht : (P g x).IsRoot t) (hhi : t < D.root j x) : False := by
  obtain ⟨i', rfl, hi'⟩ := (D.isRoot_iff hg t).1 ht
  rw [Delineation.root_lt_root_iff D] at hhi
  rw [Finset.card_eq_zero] at hcard
  have : i' ∈ (Delineation.rootIndices D g).filter (· < j) :=
    Finset.mem_filter.2 ⟨(Delineation.mem_rootIndices D).2 hi', hhi⟩
  simp [hcard] at this

/-- If every stack position occupied by member `g` is at or below `i`, then over any base point
at which `g` is not the zero polynomial, `g` has no real root above the `i`-th root function. -/
theorem not_root_above {g : ℕ} {i : Fin D.count}
    (hcard : (Delineation.rootIndices D g).card ≤
      ((Delineation.rootIndices D g).filter (· ≤ i)).card)
    {x : X} {t : ℝ}
    (hg : P g x ≠ 0) (ht : (P g x).IsRoot t) (hlo : D.root i x < t) : False := by
  obtain ⟨i', rfl, hi'⟩ := (D.isRoot_iff hg t).1 ht
  rw [Delineation.root_lt_root_iff D] at hlo
  have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard
  have : i' ∈ (Delineation.rootIndices D g).filter (· ≤ i) := by
    rw [heq]; exact (Delineation.mem_rootIndices D).2 hi'
  exact absurd (Finset.mem_filter.1 this).2 (not_le.2 hlo)

/-- The root of index `a` of a member, seen at one point, is a fixed stack root. -/
theorem exists_index {β : ℕ × ℕ} {x₀ : X} {s : ℝ} (hs : IsIndexedRoot (P β.1 x₀) β.2 s) :
    ∃ i, D.root i x₀ = s ∧ (∀ x t, IsIndexedRoot (P β.1 x) β.2 t ↔ D.root i x = t) ∧
      (∀ x t, Below P (some β) x t ↔ D.root i x < t) ∧
      ∀ x t, Above P (some β) x t ↔ t < D.root i x := by
  obtain ⟨i, hi, hdesc⟩ := Delineation.exists_root_eq_of_isIndexedRoot D hs
  refine ⟨i, hi, hdesc, fun x t ↦ ?_, fun x t ↦ ?_⟩
  · exact ⟨fun ⟨u, hu, hut⟩ ↦ ((hdesc x u).1 hu).symm ▸ hut, fun h ↦ ⟨_, (hdesc x _).2 rfl, h⟩⟩
  · exact ⟨fun ⟨u, hu, hut⟩ ↦ ((hdesc x u).1 hu).symm ▸ hut, fun h ↦ ⟨_, (hdesc x _).2 rfl, h⟩⟩

/-- A lower bound below a stack root at one point is below it at every point. -/
theorem below_root {lo : Option (ℕ × ℕ)} {i : Fin D.count} {x₀ : X}
    (h : Below P lo x₀ (D.root i x₀)) (x : X) : Below P lo x (D.root i x) := by
  match lo, h with
  | none, _ => trivial
  | some β, ⟨s, hs, hsi⟩ =>
    obtain ⟨i', hi', -, hb, -⟩ := exists_index D hs
    rw [← hi', Delineation.root_lt_root_iff D] at hsi
    exact (hb x _).2 ((Delineation.root_lt_root_iff D x).2 hsi)

/-- An upper bound above a stack root at one point is above it at every point. -/
theorem above_root {hi : Option (ℕ × ℕ)} {i : Fin D.count} {x₀ : X}
    (h : Above P hi x₀ (D.root i x₀)) (x : X) : Above P hi x (D.root i x) := by
  match hi, h with
  | none, _ => trivial
  | some β, ⟨s, hs, hsi⟩ =>
    obtain ⟨i', hi', -, -, ha⟩ := exists_index D hs
    rw [← hi', Delineation.root_lt_root_iff D] at hsi
    exact (ha x _).2 ((Delineation.root_lt_root_iff D x).2 hsi)

end Stack

/-! ## Stacks up to real roots

A certificate cell reads only the vanishing and the real roots of the family's fibres. A family
whose fibres are not themselves delineated, such as the Lazard evaluations of a family (whose
degrees may change along the base), may still share its real roots with a delineated family
(`RootStack`), which is all the cell checks need. -/

/-- `p` and `q` vanish together and have the same real roots. -/
def SameRoots (p q : ℝ[X]) : Prop :=
  (p = 0 ↔ q = 0) ∧ ∀ t, p.IsRoot t ↔ q.IsRoot t

namespace SameRoots

variable {p q : ℝ[X]}

/-- Every polynomial satisfies `SameRoots` with itself. -/
theorem refl (p : ℝ[X]) : SameRoots p p := ⟨Iff.rfl, fun _ ↦ Iff.rfl⟩

/-- Under `SameRoots p q`, `p` is nonzero exactly when `q` is. -/
theorem ne_zero (h : SameRoots p q) : p ≠ 0 ↔ q ≠ 0 := h.1.not

/-- Under `SameRoots p q`, the finite sets of distinct real roots of `p` and `q` coincide; when
the polynomials are zero both are empty, since `Polynomial.roots 0 = 0`. -/
theorem roots_toFinset (h : SameRoots p q) : p.roots.toFinset = q.roots.toFinset := by
  by_cases hp : p = 0
  · rw [hp, h.1.1 hp]
  · have hq : q ≠ 0 := h.ne_zero.1 hp
    ext t
    simp only [Multiset.mem_toFinset, mem_roots hp, mem_roots hq, h.2 t]

/-- Under `SameRoots p q`, `t` is the real root of index `a` of `p` exactly when it is that of
`q`, where the index counts the distinct real roots strictly below `t`, from `0`. -/
theorem isIndexedRoot (h : SameRoots p q) {a : ℕ} {t : ℝ} :
    IsIndexedRoot p a t ↔ IsIndexedRoot q a t := by
  unfold IsIndexedRoot
  rw [h.roots_toFinset, h.2 t, h.ne_zero]

/-- Under `SameRoots p q`, root counts at `b` are correct for `p` exactly when they are correct
for `q`: correctness depends only on whether the polynomial is zero and on its distinct real
roots. -/
theorem countOK (h : SameRoots p q) {c : Count} {b : ℝ} : CountOK c p b ↔ CountOK c q b := by
  unfold CountOK
  rw [h.roots_toFinset, h.2 b, h.1, h.ne_zero]

end SameRoots

section SameRoots

variable {X ι : Type*} {P T : ι → X → ℝ[X]} (h : ∀ k x, SameRoots (P k x) (T k x))
include h

/-- If at every base point corresponding members of `P` and `T` satisfy `SameRoots`, then `t`
lies strictly above a lower bound over `x` for `P` exactly when it does for `T`. -/
theorem below_iff_of_sameRoots {lo : Option (ι × ℕ)} {x : X} {t : ℝ} :
    Below P lo x t ↔ Below T lo x t := by
  match lo with
  | none => exact Iff.rfl
  | some (k, a) => simp only [Below, (h k x).isIndexedRoot]

/-- If at every base point corresponding members of `P` and `T` satisfy `SameRoots`, then `t`
lies strictly below an upper bound over `x` for `P` exactly when it does for `T`. -/
theorem above_iff_of_sameRoots {hi : Option (ι × ℕ)} {x : X} {t : ℝ} :
    Above P hi x t ↔ Above T hi x t := by
  match hi with
  | none => exact Iff.rfl
  | some (k, a) => simp only [Above, (h k x).isIndexedRoot]

/-- If at every base point corresponding members of `P` and `T` satisfy `SameRoots`, each
root-index cell defines the same subset of `X × ℝ` for both families. -/
theorem Cell.set_eq_of_sameRoots (c : Cell ι) : c.set P = c.set T := by
  ext z
  cases c with
  | root k a => exact (h k z.1).isIndexedRoot
  | sector lo hi =>
    simp only [Cell.mem_set_sector, below_iff_of_sameRoots h, above_iff_of_sameRoots h]

/-- If at every base point corresponding members of `P` and `T` satisfy `SameRoots`, a root-index
cell is valid at `x₀` for `P` exactly when it is valid at `x₀` for `T`. -/
theorem Cell.valid_iff_of_sameRoots {c : Cell ι} {x₀ : X} : c.Valid P x₀ ↔ c.Valid T x₀ := by
  cases c with
  | root k a => simp only [Cell.Valid, (h k x₀).isIndexedRoot]
  | sector lo hi =>
    simp only [Cell.Valid, below_iff_of_sameRoots h, above_iff_of_sameRoots h, ne_eq,
      ← (h _ x₀).ne_zero, (h _ x₀).2]

end SameRoots

/-- A delineation of a family `P` with the vanishing and the real roots of `T`. Its root functions
are a stack of `T` as far as certificate cells can tell. -/
structure RootStack {X : Type*} [TopologicalSpace X] (T : ℕ → X → ℝ[X]) where
  /-- The delineated family. -/
  P : ℕ → X → ℝ[X]
  /-- Its delineation. -/
  D : Delineation P
  /-- The delineated family has the vanishing and the real roots of `T`. -/
  same : ∀ k x, SameRoots (P k x) (T k x)

/-- A delineation of `T` is a stack of `T`. -/
def Delineation.rootStack {X : Type*} [TopologicalSpace X] {T : ℕ → X → ℝ[X]}
    (D : Delineation T) : RootStack T :=
  ⟨T, D, fun _ _ ↦ .refl _⟩

namespace RootStack

variable {X : Type*} [TopologicalSpace X] {T : ℕ → X → ℝ[X]} (R : RootStack T)

/-- The number of root functions. -/
abbrev count : ℕ := R.D.count

/-- The root functions. -/
abbrev root : Fin R.count → X → ℝ := R.D.root

/-- The stack positions of the roots of member `k`. -/
abbrev rootIndices (k : ℕ) : Finset (Fin R.count) := Delineation.rootIndices R.D k

/-- At each base point the root functions of a stack are strictly increasing in their index. -/
theorem strictMono_root (x : X) : StrictMono fun i ↦ R.root i x := R.D.strictMono_root x

/-- At each base point, the `i`-th root function of a stack is strictly less than the `j`-th
exactly when `i < j`. -/
theorem root_lt_root_iff {i j : Fin R.count} (x : X) : R.root i x < R.root j x ↔ i < j :=
  Delineation.root_lt_root_iff R.D x

/-- At each base point, the `i`-th root function of a stack is at most the `j`-th exactly when
`i ≤ j`. -/
theorem root_le_root_iff {i j : Fin R.count} (x : X) : R.root i x ≤ R.root j x ↔ i ≤ j :=
  Delineation.root_le_root_iff R.D x

include R in
/-- A member of `T` that is a nonzero polynomial over one base point is nonzero over every base
point of the stack. -/
theorem ne_zero_of_ne_zero {k : ℕ} {x₀ : X} (h : T k x₀ ≠ 0) (x : X) : T k x ≠ 0 :=
  (R.same k x).ne_zero.1 (Delineation.ne_zero_of_ne_zero R.D ((R.same k x₀).ne_zero.2 h) x)

/-- The root of index `a` of a member, seen at one point, is a fixed stack root. -/
theorem exists_index {β : ℕ × ℕ} {x₀ : X} {s : ℝ} (hs : IsIndexedRoot (T β.1 x₀) β.2 s) :
    ∃ i, R.root i x₀ = s ∧ (∀ x t, IsIndexedRoot (T β.1 x) β.2 t ↔ R.root i x = t) ∧
      (∀ x t, Below T (some β) x t ↔ R.root i x < t) ∧
      ∀ x t, Above T (some β) x t ↔ t < R.root i x := by
  obtain ⟨i, hi, hd, hb, ha⟩ := HexCoveringsTheory.exists_index R.D ((R.same _ _).isIndexedRoot.2 hs)
  refine ⟨i, hi, fun x t ↦ (R.same _ _).isIndexedRoot.symm.trans (hd x t), fun x t ↦ ?_,
    fun x t ↦ ?_⟩
  · rw [← below_iff_of_sameRoots R.same]
    exact hb x t
  · rw [← above_iff_of_sameRoots R.same]
    exact ha x t

/-- If the `i`-th stack root lies strictly above the lower bound `lo` of `T` over one base point,
it does so over every base point; an absent bound holds trivially. -/
theorem below_root {lo : Option (ℕ × ℕ)} {i : Fin R.count} {x₀ : X}
    (h : Below T lo x₀ (R.root i x₀)) (x : X) : Below T lo x (R.root i x) :=
  (below_iff_of_sameRoots R.same).1
    (HexCoveringsTheory.below_root R.D ((below_iff_of_sameRoots R.same).2 h) x)

/-- If the `i`-th stack root lies strictly below the upper bound `hi` of `T` over one base point,
it does so over every base point; an absent bound holds trivially. -/
theorem above_root {hi : Option (ℕ × ℕ)} {i : Fin R.count} {x₀ : X}
    (h : Above T hi x₀ (R.root i x₀)) (x : X) : Above T hi x (R.root i x) :=
  (above_iff_of_sameRoots R.same).1
    (HexCoveringsTheory.above_root R.D ((above_iff_of_sameRoots R.same).2 h) x)

/-- Counts at a stack root are counts of stack positions. -/
theorem countOK_stack {g : ℕ} {i : Fin R.count} {x : X} {c : Count}
    (hc : CountOK c (T g x) (R.root i x)) (hz : c.zero = false) :
    c.total = (R.rootIndices g).card ∧ c.below = ((R.rootIndices g).filter (· < i)).card ∧
      c.below + (if c.isRoot then 1 else 0) = ((R.rootIndices g).filter (· ≤ i)).card :=
  CountOK.stack R.D ((R.same g x).countOK.2 hc) hz

/-- For a stack of `T`: if member `g` occupies at most as many stack positions strictly below `j`
as at or below `i`, then over any base point `x` at which `T g` is not the zero polynomial, it has
no real root `t` with `R.root i x < t < R.root j x`. -/
theorem not_root_between {g : ℕ} {i j : Fin R.count}
    (hcard : ((R.rootIndices g).filter (· < j)).card ≤ ((R.rootIndices g).filter (· ≤ i)).card)
    {x : X} {t : ℝ} (hg : T g x ≠ 0) (ht : (T g x).IsRoot t) (hlo : R.root i x < t)
    (hhi : t < R.root j x) : False :=
  HexCoveringsTheory.not_root_between R.D hcard ((R.same g x).ne_zero.2 hg)
    (((R.same g x).2 t).2 ht) hlo hhi

/-- For a stack of `T`: if member `g` occupies no stack position strictly below `j`, then over
any base point at which `T g` is not the zero polynomial, it has no real root below the `j`-th
root function. -/
theorem not_root_below {g : ℕ} {j : Fin R.count}
    (hcard : ((R.rootIndices g).filter (· < j)).card = 0) {x : X} {t : ℝ} (hg : T g x ≠ 0)
    (ht : (T g x).IsRoot t) (hhi : t < R.root j x) : False :=
  HexCoveringsTheory.not_root_below R.D hcard ((R.same g x).ne_zero.2 hg)
    (((R.same g x).2 t).2 ht) hhi

/-- For a stack of `T`: if every stack position occupied by member `g` is at or below `i`, then
over any base point at which `T g` is not the zero polynomial, it has no real root above the
`i`-th root function. -/
theorem not_root_above {g : ℕ} {i : Fin R.count}
    (hcard : (R.rootIndices g).card ≤ ((R.rootIndices g).filter (· ≤ i)).card) {x : X} {t : ℝ}
    (hg : T g x ≠ 0) (ht : (T g x).IsRoot t) (hlo : R.root i x < t) : False :=
  HexCoveringsTheory.not_root_above R.D hcard ((R.same g x).ne_zero.2 hg)
    (((R.same g x).2 t).2 ht) hlo

/-- A cell valid at one sample is a section or a sector of the stack, over the whole base. -/
theorem isStackCell {c : Cell ℕ} {x₀ : X} (hc : c.Valid T x₀) : IsStackCell R.D (c.set T) := by
  rw [← Cell.set_eq_of_sameRoots R.same]
  exact c.isStackCell R.D ((Cell.valid_iff_of_sameRoots R.same).2 hc)

include R in
/-- Over a connected base, a cell valid at one sample is connected. -/
theorem isConnected [ConnectedSpace X] {c : Cell ℕ} {x₀ : X} (hc : c.Valid T x₀) :
    IsConnected (c.set T) := by
  rw [← Cell.set_eq_of_sameRoots R.same]
  exact c.isConnected R.D ((Cell.valid_iff_of_sameRoots R.same).2 hc)

end RootStack

end HexCoveringsTheory
