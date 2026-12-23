/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Counts
public import HexCoveringsTheory.Fibre
public import HexCoveringsTheory.Stack

/-!
# The meaning of certificate cells and paths

A level of a refutation certificate stores a family `fam` of term lists in `j + 1` variables;
over a base point `y ∈ ℝʲ` its member `i` is the polynomial `famFibre fam i y` in the new
coordinate (zero beyond the list). A certificate cell `Cert.Cell` is read as a root-index cell of
this family (`Cert.Cell.toCell`, `HexCoveringsTheory.Cell.set`), and a path of cells as the set
of points whose prefixes lie in its cells (`InPath`).

A point of a certificate is a literal sample with root counts; `Sees cs y` states that its
counts `cs` are correct at the real point `y`. Under this hypothesis the Boolean cell checks
of `Hex.Coverings.Cert` are sound: `Cert.Cell.mem` places the point in the cell and `memPath`
places it in the path.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings

namespace HexCoveringsTheory

/-- Member `i` of a level family over the base point `y`; zero beyond the family. -/
noncomputable def famFibre (fam : List KPoly) (i : ℕ) (y : List ℝ) : ℝ[X] :=
  fibre (fam.getD i []) y

/-- A certificate cell as a root-index cell over list positions. -/
def _root_.Hex.Coverings.Cert.Cell.toCell : Cert.Cell → Cell ℕ
  | .root k a => .root k a
  | .sector lo hi => .sector lo hi

/-- The cells of a path contain the prefixes of `y`. -/
def InPath (path : Cert.Path) (y : List ℝ) : Prop :=
  ∀ j (h : j < path.length),
    (y.take j, y.getD j 0) ∈ path[j].cell.toCell.set (famFibre path[j].family)

/-- The counts `cs` of a certificate point are correct at the real point `y`: every fact, not
only the first of each member that `Cert.lookup` reads. -/
def Sees (cs : Cert.Counts) (y : List ℝ) : Prop :=
  ∀ j f c, (j, f, c) ∈ cs → 1 ≤ j ∧ j ≤ y.length ∧ (∀ u ∈ f, u.1.length = j) ∧
    CountOK c (fibre f (y.take (j - 1))) (y.getD (j - 1) 0)

section Sound

variable {cs : Cert.Counts} {y : List ℝ} {j : ℕ} {fam : List KPoly}

/-- Two correct root counts of one polynomial at one point agree (`Count.Agree`): they report
alike whether the polynomial is zero and, when it is not, the number of its distinct real roots,
the number strictly below the point, and whether the point is a root. -/
theorem CountOK.agree {c c' : Count} {q : ℝ[X]} {b : ℝ} (h : CountOK c q b)
    (h' : CountOK c' q b) : c.Agree c' := by
  have hz : c.zero = c'.zero := Bool.eq_iff_iff.2 (h.1.trans h'.1.symm)
  refine ⟨hz, fun hc ↦ ?_⟩
  have hq : q ≠ 0 := fun hq ↦ by simp [h.1.2 hq] at hc
  obtain ⟨ht, hb, hr⟩ := h.2 hq
  obtain ⟨ht', hb', hr'⟩ := h'.2 hq
  exact ⟨ht.trans ht'.symm, hb.trans hb'.symm, Bool.eq_iff_iff.2 (hr.trans hr'.symm)⟩

/-- Correct counts are coherent: two facts of one member at the point agree. -/
theorem Sees.coherent (hs : Sees cs y) : Cert.Coherent cs := fun j f c c' h h' ↦
  (hs j f c h).2.2.2.agree (hs j f c' h').2.2.2

/-- Under correct counts at `y`, the count that `Cert.countOf` reads for member `k` of a level in
`j` variables is correct for the fibre of that member over the first `j - 1` coordinates of `y`,
at coordinate `j`. -/
theorem Sees.countOf (hs : Sees cs y) {k : ℕ} {c : Count} (h : Cert.countOf cs j fam k = some c) :
    CountOK c (famFibre fam k (y.take (j - 1))) (y.getD (j - 1) 0) := by
  cases hf : fam[k]? with
  | none => simp [Cert.countOf, hf] at h
  | some f =>
    have hc : Cert.lookup cs j f = some c := by simpa [Cert.countOf, hf] using h
    have : fam.getD k [] = f := by simp [List.getD_eq_getElem?_getD, hf]
    rw [famFibre, this]
    exact (hs j f c (Cert.lookup_some hc)).2.2.2

/-- Under correct counts at `y`, a passed `Cert.aboveLo` check places coordinate `j` of `y`
strictly above the lower bound `lo` over the first `j - 1` coordinates; an absent bound holds
trivially. -/
theorem Sees.aboveLo (hs : Sees cs y) {lo : Option (ℕ × ℕ)} (h : Cert.aboveLo cs j fam lo = true) :
    Below (famFibre fam) lo (y.take (j - 1)) (y.getD (j - 1) 0) := by
  match lo with
  | none => trivial
  | some (k, a) =>
    simp only [Cert.aboveLo] at h
    split at h
    · exact aboveLo_count (hs.countOf ‹_›) h
    · contradiction

/-- Under correct counts at `y`, a passed `Cert.belowHi` check places coordinate `j` of `y`
strictly below the upper bound `hi` over the first `j - 1` coordinates; an absent bound holds
trivially. -/
theorem Sees.belowHi (hs : Sees cs y) {hi : Option (ℕ × ℕ)} (h : Cert.belowHi cs j fam hi = true) :
    Above (famFibre fam) hi (y.take (j - 1)) (y.getD (j - 1) 0) := by
  match hi with
  | none => trivial
  | some (k, a) =>
    simp only [Cert.belowHi] at h
    split at h
    · exact belowHi_count (hs.countOf ‹_›) h
    · contradiction

/-- Under correct counts at `y`, a passed `Cert.atLeastLo` check gives the `a`-th real root of
member `k` over the first `j - 1` coordinates at or below coordinate `j` of `y`. -/
theorem Sees.atLeastLo (hs : Sees cs y) {k a : ℕ}
    (h : Cert.atLeastLo cs j fam (some (k, a)) = true) :
    ∃ s, IsIndexedRoot (famFibre fam k (y.take (j - 1))) a s ∧ s ≤ y.getD (j - 1) 0 := by
  simp only [Cert.atLeastLo] at h
  split at h
  · exact atLeastLo_count (hs.countOf ‹_›) h
  · contradiction

/-- Under correct counts at `y`, a passed `Cert.atMostHi` check gives the `a`-th real root of
member `k` over the first `j - 1` coordinates at or above coordinate `j` of `y`. -/
theorem Sees.atMostHi (hs : Sees cs y) {k a : ℕ}
    (h : Cert.atMostHi cs j fam (some (k, a)) = true) :
    ∃ s, IsIndexedRoot (famFibre fam k (y.take (j - 1))) a s ∧ y.getD (j - 1) 0 ≤ s := by
  simp only [Cert.atMostHi] at h
  split at h
  · exact atMostHi_count (hs.countOf ‹_›) h
  · contradiction

/-- Under correct counts at `y`, a passed `Cert.isRootOf` check makes coordinate `j` of `y` the
`a`-th real root of member `k` over the first `j - 1` coordinates. -/
theorem Sees.isRootOf (hs : Sees cs y) {k a : ℕ} (h : Cert.isRootOf cs j fam k a = true) :
    IsIndexedRoot (famFibre fam k (y.take (j - 1))) a (y.getD (j - 1) 0) := by
  simp only [Cert.isRootOf] at h
  split at h
  · exact isIndexedRoot_of_count (hs.countOf ‹_›) h
  · contradiction

/-- Under correct counts at `y`, a passed `Cert.Cell.mem` check places coordinate `j` of `y`, read
as `0` when absent, in the cell over the first `j - 1` coordinates. -/
theorem Sees.mem (hs : Sees cs y) {cell : Cert.Cell} (h : cell.mem cs j fam = true) :
    (y.take (j - 1), y.getD (j - 1) 0) ∈ cell.toCell.set (famFibre fam) := by
  cases cell with
  | root k a => exact hs.isRootOf h
  | sector lo hi =>
    simp only [Cert.Cell.mem, Bool.and_eq_true] at h
    exact ⟨hs.aboveLo h.1, hs.belowHi h.2⟩

/-- Under correct counts at `y`, a passed `Cert.memPath` check places `y` in the path: at every
level, the next coordinate of `y`, read as `0` when absent, lies in the level's cell over the
preceding coordinates. -/
theorem Sees.memPath (hs : Sees cs y) {path : Cert.Path} (h : Cert.memPath cs path = true) :
    InPath path y := by
  intro j hj
  simp only [Cert.memPath, List.all_eq_true] at h
  have hmem : (path[j], j + 1) ∈ path.zipIdx 1 := by
    rw [List.mem_iff_getElem?]
    exact ⟨j, by simp [List.getElem?_eq_getElem hj, Nat.add_comm]⟩
  simpa using hs.mem (h _ hmem)

end Sound

section Path

/-- Membership in a path reads only the first `path.length` coordinates. -/
theorem InPath.take {path : Cert.Path} {y : List ℝ} {m : ℕ} (hm : path.length ≤ m) :
    InPath path (y.take m) ↔ InPath path y := by
  unfold InPath
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
  rw [List.take_take, min_eq_left (by omega), List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]

/-- A point `y` lies in `path ++ [l]` exactly when it lies in `path` and its next coordinate
`y.getD path.length 0`, read as `0` when absent, lies in the cell of `l` over the prefix of
length `path.length`. -/
theorem inPath_append {path : Cert.Path} {l : Cert.Level} {y : List ℝ} :
    InPath (path ++ [l]) y ↔ InPath path y ∧
      (y.take path.length, y.getD path.length 0) ∈ l.cell.toCell.set (famFibre l.family) := by
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have := h j (by simp; omega)
      simpa [List.getElem_append_left hj] using this
    · simpa using h path.length (by simp)
  · rintro ⟨h, hl⟩ j hj
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j path.length with hj' | hj'
    · simpa [List.getElem_append_left hj'] using h j hj'
    · obtain rfl : j = path.length := by omega
      simpa using hl

/-- The points of `ℝᵏ` in the cells of a path. -/
def pathSet (path : Cert.Path) (k : ℕ) : Set (Fin k → ℝ) :=
  {x | InPath path (List.ofFn x)}

/-- When `y` has at least `k` entries, the point of `ℝᵏ` with coordinates `y.getD i 0` has
coordinate list `y.take k`. -/
theorem ofFn_getD {y : List ℝ} {k : ℕ} (hk : k ≤ y.length) :
    List.ofFn (fun i : Fin k ↦ y.getD i 0) = y.take k := by
  apply List.ext_getElem (by simp; omega)
  intro i h₁ h₂
  simp only [List.length_ofFn] at h₁
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < y.length by omega)]

/-- Appending a coordinate with `Fin.snoc` appends it to the coordinate list. -/
theorem ofFn_snoc {k : ℕ} (x : Fin k → ℝ) (t : ℝ) :
    List.ofFn (Fin.snoc x t : Fin (k + 1) → ℝ) = List.ofFn x ++ [t] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- The prefix of length `k` of the coordinate list of `ρ : ℝⁿ` is the coordinate list of its
projection to the first `k` coordinates. -/
theorem ofFn_take {n : ℕ} (ρ : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    (List.ofFn ρ).take k = List.ofFn fun i : Fin k ↦ ρ (Fin.castLE hk i) := by
  apply List.ext_getElem (by simp; omega)
  intro i h₁ h₂
  simp

end Path

end HexCoveringsTheory
