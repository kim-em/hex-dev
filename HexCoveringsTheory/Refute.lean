/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Children
public import HexCoveringsTheory.Conflict
public import HexCoveringsTheory.RootCount

/-!
# Points and children of a refutation certificate

* `Point.counts_sound`: the counts of a checked certificate point are correct at its real point.
* `checkSector_valid`: a checked child cell is valid for its subfamily at the child's point.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings TauCeti Set

namespace HexCoveringsTheory

/-- If `fact.check s j f` accepts, the sample `s` has a coordinate at index `j - 1`, the
coordinate the fact counts roots relative to. -/
private theorem Fact.check_coord {s : LiteralSample} {j : ℕ} {f : KPoly} {fact : Fact} {c : Count}
    (h : fact.check s j f = some c) : j - 1 < s.coords.length := by
  cases hcj : s.coords[j - 1]? with
  | none => simp [Fact.check, hcj] at h
  | some _ => exact (List.getElem?_eq_some_iff.1 hcj).1

/-- If `l.mapM g = some l'`, every `b ∈ l'` comes from some `a ∈ l` with `g a = some b`. -/
theorem mem_of_mapM {α β : Type*} {g : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM g = some l' → ∀ b ∈ l', ∃ a ∈ l, g a = some b
  | [], l', h => by simp at h; subst h; simp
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
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, List.mem_cons_self .., hb₀⟩
    · obtain ⟨a', ha', h'⟩ := mem_of_mapM hl₀ b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

/-- The counts of a checked point are correct at its real point. -/
theorem Point.counts_sound {p : Cert.Point} {cs : Cert.Counts} (h : p.counts = some cs) :
    ∃ I θ, p.sample.interval? = some I ∧ rootsOf p.sample I = {θ} ∧
      (∀ c ∈ p.sample.coords, 0 < c.2) ∧ Sees cs (samplePoint p.sample.coords θ) := by
  unfold Cert.Point.counts at h
  split at h
  · rename_i hcheck
    obtain ⟨hcs, I, hI, θ, hθ⟩ := LiteralSample.check_sound hcheck
    refine ⟨I, θ, hI, hθ, hcs, fun j f c hc ↦ ?_⟩
    obtain ⟨⟨j', f', fa⟩, -, hfa⟩ := mem_of_mapM h _ hc
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfa
    obtain ⟨c', hc', h1, h2, h3⟩ := hfa
    subst j' f' c'
    obtain ⟨hj, harity⟩ := Fact.check_arity hc'
    have hlt := Fact.check_coord hc'
    set y := samplePoint p.sample.coords θ
    have hylen : y.length = p.sample.coords.length := by simp [y, samplePoint]
    have htake : (y.take (j - 1)).length = j - 1 := by simp; omega
    obtain ⟨b, hb, hcount⟩ := Fact.check_sound hI hθ hcs hc' (fibre f (y.take (j - 1)))
      (eval_fibre fun u hu ↦ by rw [htake, harity u hu]; omega)
    have hbd : y.getD (j - 1) 0 = b := by rw [List.getD_eq_getElem?_getD, show y[j - 1]? = some b from hb]; rfl
    refine ⟨hj, by omega, harity, ?_⟩
    rw [hbd]
    exact hcount
  · contradiction

/-- The counts of a checked point are coherent: two facts of one member agree. -/
theorem Point.counts_coherent {p : Cert.Point} {cs : Cert.Counts} (h : p.counts = some cs) :
    Cert.Coherent cs := by
  obtain ⟨_, _, -, -, -, hs⟩ := Point.counts_sound h
  exact Sees.coherent hs

/-- A subfamily of a level over the base `S`, padded by zeros. -/
noncomputable abbrev subBase {k : ℕ} (fam : List KPoly) (members : List ℕ) (S : Set (Fin k → ℝ)) :
    ℕ → S → ℝ[X] :=
  fun g x ↦ if g ∈ members then onBase fam S g x else 0

section Sector

variable {path : Cert.Path} {k : ℕ} {fam : List KPoly} {members : List ℕ}
  {S : Set (Fin k → ℝ)}

/-- When the polynomial of the lower boundary is a subfamily member, lying above the lower boundary
means the same for the padded subfamily as for the whole level. -/
theorem below_subBase {lo : Option (ℕ × ℕ)} (h : ∀ β, lo = some β → β.1 ∈ members) {x : S}
    {t : ℝ} : Below (subBase fam members S) lo x t ↔ Below (onBase fam S) lo x t := by
  rcases lo with _ | ⟨g, a⟩
  · rfl
  · simp only [Below, subBase, h _ rfl, ite_true]

/-- When the polynomial of the upper boundary is a subfamily member, lying below the upper boundary
means the same for the padded subfamily as for the whole level. -/
theorem above_subBase {hi : Option (ℕ × ℕ)} (h : ∀ β, hi = some β → β.1 ∈ members) {x : S}
    {t : ℝ} : Above (subBase fam members S) hi x t ↔ Above (onBase fam S) hi x t := by
  rcases hi with _ | ⟨g, a⟩
  · rfl
  · simp only [Above, subBase, h _ rfl, ite_true]

/-- **Sector validity.** A checked child cell is valid for its subfamily at the child's point:
the counts at the bounding chain points, read as stack positions over the whole base, leave no
root of a nonzero member strictly inside the sector. -/
theorem checkSector_valid (D : RootStack (onBase fam (pathSet path k)))
    {pts : List (Cert.Boundary × Cert.Counts)} (hpts : ∀ p ∈ pts, ∃ i, IdxOK D p i)
    {cs : Cert.Counts} {y : List ℝ} (hs : Sees cs y) (hlen : y.length = k + 1)
    (hx : bx k y ∈ pathSet path k) {cell : Cert.Cell}
    (hbounds : ∀ g ∈ cell.bounds, g ∈ members) (hcm : cell.mem cs (k + 1) fam = true)
    (h : Cert.checkSector cs (k + 1) fam pts members cell = true) :
    cell.toCell.Valid (subBase fam members _) ⟨bx k y, hx⟩ := by
  have hcm' : (⟨bx k y, hx⟩, y.getD k 0) ∈ cell.toCell.set (onBase fam (pathSet path k)) := by
    rw [mem_set_onBase, ofFn_bx (by omega)]
    simpa using hs.mem hcm
  cases cell with
  | root m a =>
    have hm : m ∈ members := hbounds m (by simp [Cert.Cell.bounds])
    refine ⟨y.getD k 0, ?_⟩
    simp only [subBase, hm, ite_true]
    exact hcm'
  | sector lo hi =>
    have hlo : ∀ β, lo = some β → β.1 ∈ members := fun β h ↦
      hbounds _ (by simp [Cert.Cell.bounds, h])
    have hhi : ∀ β, hi = some β → β.1 ∈ members := fun β h ↦
      hbounds _ (by simp [Cert.Cell.bounds, h])
    refine ⟨⟨_, (below_subBase hlo).2 hcm'.1, (above_subBase hhi).2 hcm'.2⟩,
      fun g t hg ht hbt ↦ ?_⟩
    rw [below_subBase hlo, above_subBase hhi] at hbt
    obtain ⟨hb, ha⟩ := hbt
    have hgm : g ∈ members := by
      by_contra hn
      simp [subBase, hn] at hg
    simp only [subBase, hgm, ite_true] at hg ht
    have hglt : g < fam.length := by
      by_contra hn
      apply hg
      simp [onBase, famFibre, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hn)]
    have hf : fam[g]? = some fam[g] := List.getElem?_eq_getElem hglt
    simp only [Cert.checkSector, List.all_eq_true] at h
    have hg' := h g hgm
    simp only [hf] at hg'
    have hnz := D.ne_zero_of_ne_zero hg
    have hzero {x : pathSet path k} {c : Count} {b : ℝ} (hc : CountOK c (onBase fam _ g x) b) :
        c.zero = false := by
      cases hcz : c.zero
      · rfl
      · exact absurd (hc.1.1 hcz) (hnz x)
    have hfg : famFibre fam g (y.take k) = fibre fam[g] (y.take k) := by
      simp [famFibre, List.getD_eq_getElem?_getD, hf]
    rcases lo with _ | β <;> rcases hi with _ | γ
    · cases hl : Cert.lookup cs (k + 1) fam[g] with
      | none => simp [hl] at hg'
      | some c =>
        simp only [hl] at hg'
        simp at hg'
        have hc := (hs (k + 1) _ c (Cert.lookup_some hl)).2.2.2
        simp only [Nat.add_sub_cancel] at hc
        rw [← hfg, famFibre_take (by omega) hx] at hc
        rcases hg' with hz | htot
        · simp [hzero hc] at hz
        · have := (hc.2 hg).1
          rw [htot, eq_comm, Finset.card_eq_zero] at this
          have hmem : t ∈ (onBase fam _ g ⟨bx k y, hx⟩).roots.toFinset := by
            simpa [mem_roots hg] using ht
          simp [this] at hmem
    · cases hbp : Cert.boundPoint pts γ with
      | none => simp [hbp] at hg'
      | some cs' =>
      cases hl : Cert.lookup cs' (k + 1) fam[g] with
      | none => simp [hbp, hl] at hg'
      | some c =>
        simp [hbp, hl] at hg'
        obtain ⟨i, -, hai, x', hc⟩ := boundPoint_sound D hpts hbp hf hl
        obtain ⟨-, hbelow, -⟩ := D.countOK_stack hc (hzero hc)
        rcases hg' with hz | hz
        · simp [hzero hc] at hz
        · exact D.not_root_below (hbelow ▸ hz) hg ht ((hai _ _).1 ha)
    · cases hbp : Cert.boundPoint pts β with
      | none => simp [hbp] at hg'
      | some cs' =>
      cases hl : Cert.lookup cs' (k + 1) fam[g] with
      | none => simp [hbp, hl] at hg'
      | some c =>
        simp [hbp, hl] at hg'
        obtain ⟨i, hbi, -, x', hc⟩ := boundPoint_sound D hpts hbp hf hl
        obtain ⟨htotal, -, hle⟩ := D.countOK_stack hc (hzero hc)
        rcases hg' with hz | hz
        · simp [hzero hc] at hz
        · exact D.not_root_above (by rw [← htotal, hz, hle]) hg ht ((hbi _ _).1 hb)
    · cases hbp : Cert.boundPoint pts β with
      | none => simp [hbp] at hg'
      | some cs' =>
      cases hl : Cert.lookup cs' (k + 1) fam[g] with
      | none => simp [hbp, hl] at hg'
      | some c =>
      cases hbp' : Cert.boundPoint pts γ with
      | none => simp [hbp, hl, hbp'] at hg'
      | some cs'' =>
      cases hl' : Cert.lookup cs'' (k + 1) fam[g] with
      | none => simp [hbp, hl, hbp', hl'] at hg'
      | some c' =>
        simp [hbp, hl, hbp', hl'] at hg'
        obtain ⟨i, hbi, -, x', hc⟩ := boundPoint_sound D hpts hbp hf hl
        obtain ⟨i', -, hai, x'', hc'⟩ := boundPoint_sound D hpts hbp' hf hl'
        obtain ⟨-, -, hle⟩ := D.countOK_stack hc (hzero hc)
        obtain ⟨-, hbelow, -⟩ := D.countOK_stack hc' (hzero hc')
        rcases hg' with (hz | hz) | hz
        · simp [hzero hc] at hz
        · simp [hzero hc'] at hz
        · exact D.not_root_between (by rw [← hbelow, hz, hle]) hg ht ((hbi _ _).1 hb)
            ((hai _ _).1 ha)

end Sector

end HexCoveringsTheory
