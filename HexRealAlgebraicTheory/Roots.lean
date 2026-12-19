/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealAlgebraicTheory.Polynomial

public section

/-! Filtering and sorting preserve the complete real root set. -/

namespace Hex.RealRootSet

/-- Semantic membership, including the universal root set of zero. -/
@[expose] def Contains (roots : RealRootSet) (r : ℝ) : Prop :=
  match roots with
  | .all => True
  | .finite entries => ∃ entry ∈ entries.toList, entry.root.toReal = r

/-- Executable membership agrees with real-value membership. -/
theorem contains_iff (roots : RealRootSet) (a : RealAlgebraicNumber) :
    roots.contains a = true ↔ roots.Contains a.toReal := by
  cases roots with
  | all => simp [contains, Contains]
  | finite entries =>
    simp only [contains, Contains, ← Array.any_toList, List.any_eq_true, RealAlgebraicNumber.beq_iff,
      Array.mem_toList_iff, RealAlgebraicNumber.toReal_injective.eq_iff]

end Hex.RealRootSet

namespace Hex.RealAlgebraicPoly

/-- Retaining a root preserves its exact value and multiplicity. -/
theorem realRoot?_sound (r : RootCount) (s : RealRootCount) (h : realRoot? r = some s) :
    s.root.toAlgebraic = r.root.exact ∧ s.multiplicity = r.multiplicity := by
  rw [realRoot?_eq, RealAlgebraicNumber.ofRoot?_eq, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨((RealAlgebraicNumber.ofAlgebraic?_eq_some _ _).mp ha).symm, rfl⟩

/-- Every real-valued lazy root passes exactification and the reality filter. -/
theorem realRoot?_complete (r : RootCount) (x : ℝ) (h : r.root.toComplex = (x : ℂ)) :
    ∃ s, realRoot? r = some s ∧ s.root.toReal = x := by
  have hr : r.root.exact.isReal = true := by
    rw [AlgebraicNumber.isReal_iff, AlgebraicRoot.exact_toComplex, h]
    rfl
  let a := RealAlgebraicNumber.ofAlgebraic r.root.exact hr
  refine ⟨⟨a, r.multiplicity, r.multiplicity_pos⟩, ?_, ?_⟩
  · rw [realRoot?_eq, RealAlgebraicNumber.ofRoot?_eq,
      (RealAlgebraicNumber.ofAlgebraic?_eq_some _ a).mpr
        (RealAlgebraicNumber.toAlgebraic_ofAlgebraic _ _).symm]
    rfl
  · show (RealAlgebraicNumber.ofAlgebraic r.root.exact hr).toReal = x
    apply Complex.ofReal_injective
    rw [RealAlgebraicNumber.ofReal_toReal, RealAlgebraicNumber.toAlgebraic_ofAlgebraic,
      AlgebraicRoot.exact_toComplex, h]

/-- Filtering and sorting retain exactly the real members of a complex root set. -/
theorem contains_realRoots (roots : RootSet) (x : ℝ) :
    (realRoots roots).Contains x ↔ roots.Contains (x : ℂ) := by
  cases roots with
  | all => simp [realRoots, RealRootSet.Contains, RootSet.Contains]
  | finite entries =>
    simp only [realRoots, RealRootSet.Contains, RootSet.Contains,
      List.mem_mergeSort, Array.toList_filterMap, List.mem_filterMap]
    constructor
    · rintro ⟨s, ⟨r, hr, hs⟩, hx⟩
      refine ⟨r, hr, ?_⟩
      rw [← AlgebraicRoot.exact_toComplex, ← (realRoot?_sound r s hs).1,
        ← RealAlgebraicNumber.ofReal_toReal, hx]
    · rintro ⟨r, hr, hx⟩
      obtain ⟨s, hs, hsr⟩ := realRoot?_complete r x hx
      exact ⟨s, ⟨r, hr, hs⟩, hsr⟩

/-- Real polynomial roots are complete for every real value. -/
theorem contains_roots_iff (f : RealAlgebraicPoly) (x : ℝ) :
    f.roots.Contains x ↔ f.toPolynomial.eval x = 0 := by
  rw [roots, contains_realRoots, AlgebraicPoly.contains_roots_iff, ← ofReal_eval]
  exact Complex.ofReal_eq_zero

/-- Universal real roots occur exactly for the zero polynomial. -/
theorem roots_all_iff (f : RealAlgebraicPoly) :
    f.roots = .all ↔ f.toPolynomial = 0 := by
  rw [toPolynomial_eq_zero, ← AlgebraicPoly.roots_all_iff]
  unfold roots
  cases f.toAlgebraic.roots <;> simp [realRoots]

/-- An array with a nonzero entry gives a polynomial with finitely many real roots. -/
theorem ofArray_roots_finite (cs : Array RealAlgebraicNumber) (h : cs.all (· == 0) = false) :
    ((ofArray cs).roots.finite?).isSome = true := by
  obtain ⟨i, hi, hne⟩ : ∃ (i : Nat) (hi : i < cs.size), ¬ (cs[i] == 0) = true := by
    simpa [Array.all_eq_false] using h
  have hc : cs[i] ≠ 0 := fun e => hne ((RealAlgebraicNumber.beq_iff _ _).mpr e)
  have hp : (ofArray cs).toPolynomial ≠ 0 := by
    intro h0
    have hcoeff := coeff_ofArray cs i
    rw [h0, Polynomial.coeff_zero, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
      Option.getD_some] at hcoeff
    exact hc (RealAlgebraicNumber.toReal_injective (by simpa using hcoeff.symm))
  cases hr : (ofArray cs).roots with
  | all => exact absurd ((roots_all_iff _).mp hr) hp
  | finite rs => rfl

/-- The real comparison sort puts all retained roots in nondecreasing order. -/
theorem realRoots_sorted (roots : RootSet) :
    (realRoots roots).toArray.toList.Pairwise (fun a b => a.root ≤ b.root) := by
  cases roots with
  | all => simp [realRoots, RealRootSet.toArray, RealRootSet.finite?]
  | finite entries =>
    simp only [realRoots, RealRootSet.toArray, RealRootSet.finite?, Option.getD_some,
      List.toList_toArray]
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun a b : RealRootCount => decide (a.root ≤ b.root))
        (fun a b c hab hbc => by simpa using le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
        (fun a b => by simpa using le_total a.root b.root) _)

/-- Distinct complex roots remain distinct after retaining their real values and sorting. -/
theorem realRoots_noDuplicates (roots : RootSet) (h : roots.NoDuplicates) :
    (realRoots roots).toArray.toList.Pairwise (fun a b => a.root ≠ b.root) := by
  cases roots with
  | all => simp [realRoots, RealRootSet.toArray, RealRootSet.finite?]
  | finite entries =>
    simp only [realRoots, RealRootSet.toArray, RealRootSet.finite?, Option.getD_some,
      List.toList_toArray, Array.toList_filterMap]
    apply List.Pairwise.perm _ (List.mergeSort_perm _ _).symm (fun h => h.symm)
    apply List.pairwise_filterMap.mpr
    apply h.imp
    intro a b hab s hs t ht hst
    apply hab
    rw [← AlgebraicRoot.exact_toComplex a.root, ← AlgebraicRoot.exact_toComplex b.root,
      ← (realRoot?_sound a s hs).1, ← (realRoot?_sound b t ht).1, hst]

/-- The finite real-root view has distinct roots in strictly increasing order. -/
theorem roots_sorted (f : RealAlgebraicPoly) :
    f.roots.toArray.toList.Pairwise (fun a b => a.root < b.root) := by
  exact ((realRoots_sorted f.toAlgebraic.roots).and
    (realRoots_noDuplicates f.toAlgebraic.roots (AlgebraicPoly.roots_noDuplicates _))).imp
      (fun h => lt_of_le_of_ne h.1 h.2)

/-- In a list with pairwise distinct complex values, looking up an entry's
value finds that entry's multiplicity. Distinctness is what makes the first
match the entry itself. -/
private theorem findMultiplicity_mem (entries : List RootCount)
    (hn : entries.Pairwise (fun a b => a.root.toComplex ≠ b.root.toComplex))
    (r : RootCount) (hr : r ∈ entries) :
    ((entries.find? fun s => s.root.toComplex = r.root.toComplex).map
      RootCount.multiplicity).getD 0 = r.multiplicity := by
  classical
  induction entries with
  | nil => simp at hr
  | cons s entries ih =>
    obtain ⟨hne, htail⟩ := List.pairwise_cons.mp hn
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [List.find?]
    · simpa [List.find?, hne r hr] using ih htail hr

/-- Each stored multiplicity is the real polynomial's root multiplicity. -/
theorem roots_multiplicity (f : RealAlgebraicPoly) (s : RealRootCount)
    (hs : s ∈ f.roots.toArray) :
    s.multiplicity = f.toPolynomial.rootMultiplicity s.root.toReal := by
  cases hroots : f.toAlgebraic.roots with
  | all => simp [roots, hroots, realRoots, RealRootSet.toArray, RealRootSet.finite?] at hs
  | finite entries =>
    simp only [roots, hroots, realRoots, RealRootSet.toArray, RealRootSet.finite?,
      Option.getD_some, List.mem_toArray, List.mem_mergeSort, Array.toList_filterMap,
      List.mem_filterMap] at hs
    obtain ⟨r, hr, hrs⟩ := hs
    obtain ⟨hv, hm⟩ := realRoot?_sound r s hrs
    have hn := AlgebraicPoly.roots_noDuplicates f.toAlgebraic
    rw [hroots, RootSet.NoDuplicates] at hn
    have hlookup : (RootSet.finite entries).multiplicityOf r.root.toComplex = r.multiplicity := by
      unfold RootSet.multiplicityOf
      exact findMultiplicity_mem entries.toList hn r hr
    have hmult := AlgebraicPoly.multiplicity_roots f.toAlgebraic r.root.toComplex
    rw [hroots, hlookup] at hmult
    rw [hm, hmult, ← RealAlgebraicPoly.map_toPolynomial,
      ← AlgebraicRoot.exact_toComplex, ← hv, ← RealAlgebraicNumber.ofReal_toReal]
    exact (Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective s.root.toReal).symm

/-- Every root count carries a positive multiplicity, by the structure invariant. -/
theorem roots_positive (s : RealRootCount) : 0 < s.multiplicity := s.multiplicity_pos

/-- The complete root-driver contract: the zero polynomial has universal roots;
every real zero is represented; executable membership agrees with evaluation;
finite roots are strictly ordered and carry their positive exact multiplicities. -/
theorem roots_spec (f : RealAlgebraicPoly) :
    (f.roots = .all ↔ f.toPolynomial = 0) ∧
    (∀ x : ℝ, f.roots.Contains x ↔ f.toPolynomial.eval x = 0) ∧
    (∀ a : RealAlgebraicNumber, f.roots.contains a = true ↔
      f.toPolynomial.eval a.toReal = 0) ∧
    f.roots.toArray.toList.Pairwise (fun a b => a.root < b.root) ∧
    (∀ s ∈ f.roots.toArray,
      s.multiplicity = f.toPolynomial.rootMultiplicity s.root.toReal ∧
        0 < s.multiplicity) := by
  refine ⟨roots_all_iff f, contains_roots_iff f, ?_, roots_sorted f, ?_⟩
  · intro a
    exact (RealRootSet.contains_iff f.roots a).trans (contains_roots_iff f a.toReal)
  · intro s hs
    exact ⟨roots_multiplicity f s hs, roots_positive s⟩

end Hex.RealAlgebraicPoly
