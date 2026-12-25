/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.SampleSigns
public import HexRealClosureTheory.LocalSample
public import HexRealClosureTheory.LocalSigns
public import HexRealRootsTheory.RealClosed

public section

/-! Correctness of native infinitesimal sector signs over an ordinary real model.

`Root.rightSign` and `Root.leftSign` compute the `LocalSign.right` and
`LocalSign.left` signs of the interpreted polynomial at the selected real root.
Consequently `Region.localSigns` agrees with the ordinary sample signs of every
cell of a complete family, and therefore with the signs at every point of that
cell in the model.

The theorems hold for a model in any ordered real closed field, including
models of parents whose base contains infinitesimals. -/

namespace Hex.RealClosure.Tower
open Polynomial
variable {registry : BaseContext.Registry} {parent : Context registry} {K : Type u}
variable [Field K] [LinearOrder K] [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K]

omit [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem eq_zero_of_sign {a : K} (h : (SignType.sign a : Int) = 0) : a = 0 := by
  rcases lt_trichotomy a 0 with h' | h' | h'
  · rw [sign_neg h'] at h; simp at h
  · exact h'
  · rw [sign_pos h'] at h; simp at h

omit [DecidableEq K] [IsRealClosed K] in
private theorem top_ne (P : K[X]) (r : K) (h : P ≠ 0) :
    (derivative^[P.natDegree] P).eval r ≠ 0 := by
  have degree : (derivative^[P.natDegree] P).natDegree = 0 := by
    have := natDegree_iterate_derivative P P.natDegree
    omega
  rw [eq_C_of_natDegree_eq_zero degree, eval_C, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]
  exact mul_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne') (leadingCoeff_ne_zero.mpr h)

omit [IsStrictOrderedRing K] [IsRealClosed K] in
/-- If the interpretation of `p` in `original` is nonzero, its degree is less than `p.size`, the
stored coefficient count. -/
private theorem natDegree_lt_size (original : Model parent K) (p : parent.Poly)
    (h : HexPolyTheory.Interpret.interpret original.value original.zero_iff p ≠ 0) :
    (HexPolyTheory.Interpret.interpret original.value original.zero_iff p).natDegree < p.size := by
  apply Nat.lt_of_not_le
  intro large
  apply leadingCoeff_ne_zero.mpr h
  rw [leadingCoeff, HexPolyTheory.Interpret.coeff_interpret,
    DensePoly.coeff_eq_zero_of_size_le p large]
  exact (original.zero_iff 0).mpr rfl

/-- Loop invariant of `root.scan fuel k q`, with `P` the interpretation of `p`: if `q` interprets
as the `k`-th derivative of `P`, the derivatives of `P` below order `k` vanish at the root, and
`P ≠ 0` implies `P.natDegree < k + fuel`, then all derivatives below the returned order `j` vanish
at the root, and either `P = 0` and the returned sign is `0`, or the `j`-th derivative is nonzero
at the root and the returned sign is its sign. -/
private theorem scan_spec (root : Root parent) (original : Model parent K) (p : parent.Poly) :
    ∀ fuel k (q : parent.Poly),
      HexPolyTheory.Interpret.interpret original.value original.zero_iff q =
        derivative^[k] (HexPolyTheory.Interpret.interpret original.value original.zero_iff p) →
      (∀ j < k, (derivative^[j] (HexPolyTheory.Interpret.interpret original.value
        original.zero_iff p)).eval (root.denote original) = 0) →
      (HexPolyTheory.Interpret.interpret original.value original.zero_iff p ≠ 0 →
        (HexPolyTheory.Interpret.interpret original.value original.zero_iff p).natDegree <
          k + fuel) →
      (∀ j < (root.scan fuel k q).1, (derivative^[j] (HexPolyTheory.Interpret.interpret
        original.value original.zero_iff p)).eval (root.denote original) = 0) ∧
      ((HexPolyTheory.Interpret.interpret original.value original.zero_iff p = 0 ∧
          (root.scan fuel k q).2 = 0) ∨
        ((derivative^[(root.scan fuel k q).1] (HexPolyTheory.Interpret.interpret original.value
            original.zero_iff p)).eval (root.denote original) ≠ 0 ∧
          (root.scan fuel k q).2 = (SignType.sign ((derivative^[(root.scan fuel k q).1]
            (HexPolyTheory.Interpret.interpret original.value original.zero_iff p)).eval
              (root.denote original)) : Int))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k q _ lower bound
    refine ⟨lower, Or.inl ⟨?_, rfl⟩⟩
    by_contra nonzero
    exact top_ne _ _ nonzero (lower _ (by simpa using bound nonzero))
  | succ fuel ih =>
    intro k q invariant lower bound
    have sign := root.signAt_value original q
    rw [invariant] at sign
    by_cases zero : root.signAt q = 0
    · have vanish : (derivative^[k] (HexPolyTheory.Interpret.interpret original.value
          original.zero_iff p)).eval (root.denote original) = 0 := by
        rw [zero] at sign
        exact eq_zero_of_sign sign.symm
      simp only [Root.scan, zero, ite_true]
      apply ih (k + 1) q.derivative
      · rw [HexPolyTheory.Interpret.interpret_derivative original.value original.zero_iff
          original.nat original.mul, invariant,
          Function.iterate_succ_apply']
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact lower j hj
        · exact vanish
      · intro nonzero
        have := bound nonzero
        omega
    · simp only [Root.scan, zero, ite_false]
      refine ⟨lower, Or.inr ⟨?_, sign⟩⟩
      intro vanish
      rw [vanish] at sign
      exact zero (by simpa using sign)

/-- `root.lowest p` returns an order `j` such that all derivatives of the interpreted `p` below
order `j` vanish at the root, together with a sign: either the interpreted `p` is zero and the sign
is `0`, or the `j`-th derivative is nonzero at the root and the sign is its sign. -/
private theorem lowest_spec (root : Root parent) (original : Model parent K) (p : parent.Poly) :
    let P := HexPolyTheory.Interpret.interpret original.value original.zero_iff p
    let r := root.denote original
    (∀ j < (root.lowest p).1, (derivative^[j] P).eval r = 0) ∧
      ((P = 0 ∧ (root.lowest p).2 = 0) ∨
        ((derivative^[(root.lowest p).1] P).eval r ≠ 0 ∧
          (root.lowest p).2 = (SignType.sign ((derivative^[(root.lowest p).1] P).eval r) : Int))) :=
  scan_spec root original p p.size 0 p rfl (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun nonzero => by simpa using natDegree_lt_size original p nonzero)

/-- The native `r+ε` sign is the Taylor sign in the model at the selected root. -/
theorem Root.rightSign_eq (root : Root parent) (original : Model parent K) (p : parent.Poly) :
    root.rightSign p = LocalSign.right
      (HexPolyTheory.Interpret.interpret original.value original.zero_iff p) (root.denote original) := by
  obtain ⟨lower, zero | nonzero⟩ := lowest_spec root original p
  · rw [Root.rightSign, zero.2, zero.1]
    simp [LocalSign.right]
  · rw [Root.rightSign, nonzero.2, LocalSign.right_eq_of_derivative _ _ _ lower nonzero.1]

/-- The native `r-ε` sign is the Taylor sign in the model with its parity factor. -/
theorem Root.leftSign_eq (root : Root parent) (original : Model parent K) (p : parent.Poly) :
    root.leftSign p = LocalSign.left
      (HexPolyTheory.Interpret.interpret original.value original.zero_iff p) (root.denote original) := by
  obtain ⟨lower, zero | nonzero⟩ := lowest_spec root original p
  · rw [Root.leftSign, zero.1]
    simp [zero.2, LocalSign.left, LocalSign.right]
  · rw [Root.leftSign, LocalSign.left_eq_of_derivative _ _ _ lower nonzero.1, ← nonzero.2]
    rcases Nat.even_or_odd (root.lowest p).1 with even | odd
    · simp only [Nat.even_iff.mp even, ite_true, even.neg_one_pow, one_mul]
    · simp only [Nat.odd_iff.mp odd, Nat.one_ne_zero, ite_false, odd.neg_one_pow, neg_one_mul]

namespace Sample

omit [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem map_signs (polynomials : List parent.Poly) (f : parent.Poly → Int)
    (s : K[X] → Int) (interp : parent.Poly → K[X]) (x : K)
    (signs : ∀ q ∈ polynomials.map interp, (SignType.sign (q.eval x) : Int) = s q)
    (same : ∀ p, f p = s (interp p)) :
    polynomials.map (fun p => (SignType.sign ((interp p).eval x) : Int)) = polynomials.map f := by
  apply List.map_congr_left
  intro p member
  rw [same, signs _ (List.mem_map.mpr ⟨p, member, rfl⟩)]

/-- In every cell of a complete family, the infinitesimal sample signs equal
the ordinary sample signs. -/
theorem Family.localSigns_eq {polynomials : List parent.Poly} (family : Family parent polynomials)
    (original : Model parent K) (region : Region parent) (present : region ∈ family.cells) :
    region.localSigns polynomials = region.sample.signs polynomials := by
  have constant := (family.cell_signs original region present).2
  let interp := fun p : parent.Poly =>
    HexPolyTheory.Interpret.interpret original.value original.zero_iff p
  have sector : ∀ {region : Region parent}, region ∈ family.cells →
      (∀ root, region ≠ .section root) → region ∈ family.regions := by
    intro region member notSection
    rcases (family.mem_cells region).mp member with ⟨root, _, rfl⟩ | inside
    · exact absurd rfl (notSection root)
    · exact inside
  cases region with
  | «section» root => rfl
  | whole => rfl
  | between lower upper =>
    have ordered := (family.regions_correct original _
      (sector present (fun _ h => by cases h))).1
    obtain ⟨x, above, below, signs⟩ :=
      LocalSign.exists_right (polynomials.map interp) (ordered : lower.denote original < _)
    rw [constant x ⟨above, below⟩]
    exact (map_signs polynomials lower.rightSign _ interp x signs
      (fun p => lower.rightSign_eq original p)).symm
  | right lower =>
    obtain ⟨x, above, _, signs⟩ := LocalSign.exists_right (polynomials.map interp)
      (lt_add_one (lower.denote original))
    rw [constant x above]
    exact (map_signs polynomials lower.rightSign _ interp x signs
      (fun p => lower.rightSign_eq original p)).symm
  | left upper =>
    obtain ⟨x, _, below, signs⟩ := LocalSign.exists_left (polynomials.map interp)
      (sub_one_lt (upper.denote original))
    rw [constant x below]
    exact (map_signs polynomials upper.leftSign _ interp x signs
      (fun p => upper.leftSign_eq original p)).symm

/-- The infinitesimal sample signs of a cell are the evaluation signs in the
model at every point of that cell. -/
theorem Family.localSigns_real {polynomials : List parent.Poly} (family : Family parent polynomials)
    (original : Model parent K) (region : Region parent) (present : region ∈ family.cells)
    (x : K) (inside : region.Mem original x) :
    region.localSigns polynomials = polynomials.map (fun p => (SignType.sign
      ((HexPolyTheory.Interpret.interpret original.value original.zero_iff p).eval x) : Int)) := by
  rw [family.localSigns_eq original region present]
  exact (family.cell_signs original region present).2 x inside

end Sample
end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.Sample.Family.localSigns_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Sample.Family.localSigns_real

/-- info: 'Hex.RealClosure.Tower.Root.leftSign_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Root.leftSign_eq
