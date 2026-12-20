/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Coverage
public import HexGroebnerTheory.Refines.Queue

@[expose] public section

/-! Queue-level pair coverage.

The leading monomials of the basis are an abstract family `lm : ℕ → σ →₀ ℕ`,
and `lev` is a ghost level, fixed when the larger index of a pair is installed.
The coverage measure of a pair is `μ(i,j) = (lcm, max i j, lev)`, compared
lexicographically with the term order on the LCM (`measure`). It depends only
on the unordered pair.

`Inv` is the queue part of the F4 driver invariant for the first `size` basis
entries (items 4, 5 and 6 of the driver invariant in `PLAN-refines.md`):

* every pair `i < j < size` is queued, resolved, or cites a middle member `k`
  whose leading monomial divides the pair LCM, with both connecting pairs
  strictly smaller in the measure (`Covered`);
* `active` is strictly ascending and below `frontier ≤ size`, and every index
  below the frontier that is not active has a retirement witness: an index
  below the frontier whose leading monomial divides its own and that is active
  or of smaller retirement rank. The witness chain then reaches an active index
  (`Inv.chain`);
* heap pairs and resolved keys have endpoints `left < right < size`, and the
  heap is a well-formed ordered leftist heap.

`cover_of_empty` turns the invariant on an empty heap, together with strict
representations of the resolved pairs, into exactly the coverage hypothesis
of `groebner_of_cover`, and `groebner_of_empty` concludes the Gröbner basis
property. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Coverage
open Hex.Groebner Hex.Groebner.PairQueue PairHeap Queue

/-- A coordinate of an identifier's exponent vector. -/
theorem mono_apply (T : MonomialTable) (n id : ℕ) (c : Fin n) :
    mono T n id c = (T.exponent id c).toNat := by
  simp only [mono, HexMvPolyTheory.monoEquiv_apply, vec]
  exact Hex.Vector.getElem_ofFn' _ c.1 c.2

variable {σ : Type*} (m : MonomialOrder σ) (lm : ℕ → σ →₀ ℕ) (lev : ℕ → ℕ → ℕ)

/-- The coverage measure of a pair: its LCM in the term order, its larger index,
then the level of the unordered pair. -/
def measure (i j : ℕ) : m.syn ×ₗ ℕ ×ₗ ℕ :=
  toLex (m.toSyn (lm i ⊔ lm j), toLex (max i j, lev (min i j) (max i j)))

theorem measure_comm (i j : ℕ) : measure m lm lev i j = measure m lm lev j i := by
  simp only [measure, sup_comm, Nat.min_comm]

variable {m lm lev} in
/-- A pair whose LCM properly divides another pair's LCM is smaller. -/
theorem measure_lt_lcm {a b i j : ℕ} (h : lm a ⊔ lm b < lm i ⊔ lm j) :
    measure m lm lev a b < measure m lm lev i j :=
  Prod.Lex.toLex_lt_toLex.2 (.inl (m.toSyn_strictMono h))

variable {m lm lev} in
/-- A pair whose LCM divides another pair's LCM, with smaller larger index, is smaller. -/
theorem measure_lt_max {a b i j : ℕ} (h : lm a ⊔ lm b ≤ lm i ⊔ lm j) (hmax : max a b < max i j) :
    measure m lm lev a b < measure m lm lev i j := by
  rcases (m.toSyn_monotone h).lt_or_eq with hl | he
  · exact Prod.Lex.toLex_lt_toLex.2 (.inl hl)
  · exact Prod.Lex.toLex_lt_toLex.2 (.inr ⟨he, Prod.Lex.toLex_lt_toLex.2 (.inl hmax)⟩)

variable {m lm lev} in
/-- A pair whose LCM divides another pair's LCM, with the same larger index and
a smaller level, is smaller. -/
theorem measure_lt_lev {a b i j : ℕ} (h : lm a ⊔ lm b ≤ lm i ⊔ lm j) (hmax : max a b = max i j)
    (hlev : lev (min a b) (max a b) < lev (min i j) (max i j)) :
    measure m lm lev a b < measure m lm lev i j := by
  rcases (m.toSyn_monotone h).lt_or_eq with hl | he
  · exact Prod.Lex.toLex_lt_toLex.2 (.inl hl)
  · exact Prod.Lex.toLex_lt_toLex.2 (.inr ⟨he, Prod.Lex.toLex_lt_toLex.2 (.inr ⟨hmax, hlev⟩)⟩)

/-- A middle member `k` covers the pair `(i, j)`: its leading monomial divides
the pair LCM and both connecting pairs are smaller in the measure. -/
def Cites (size i j : ℕ) : Prop :=
  ∃ k < size, lm k ≤ lm i ⊔ lm j ∧ measure m lm lev i k < measure m lm lev i j ∧
    measure m lm lev k j < measure m lm lev i j

/-- The pair `(i, j)` is queued, resolved, or cites a middle member. -/
def Covered (size : ℕ) (Q : PairQueue) (i j : ℕ) : Prop :=
  (∃ p ∈ toMultiset Q.heap, p.left = i ∧ p.right = j) ∨ (i, j) ∈ Q.resolved ∨
    Cites m lm lev size i j

/-- The queue part of the F4 driver invariant for the first `size` basis entries. -/
structure Inv (size : ℕ) (Q : PairQueue) : Prop where
  wf : WF Q.heap
  ordered : Ordered Q.heap
  /-- Heap pairs have endpoints `left < right < size`. -/
  heap : ∀ p ∈ toMultiset Q.heap, p.left < p.right ∧ p.right < size
  /-- Resolved keys have endpoints `left < right < size`. -/
  resolved : ∀ k ∈ Q.resolved, k.1 < k.2 ∧ k.2 < size
  /-- Every index below the frontier has been installed. -/
  frontier : Q.frontier ≤ size
  /-- The active indices are strictly ascending. -/
  sorted : Q.active.toList.Pairwise (· < ·)
  /-- The active indices lie below the frontier. -/
  below : ∀ i ∈ Q.active, i < Q.frontier
  /-- **Retirement witness.** For some retirement rank, every installed index
  that is not active has an installed witness whose leading monomial divides its
  own and that is active or of smaller rank. -/
  retire : ∃ rank : ℕ → ℕ, ∀ i < Q.frontier, i ∉ Q.active →
    ∃ k < Q.frontier, lm k ≤ lm i ∧ (k ∈ Q.active ∨ rank k < rank i)
  /-- **Coverage.** Every pair is queued, resolved, or cites a middle member. -/
  cover : ∀ i j, i < j → j < size → Covered m lm lev size Q i j

/-- The empty queue covers the empty basis. -/
theorem inv_empty : Inv m lm lev 0 {} where
  wf := trivial
  ordered := trivial
  heap := by simp [toMultiset]
  resolved := by simp
  frontier := le_rfl
  sorted := by simp
  below := by simp
  retire := ⟨fun _ => 0, by simp⟩
  cover := by omega

variable {m lm lev}

/-- The chain of witnesses of an installed index reaches an active index whose
leading monomial divides its own. -/
theorem Inv.chain {size : ℕ} {Q : PairQueue} (h : Inv m lm lev size Q) :
    ∀ i < Q.frontier, ∃ k ∈ Q.active, lm k ≤ lm i := by
  obtain ⟨rank, hr⟩ := h.retire
  intro i hi
  induction hd : rank i using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    by_cases ha : i ∈ Q.active
    · exact ⟨i, ha, le_rfl⟩
    obtain ⟨k, hk, hle, hka | hlt⟩ := hr i hi ha
    · exact ⟨k, hka, hle⟩
    · obtain ⟨k', hk', hle'⟩ := ih (rank k) (by omega) k hk rfl
      exact ⟨k', hk', hle'.trans hle⟩

/-- Covered pairs stay covered when the measure, the heap and the resolved set
only grow on the relevant pairs. -/
theorem Covered.mono {size size' : ℕ} {lev' : ℕ → ℕ → ℕ} {Q Q' : PairQueue} {i j : ℕ}
    (h : Covered m lm lev size Q i j) (hs : size ≤ size')
    (hlev : ∀ a b, a < size → b < size → lev' (min a b) (max a b) = lev (min a b) (max a b))
    (hi : i < size) (hj : j < size)
    (hheap : ∀ p ∈ toMultiset Q.heap, p ∈ toMultiset Q'.heap)
    (hres : ∀ k ∈ Q.resolved, k ∈ Q'.resolved) : Covered m lm lev' size' Q' i j := by
  have hμ : ∀ a b, a < size → b < size → measure m lm lev' a b = measure m lm lev a b :=
    fun a b ha hb => by simp only [measure, hlev a b ha hb]
  rcases h with ⟨p, hp, hl, hr⟩ | h | ⟨k, hk, hd, h1, h2⟩
  · exact .inl ⟨p, hheap p hp, hl, hr⟩
  · exact .inr (.inl (hres _ h))
  · refine .inr (.inr ⟨k, by omega, hd, ?_, ?_⟩)
    · rwa [hμ i k hi hk, hμ i j hi hj]
    · rwa [hμ k j hk hj, hμ i j hi hj]

/-! The coverage hypothesis on an empty heap. -/

section Empty
variable {K : Type*} [Field K]

/-- **Coverage on an empty heap.** With no queued pair, the invariant and strict
representations of the resolved pairs give exactly the coverage hypothesis of
`groebner_of_cover`, for the measure `measure m lm lev` on basis positions. -/
theorem cover_of_empty {size : ℕ} {Q : PairQueue} (h : Inv m lm lev size Q)
    (hempty : toMultiset Q.heap = 0) (g : Fin size → MvPolynomial σ K)
    (hg : ∀ i, m.degree (g i) = lm i)
    (hres : ∀ i j : Fin size, i < j → ((i : ℕ), (j : ℕ)) ∈ Q.resolved →
      RepBelow m (Set.range g) (lcmSyn m (g i) (g j)) (m.sPolynomial (g i) (g j))) :
    ∀ i j : Fin size, i ≠ j →
      RepBelow m (Set.range g) (lcmSyn m (g i) (g j)) (m.sPolynomial (g i) (g j)) ∨
      ∃ k, m.degree (g k) ≤ m.degree (g i) ⊔ m.degree (g j) ∧
        measure m lm lev i k < measure m lm lev i j ∧ measure m lm lev k j < measure m lm lev i j := by
  have side : ∀ i j : Fin size, i < j →
      RepBelow m (Set.range g) (lcmSyn m (g i) (g j)) (m.sPolynomial (g i) (g j)) ∨
      ∃ k, m.degree (g k) ≤ m.degree (g i) ⊔ m.degree (g j) ∧
        measure m lm lev i k < measure m lm lev i j ∧
          measure m lm lev k j < measure m lm lev i j := by
    intro i j hij
    rcases h.cover i j hij j.2 with ⟨p, hp, -, -⟩ | hr | ⟨k, hk, hd, h1, h2⟩
    · rw [hempty] at hp; exact absurd hp (Multiset.notMem_zero p)
    · exact .inl (hres i j hij hr)
    · exact .inr ⟨⟨k, hk⟩, by simpa only [hg] using hd, h1, h2⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact side i j hlt
  · rcases side j i hlt with hc | ⟨k, hk, h1, h2⟩
    · exact .inl hc.symm
    · refine .inr ⟨k, by rwa [sup_comm], ?_, ?_⟩
      · rw [measure_comm m lm lev i k, measure_comm m lm lev i j]; exact h2
      · rw [measure_comm m lm lev k j, measure_comm m lm lev i j]; exact h1

/-- **Gröbner basis on an empty heap.** With no queued pair, the invariant and
strict representations of the resolved pairs make the basis a Gröbner basis of
the ideal it generates. -/
theorem groebner_of_empty {size : ℕ} {Q : PairQueue} (h : Inv m lm lev size Q)
    (hempty : toMultiset Q.heap = 0) (g : Fin size → MvPolynomial σ K) (hne : ∀ i, g i ≠ 0)
    (hg : ∀ i, m.degree (g i) = lm i)
    (hres : ∀ i j : Fin size, i < j → ((i : ℕ), (j : ℕ)) ∈ Q.resolved →
      RepBelow m (Set.range g) (lcmSyn m (g i) (g j)) (m.sPolynomial (g i) (g j))) :
    IsGroebnerBasis m (Set.range g) (Ideal.span (Set.range g)) :=
  groebner_of_cover m g (fun i j => measure m lm lev i j) hne (cover_of_empty h hempty g hg hres)

end Empty

end HexGroebnerTheory.Refines.Coverage

end

/-- info: 'HexGroebnerTheory.Refines.Coverage.cover_of_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Coverage.cover_of_empty
/-- info: 'HexGroebnerTheory.Refines.Coverage.groebner_of_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Coverage.groebner_of_empty
