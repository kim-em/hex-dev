/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Solve
public import HexGroebnerTheory.Refines.Queue
public import HexGroebnerTheory.Termination

@[expose] public section

/-! The two steps of the F4 round measure, for the executable.

* `Growth.fresh`: when the symbolic matrix `M` is closed over `basis` (every
  column divisible by the leading monomial of a nonzero basis member is the
  leading monomial of a reducer), no leading monomial of a new row of
  `SymbolicMatrix.eliminate` is divisible by a basis leading monomial. Such a
  reducer would have the new row's leading monomial, where every new row has a
  zero coefficient. `Growth.distinct`: the new rows have pairwise distinct
  leading monomials. `Growth.extends`: a nonempty batch of new rows is an
  `Extends` step of the basis, the measure of `extends_wf`.
* `Growth.select_size`: a successful `PairQueue.select` on a nonempty
  well-formed heap returns a strictly smaller heap. The batch cap is
  `max 1 limits.batchSize`, so `batchSize = 0` acts as `1` and the first pair is
  always popped, whether it is then selected or pruned by a chain criterion. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle.Growth
open Hex.Groebner Solve
open scoped Solve

variable {context : Context} {T : MonomialTable} {M : SymbolicMatrix}
  {out basis : Array BasisElement}

/-- Symbolic preprocessing closure of `M` over `basis`, as
`Solve.RemainderInput.closure` states it. -/
def Closed (context : Context) (T : MonomialTable) (basis : Array BasisElement)
    (M : SymbolicMatrix) : Prop :=
  ∀ c < M.columns.size, ∀ g ∈ basis, 0 < g.polynomial.size →
    (order context).degree (denotePoly context T g.polynomial) ≤
      mono T context.variables M.columns[c]! →
    ∃ r ∈ M.reducers, (order context).degree (denotePoly context T r.polynomial) =
      mono T context.variables M.columns[c]!

/-- **New leading monomials.** On a matrix closed over `basis`, no basis
leading monomial divides the leading monomial of a new row. -/
theorem fresh (h : Eliminated context T M out) (hT : T.arity = context.variables)
    (hM : Closed context T basis M) {g : BasisElement} (hg : g ∈ out) {b : BasisElement}
    (hb : b ∈ basis) (hb0 : 0 < b.polynomial.size) :
    ¬ (order context).degree (denotePoly context T b.polynomial) ≤
      (order context).degree (denotePoly context T g.polynomial) := by
  intro hle
  have hg0 := h.nonzero g hg
  have hdeg := (h.canonical g hg).degree hT hg0
  obtain ⟨c, hc, hcol⟩ := Array.mem_iff_getElem.mp (h.columns g hg 0 hg0)
  have hc' : M.columns[c]! = g.polynomial.monomial 0 := by rw [getElem!_pos M.columns c hc, hcol]
  obtain ⟨r, hr, hrd⟩ := hM c hc b hb hb0 (by rw [hc', ← hdeg]; exact hle)
  have hz := h.reduced g hg r hr
  rw [hrd, hc', ← hdeg] at hz
  have h1 := h.monic g hg
  rw [MonomialOrder.leadingCoeff, hz] at h1
  exact zero_ne_one h1

/-- The new rows have pairwise distinct leading monomials. -/
theorem distinct (h : Eliminated context T M out) :
    ((denotes context T out).map (order context).degree).Nodup := by
  have := (List.pairwise_append.mp h.echelon.distinct).2.1
  exact List.pairwise_map.mpr this

/-- A nonempty batch of new rows on a closed matrix enlarges the leading
monomial ideal of the basis: an `Extends` step. -/
theorem «extends» (h : Eliminated context T M out) (hT : T.arity = context.variables)
    (hM : Closed context T basis M) (hne : out ≠ #[]) :
    _root_.HexGroebnerTheory.Extends (order context) {x | x ∈ denotes context T (basis ++ out)}
      {x | x ∈ denotes context T basis} := by
  obtain ⟨g, hg⟩ : ∃ g, g ∈ out := by
    rcases out with ⟨_ | ⟨g, _⟩⟩
    · exact absurd rfl hne
    · exact ⟨g, by simp⟩
  have happ : denotes context T (basis ++ out) = denotes context T basis ++ denotes context T out := by
    simp [denotes]
  refine ⟨fun x (hx : x ∈ denotes context T basis) => ?_, denotePoly context T g.polynomial,
    ?_, ?_, fun x (hx : x ∈ denotes context T basis) hx0 => ?_⟩
  · show x ∈ denotes context T (basis ++ out)
    rw [happ]; exact List.mem_append_left _ hx
  · show _ ∈ denotes context T (basis ++ out)
    rw [happ]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨g, by simpa using hg, rfl⟩)
  · intro h0
    have := ((h.canonical g hg).size_eq_zero hT).mpr h0
    have := h.nonzero g hg
    omega
  · simp only [denotes, List.mem_map, Array.mem_toList_iff] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    refine fresh h hT hM hg hb (Nat.pos_of_ne_zero fun h0 => hx0 ?_)
    exact denotePoly_of_size context T h0

open PairHeap in
/-- **Queue shrink.** A successful `PairQueue.select` on a nonempty well-formed
heap returns a heap with strictly fewer pairs, even when it selects none. -/
theorem select_size {limits : Limits} {queue queue' : PairQueue} {index : ReducerIndex}
    {selected : Array CriticalPair} {s s' : Workspace} {previous : Option Nat} (wf : WF queue.heap)
    (hne : queue.heap.isEmpty = false)
    (h : (PairQueue.select context limits queue index basis previous).run.run s =
      (.ok (selected, queue'), s')) :
    queue'.heap.size < queue.heap.size := by
  obtain ⟨_, hsel⟩ := Queue.select_ok wf h
  rw [wf.size_eq, hsel.wf.size_eq]
  refine hsel.progress fun h0 => ?_
  rw [← PairHeap.isEmpty_iff] at h0
  rw [h0] at hne
  exact Bool.noConfusion hne

end HexGroebnerTheory.Refines.Settle.Growth

/--
info: 'HexGroebnerTheory.Refines.Settle.Growth.fresh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HexGroebnerTheory.Refines.Settle.Growth.fresh

/--
info: 'HexGroebnerTheory.Refines.Settle.Growth.select_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HexGroebnerTheory.Refines.Settle.Growth.select_size
