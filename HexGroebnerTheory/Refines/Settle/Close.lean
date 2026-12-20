/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Close.Loop
public import HexGroebnerTheory.Refines.Settle.Close.Run
public import HexGroebnerTheory.Refines.Settle.Close.Step
public import HexGroebnerTheory.Refines.Settle.Close.Seed
import all HexGroebner.Symbolic

@[expose] public section

/-! Stability of F4 symbolic preprocessing.

`prepareWith_stable`: on the input of `Preprocess.prepareWith_spec`
(`Close.Input`: a valid arena, support scratch and reducer cache, a reducer
index of a canonical basis over an arena that the current one extends,
initial reducers that are basis multiples with pairwise distinct leading
identifiers, and canonical targets), `SymbolicMatrix.prepareWith` is stable,
and its result is described by `Preprocess.Prepared`. `prepare_stable` is the
same for `SymbolicMatrix.prepare`, which first builds the reducer index.

The closure loop `for _ in [:limits.monomials]` is bounded by a limit. Its
requirement includes `limits.monomials ≥ |Fuel.hull|`, the closure size of
the projected input: the queue is duplicate-free and inside the closure, so
the cursor reaches its end within that many iterations, every later iteration
stops at once, and the range bound is never reached (`Close.loopFrom_stable`).
In particular the fuel check `.exhausted .monomials` never fires. This bound
alone does not make the outcome independent of `limits.monomials`: the
quotients interned inside the loop also require `limits.monomials` to cover
the arena count, which can exceed the closure size. That arena requirement is
collected from the stable arena operations, and under the whole requirement
the outcome is independent of the limits. Per iteration, the reducer lookup,
the quotient, the cached multiplication, the charge and the queueing are
stable (`Close.body_stable`); there are at most `|Fuel.hull| + 1`
iterations. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle.Close
open Hex.Groebner Computation Preprocess

variable {f : Flags} {context : Context} {index : ReducerIndex}
  {basis targets : Array BasisElement} {cache : ReducerCache} {initial : Array SymbolicReducer}
  {choices : Std.HashMap Nat Nat} {record : Bool}

private theorem core (v₀ : Values) :
    Stable f (fun s => Input context index basis targets cache initial s ∧ values s = v₀)
      (fun L => SymbolicMatrix.prepareWith context L index basis targets cache initial choices record)
      (fun _ _ => True) := by
  refine Stable.congr ?_ fun L _ => prepareWith_eq ..
  refine Stable.bind seed_stable fun closed => ?_
  by_cases hc : ∀ m, closed.contains m ↔ m ∈ initial.toList.map lead
  swap
  · exact Stable.of_false.weaken (fun _ h => hc h.1) fun _ _ h => h
  refine Stable.bind ((loop_stable hc _).weaken (fun _ h => h.2) fun _ _ h => h) fun st => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => by
    have hq : s.support = s'.support := congrArg Values.support hv
    simp only [hq]) fun d _ => ?_
  refine Stable.ite (fun hlt => Stable.of_false.weaken (fun s ⟨hs, hv⟩ => ?_) fun _ _ h => h)
    fun _ => ?_
  · have hq : s.support = d.support := congrArg Values.support hv
    rw [hq] at hs
    omega
  exact Stable.bind (Q := fun _ _ => True)
    ((sortSupport_stable (P := fun _ => True) context).weaken (fun _ _ => trivial)
      fun _ _ _ => trivial) fun _ => Stable.bind (Q := fun _ _ => True)
        (Stable.spend _ fun _ _ => trivial) fun _ => Stable.pure _ fun _ _ => trivial

/-- **Symbolic preprocessing is stable.** On every workspace satisfying `P`,
which supplies the input of `Preprocess.prepareWith_spec` with pairwise
distinct initial leading identifiers (`Input`), `prepareWith` is stable, and a
successful run returns a matrix described by `Preprocess.Prepared`. The
requirement includes `limits.monomials ≥ |Fuel.hull|`, so the fuel check never
fires, besides the arena count bounds of the interning in the closure loop. -/
theorem prepareWith_stable (P : Workspace → Prop)
    (hP : ∀ s, P s → Input context index basis targets cache initial s) :
    Stable f P (fun L => SymbolicMatrix.prepareWith context L index basis targets cache initial choices record)
      (fun M s' => ∃ s, P s ∧ Prepared context s s' basis targets initial M) := by
  refine ((Stable.of_values fun v₀ => (core (f := f) v₀).weaken (fun s ⟨hs, hv⟩ => ⟨hP s hs, hv⟩)
      fun _ _ h => h).and_run (R := fun s M s' => Prepared context s s' basis targets initial M)
    fun L s M s' hs _ h => ?_).weaken (fun _ h => h) fun _ _ h => h.2
  obtain ⟨hT, hS, hC, ⟨T₀, hT₀, hx₀, hidx, hB⟩, hI, htar, -⟩ := hP s hs
  exact prepareWith_spec hT hS hC hT₀ hx₀ hidx hB hI htar h

/-- **Symbolic preprocessing with a fresh index is stable.** On every
workspace satisfying `P`, which supplies a valid arena and support scratch
with a canonical basis and canonical targets, `prepare` (the reducer-index
build, then `prepareWith` without initial reducers) is stable, and a
successful run returns a matrix described by `Preprocess.Prepared`. -/
theorem prepare_stable (P : Workspace → Prop)
    (hP : ∀ s, P s → TableValid s.table context.variables ∧ Support.SupportValid s.support ∧
      (∀ g ∈ basis, Canonical context s.table g.polynomial) ∧
      (∀ t ∈ targets, Canonical context s.table t.polynomial)) :
    Stable f P (fun L => SymbolicMatrix.prepare context L basis targets)
      (fun M s' => ∃ s, P s ∧ Prepared context s s' basis targets #[] M) := by
  refine (Stable.and_run (Q := fun _ _ => True)
    (R := fun s M s' => Prepared context s s' basis targets #[] M) ?_
    fun L s M s' hs _ h => ?_).weaken (fun _ h => h) fun _ _ h => h.2
  · unfold SymbolicMatrix.prepare
    refine Stable.bind (build_stable (P := P) context basis) fun index => ?_
    refine (prepareWith_stable (cache := .empty) (initial := #[]) (choices := {}) (record := false) _ fun s' ⟨s, hs, hidx, hch⟩ => ?_).weaken
      (fun _ h => h) fun _ _ _ => trivial
    obtain ⟨hT, hS, hB, htar⟩ := hP s hs
    have ht := hch.table
    exact ⟨ht ▸ hT, hch.support ▸ hS, ht ▸ Cache.Valid.empty _ _,
      ⟨s.table, hT.coherent, ht ▸ Extends.refl _, hidx, hB⟩, by simp, ht ▸ htar, by simp⟩
  · obtain ⟨hT, hS, hB, htar⟩ := hP s hs
    exact prepare_spec hT hS hB htar h

/-- info: 'HexGroebnerTheory.Refines.Settle.Close.prepareWith_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prepareWith_stable
/-- info: 'HexGroebnerTheory.Refines.Settle.Close.prepare_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prepare_stable

end HexGroebnerTheory.Refines.Settle.Close
