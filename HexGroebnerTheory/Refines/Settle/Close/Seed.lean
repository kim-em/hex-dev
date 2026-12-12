/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Close.Step

@[expose] public section

/-! Stability of the seeding phase of symbolic preprocessing.

`seed_stable`: on the input `Close.Input`, the seeding phase `Close.seedQueue`
is stable; it never rejects an initial reducer (they are nonzero with distinct
leading identifiers), returns the set of initial leading identifiers and
establishes the closure-loop invariant `Close.Inv` at cursor `0`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle.Close
open Hex.Groebner Computation Preprocess Fuel

variable {f : Flags} {context : Context} {index : ReducerIndex}
  {basis targets : Array BasisElement} {cache : ReducerCache} {initial : Array SymbolicReducer}

/-- The leading identifiers recorded so far. -/
private def Leads (pre : List SymbolicReducer) (closed : Std.HashSet Nat) : Prop :=
  ∀ m, closed.contains m ↔ m ∈ pre.map lead

private theorem initial_loop (hnz : ∀ r ∈ initial, 0 < r.polynomial.size)
    (hnd : (initial.toList.map lead).Nodup) :
    Stable f (fun _ => Leads [] ∅) (fun L => forIn initial ∅ (seedStep L))
      (fun closed _ => Leads initial.toList closed) := by
  refine Stable.forIn_array (fun pre c _ => Leads pre c) _ (fun pre x suf hxs c => ?_)
    fun _ _ h => h
  have hx : x ∈ initial := Array.mem_toList_iff.mp (hxs ▸ List.mem_append_right _ List.mem_cons_self)
  unfold seedStep
  refine Stable.ite (fun hbad => Stable.of_false.weaken (fun _ hc => ?_) fun _ _ h => h) fun _ => ?_
  · simp only [Bool.or_eq_true, beq_iff_eq] at hbad
    rcases hbad with h0 | hm
    · exact absurd h0 (Nat.ne_of_gt (hnz x hx))
    · rw [hxs, List.map_append, List.map_cons, List.nodup_append] at hnd
      exact hnd.2.2 _ ((hc _).mp hm) _ List.mem_cons_self rfl
  refine Stable.bind (Q := fun _ _ => Leads pre c) (Stable.spend _ fun _ h => h) fun _ => ?_
  refine Stable.bind (Q := fun _ _ => Leads pre c)
    ((queueSupport_stable (P := fun _ => Leads pre c) _).weaken (fun _ h => h)
      fun _ _ ⟨_, h, _⟩ => h) fun _ => Stable.pure _ fun _ hc m => ?_
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, hc]
  simp only [beq_iff_eq, List.map_append, List.map_cons, List.map_nil, List.mem_append,
    List.mem_singleton]
  exact or_comm.trans (or_congr_right eq_comm)

private theorem core {v₀ : Values} :
    Stable f (fun s => Input context index basis targets cache initial s ∧ values s = v₀)
      (fun L => seedQueue L initial targets)
      (fun closed _ => ∀ m, closed.contains m ↔ m ∈ initial.toList.map lead) := by
  refine of_witness fun s₀ ⟨hin, _⟩ => ?_
  have hnz : ∀ r ∈ initial, 0 < r.polynomial.size := fun r hr => (hin.multiples r hr).size
  unfold seedQueue
  refine Stable.bind (Q := fun _ _ => True)
    ((resetSupport_stable (P := fun _ => True)).weaken (fun _ _ => trivial) fun _ _ _ => trivial)
    fun _ => ?_
  refine Stable.bind ((initial_loop hnz hin.distinct).weaken (fun _ _ => by simp [Leads])
    fun _ _ h => h) fun closed => ?_
  refine Stable.bind (Q := fun _ _ => Leads initial.toList closed)
    (Stable.forIn_array (fun _ _ _ => Leads initial.toList closed) _ (fun _ x _ _ _ => ?_)
      fun _ _ h => h) fun _ => Stable.pure _ fun _ h => h
  unfold targetStep
  refine Stable.bind (Q := fun _ _ => Leads initial.toList closed) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  exact Stable.bind (Q := fun _ _ => Leads initial.toList closed)
    ((queueSupport_stable (P := fun _ => Leads initial.toList closed) _).weaken (fun _ h => h)
      fun _ _ ⟨_, h, _⟩ => h) fun _ => Stable.pure _ fun _ h => h

/-- **Seeding is stable.** On the input `Input` it returns the set of initial
leading identifiers and establishes the closure-loop invariant at cursor `0`. -/
theorem seed_stable {v₀ : Values} :
    Stable f (fun s => Input context index basis targets cache initial s ∧ values s = v₀)
      (fun L => seedQueue L initial targets)
      (fun closed w => (∀ m, closed.contains m ↔ m ∈ initial.toList.map lead) ∧
        Inv context index basis targets cache initial v₀ 0 (cache, 0, initial) w) := by
  refine (core.and_run (R := fun s _ w =>
      Closing context s.table basis targets initial w cache 0 initial ∧
      Hulled (hull context s.table basis initial targets) w)
    fun L s _ _ hs _ h => ⟨((seed_ok (limits := L) hs.1).ok h).1,
      ((seed_ok (limits := L) hs.1).ok h).2.1⟩).weaken (fun _ h => h) ?_
  rintro c w ⟨hc, s, ⟨hin, hv⟩, hI, hH⟩
  exact ⟨hc, s, hin, hv, hI, hH, rfl⟩

end HexGroebnerTheory.Refines.Settle.Close
