/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Index.Basic
public import HexGroebnerTheory.Refines.Support
import all HexGroebnerTheory.Refines.Settle.Index.Basic
import all HexGroebner.Runtime
import all HexGroebner.Native

/-! Stability of the symbolic support scratch operations.

`resetSupport`, `queueSupport` and `sortSupport` are stable on every
workspace: their outcomes are functions of the scratch, the arena and the
flags, every charge (clearing, bitmap growth, sorting comparisons) is covered
by the requirement, and their only other failures are the hard caps
`.representation .index` (rejected scratch geometry) and
`.representation .address`. The postconditions carry the merged scratch
correctness of `Refines.Support` for runs from valid scratch. -/

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation Support

variable {f : Flags} {P : Workspace → Prop}

private theorem reset : Stable f P (fun L => Computation.resetSupport L) (fun _ _ => True) := by
  unfold Computation.resetSupport
  apply Stable.get_bind
  · intro L s s' _ _ _ h
    have : s.support = s'.support := congrArg Values.support h
    simp only [this]
  · intro s₀ _
    refine Stable.bind (Stable.spend (Q := fun _ _ => True) _ (fun _ _ => trivial)) fun _ => ?_
    refine Stable.bind (Stable.forIn_range (Nat.zero_le _) (fun _ _ _ => True) (fun _ _ => True) ?_ ?_) fun _ => ?_
    · intro i _ _ acc
      refine Stable.bind (Stable.supportStep _ (fun bits queue =>
        (Native.Support.clearPortable bits queue (i * 4096) (min 4096 (s₀.support.queue.size - i * 4096))).bind
          fun b => some (b, queue)) fun L _ => ?_) fun _ => ?_
      · funext bits queue
        split <;> rfl
      exact Stable.pure _ fun _ _ => trivial
    · intros; trivial
    · exact Stable.modify _ (fun v => ⟨v.table, ⟨v.support.bits, #[]⟩⟩) (fun _ => {})
        (fun _ _ => rfl) (fun _ _ => ⟨by simp, by simp [packedUsage], by simp, by simp, by simp, by simp⟩)
        (fun _ _ => trivial)

private theorem queue (support : ByteArray) :
    Stable f P (fun L => Computation.queueSupport L support) (fun _ _ => True) := by
  unfold Computation.queueSupport
  dsimp only
  refine Stable.ite (fun _ => Stable.throw_bind (by trivial)) fun _ => ?_
  refine Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial) fun _ => ?_
  apply Stable.get_bind
  · intro L s s' _ _ _ h
    have : s.table.count = s'.table.count := congrArg (fun v => v.table.count) h
    simp only [this]
  intro s₀ _
  refine Stable.ite (fun _ => Stable.throw_bind (by trivial)) fun _ => ?_
  apply Stable.get_bind
  · intro L s s' _ _ _ h
    have : s.support = s'.support := congrArg Values.support h
    simp only [this]
  intro s₁ _
  have hq : Stable f (fun _ => True) (fun L => do
      forIn [:(support.size / 4 + 4095) / 4096] PUnit.unit fun chunk _ => do
          Computation.supportStep fun bits queue =>
              if L.nativeMonomials = true then
                Native.Support.queue s₀.table.count.toUInt64 support (chunk * 4096)
                  (min 4096 (support.size / 4 - chunk * 4096)) bits queue
              else
                Native.Support.queuePortable s₀.table.count.toUInt64 support (chunk * 4096)
                  (min 4096 (support.size / 4 - chunk * 4096)) bits queue
          pure (ForInStep.yield PUnit.unit)
      pure ()) (fun _ _ => True) := by
    refine Stable.bind (Stable.forIn_range (Nat.zero_le _) (fun _ _ _ => True) (fun _ _ => True) ?_
      (fun _ _ _ => trivial)) fun _ => Stable.pure _ fun _ _ => trivial
    intro i _ _ acc
    refine Stable.bind (Stable.supportStep _ (fun bits queue => Native.Support.queuePortable
      s₀.table.count.toUInt64 support (i * 4096) (min 4096 (support.size / 4 - i * 4096)) bits queue)
      fun L _ => ?_) fun _ => Stable.pure _ fun _ _ => trivial
    funext bits queue
    split <;> rfl
  refine Stable.ite (fun _ => ?_) (fun _ => hq.weaken (fun _ _ => trivial) fun _ _ h => h)
  refine Stable.bind (Stable.spend (Q := fun _ _ => True) _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (Stable.allocate (Q := fun _ _ => True) _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (Stable.forIn_range (Nat.zero_le _) (fun _ _ _ => True) (fun _ _ => True) ?_
    (fun _ _ _ => trivial)) fun _ => hq
  intro i _ _ acc
  refine Stable.bind (Stable.supportStep _ (fun bits queue => (Native.Columns.zerosPortable bits
    (min 4096 ((s₀.table.count + 7) / 8 - s₁.support.bits.size - i * 4096))).bind
      fun b => some (b, queue)) fun L _ => ?_) fun _ => Stable.pure _ fun _ _ => trivial
  funext bits queue
  split <;> rfl

private theorem sort (context : Context) :
    Stable f P (fun L => Computation.sortSupport context L) (fun _ _ => True) := by
  unfold Computation.sortSupport
  apply Stable.get_bind
  · intro L s s' _ _ _ h
    have : s.support = s'.support := congrArg Values.support h
    simp only [this]
  intro s₀ _
  refine Stable.bind (Stable.spend (Q := fun _ _ => True) _ fun _ _ => trivial) fun _ => ?_
  apply Stable.get_bind
  · intro L s s' _ _ _ h
    have ht : ({ s.table with work := 0 } : MonomialTable) = { s'.table with work := 0 } :=
      congrArg Values.table h
    have : Computation.sortIds s.table = Computation.sortIds s'.table := by
      funext o ids
      rw [← sortIds_work s.table 0, ← sortIds_work s'.table 0, ht]
    simp only [this]
  intro s₁ _
  refine Stable.bind (Stable.supportStep _ _ fun _ _ => rfl) fun _ => ?_
  apply Stable.get_bind
  · intro L s s' _ _ _ h
    have : s.support = s'.support := congrArg Values.support h
    simp only [this]
  exact fun _ _ => Stable.pure _ fun _ _ => trivial

@[expose] public section

/-- `resetSupport` is stable. From valid scratch, a run clears every bit,
empties the queue and charges the queue length (`Support.resetSupport_ok`). -/
theorem resetSupport_stable :
    Stable f P (fun L => Computation.resetSupport L) (fun _ s' => ∃ s, P s ∧
      (SupportValid s.support → SupportValid s'.support ∧ s'.support.queue = #[] ∧
        (∀ x, bit s'.support.bits x = false) ∧ s'.support.bits.size = s.support.bits.size ∧
        s'.table = s.table ∧
        s'.statistics = { s.statistics with work := s.statistics.work + s.support.queue.size })) :=
  ((reset (P := P)).and_run (R := fun s _ _ => SupportValid s.support → _)
    fun _ _ _ _ _ _ h hv => resetSupport_ok hv h).weaken (fun _ h => h) fun _ _ h => h.2

/-- `queueSupport` is stable. From valid scratch, a run appends the unqueued
support identifiers in first-occurrence order and charges the bitmap growth
to work and allocation (`Support.queueSupport_ok`). -/
theorem queueSupport_stable (support : ByteArray) :
    Stable f P (fun L => Computation.queueSupport L support) (fun _ s' => ∃ s, P s ∧
      (SupportValid s.support → SupportValid s'.support ∧
        s'.support.queue.toList = enqueue s.support.queue.toList (Support.ids support) ∧
        (∀ id ∈ Support.ids support, id < s.table.count) ∧ s'.table = s.table ∧
        s'.statistics = { s.statistics with
          work := s.statistics.work + Support.growth s support
          allocatedBytes := s.statistics.allocatedBytes + Support.growth s support })) :=
  ((queue (P := P) support).and_run (R := fun s _ _ => SupportValid s.support → _)
    fun _ _ _ _ _ _ h hv => queueSupport_ok hv h).weaken (fun _ h => h) fun _ _ h => h.2

/-- `sortSupport` is stable. On a coherent table and valid scratch of arena
identifiers, it returns the queued identifiers in strictly decreasing term
order and keeps valid scratch holding them (`Support.sortSupport_columns`). -/
theorem sortSupport_stable (context : Context) :
    Stable f P (fun L => Computation.sortSupport context L) (fun out s' => ∃ s, P s ∧
      (Coherent s.table context.variables → SupportValid s.support →
        (∀ id ∈ s.support.queue, id < s.table.count) →
        (∀ id, id ∈ out ↔ id ∈ s.support.queue) ∧ out.toList.Nodup ∧
        (∀ i j (hij : i < j) (hj : j < out.size),
          (order context).toSyn (mono s.table context.variables out[j]) <
            (order context).toSyn (mono s.table context.variables (out[i]'(by omega)))) ∧
        SupportValid s'.support ∧ s'.support.queue = out ∧ s'.table = s.table)) :=
  ((sort (P := P) context).and_run (R := fun s _ _ => Coherent s.table context.variables → _)
    fun _ _ _ _ _ _ h hT hv hlt => sortSupport_columns hT hv hlt h).weaken (fun _ h => h)
    fun _ _ h => h.2

end

end HexGroebnerTheory.Refines.Settle

/--
info: 'HexGroebnerTheory.Refines.Settle.queueSupport_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.queueSupport_stable
