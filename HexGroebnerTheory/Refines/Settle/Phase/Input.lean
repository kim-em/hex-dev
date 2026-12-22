/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Assembly
public import HexGroebnerTheory.Refines.Settle.Prims
public import HexGroebnerTheory.Refines.Settle.Close
public import HexGroebnerTheory.Refines.Settle.Solve
public import HexGroebnerTheory.Refines.Settle.Queue.F4
public import HexGroebnerTheory.Refines.Driver.Labelled
import all HexGroebner.F4
import all HexGroebnerTheory.Refines.Settle.Queue.F4
import all HexGroebnerTheory.Refines.Driver

@[expose] public section

/-! Stability of the input phase of the F4 driver.

`input_stable`: from valid raw generators, the `.input` step of `F4.step` is
`Stable` from the driver invariant, with the driver invariant as its success
postcondition; this is the `input` field of `StepStable`. The step charges one
unit of work and runs `F4.inputBasis`:

* `F4.reduceInput` normalizes every generator (`Stable.normalize`), computes
  its sugar (`F4.degree_stable`), and eliminates the nonzero ones jointly:
  symbolic preprocessing without reducers (`Close.prepare_stable`), then
  `eliminate_stable`. The arena stays valid and every collected input stays
  canonical in it.
* `F4.start` searches for a unit (`F4.unit_stable`). On the unit exit the
  basis check `limits.basis == 0` is a structural branch, fixed by the
  requirement `basis ≥ 1`; otherwise the pair queue is installed
  (`F4.install_stable`, requirement `basis ≥` the size of the eliminated
  input basis).

The driver invariant of each successful run is `Driver.step_inv`.

`restart_stable`: `F4.restart`, which starts plain F4 from the echelon form a
labelled run hands over, is `F4.start` on that basis, so it is stable from the
handover (`Driver.Handover`); every successful run ends at `.pairs` with the
round invariant or at the unit exit (`Round.restart_spec`). This is the
`restart` field of `StepStable`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle.Phase
open Hex.Groebner Computation

variable {context : Context} {f : Flags}

/-- The arena and support scratch are valid. -/
private def ArenaValid (context : Context) (s : Workspace) : Prop :=
  TableValid s.table context.variables ∧ Support.SupportValid s.support

/-- `F4.reduceInput` is stable on valid raw generators and keeps the arena and
support scratch valid. -/
private theorem reduceInput_stable (generators : Array RawPolynomial)
    (hraw : ∀ r ∈ generators, RawValid context r) :
    Stable f (ArenaValid context) (fun L => F4.reduceInput context L generators)
      (fun _ s => ArenaValid context s) := by
  unfold F4.reduceInput
  refine Stable.bind (Q := fun _ s => ArenaValid context s) (Stable.spend _ fun _ h => h) fun _ => ?_
  dsimp only
  let I : Nat → Array Hex.Groebner.Polynomial × Array BasisElement → Workspace → Prop :=
    fun _ acc s => ArenaValid context s ∧ ∀ t ∈ acc.2, Canonical context s.table t.polynomial
  refine Stable.bind (Q := I generators.size) ((Stable.forIn_range (Nat.zero_le _) I
    (I generators.size) (fun i _ hi acc => ?_) fun _ _ h => h).weaken (fun _ h => ⟨h, by simp⟩)
    fun _ _ h => h) fun acc => ?_
  · have hr : RawValid context generators[i]! := by
      rw [getElem!_pos generators i hi]; exact hraw _ (Array.getElem_mem hi)
    refine Stable.bind (Q := fun p s => ArenaValid context s ∧
        (∀ t ∈ acc.2, Canonical context s.table t.polynomial) ∧ Canonical context s.table p)
      ((Stable.and_post (Stable.of_values fun v => (Stable.normalize f context i hr v).weaken
        (fun s ⟨hs, hv⟩ => ⟨hv, hs.1.1⟩) fun _ _ _ => True.intro)
        fun s L p s' hs _ hrun => ?_).weaken (fun _ h => h) fun _ _ h => h.2) fun p => ?_
    · obtain ⟨hT₁, hx₁, hS₁, hp, -⟩ := normalize_ok hs.1.1 hr hrun
      exact ⟨⟨hT₁, hS₁ ▸ hs.1.2⟩, fun t ht => (hs.2 t ht).extend hs.1.1.arity hx₁, hp⟩
    refine Stable.bind (Q := fun _ s => ArenaValid context s ∧
        (∀ t ∈ acc.2, Canonical context s.table t.polynomial) ∧ Canonical context s.table p)
      ((F4.degree_stable (P := fun _ => True) (R := fun T S => (TableValid T context.variables ∧
        Support.SupportValid S) ∧ (∀ t ∈ acc.2, Canonical context T t.polynomial) ∧
          Canonical context T p) p).weaken (fun _ h => ⟨trivial, h⟩) fun _ _ h => h.1)
      fun sugar => ?_
    refine Stable.ite (fun _ => Stable.pure _ fun s ⟨h, hc, hp⟩ => ⟨h, fun t ht => ?_⟩)
      fun _ => Stable.pure _ fun s ⟨h, hc, _⟩ => ⟨h, hc⟩
    rcases Array.mem_push.mp ht with ht | rfl
    · exact hc t ht
    · exact hp
  refine Stable.bind (Close.prepare_stable (basis := #[]) (targets := acc.2) _
    fun s ⟨⟨hT, hS⟩, hC⟩ => ⟨hT, hS, by simp, hC⟩) fun M => ?_
  refine Stable.bind ((eliminate_stable context f M (P := ArenaValid context)
    fun s s' ht hs h => ⟨ht ▸ h.1, hs ▸ h.2⟩).weaken
    (fun s ⟨_, _, hP⟩ => ⟨⟨hP.table, hP.support⟩, hP.valid⟩) fun _ _ h => h.1) fun out => ?_
  exact Stable.pure _ fun _ h => h

/-- `F4.start` is stable from a valid arena and support scratch. -/
private theorem start_stable (basis : Array BasisElement) :
    Stable f (ArenaValid context) (fun L => F4.start context L basis) (fun _ _ => True) := by
  unfold F4.start
  refine Stable.bind ((F4.unit_stable (P := fun _ => True) (R := fun T S =>
    TableValid T context.variables ∧ Support.SupportValid S) basis).weaken
    (fun _ h => ⟨trivial, h⟩) fun _ _ h => h.1) fun g => ?_
  cases g with
  | some g =>
    refine Stable.structural { basis := 1 }
      (Stable.pure ({ basis := #[g], phase := .complete } : F4.Checkpoint) fun _ _ => trivial)
      fun L _ _ hb => ?_
    have : (L.basis == 0) = false := by simp only at hb; simp; omega
    simp only [this]
    rfl
  | none =>
    exact Stable.bind ((F4.install_stable (P := fun _ => True) context context.variables basis
      {} 0).weaken (fun _ h => ⟨trivial, h.1⟩) fun _ _ _ => trivial)
      fun _ => Stable.pure _ fun _ _ => trivial

/-- **The input phase is stable.** From valid raw generators and a checkpoint
at `.input` satisfying the driver invariant, `F4.step` (normalization of every
generator, symbolic preprocessing and elimination of the normalized inputs,
then the unit exit or the installation of the pair queue) is stable for every
flag class, and every successful run re-establishes the driver invariant
(`Driver.step_inv`). Its requirement includes `basis ≥ 1` on the unit exit and
`basis ≥ |eliminated input basis|` otherwise. -/
theorem input_stable (generators : Array RawPolynomial)
    (hraw : ∀ r ∈ generators, RawValid context r) (cp : F4.Checkpoint) (hp : cp.phase = .input) :
    Stable f (Inv context generators cp) (fun L => F4.step context L generators cp)
      (fun cp' s' => Inv context generators cp' s') := by
  have h : Stable f (Inv context generators cp) (fun L => F4.step context L generators cp)
      (fun _ _ => True) := by
    refine Stable.congr (y := fun L => Computation.spend L 1 >>= fun _ =>
      F4.inputBasis context L generators) ?_ fun L _ => by simp only [F4.step, hp]
    refine Stable.bind (Q := fun _ s => ArenaValid context s) (Stable.spend _ fun s h => ?_) fun _ => ?_
    · exact Driver.Inv.to_at (s := s) hp h
    unfold F4.inputBasis
    exact Stable.bind (reduceInput_stable generators hraw) fun out => start_stable out.2
  exact (Stable.and_post h fun s L a s' hs _ hrun =>
    Driver.step_inv (b := (s', a)) hraw hs hrun).weaken (fun _ h => h) fun _ _ h => h.2

/-- **The restart is stable.** From a handover to a nonempty echelon form,
`F4.restart` (the unit search, then the installation of the pair queue) is
stable for every flag class, and every successful run has an empty reducer
cache and ends at `.pairs` with the round invariant or at the unit exit
(`Round.restart_spec`). Its requirement includes `basis ≥ 1` on the unit exit
and `basis ≥ |echelon|` otherwise. -/
theorem restart_stable {F : List (Solve.Poly context)} (echelon : Array BasisElement)
    (hne : echelon ≠ #[]) :
    Stable f (Driver.Handover context F · echelon) (fun L => F4.restart context L echelon)
      (fun cp s' => cp.cache = .empty ∧ ((cp.phase = .pairs ∧ Round.Inv context F s' cp) ∨
        (cp.phase = .complete ∧ Round.Unit context F s' cp.basis))) := by
  refine (Stable.and_post ((start_stable (f := f) (context := context) echelon).weaken
      (fun _ h => ⟨h.table, h.support⟩) fun _ _ h => h) fun _ _ _ _ h _ hrun =>
    Round.restart_spec h.table h.support h.basis (h.ideal hne) hrun).weaken
      (fun _ h => h) fun _ _ h => h.2

end HexGroebnerTheory.Refines.Settle.Phase

/--
info: 'HexGroebnerTheory.Refines.Settle.Phase.input_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.Phase.input_stable
/--
info: 'HexGroebnerTheory.Refines.Settle.Phase.restart_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.Phase.restart_stable
