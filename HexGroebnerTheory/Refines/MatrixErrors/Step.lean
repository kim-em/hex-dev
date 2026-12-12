/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.MatrixState
public import HexGroebner.MatrixState
import all HexGroebnerTheory.Refines.MatrixStep
import all HexGroebnerTheory.Refines.MatrixInv
public import HexGroebnerTheory.Refines.MatrixInv
public import HexGroebnerTheory.Refines.MatrixErrors.Work
public import HexGroebnerTheory.Refines.MatrixErrors.Gather
import all HexGroebnerTheory.Refines.MatrixPhases
import all HexGroebnerTheory.Refines.Matrix
public import HexGroebner.MatrixStateFuel
public import HexGroebner.EliminationProof

/-! The portable matrix continuation fails only by exhaustion on valid input.

`Shape` collects the facts about the input that rule out every `dimensions`
failure: at most `2^32 - 1` columns and input rows, an addressable dense
workspace, sugar labels that are absent or one per input row, and valid input
rows. `Fuel` records that the remaining scan and gather quanta of the current
row suffice, so the `rowUpdate` fallbacks of the bounded kernels are never
taken. Every phase preserves `Fuel` alongside the semantic invariant `Inv` of
the reference proof, and `finish_exhausted` concludes that a completed
continuation started from input in shape returns no error other than
`exhausted`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.MatrixErrors
open Hex.Groebner Hex.Groebner.MatrixState Rows Step Elimination Std.Do

/-- Shape facts about the input of a continuation that rule out every
`dimensions` failure, together with the validity of every input row. -/
structure Shape (s : State) : Prop where
  columns : s.columns ≤ 4294967295
  rows : total s ≤ 4294967295
  workspace : s.columns * (s.field.width.bytes + 4) < USize.size
  sugars : s.sugars.isEmpty = true ∨ s.sugars.size = total s
  valid : AllValid s

/-- Remaining per-row quanta cover the current scan or gather, and a terminal
failure is an exhaustion. -/
def Fuel (s : State) : Prop :=
  match s.phase with
  | .scan => 1 ≤ s.quanta ∧ scanCost s.columns s.scan ≤ 4096 * (s.quanta - 1) ∧
      s.scan.chargedUntil ≤ s.columns ∧ s.scan.factor.toNat < s.field.modulus.toNat
  | .gather => 1 ≤ s.quanta ∧ s.gather.cursor ≤ s.scan.last + 1 ∧
      s.scan.last + 1 - s.gather.cursor ≤ 4096 * (s.quanta - 1)
  | .done => ∀ e, s.result = some (.error e) → ∃ r, e = .exhausted r ∧ r ≠ .traceNodes
  | _ => True

/-- Postcondition of a phase: the successor keeps its fuel whenever it satisfies
the semantic invariant, and every failure is an exhaustion. -/
abbrev Safe : Post PUnit :=
  (fun _ st => ⌜Inv st → Fuel st⌝, fun e _ => ⌜∃ r, e = .exhausted r ∧ r ≠ .traceNodes⌝, PUnit.unit)

theorem lift_error {α : Type} {a : Matrix.Work α} (ha : OnlyExhaustion a) {st : MatrixStats}
    {e : MatrixError} {st' : MatrixStats} (h : a.run st = (.error e, st')) :
    ∃ r, e = .exhausted r ∧ r ≠ .traceNodes := ha st e st' h

set_option linter.deprecated.syntax false in
theorem step_check (s : State) (hphase : s.phase = .check) (hshape : Shape s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜st = s⌝) Safe := by
  unfold step
  mvcgen
  all_goals subst_vars
  all_goals simp_all [Fuel]
  all_goals
    rcases hshape with ⟨h1, h2, -, h3, -⟩
    simp only [total] at h2 h3
    rcases h3 with h3 | h3 <;> (try simp_all) <;> omega

set_option linter.deprecated.syntax false in
theorem step_validate (s : State) (hphase : s.phase = .validate) (hshape : Shape s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜st = s⌝) Safe := by
  unfold step
  mvcgen
  all_goals subst_vars
  all_goals simp_all [Fuel]
  simp only [liftPre]
  split
  · rename_i r st hr
    mvcgen
    simp +zetaDelta [Fuel, hphase]
  · rename_i e st hr
    exact lift_error (OnlyExhaustion.validate _ _ _ _ _ (hshape.valid _ (by simpa [total] using ‹_›))) hr

set_option linter.deprecated.syntax false in
theorem step_workspace (s : State) (hphase : s.phase = .workspace) (hshape : Shape s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜st = s⌝) Safe := by
  unfold step work
  mvcgen
  all_goals subst_vars
  all_goals simp_all
  · exfalso
    exact absurd hshape.workspace (by simp only [Nat.not_lt]; assumption)
  · simp only [liftPre]
    split
    · rename_i r st hr
      mvcgen
      simp only [liftPre]
      split
      · rename_i r' st' hr'
        mvcgen
        simp +zetaDelta [Fuel]
      · rename_i e st' hr'
        exact lift_error (OnlyExhaustion.work _ _) hr'
    · rename_i e st hr
      exact lift_error (OnlyExhaustion.packedBytes _ _) hr

set_option linter.deprecated.syntax false in
theorem step_order (s : State) (hphase : s.phase = .order) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜st = s⌝) Safe := by
  unfold step work
  mvcgen
  all_goals subst_vars
  all_goals simp_all
  · simp only [liftPre]
    split
    · rename_i r st hr
      simp +zetaDelta only [order_forIn, wp_pure]
      mvcgen
      simp +zetaDelta [Fuel]
    · rename_i e st hr
      exact lift_error (OnlyExhaustion.work _ _) hr
  · simp +zetaDelta [Fuel]

theorem fuel_entry (C f : Nat) :
    (C - f) * (C + 2) ≤ 4096 * ((C * (C + 2) + 4095) / 4096 + 1 - 1) := by
  have : (C - f) * (C + 2) ≤ C * (C + 2) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  omega

/-- A freshly started scan has the full per-row fuel. -/
theorem fuel_scan_entry (st : State) (hph : st.phase = .scan) (hI : Inv st)
    (hq : st.quanta = scanFuel st.columns) (hp : st.scan.pending = 0)
    (hcu : st.scan.chargedUntil = st.scan.column) (hfa : st.scan.factor = 0) : Fuel st := by
  simp only [Elimination.Inv, hph] at hI
  have hsi := hI.2.2.2.2.2.2
  simp only [Fuel, hph, hq, scanFuel, scanCost, hp, ite_true, hcu, hfa]
  have hp2 := modulus_two st.field
  refine ⟨by omega, fuel_entry _ _, hsi.column_le, by simp; omega⟩

set_option linter.deprecated.syntax false in
theorem step_input (s : State) (hphase : s.phase = .input) (hshape : Shape s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜st = s⌝) Safe := by
  unfold step work install zeroRow completeRow isTarget takeDense
  mvcgen
  all_goals subst_vars
  all_goals try (simp only [hphase, reduceCtorEq] at *; done)
  · intro _; simp [Fuel]
  · simp only [liftPre]
    split
    · rename_i r st hr
      mvcgen
      · intro _; simp +zetaDelta [Fuel]
      · simp only [liftPre]
        split
        · rename_i inv st2 hr2
          mvcgen
          simp only [liftPre]
          split
          · rename_i out st3 hr3
            mvcgen
            all_goals (intro _; simp +zetaDelta [Fuel])
          · rename_i e st3 hr3
            exact lift_error (OnlyExhaustion.scaleSparse _ _ _ _) hr3
        · rename_i e st2 hr2
          exact lift_error (OnlyExhaustion.inverse _ _ _) hr2
      · simp only [liftPre]
        split
        · rename_i u st2 hr2
          simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
          mvcgen
          intro hI
          exact fuel_scan_entry _ (by simp +zetaDelta) hI (by simp +zetaDelta)
            (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta)
        · rename_i e st2 hr2
          exact lift_error (OnlyExhaustion.work _ _) hr2
    · rename_i e st hr
      exact lift_error (OnlyExhaustion.work _ _) hr

/-- A scan suspended at a quantum boundary keeps enough fuel. -/
theorem fuel_scan_step (st : State) (hph : st.phase = .scan) {q c0 : Nat}
    (hq : st.quanta = q - 1) (hq1 : q ≠ 1) (hq0 : 1 ≤ q)
    (hcost : scanCost st.columns st.scan + 4096 ≤ c0) (hc0 : c0 ≤ 4096 * (q - 1))
    (hcu : st.scan.chargedUntil ≤ st.columns)
    (hfa : st.scan.factor.toNat < st.field.modulus.toNat) : Fuel st := by
  simp only [Fuel, hph, hq]
  refine ⟨by omega, by omega, hcu, hfa⟩

/-- A freshly started gather has the full per-row fuel. -/
theorem fuel_gather_entry (st : State) (hph : st.phase = .gather) (hI : Inv st)
    (hq : st.quanta = (st.scan.last + 1 - st.gather.cursor + 4095) / 4096 + 1)
    (hc : st.gather.cursor = st.leading) : Fuel st := by
  simp only [Elimination.Inv, hph] at hI
  obtain ⟨d, -, -, -, -, -, -, hle, -⟩ := hI.2.2.2.2.2.2
  simp only [Fuel, hph, hq, hc]
  refine ⟨by omega, by omega, by omega⟩

set_option linter.deprecated.syntax false in
theorem step_scan (s : State) (hphase : s.phase = .scan) (hinv : Inv s) (hfuel : Fuel s)
    (hshape : Shape s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜st = s⌝) Safe := by
  simp only [Elimination.Inv, hphase] at hinv
  obtain ⟨_, hvalid, hcore, hscan⟩ := hinv
  simp only [Fuel, hphase] at hfuel
  obtain ⟨hq, hcost, hcu, hfa⟩ := hfuel
  have hsz : s.scan.dense.size = s.columns * s.field.width.bytes := hscan.2.2.2.size
  have hout := scanRows_spec s.field s.columns s.slots s.nativePivots s.densePivots false s.scan
    (s.limits.work - s.stats.work) hsz
  have hS : ∀ i < s.nativePivots.size, rowVec s.field (nativeRow s.nativePivots[i]!) ∈ pivotSpan s := by
    intro i hi
    have hi' : i < s.pivots.size := hcore.native_size ▸ hi
    rw [hcore.native i hi']
    exact Submodule.subset_span ⟨i, ⟨Nat.zero_le _, hi'⟩, rfl⟩
  have hcount : s.nativePivots.size ≤ 4294967295 := by
    have := hcore.native_size; have := hcore.size_le; have := hcore.bound; have := hscan.1
    simp only [total] at *; omega
  have hprog := scan_progress s.field s.columns s.slots s.nativePivots (pivotSpan s)
    (rowVec s.field (rowOf s)) s.scan (s.limits.work - s.stats.work) hcore.table hS hscan.2.2.2
    hshape.columns hcount hcu hfa
  generalize Native.Scan.portable s.field.modulus s.slots s.nativePivots s.scan 4096
    (s.limits.work - s.stats.work) 0 false = P at hout hprog
  unfold step work zeroRow completeRow isTarget takeScan
  mvcgen
  all_goals subst_vars
  all_goals try (simp only [hphase, reduceCtorEq] at *; done)
  case vc12.h_5.isTrue =>
    exfalso
    have h := ‹(_ == 0) = true›
    simp +zetaDelta only [beq_iff_eq] at h
    omega
  case vc13.h_5.isFalse =>
    simp only [liftPre]
    split
    · rename_i r st hr
      mvcgen
      all_goals try (refine ⟨_, rfl, ?_⟩; simp; done)
      case vc2.h_1.isFalse.isTrue =>
        exfalso
        simp +zetaDelta only [beq_iff_eq, bne_iff_ne, Bool.and_eq_true, ne_eq, decide_eq_true_eq] at *
        rcases hprog.1 with h | h | h <;> simp_all
      case vc3.h_1.isFalse.isFalse.isTrue =>
        exfalso
        simp +zetaDelta only [beq_iff_eq, bne_iff_ne, Bool.and_eq_true, ne_eq, decide_eq_true_eq] at *
        rcases hprog.1 with h | h | h <;> simp_all
      case vc4.h_1.isFalse.isFalse.isFalse.isTrue =>
        exfalso
        simp +zetaDelta only [beq_iff_eq, bne_iff_ne, Bool.and_eq_true, ne_eq, decide_eq_true_eq] at *
        have := (hprog.2 (by simp_all)).1
        simp_all
      case vc8.h_1.isFalse.isFalse.isFalse.isFalse.isFalse =>
        intro _
        simp +zetaDelta only [beq_iff_eq, bne_iff_ne, Bool.and_eq_true, ne_eq, decide_eq_true_eq] at *
        obtain ⟨h1, h2, h3⟩ := hprog.2 (by rcases hprog.1 with h | h | h <;> simp_all)
        exact fuel_scan_step _ (by simp +zetaDelta [hphase]) (by simp +zetaDelta)
          (fun h => by simp_all) hq (by simpa +zetaDelta using h1) hcost (by simpa +zetaDelta using h2)
          (by simpa +zetaDelta using h3)
      case vc5.h_1.isFalse.isFalse.isFalse.isFalse.isTrue.isTrue =>
        intro _; simp +zetaDelta [Fuel]
      case vc6.h_1.isFalse.isFalse.isFalse.isFalse.isTrue.isFalse.isTrue =>
        simp only [liftPre]
        split
        · rename_i r2 st2 hr2
          mvcgen
          intro hI
          exact fuel_gather_entry _ (by simp +zetaDelta) hI (by simp +zetaDelta) (by simp +zetaDelta)
        · rename_i e st2 hr2
          exact lift_error (OnlyExhaustion.work _ _) hr2
      case vc7.h_1.isFalse.isFalse.isFalse.isFalse.isTrue.isFalse.isFalse =>
        simp only [liftPre]
        split
        · rename_i inv st2 hr2
          mvcgen
          simp only [liftPre]
          split
          · rename_i r3 st3 hr3
            mvcgen
            intro hI
            exact fuel_gather_entry _ (by simp +zetaDelta) hI (by simp +zetaDelta) (by simp +zetaDelta)
          · rename_i e st3 hr3
            exact lift_error (OnlyExhaustion.work _ _) hr3
        · rename_i e st2 hr2
          exact lift_error (OnlyExhaustion.inverse _ _ _) hr2
    · rename_i e st hr
      exact lift_error (OnlyExhaustion.work _ _) hr

/-- A gather suspended at a quantum boundary keeps enough fuel. -/
theorem fuel_gather_step (st : State) (hph : st.phase = .gather) {q c stop : Nat}
    (hq : st.quanta = q - 1) (hq1 : q ≠ 1) (hq0 : 1 ≤ q)
    (hc : st.gather.cursor = c + 4096) (hle : st.gather.cursor ≤ stop)
    (hstop : st.scan.last + 1 = stop) (hrem : stop - c ≤ 4096 * (q - 1)) : Fuel st := by
  simp only [Fuel, hph, hq]
  refine ⟨by omega, by omega, by omega⟩

theorem inverse_bounds (s : State) (d : ℕ → ℕ)
    (hif : if s.independent = true ∧ s.reducers.size ≤ s.input then s.inverse = 1
      else d s.leading * s.inverse.toNat % s.field.modulus.toNat = 1 ∧
        s.inverse.toNat < s.field.modulus.toNat) :
    0 < s.inverse.toNat ∧ s.inverse.toNat < s.field.modulus.toNat := by
  have hp := modulus_two s.field
  split at hif
  · rw [hif]; exact ⟨by decide, by simp; omega⟩
  · obtain ⟨h1, h2⟩ := hif
    refine ⟨Nat.pos_of_ne_zero fun h => ?_, h2⟩
    rw [h, Nat.mul_zero, Nat.zero_mod] at h1
    exact absurd h1 (by decide)

set_option linter.deprecated.syntax false in
theorem step_gather (s : State) (hphase : s.phase = .gather) (hinv : Inv s) (hfuel : Fuel s)
    (hshape : Shape s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜st = s⌝) Safe := by
  simp only [Elimination.Inv, hphase] at hinv
  obtain ⟨_, hvalid, hcore, -, -, -, d, hdlt, -, -, -, -, -, -, hlast, -, hif, hgi⟩ := hinv
  simp only [Fuel, hphase] at hfuel
  obtain ⟨hq, hcur, hrem⟩ := hfuel
  have hf := inverse_bounds s d hif
  have hprog := gather_progress s.field s.columns d s.leading s.gather (s.scan.last + 1)
    (s.limits.outputEntries - s.stats.outputEntries) (s.limits.packedBytes - s.stats.packedBytes)
    (s.limits.work - s.stats.work) s.inverse hf.1 hf.2 hgi hdlt (by omega) hcur hshape.workspace
    hshape.columns
  unfold step work install completeRow isTarget takeGather
  mvcgen
  all_goals subst_vars
  all_goals try (simp only [hphase, reduceCtorEq] at *; done)
  case vc14.h_6.isTrue =>
    exfalso
    have h := ‹(_ == 0) = true›
    simp +zetaDelta only [beq_iff_eq] at h
    omega
  case vc15.h_6.isFalse =>
    simp only [liftPre]
    split
    · rename_i r1 st1 hr1
      mvcgen
      simp only [liftPre]
      split
      · rename_i r2 st2 hr2
        mvcgen
        simp only [liftPre]
        split
        · rename_i r3 st3 hr3
          mvcgen
          all_goals try (refine ⟨_, rfl, ?_⟩; simp; done)
          all_goals simp +zetaDelta only [beq_iff_eq, bne_iff_ne, Bool.and_eq_true, ne_eq,
            decide_eq_true_eq, Bool.false_eq_true, ite_false] at *
          case vc4.h_1.isFalse.isFalse.isFalse.isTrue =>
            exfalso; rcases hprog.1 with h | h | h | h | h <;> simp_all
          case vc5.h_1.isFalse.isFalse.isFalse.isFalse.isTrue =>
            exfalso; rcases hprog.1 with h | h | h | h | h <;> simp_all
          case vc6.h_1.isFalse.isFalse.isFalse.isFalse.isFalse.isTrue =>
            exfalso
            rename_i hcase
            obtain ⟨hs0, hq1⟩ := hcase
            obtain ⟨h1, h2⟩ := hprog.2 hs0
            rw [hq1] at hrem
            omega
          case vc9.h_1.isFalse.isFalse.isFalse.isFalse.isFalse.isFalse.isFalse =>
            intro _
            obtain ⟨h1, h2⟩ := hprog.2 (by rcases hprog.1 with h | h | h | h | h <;> simp_all)
            exact fuel_gather_step _ (by simp +zetaDelta [hphase]) (by simp +zetaDelta)
              (fun h => by simp_all) hq (by simpa +zetaDelta using h1) (by simpa +zetaDelta using h2)
              (by simp +zetaDelta) hrem
          all_goals (intro _; simp +zetaDelta [Fuel])
        · rename_i e st3 hr3
          exact lift_error (OnlyExhaustion.work _ _) hr3
      · rename_i e st2 hr2
        exact lift_error (OnlyExhaustion.packedBytes _ _) hr2
    · rename_i e st1 hr1
      exact lift_error (OnlyExhaustion.charge .outputEntries _ _ _ _ nofun) hr1

/-- Every phase of a continuation with valid input in shape fails only by
exhaustion, and a successful phase keeps enough fuel. -/
theorem step_safe (s : State) (hinv : Elimination.Inv s) (hfuel : Fuel s) (hshape : Shape s)
    (hphase : s.phase ≠ .done) :
    match (step false).run s with
    | (.ok _, out) => Elimination.Inv out → Fuel out
    | (.error e, _) => ∃ r, e = .exhausted r ∧ r ≠ .traceNodes := by
  have h : Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜st = s⌝) Safe := by
    cases hp : s.phase
    · exact step_check s hp hshape
    · exact step_validate s hp hshape
    · exact step_workspace s hp hshape
    · exact step_input s hp hshape
    · exact step_scan s hp hinv hfuel hshape
    · exact step_gather s hp hinv hfuel hshape
    · exact step_order s hp
    · exact absurd hp hphase
  rw [Triple.iff] at h
  have result := h s rfl
  cases hr : (step false).run s with
  | mk value st =>
    change step false s = (value, st) at hr
    cases value <;> simpa [Std.Do.WP.wp, ExceptT.run, StateT.run, Id.run, Pure.pure, hr] using result

/-- The shape facts depend only on the identity of a continuation. -/
theorem shape_identity {s t : State} (h : t.identity = s.identity) (hs : Shape s) : Shape t := by
  simp only [State.identity, Prod.mk.injEq] at h
  obtain ⟨hf, -, hc, hr, ht, hsg, -⟩ := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp_all [total, AllValid]

/-- The invariant carried through the continuation by the error proof. -/
def Good (s : State) : Prop := Elimination.Inv s ∧ Fuel s ∧ Shape s

theorem phase_good (s : State) (h : Good s) : Good (advancePhase s false) := by
  obtain ⟨hinv, hfuel, hshape⟩ := h
  have hid : (advancePhase s false).identity = s.identity := by
    have := next_identity s
    rw [next_spec] at this
    exact this
  refine ⟨Elimination.phase_inv s hinv, ?_, shape_identity hid hshape⟩
  by_cases hdone : s.phase = .done
  · have : (s.phase == .done) = true := by rw [hdone]; rfl
    simpa [advancePhase, this, Id.run, Pure.pure] using hfuel
  · have : (s.phase == .done) = false := by
      cases h : s.phase <;> simp_all <;> rfl
    have hs := step_safe s hinv hfuel hshape hdone
    have hi := Elimination.phase_inv s hinv
    cases hr : (step false).run s with
    | mk r out =>
      rw [hr] at hs
      change step false s = (r, out) at hr
      cases r with
      | ok u =>
        simp only [advancePhase, Id.run, ExceptT.run, this, hr] at hi ⊢
        exact hs hi
      | error e =>
        simp only [advancePhase, Id.run, ExceptT.run, this, hr]
        simp only [Fuel, Pure.pure]
        intro e' he'
        cases he'
        exact hs

set_option linter.deprecated.syntax false in
theorem advance_good_spec (s : State) (steps : Nat) (h : Good s) :
    Triple (m := Id) (advanceWith s steps false) ⌜True⌝
      (PostCond.noThrow fun out => ⌜Good out⌝) := by
  unfold advanceWith
  dsimp only [Id.run]
  mvcgen invariants
  · ⟨fun ⟨_, out⟩ => ⌜Good out⌝, ExceptConds.false⟩
  all_goals simp_all [phase_good]

theorem advance_good (s : State) (steps : Nat) (h : Good s) : Good (advancePortable s steps) :=
  (advance_good_spec s steps h) True.intro

set_option linter.deprecated.syntax false in
theorem finish_good_spec (s : State) (quantum : Nat) (h : Good s) :
    Triple (m := Id) (finishState quantum s false) ⌜True⌝
      (PostCond.noThrow fun out => ⌜Good out⌝) := by
  unfold finishState
  dsimp only [Id.run]
  mvcgen invariants
  · ⟨fun ⟨_, out⟩ => ⌜Good out⌝, ExceptConds.false⟩
  all_goals simp_all [advance_good]

/-- Input of an elimination on which none of the kernel's `dimensions` checks
fails: at most `2^32 - 1` columns and input rows, an addressable dense
workspace, sugar labels that are absent or one per input row, and valid rows. -/
public structure Admissible (field : PrimeField) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) : Prop where
  column_bound : columns ≤ 4294967295
  row_bound : reducers.size + targets.size ≤ 4294967295
  workspace : columns * (field.width.bytes + 4) < USize.size
  labels : sugars.isEmpty = true ∨ sugars.size = reducers.size + targets.size
  reducer_valid : ∀ r ∈ reducers, RowValid field columns r
  target_valid : ∀ t ∈ targets, RowValid field columns t

theorem start_shape {field : PrimeField} {limits : MatrixLimits} {columns : Nat}
    {reducers targets : Array SparseRow} {sugars : Array Nat} {independent : Bool}
    (h : Admissible field columns reducers targets sugars) :
    Shape (start field limits columns reducers targets sugars independent) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro i hi
  change i < reducers.size + targets.size at hi
  change RowValid field columns (inputRow reducers targets i)
  unfold inputRow
  by_cases hr : i < reducers.size
  · rw [if_pos hr, getElem!_pos reducers i hr]
    exact h5 _ (Array.getElem_mem hr)
  · have ht : i - reducers.size < targets.size := by omega
    rw [if_neg hr, getElem!_pos targets _ ht]
    exact h6 _ (Array.getElem_mem ht)

/-- The completed portable continuation started from admissible input fails
only by exhaustion, for every completion quantum and all limits. -/
public theorem finish_exhausted (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool)
    (hinput : Admissible field columns reducers targets sugars)
    (quantum : Nat) (e : MatrixError)
    (h : (finishWith quantum (start field limits columns reducers targets sugars independent)
      false).1 = .error e) :
    ∃ r, e = .exhausted r ∧ r ≠ .traceNodes := by
  have hgood : Good (start field limits columns reducers targets sugars independent) :=
    ⟨Elimination.start_inv .., by simp [Fuel, start], start_shape hinput⟩
  have hfin := (finish_good_spec _ quantum hgood) True.intro
  have hsome := finishState_result _ quantum false (start_valid field limits columns reducers targets sugars independent)
  have hdone := finishState_done _ quantum false
    (start_geometry field limits columns reducers targets sugars independent)
  simp only [finishWith] at h
  generalize finishState quantum (start field limits columns reducers targets sugars independent)
    false = out at hfin hsome hdone h
  obtain ⟨-, hfuel, -⟩ := hfin
  simp only [Id.run] at hfuel
  simp only [Fuel, hdone] at hfuel
  cases hr : out.result with
  | none => simp [hr] at hsome
  | some x =>
    simp only [hr, Option.getD_some] at h
    exact hfuel e (by rw [hr, h])

end HexGroebnerTheory.Refines.MatrixErrors
