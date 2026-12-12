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
import HexGroebnerTheory.Refines.MatrixOrder

/-! Preservation of the semantic invariant by the setup and final phases. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Elimination
open Hex.Groebner Hex.Groebner.MatrixState Rows Step Std.Do

set_option linter.deprecated.syntax false in
theorem step_check (s : State) (hphase : s.phase = .check) (hinv : Inv s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜st = s⌝) (fun _ st => ⌜Inv st⌝, fun _ _ => ⌜True⌝, PUnit.unit) := by
  unfold step
  mvcgen
  all_goals subst_vars
  all_goals simp_all [Inv, Fresh, total]

set_option linter.deprecated.syntax false in
theorem step_validate (s : State) (hphase : s.phase = .validate) (hinv : Inv s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜st = s⌝) (fun _ st => ⌜Inv st⌝, fun _ _ => ⌜True⌝, PUnit.unit) := by
  unfold step
  mvcgen
  all_goals subst_vars
  all_goals simp_all
  · simp only [Inv, hphase] at hinv ⊢
    refine ⟨fun _ => hinv.1 Phase.noConfusion, hinv.2.1, hinv.2.2.1,
      fun i hi => hinv.2.2.2.2 i (by simp only [total] at hi ⊢; omega)⟩
  · simp only [liftPre]
    split
    · rename_i r stats hr
      simp only [Std.Do.WP.wp, MonadStateOf.modifyGet, ExceptT.run, ExceptT.lift, ExceptT.mk,
        monadLift, MonadLift.monadLift]
      simp only [Inv, hphase] at hinv ⊢
      have hvalid := validate_valid _ _ _ _ _ _ _ hr
      refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, by simp only [total] at *; omega, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact hinv.2.2.2.2 i hi
      · subst hi; exact hvalid
    · trivial

set_option linter.deprecated.syntax false in
theorem step_workspace (s : State) (hphase : s.phase = .workspace) (hinv : Inv s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜st = s⌝) (fun _ st => ⌜Inv st⌝, fun _ _ => ⌜True⌝, PUnit.unit) := by
  unfold step work
  mvcgen
  all_goals subst_vars
  all_goals simp_all +zetaDelta
  simp only [liftPre]
  split
  · rename_i r stats hr
    mvcgen
    simp only [liftPre]
    split
    · rename_i r stats' hr'
      simp only [wp_modifyGet]
      simp only [Inv, hphase, Fresh] at hinv
      obtain ⟨hres, ⟨hin, hpiv, hnat, hrem, hrank⟩, hbound, hvalid⟩ := hinv
      simp only [Inv, SPred.down_pure, CoreOf, hin, hpiv, hnat, hrem, hrank]
      refine ⟨fun _ => hres Phase.noConfusion, hvalid, core_empty _ _ _ _ _ hbound,
        by simp, ?_⟩
      intro j hj
      simp [cell, MatrixBytes.read_zeros]
    · trivial
  · trivial

theorem order_forIn (columns : Nat) (slots : ByteArray) (pivots : Array Pivot) :
    (forIn (List.range' 0 columns) (#[] : Array Pivot) (fun column acc =>
      if (Packed.read .u32 slots column).toNat = 0 then pure (ForInStep.yield acc)
      else pure (ForInStep.yield (acc.push pivots[(Packed.read .u32 slots column).toNat - 1]!))) :
        M (Array Pivot)) = pure (orderedPivots columns slots pivots) := by
  have body : ∀ column (acc : Array Pivot),
      (if (Packed.read .u32 slots column).toNat = 0 then pure (ForInStep.yield acc)
        else pure (ForInStep.yield (acc.push pivots[(Packed.read .u32 slots column).toNat - 1]!)) :
          M (ForInStep (Array Pivot))) =
      pure (ForInStep.yield (if (Packed.read .u32 slots column).toNat = 0 then acc
        else acc.push pivots[(Packed.read .u32 slots column).toNat - 1]!)) := by
    intro column acc; split <;> rfl
  simp only [body, List.forIn_pure_yield_eq_foldl]
  rfl

/-- The completed result of a continuation that has processed every input. -/
theorem order_done (s : State) (hvalid : AllValid s) (hcore : CoreOf s) (hinput : s.input = total s) :
    EliminationSpec s.field s.columns s.reducers s.targets s.independent
      (⟨if s.independent then #[] else orderedPivots s.columns s.slots s.pivots, s.rank, #[]⟩,
        s.remainders) := by
  simp only [CoreOf, hinput, total] at hcore
  exact order_spec s.field s.columns s.reducers s.targets s.independent s.slots s.pivots
    s.nativePivots s.remainders s.rank hvalid hcore

set_option linter.deprecated.syntax false in
theorem step_order (s : State) (hphase : s.phase = .order) (hinv : Inv s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜st = s⌝) (fun _ st => ⌜Inv st⌝, fun _ _ => ⌜True⌝, PUnit.unit) := by
  unfold step work
  mvcgen
  all_goals subst_vars
  all_goals simp_all +zetaDelta
  · simp only [liftPre]
    split
    · rename_i r stats hr
      simp only [order_forIn, wp_pure, wp_modifyGet]
      simp only [Inv, hphase] at hinv
      obtain ⟨hres, hvalid, hcore, hinput⟩ := hinv
      have spec := order_done _ hvalid hcore hinput
      simp only [Inv, SPred.down_pure]
      refine ⟨fun h => absurd rfl h, ?_⟩
      intro x hx
      simp only [Option.some.injEq, Except.ok.injEq] at hx
      subst hx
      exact ⟨by simpa [AllValid, total] using hvalid, by simpa [*] using spec⟩
    · trivial
  · simp only [Inv, hphase] at hinv
    obtain ⟨hres, hvalid, hcore, hinput⟩ := hinv
    have spec := order_done _ hvalid hcore hinput
    simp only [Inv]
    refine ⟨fun h => absurd rfl h, ?_⟩
    intro x hx
    simp only [Option.some.injEq, Except.ok.injEq] at hx
    subst hx
    exact ⟨by simpa [AllValid, total] using hvalid, by simpa [*] using spec⟩

end HexGroebnerTheory.Refines.Elimination
