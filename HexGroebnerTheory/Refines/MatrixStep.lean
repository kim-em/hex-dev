/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.MatrixState
public import HexGroebner.MatrixState
public import HexGroebnerTheory.Refines.MatrixRows

/-! Inversion lemmas for successful runs of the matrix continuation monad. -/

namespace HexGroebnerTheory.Refines.Step
open Hex.Groebner Hex.Groebner.MatrixState

abbrev M := ExceptT MatrixError (StateM State)

theorem bind_ok {α β : Type} {x : M α} {f : α → M β} {s out : State} {b : β}
    (h : (x >>= f).run s = (.ok b, out)) :
    ∃ a s', x.run s = (.ok a, s') ∧ (f a).run s' = (.ok b, out) := by
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind] at h ⊢
  cases hx : x s with
  | mk r s' =>
    rw [hx] at h
    cases r with
    | error e => exact absurd h (by simp only [pure, StateT.pure]; intro h'; cases h')
    | ok a => exact ⟨a, s', rfl, h⟩

theorem get_run (s : State) : (get : M State).run s = (.ok s, s) := rfl

theorem set_run (s t : State) : (set t : M PUnit).run s = (.ok ⟨⟩, t) := rfl

theorem modify_run (s : State) (f : State → State) : (modify f : M PUnit).run s = (.ok ⟨⟩, f s) := rfl

theorem pure_run {α : Type} (s : State) (a : α) : (pure a : M α).run s = (.ok a, s) := rfl

theorem throw_run {α : Type} (s : State) (e : MatrixError) :
    (throw e : M α).run s = (.error e, s) := rfl

theorem liftWork_ok {α : Type} (a : Matrix.Work α) (s out : State) (r : α)
    (h : (liftWork a).run s = (.ok r, out)) :
    a.run s.stats = (.ok r, out.stats) ∧ out = { s with stats := out.stats } := by
  simp only [liftWork, ExceptT.run, ExceptT.mk] at h
  cases ha : a s.stats with
  | mk res st =>
    rw [ha] at h
    cases h
    exact ⟨ha, rfl⟩

open Std.Do

abbrev Post (α : Type) := PostCond α (.except MatrixError (.arg State .pure))

/-- Exact weakest precondition of a lifted reference action. -/
def liftPre {α : Type} (action : Matrix.Work α) (post : Post α) :
    Assertion (.except MatrixError (.arg State .pure)) :=
  fun st => match action.run st.stats with
    | (.ok a, stats) => post.1 a { st with stats }
    | (.error e, stats) => post.2.1 e { st with stats }

@[spec] theorem liftWork_run {α : Type} (action : Matrix.Work α) (post : Post α) :
    Triple (m := M) (liftWork action) (liftPre action post) post := by
  simp only [Triple.iff]
  intro st h
  cases hr : action.run st.stats with
  | mk result out =>
    change action st.stats = (result, out) at hr
    cases result <;>
      simpa [Std.Do.WP.wp, ExceptT.run, StateT.run, Id.run, Pure.pure, liftPre, liftWork,
        ExceptT.mk, hr] using h

theorem wp_modifyGet (f : State → State) (Q : Post PUnit) (st : State) :
    wp⟦(MonadStateOf.modifyGet fun s => (PUnit.unit, f s) : M PUnit)⟧ Q st = Q.1 ⟨⟩ (f st) := rfl

theorem wp_pure {α : Type} (a : α) (Q : Post α) (st : State) :
    wp⟦(pure a : M α)⟧ Q st = Q.1 a st := rfl

set_option linter.deprecated.syntax false in
theorem step_check (s : State) (hphase : s.phase = .check) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜st = s⌝)
      (fun _ st => ⌜st = { s with phase := .validate }⌝, fun _ _ => ⌜True⌝, PUnit.unit) := by
  unfold step
  mvcgen
  all_goals (subst_vars; simp_all)

end HexGroebnerTheory.Refines.Step
