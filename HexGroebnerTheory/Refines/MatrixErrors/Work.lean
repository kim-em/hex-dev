/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.MatrixArith
import all HexGroebnerTheory.Refines.MatrixArith
public import Std.Do
meta import Std.Tactic.Do

@[expose] public section

/-! Charged reference actions fail only by exhaustion.

`OnlyExhaustion a` says every failure of the matrix action `a` is a
`MatrixError.exhausted`. Charges, inversion and sparse scaling do so
on every input; validation does so on valid rows. -/

noncomputable section

namespace HexGroebnerTheory.Refines.MatrixErrors
open Hex.Groebner Rows Std.Do

/-- Every failure of `a` reports exhaustion of a resource other than trace
nodes. -/
def OnlyExhaustion {α : Type} (a : Matrix.Work α) : Prop :=
  ∀ st e st', a.run st = (.error e, st') → ∃ r, e = .exhausted r ∧ r ≠ .traceNodes

theorem OnlyExhaustion.charge (resource : Resource) (amount limit : Nat)
    (getCount : MatrixStats → Nat) (setCount : MatrixStats → Nat → MatrixStats)
    (hr : resource ≠ .traceNodes) :
    OnlyExhaustion (Matrix.charge resource amount limit getCount setCount) := by
  intro st e st' h
  rw [Matrix.charge_run] at h
  split at h
  · cases h; exact ⟨_, rfl, hr⟩
  · cases h

theorem OnlyExhaustion.work (limits : MatrixLimits) (n : Nat) : OnlyExhaustion (Matrix.work limits n) :=
  OnlyExhaustion.charge _ _ _ _ _ nofun

theorem OnlyExhaustion.packedBytes (limits : MatrixLimits) (n : Nat) :
    OnlyExhaustion (Matrix.packedBytes limits n) :=
  OnlyExhaustion.charge _ _ _ _ _ nofun

set_option linter.deprecated.syntax false in
private theorem validate_triple (field : PrimeField) (limits : MatrixLimits) (columns index : Nat)
    (row : SparseRow) (hrow : RowValid field columns row) :
    Triple (m := Matrix.Work) (ps := .except MatrixError (.arg MatrixStats .pure))
      (Matrix.validate field limits columns index row) (fun _ => ⌜True⌝)
      (fun _ _ => ⌜True⌝, fun e _ => ⌜∃ r, e = .exhausted r ∧ r ≠ .traceNodes⌝, PUnit.unit) := by
  unfold Matrix.validate Matrix.work Matrix.packedBytes Matrix.charge
  mvcgen invariants
  · (fun ⟨cursor, previous⟩ _ =>
      ⌜previous = (if cursor.prefix.length = 0 then none else some (column row (cursor.prefix.length - 1)))⌝,
      fun e _ => ⌜∃ r, e = .exhausted r ∧ r ≠ .traceNodes⌝, PUnit.unit)
  all_goals simp +zetaDelta only [beq_iff_eq, gt_iff_lt, List.length_append, List.length_cons,
    List.length_nil, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq, not_or] at *
  all_goals try (refine ⟨_, rfl, ?_⟩; simp; done)
  case vc2.isFalse.isTrue =>
    exfalso
    have h4 := hrow.columns_size
    have hsz := hrow.coefficients_size
    rcases ‹_ ∨ _› with h | h
    · exact h (by simp only [SparseRow.size] at h4 ⊢; omega)
    · exact h hsz
  case vc6.step.isTrue =>
    exfalso
    obtain ⟨hc, hlt⟩ := range_cursor _ _ _ _ ‹_›
    have := hrow.column_lt _ (hc ▸ hlt)
    simp only [column] at this
    omega
  case vc7.step.isFalse.h_1.isTrue =>
    exfalso
    obtain ⟨hc, hlt⟩ := range_cursor _ _ _ _ ‹_›
    subst hc
    exact prev_contra field columns row hrow _ _ hlt ‹_› ‹_›
  case vc8.step.isFalse.h_1.isFalse.isTrue =>
    exfalso
    obtain ⟨hc, hlt⟩ := range_cursor _ _ _ _ ‹_›
    have h1 := hrow.coeff_pos _ (hc ▸ hlt)
    have h2 := hrow.coeff_lt _ (hc ▸ hlt)
    simp only [coeff] at h1 h2
    rcases ‹_ ∨ _› with h | h
    · rw [h] at h1; simp at h1
    · rw [ge_iff_le, UInt64.le_iff_toNat_le] at h; omega
  case vc10.step.isFalse.h_2.isTrue =>
    exfalso
    obtain ⟨hc, hlt⟩ := range_cursor _ _ _ _ ‹_›
    have h1 := hrow.coeff_pos _ (hc ▸ hlt)
    have h2 := hrow.coeff_lt _ (hc ▸ hlt)
    simp only [coeff] at h1 h2
    rcases ‹_ ∨ _› with h | h
    · rw [h] at h1; simp at h1
    · rw [ge_iff_le, UInt64.le_iff_toNat_le] at h; omega
  all_goals
    obtain ⟨hc, -⟩ := range_cursor _ _ _ _ ‹_›
    subst hc
    simp [column]


theorem OnlyExhaustion.validate (field : PrimeField) (limits : MatrixLimits) (columns index : Nat)
    (row : SparseRow) (hrow : RowValid field columns row) :
    OnlyExhaustion (Matrix.validate field limits columns index row) :=
  fun st e st' h => error_of_triple _ (fun e => ∃ r, e = .exhausted r ∧ r ≠ .traceNodes)
    (validate_triple field limits columns index row hrow) st st' e h

theorem OnlyExhaustion.bind {α β : Type} {a : Matrix.Work α} {f : α → Matrix.Work β}
    (ha : OnlyExhaustion a) (hf : ∀ x, OnlyExhaustion (f x)) : OnlyExhaustion (a >>= f) := by
  intro st e st' h
  cases hr : a.run st with
  | mk r s =>
    change a st = (r, s) at hr
    cases r with
    | ok x =>
      have : (a >>= f).run st = (f x).run s := by
        change (a >>= f) st = _
        simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, StateT.bind, hr]
        rfl
      exact hf x s e st' (this ▸ h)
    | error e' =>
      have : (a >>= f).run st = (.error e', s) := by
        change (a >>= f) st = _
        simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, StateT.bind, hr]
        rfl
      rw [this] at h
      injection h with h1 h2
      injection h1 with h1
      subst h1
      exact ha st _ _ hr

theorem OnlyExhaustion.pure {α : Type} (x : α) : OnlyExhaustion (pure x : Matrix.Work α) := by
  intro st e st' h
  cases h

/-- Validation of valid input rows fails only by exhaustion. -/
theorem OnlyExhaustion.validateRows (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (native : Bool)
    (hvalid : ∀ i < reducers.size + targets.size,
      RowValid field columns (if i < reducers.size then reducers[i]! else targets[i - reducers.size]!)) :
    OnlyExhaustion (Matrix.validateRows field limits columns reducers targets native) := by
  rw [← Matrix.validateFrom_zero field limits columns reducers targets native]
  suffices ∀ n c, reducers.size + targets.size - c = n →
      OnlyExhaustion (Matrix.validateFrom field limits columns reducers targets c) from this _ 0 rfl
  intro n
  induction n with
  | zero =>
    intro c hc
    rw [Matrix.validateFrom_of_le _ _ _ _ _ _ (by omega)]
    exact OnlyExhaustion.pure _
  | succ n ih =>
    intro c hc
    rw [Matrix.validateFrom_succ _ _ _ _ _ _ (by omega)]
    exact OnlyExhaustion.bind (OnlyExhaustion.validate _ _ _ _ _ (hvalid c (by omega)))
      fun _ => ih (c + 1) (by omega)

set_option linter.deprecated.syntax false in
private theorem inverse_triple (field : PrimeField) (limits : MatrixLimits) (a : UInt64) :
    Triple (m := Matrix.Work) (ps := .except MatrixError (.arg MatrixStats .pure))
      (Matrix.inverse field field.barrett limits a) (fun _ => ⌜True⌝)
      (fun _ _ => ⌜True⌝, fun e _ => ⌜∃ r, e = .exhausted r ∧ r ≠ .traceNodes⌝, PUnit.unit) := by
  unfold Matrix.inverse Matrix.inverseWith Matrix.work Matrix.charge
  mvcgen invariants
  · (fun _ _ => ⌜True⌝, fun e _ => ⌜∃ r, e = .exhausted r ∧ r ≠ .traceNodes⌝, PUnit.unit)
  all_goals simp_all

theorem OnlyExhaustion.inverse (field : PrimeField) (limits : MatrixLimits) (a : UInt64) :
    OnlyExhaustion (Matrix.inverse field field.barrett limits a) :=
  fun st e st' h => error_of_triple _ (fun e => ∃ r, e = .exhausted r ∧ r ≠ .traceNodes)
    (inverse_triple field limits a) st st' e h

set_option linter.deprecated.syntax false in
private theorem scaleSparse_triple (field : PrimeField) (limits : MatrixLimits) (row : SparseRow)
    (inv : UInt64) :
    Triple (m := Matrix.Work) (ps := .except MatrixError (.arg MatrixStats .pure))
      (Matrix.scaleSparse field field.barrett limits row inv) (fun _ => ⌜True⌝)
      (fun _ _ => ⌜True⌝, fun e _ => ⌜∃ r, e = .exhausted r ∧ r ≠ .traceNodes⌝, PUnit.unit) := by
  unfold Matrix.scaleSparse Matrix.work Matrix.packedBytes Matrix.charge
  mvcgen invariants
  · (fun _ _ => ⌜True⌝, fun e _ => ⌜∃ r, e = .exhausted r ∧ r ≠ .traceNodes⌝, PUnit.unit)
  all_goals simp_all

theorem OnlyExhaustion.scaleSparse (field : PrimeField) (limits : MatrixLimits) (row : SparseRow)
    (inv : UInt64) : OnlyExhaustion (Matrix.scaleSparse field field.barrett limits row inv) :=
  fun st e st' h => error_of_triple _ (fun e => ∃ r, e = .exhausted r ∧ r ≠ .traceNodes)
    (scaleSparse_triple field limits row inv) st st' e h

end HexGroebnerTheory.Refines.MatrixErrors
