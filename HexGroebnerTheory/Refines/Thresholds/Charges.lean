/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.MatrixErrors.Work
import all HexGroebnerTheory.Refines.MatrixArith
public import Std.Do
meta import Std.Tactic.Do

@[expose] public section

/-! Charges of the elementary matrix actions.

`Runs limits a c` says that the action `a` succeeds from every counter state
with room for the cost `c` below `limits`, and grows each counter by at most
its part of `c`. Charges, Fermat inversion (at most 62 products for a prime
below `2^31`), sparse scaling and validation of a valid row satisfy it. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Thresholds
open Hex.Groebner Rows Std.Do

/-- Charges to the four bounded counters of a matrix call. -/
structure Cost where
  work : Nat := 0
  inputEntries : Nat := 0
  outputEntries : Nat := 0
  packedBytes : Nat := 0

/-- Room for the cost `c` above the counters `st` within `limits`. -/
def Fits (limits : MatrixLimits) (st : MatrixStats) (c : Cost) : Prop :=
  st.work + c.work ≤ limits.work ∧ st.inputEntries + c.inputEntries ≤ limits.inputEntries ∧
    st.outputEntries + c.outputEntries ≤ limits.outputEntries ∧
    st.packedBytes + c.packedBytes ≤ limits.packedBytes

/-- The counters `st'` exceed `st` by at most the cost `c`. -/
def Grows (st st' : MatrixStats) (c : Cost) : Prop :=
  st'.work ≤ st.work + c.work ∧ st'.inputEntries ≤ st.inputEntries + c.inputEntries ∧
    st'.outputEntries ≤ st.outputEntries + c.outputEntries ∧
    st'.packedBytes ≤ st.packedBytes + c.packedBytes

/-- The action succeeds whenever its cost fits, charging at most that cost. -/
def Runs {α : Type} (limits : MatrixLimits) (a : Matrix.Work α) (c : Cost) : Prop :=
  ∀ st, Fits limits st c → ∃ v st', a.run st = (.ok v, st') ∧ Grows st st' c

theorem runs_of_triple {α : Type} {limits : MatrixLimits} {a : Matrix.Work α} {c : Cost}
    (h : ∀ st0, Fits limits st0 c →
      Triple (m := Matrix.Work) (ps := .except MatrixError (.arg MatrixStats .pure)) a
        (fun st => ⌜st = st0⌝) (fun _ st => ⌜Grows st0 st c⌝, fun _ _ => ⌜False⌝, PUnit.unit)) :
    Runs limits a c := by
  intro st0 hfit
  have h := h st0 hfit
  rw [Triple.iff] at h
  have result := h st0 rfl
  cases hr : a.run st0 with
  | mk r st' =>
    change a st0 = (r, st') at hr
    cases r with
    | ok v =>
      refine ⟨v, st', rfl, ?_⟩
      simpa [Std.Do.WP.wp, ExceptT.run, StateT.run, Id.run, Pure.pure, hr] using result
    | error e =>
      simp [Std.Do.WP.wp, ExceptT.run, StateT.run, Id.run, Pure.pure, hr] at result

theorem Runs.grows {α : Type} {limits : MatrixLimits} {a : Matrix.Work α} {c : Cost}
    (h : Runs limits a c) {st st' : MatrixStats} {v : α} (hf : Fits limits st c)
    (hr : a.run st = (.ok v, st')) : Grows st st' c := by
  obtain ⟨v', st'', h1, h2⟩ := h st hf
  rw [hr] at h1
  cases h1
  exact h2

theorem Runs.not_error {α : Type} {limits : MatrixLimits} {a : Matrix.Work α} {c : Cost}
    (h : Runs limits a c) {st st' : MatrixStats} {e : MatrixError} (hf : Fits limits st c)
    (hr : a.run st = (.error e, st')) : False := by
  obtain ⟨v', st'', h1, -⟩ := h st hf
  rw [hr] at h1
  cases h1

set_option linter.deprecated.syntax false in
theorem runs_work (limits : MatrixLimits) (n : Nat) :
    Runs limits (Matrix.work limits n) { work := n } := by
  apply runs_of_triple
  intro st0 hfit
  unfold Matrix.work Matrix.charge
  mvcgen
  all_goals try dsimp only at *
  all_goals simp_all +zetaDelta [Fits, Grows]
  all_goals omega

set_option linter.deprecated.syntax false in
theorem runs_packedBytes (limits : MatrixLimits) (n : Nat) :
    Runs limits (Matrix.packedBytes limits n) { packedBytes := n } := by
  apply runs_of_triple
  intro st0 hfit
  unfold Matrix.packedBytes Matrix.charge
  mvcgen
  all_goals try dsimp only at *
  all_goals simp_all +zetaDelta [Fits, Grows]
  all_goals omega

set_option linter.deprecated.syntax false in
theorem runs_outputEntries (limits : MatrixLimits) (n : Nat) :
    Runs limits (Matrix.charge .outputEntries n limits.outputEntries (·.outputEntries)
      fun s n => { s with outputEntries := n }) { outputEntries := n } := by
  apply runs_of_triple
  intro st0 hfit
  unfold Matrix.charge
  mvcgen
  all_goals try dsimp only at *
  all_goals simp_all +zetaDelta [Fits, Grows]
  all_goals omega

theorem range_len {n cur : Nat} {pref suff : List Nat}
    (h : [:n].toList = pref ++ cur :: suff) : pref.length + suff.length + 1 = n := by
  have := congrArg List.length h
  simp [Std.Legacy.Range.toList] at this
  omega

theorem log2_bound (field : PrimeField) : field.modulus.toNat.log2 + 1 ≤ 31 := by
  have hb := field.bound
  by_cases h0 : field.modulus.toNat = 0
  · rw [h0]; decide
  · have := (Nat.log2_lt h0).2 hb
    omega

set_option linter.deprecated.syntax false in
/-- Fermat inversion charges at most two products per exponent bit. -/
theorem runs_inverse (field : PrimeField) (limits : MatrixLimits) (a : UInt64) :
    Runs limits (Matrix.inverse field field.barrett limits a) { work := 62 } := by
  apply runs_of_triple
  intro st0 hfit
  have hl := log2_bound field
  unfold Matrix.inverse Matrix.inverseWith Matrix.work Matrix.charge
  mvcgen invariants
  · (fun ⟨cursor, _⟩ st => ⌜st.work + 2 * (field.modulus.toNat.log2 + 1 - cursor.prefix.length) ≤
      st0.work + 62 ∧ cursor.prefix.length ≤ field.modulus.toNat.log2 + 1 ∧
      st.inputEntries = st0.inputEntries ∧ st.outputEntries = st0.outputEntries ∧
      st.packedBytes = st0.packedBytes⌝, fun _ _ => ⌜False⌝, PUnit.unit)
  all_goals try dsimp only at *
  all_goals simp_all +zetaDelta [Fits, Grows]
  all_goals try (have := range_len ‹_›)
  all_goals omega

set_option linter.deprecated.syntax false in
theorem prepare_bound (modulus : UInt64) (columns : Nat) (source : Native.Scan.Pivot)
    (workBudget bytesBudget : Nat) :
    Triple (m := Id) (Native.Dense.preparePortable modulus columns source workBudget bytesBudget)
      ⌜True⌝ (PostCond.noThrow fun out => ⌜out.work ≤ 53250 ∧ out.packedBytes ≤ 32768⌝) := by
  unfold Native.Dense.preparePortable
  dsimp only [Id.run]
  mvcgen invariants
  · PostCond.noThrow fun _ => ⌜True⌝
  all_goals simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or,
    Decidable.not_not, Nat.not_lt, Nat.not_le, gt_iff_lt] at *
  all_goals try omega
  all_goals
    obtain ⟨⟨⟨⟨⟨hm, -⟩, -⟩, -⟩, -⟩, -⟩ := ‹((((modulus = 2147483647 ∧ _) ∧ _) ∧ _) ∧ _) ∧ _›
    have hw : Native.width modulus.toNat = 4 := by rw [hm]; decide
    rw [hw] at *
    omega

/-- Optional dense preparation of one pivot charges at most `13 * 4096 + 2`
work and `8 * 4096` packed bytes, whatever the remaining allowances. -/
theorem preparePivot_bound (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (source : Native.Scan.Pivot) (stats : MatrixStats) :
    (Matrix.preparePivot field limits columns source stats).work ≤ 53250 ∧
      (Matrix.preparePivot field limits columns source stats).packedBytes ≤ 32768 := by
  unfold Matrix.preparePivot
  dsimp only
  split
  · simp
  · split
    · exact (prepare_bound field.modulus columns source _ _) True.intro
    · simp

/-- Cost of scaling a sparse row. -/
def scaleCost (row : SparseRow) : Cost :=
  { work := row.size, outputEntries := row.size,
    packedBytes := row.columns.size + row.coefficients.size }

/-- Cost of validating a row. -/
def validateCost (row : SparseRow) : Cost :=
  { work := 1 + row.size, inputEntries := row.size,
    packedBytes := row.columns.size + row.coefficients.size }

set_option linter.deprecated.syntax false in
theorem runs_scaleSparse (field : PrimeField) (limits : MatrixLimits) (row : SparseRow)
    (inv : UInt64) :
    Runs limits (Matrix.scaleSparse field field.barrett limits row inv) (scaleCost row) := by
  apply runs_of_triple
  intro st0 hfit
  simp only [scaleCost, Fits] at hfit ⊢
  unfold Matrix.scaleSparse Matrix.work Matrix.packedBytes Matrix.charge
  mvcgen invariants
  · PostCond.noThrow fun _ st => ⌜Grows st0 st (scaleCost row)⌝
  all_goals try dsimp only at *
  all_goals simp_all +zetaDelta [Grows, scaleCost]
  all_goals omega

set_option linter.deprecated.syntax false in
/-- Validation of a valid row charges one visit and its entries in work, its
entries in input entries and its payload in packed bytes. -/
theorem runs_validate (field : PrimeField) (limits : MatrixLimits) (columns index : Nat)
    (row : SparseRow) (hrow : RowValid field columns row) :
    Runs limits (Matrix.validate field limits columns index row) (validateCost row) := by
  apply runs_of_triple
  intro st0 hfit
  have h4 := hrow.columns_size
  have hsz := hrow.coefficients_size
  simp only [SparseRow.size] at h4 hsz
  unfold Matrix.validate Matrix.work Matrix.packedBytes Matrix.charge
  mvcgen invariants
  · (fun ⟨cursor, previous⟩ st =>
      ⌜previous = (if cursor.prefix.length = 0 then none else some (column row (cursor.prefix.length - 1))) ∧
        Grows st0 st (validateCost row)⌝,
      fun _ _ => ⌜False⌝, PUnit.unit)
  all_goals simp +zetaDelta only [beq_iff_eq, gt_iff_lt, List.length_append, List.length_cons,
    List.length_nil, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq, not_or, Fits, Grows,
    validateCost] at *
  all_goals try (subst_vars; omega)
  case vc2.isFalse.isTrue =>
    exfalso
    rcases ‹_ ∨ _› with h | h
    · exact h (by omega)
    · exact h hrow.coefficients_size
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
    exact prev_contra field columns row hrow _ _ hlt (‹some _ = _ ∧ _›).1 ‹_›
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
    try (obtain ⟨hc, -⟩ := range_cursor _ _ _ _ ‹_›; subst hc)
    refine ⟨by simp [column], ?_⟩
    try subst_vars
    omega


end HexGroebnerTheory.Refines.Thresholds
