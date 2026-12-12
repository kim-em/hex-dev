/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Solve.ColumnMap
public import HexGroebnerTheory.Refines.Solve.Errors
public import HexGroebnerTheory.Refines.Thresholds.Need
import all HexGroebnerTheory.Refines.Solve.Errors
import all HexGroebnerTheory.Refines.Solve.Run
import all HexGroebner.Symbolic
import all HexGroebner.Runtime

/-! Stability of the matrix translation `SymbolicMatrix.translate`.

`translate_fixed`: the translation is `Fixed` (`Settle.Solve.ColumnMap`): under
allowances with flags `f` that fit a requirement depending only on the matrix,
its outcome (the kernel input, or a hard cap) is the same, it leaves the
monomial table and support scratch unchanged, and its counters grow within the
requirement. The requirement covers the column-map build (`build_fixed`), each
row's lookup work and payload allocation, the target ordering, and the row and
entry counts as `matrixRows` and `matrixEntries`; the closing counter checks are
rewritten with `Fixed.guard` (`Fixed.checks`).

`translate_sums`: a successful translation's accumulated entry count is the
total size of its rows and its input byte count their total payload.
`translate_ok` turns this, with `SolveErrors.translate_bounds` and
`translate_admissible`, into `Translated` input on a valid symbolic matrix, and
`translate_stable` is the resulting `Stable` statement, for any invariant kept
by steps that leave the table and support scratch unchanged.

`SymbolicMatrix.Input` is private, so the declarations here are reached with
`import all`, as for `SolveErrors.translate_admissible`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner

namespace Fixed

/-- The closing checks of `translate`: the row and address caps are fixed, and
the matrix row and entry checks pass once the allowances fit the row and entry
counts. -/
theorem checks {α : Type} {f : Flags} (R E : Nat) (A : Prop) [Decidable A] (X : α)
    (K₁ K₂ K₃ K₄ : Workspace → Limits → PUnit → Hex.Groebner.Computation α) :
    Fixed f (fun L => (get : Hex.Groebner.Computation Workspace) >>= fun s =>
      if R > 4294967295 then MonadExcept.throw (ComputeError.representation .index) >>= K₁ s L
      else if A then MonadExcept.throw (ComputeError.representation .address) >>= K₂ s L
      else if s.statistics.matrixRows + R > L.matrixRows then
        MonadExcept.throw (ComputeError.exhausted .matrixRows) >>= K₃ s L
      else if s.statistics.matrixEntries + E > L.matrixEntries then
        MonadExcept.throw (ComputeError.exhausted .matrixEntries) >>= K₄ s L
      else Pure.pure X) := by
  refine guard { matrixRows := R, matrixEntries := E }
    (y := fun _ => if R > 4294967295 then MonadExcept.throw (ComputeError.representation .index)
      else if A then MonadExcept.throw (ComputeError.representation .address) else Pure.pure X)
    (by fixed_walk) fun s L _ hc => ?_
  have h1 := hc.matrixRows
  have h2 := hc.matrixEntries
  simp only at h1 h2
  have e : ∀ k : Workspace → Hex.Groebner.Computation α,
      ((get : Hex.Groebner.Computation Workspace) >>= k).run s = (k s).run s := fun _ => rfl
  rw [e]
  split
  · rfl
  split
  · rfl
  split
  · omega
  split
  · omega
  rfl

end Fixed

/-- One row encoding is fixed. -/
theorem row_fixed (f : Flags) (context : Context) (positions : ColumnMap) (p : Polynomial) :
    Fixed f (fun L => SymbolicMatrix.row context L positions p) := by
  unfold SymbolicMatrix.row
  fixed_walk
  refine Fixed.native ?_
  dsimp only
  generalize positions.encode p.support f.nativeRows = o
  cases o <;> fixed_walk

/-- **`translate` is fixed.** -/
theorem translate_fixed (f : Flags) (context : Context) (M : SymbolicMatrix) (independent : Bool) :
    Fixed f (fun L => SymbolicMatrix.translate context L M independent) := by
  unfold SymbolicMatrix.translate
  dsimp only
  fixed_walk [build_fixed f _, row_fixed f context _ _, Fixed.checks _ _ _ _ _ _ _ _]


/-! Accumulated entry and byte counts. -/

/-- Payload bytes of a row. -/
abbrev payload (r : SparseRow) : Nat := r.columns.size + r.coefficients.size

/-- The row loop of `translate` appends rows and adds their entries and payload
bytes to the accumulated counts, whatever rows it builds. -/
theorem sums_loop {γ : Type} (row : γ → Hex.Groebner.Computation SparseRow) (sug : γ → Nat)
    (xs : List γ) (init : Array SparseRow × Nat × Nat × Array Nat) (s : Workspace) :
    Holds ((forIn xs init fun p b => do
        let r ← row p
        pure (ForInStep.yield (b.1.push r, b.2.1 + r.size,
          b.2.2.1 + r.columns.size + r.coefficients.size, b.2.2.2.push (sug p)))).run s)
      (fun out _ => ∃ rs : List SparseRow, out.1.toList = init.1.toList ++ rs ∧
        out.2.1 = init.2.1 + (rs.map SparseRow.size).sum ∧
        out.2.2.1 = init.2.2.1 + (rs.map payload).sum) (fun _ _ => True) := by
  induction xs generalizing init s with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons, holds_bind, holds_bind]
    rcases (row x).run s with ⟨_ | r, s1⟩
    · trivial
    · rw [Solve.holds_ok, holds_pure]
      refine holds_mono (ih _ s1) ?_ (fun _ _ h => h)
      rintro out _ ⟨rs, h1, h2, h3⟩
      refine ⟨r :: rs, by simp [h1], by simp [h2]; omega, by simp [h3, payload]; omega⟩

/-- **Accumulated counts of `translate`.** A successful translation's entry
count is the total size of its rows, and its input byte count is their total
payload. -/
theorem translate_sums {context : Context} {limits : Limits} {M : SymbolicMatrix}
    {independent : Bool} {s s' : Workspace} {inp : SymbolicMatrix.Input}
    (h : (SymbolicMatrix.translate context limits M independent).run s = (.ok inp, s')) :
    inp.entries = ((inp.reducers.toList ++ inp.targets.toList).map SparseRow.size).sum ∧
      inp.inputBytes = ((inp.reducers.toList ++ inp.targets.toList).map payload).sum := by
  have H : Holds ((SymbolicMatrix.translate context limits M independent).run s)
      (fun inp _ =>
        inp.entries = ((inp.reducers.toList ++ inp.targets.toList).map SparseRow.size).sum ∧
        inp.inputBytes = ((inp.reducers.toList ++ inp.targets.toList).map payload).sum)
      (fun _ _ => True) := by
    unfold SymbolicMatrix.translate
    simp only [holds_bind, Solve.holds_ite, Solve.holds_throw, Solve.holds_get, holds_pure,
      ← Array.forIn_toList]
    split
    · trivial
    rcases (ColumnMap.build limits M.columns).run s with ⟨_ | m, s1⟩
    · trivial
    rw [Solve.holds_ok]
    refine holds_mono (sums_loop (fun x : SymbolicReducer =>
      SymbolicMatrix.row context limits m x.polynomial) (fun x => x.sugar) M.reducers.toList _ s1) ?_
      (fun _ _ h => h)
    rintro red s2 ⟨rs, hrs, hre, hrb⟩
    simp only [List.nil_append, Nat.zero_add] at hrs hre hrb
    have tail : ∀ (ordered : List BasisElement) s3,
        Holds ((forIn ordered (#[], red.2.1, red.2.2.1, red.2.2.2)
            fun (p : BasisElement) (b : Array SparseRow × Nat × Nat × Array Nat) => do
            let r ← SymbolicMatrix.row context limits m p.polynomial
            pure (ForInStep.yield (b.1.push r, b.2.1 + r.size,
              b.2.2.1 + r.columns.size + r.coefficients.size, b.2.2.2.push p.sugar))).run s3)
          (fun a s' =>
            if red.1.size + a.1.size > 4294967295 then True
            else if M.columns.size * (context.field.width.bytes + 4) ≥ USize.size then True
            else if s'.statistics.matrixRows + (red.1.size + a.1.size) > limits.matrixRows then True
            else if s'.statistics.matrixEntries + a.2.1 > limits.matrixEntries then True
            else a.2.1 = ((red.1.toList ++ a.1.toList).map SparseRow.size).sum ∧
              a.2.2.1 = ((red.1.toList ++ a.1.toList).map payload).sum)
          (fun _ _ => True) := by
      intro ordered s3
      refine holds_mono (sums_loop (fun x : BasisElement =>
        SymbolicMatrix.row context limits m x.polynomial) (fun x => x.sugar) ordered _ s3) ?_
        (fun _ _ h => h)
      rintro tg s4 ⟨ts, hts, hte, htb⟩
      simp only [List.nil_append] at hts hte htb
      split; · trivial
      split; · trivial
      split; · trivial
      split; · trivial
      simp only [List.map_append, List.sum_append, hrs, hts, hte, htb, hre, hrb]
      refine ⟨?_, ?_⟩ <;> trivial
    split
    · exact tail _ s2
    · exact holds_mono (holds_spend limits _ s2) (fun _ s3 _ => tail _ s3) (fun _ _ _ => trivial)
  exact H.ok h

/-- Sum of `g` over the entries of an array, by index. -/
theorem sum_getElem {β : Type} [Inhabited β] (g : β → Nat) (xs : Array β) :
    ∑ i ∈ Finset.range xs.size, g xs[i]! = (xs.toList.map g).sum := by
  rcases xs with ⟨l⟩
  simp only [List.size_toArray]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih]
    simp [Nat.add_comm]

/-- The entry count of the matrix input is the total size of its rows. -/
theorem entries_eq (reducers targets : Array SparseRow) :
    Thresholds.entries reducers targets =
      ((reducers.toList ++ targets.toList).map SparseRow.size).sum := by
  unfold Thresholds.entries Thresholds.rest Thresholds.entriesOf
  rw [← Finset.range_eq_Ico, Finset.sum_range_add, List.map_append, List.sum_append,
    ← sum_getElem, ← sum_getElem]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by
      simp [Elimination.inputRow, Finset.mem_range.mp hi]
  · exact Finset.sum_congr rfl fun i _ => by simp [Elimination.inputRow]

/-- On valid rows, the payload is the entry count times `4 + w`. -/
theorem payload_sum {field : PrimeField} {columns : Nat} {rows : List SparseRow}
    (h : ∀ r ∈ rows, Rows.RowValid field columns r) :
    (rows.map payload).sum = (rows.map SparseRow.size).sum * (4 + field.width.bytes) := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    have hr := h r (by simp)
    simp only [List.map_cons, List.sum_cons, payload, hr.columns_size, hr.coefficients_size,
      ih fun x hx => h x (by simp [hx])]
    ring

/-! Stability of `translate`. -/

/-- The facts about the kernel input built by `translate` that the matrix
kernel call needs: admissible input, the entry count of its rows, its payload
bytes, and one row per reducer and per target. -/
structure Translated (context : Context) (M : SymbolicMatrix) (inp : SymbolicMatrix.Input) :
    Prop where
  admissible : MatrixErrors.Admissible context.field M.columns.size inp.reducers inp.targets
    inp.sugars
  entries : inp.entries = Thresholds.entries inp.reducers inp.targets
  inputBytes : inp.inputBytes =
    Thresholds.entries inp.reducers inp.targets * (4 + context.field.width.bytes)
  reducers : inp.reducers.size = M.reducers.size
  targets : inp.targets.size = M.targets.size

/-- A successful translation of a valid symbolic matrix leaves the table and
support scratch unchanged and builds `Translated` input. -/
theorem translate_ok {context : Context} {limits : Limits} {M : SymbolicMatrix}
    {independent : Bool} {s s' : Workspace} {inp : SymbolicMatrix.Input}
    (h : (SymbolicMatrix.translate context limits M independent).run s = (.ok inp, s'))
    (hM : Solve.Valid context s.table M) : Frame s s' ∧ Translated context M inp := by
  obtain ⟨hf, -, -, -, hrr, ordered, hperm, -, htt, -⟩ :=
    SolveErrors.translate_bounds h hM.columns.nodup
      (fun r hr => Solve.ids_cover (hM.reducer_cover r hr))
      (fun t ht => Solve.ids_cover (hM.target_cover t ht))
  have ha := SolveErrors.translate_admissible h hM
  obtain ⟨he, hb⟩ := translate_sums h
  have hv : ∀ r ∈ inp.reducers.toList ++ inp.targets.toList,
      Rows.RowValid context.field M.columns.size r := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ha.reducer_valid r (by simpa using hr)
    · exact ha.target_valid r (by simpa using hr)
  refine ⟨hf, ha, by rw [he, entries_eq], by rw [hb, payload_sum hv, entries_eq], ?_, ?_⟩
  · simpa using hrr.length_eq.symm
  · simpa [hperm.length_eq] using htt.length_eq.symm

/-- **`translate` is stable**, for every invariant `P` preserved by any step
that leaves the monomial table and support scratch unchanged. The outcome is
fixed by the matrix and the flags (`translate_fixed`); the requirement covers
the column-map build, the row encodings and the target ordering, and the row
and entry counts as `matrixRows` and `matrixEntries`. -/
theorem translate_stable (context : Context) (f : Flags) (M : SymbolicMatrix)
    (independent : Bool) {P : Workspace → Prop}
    (hP : ∀ s s', s'.table = s.table → s'.support = s.support → P s → P s') :
    Stable f (fun s => P s ∧ Solve.Valid context s.table M)
      (fun L => SymbolicMatrix.translate context L M independent)
      (fun inp s' => (P s' ∧ Solve.Valid context s'.table M) ∧ Translated context M inp) :=
  (translate_fixed f context M independent).stable fun _ _ _ _ hs _ hrun => by
    obtain ⟨hf, ht⟩ := translate_ok hrun hs.2
    exact ⟨⟨hP _ _ hf.1 hf.2 hs.1, hf.1 ▸ hs.2⟩, ht⟩

/-- `translate_stable` with no further invariant. -/
theorem translate_stable_valid (context : Context) (f : Flags) (M : SymbolicMatrix)
    (independent : Bool) :
    Stable f (fun s => Solve.Valid context s.table M)
      (fun L => SymbolicMatrix.translate context L M independent)
      (fun inp s' => Solve.Valid context s'.table M ∧ Translated context M inp) :=
  (translate_fixed f context M independent).stable fun _ _ _ _ hs _ hrun => by
    obtain ⟨hf, ht⟩ := translate_ok hrun hs
    exact ⟨hf.1 ▸ hs, ht⟩

/--
info: '_private.HexGroebnerTheory.Refines.Settle.Solve.Translate.0.HexGroebnerTheory.Refines.Settle.translate_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms translate_stable

/--
info: '_private.HexGroebnerTheory.Refines.Settle.Solve.Translate.0.HexGroebnerTheory.Refines.Settle.translate_stable_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms translate_stable_valid

/--
info: '_private.HexGroebnerTheory.Refines.Settle.Solve.Translate.0.HexGroebnerTheory.Refines.Settle.translate_sums' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms translate_sums


end HexGroebnerTheory.Refines.Settle
