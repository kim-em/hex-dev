/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Solve.Pivots
public import HexGroebnerTheory.Refines.Dispatch
public import HexGroebner.Symbolic
import all HexGroebner.Symbolic
import all HexGroebner.Runtime

@[expose] public section

/-! Runs of the symbolic-matrix solver.

Each successful private step of `SymbolicMatrix.solve` is described in terms of
matrix rows: `translate` encodes the reducers and the (reordered) targets as
rows of their packed polynomials and builds one sugar per row; `interreduce`
returns an echelon form of the new pivots with no reducers; `decode` returns the
decoded polynomial of a row. Every step leaves the monomial table and support
scratch unchanged (`Frame`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Solve
open Hex.Groebner Rows Elimination

theorem holds_get_bind {α : Type} (f : Workspace → Hex.Groebner.Computation α) (s : Workspace)
    (Q : α → Workspace → Prop) (E : ComputeError → Workspace → Prop) :
    Holds ((get >>= f).run s) Q E ↔ Holds ((f s).run s) Q E := Iff.rfl

theorem holds_set_bind {α : Type} (s₁ : Workspace) (f : PUnit → Hex.Groebner.Computation α) (s : Workspace)
    (Q : α → Workspace → Prop) (E : ComputeError → Workspace → Prop) :
    Holds ((set s₁ >>= f).run s) Q E ↔ Holds ((f ()).run s₁) Q E := Iff.rfl

theorem holds_throw {α : Type} (e : ComputeError) (s : Workspace)
    (Q : α → Workspace → Prop) (E : ComputeError → Workspace → Prop) :
    Holds ((throw e : Hex.Groebner.Computation α).run s) Q E ↔ E e s := Iff.rfl

theorem holds_ite {α : Type} (c : Prop) [Decidable c] (x y : Hex.Groebner.Computation α) (s : Workspace)
    (Q : α → Workspace → Prop) (E : ComputeError → Workspace → Prop) :
    Holds ((if c then x else y).run s) Q E ↔ if c then Holds (x.run s) Q E else Holds (y.run s) Q E := by
  split <;> rfl

theorem holds_ok {α : Type} (a : α) (s : Workspace) (Q : α → Workspace → Prop)
    (E : ComputeError → Workspace → Prop) : Holds (.ok a, s) Q E ↔ Q a s := Iff.rfl

theorem holds_get (s : Workspace) (Q : Workspace → Workspace → Prop)
    (E : ComputeError → Workspace → Prop) :
    Holds ((get : Hex.Groebner.Computation Workspace).run s) Q E ↔ Q s s := Iff.rfl

theorem holds_set (s₁ s : Workspace) (Q : PUnit → Workspace → Prop)
    (E : ComputeError → Workspace → Prop) :
    Holds ((set s₁ : Hex.Groebner.Computation PUnit).run s) Q E ↔ Q () s₁ := Iff.rfl

private theorem holds_matrixOutcome {α : Type} (r : Except MatrixError α) (s : Workspace)
    (Q : α → Workspace → Prop) (E : ComputeError → Workspace → Prop)
    (hok : ∀ a, r = .ok a → Q a s) (herr : ∀ e, E e s) :
    Holds ((SymbolicMatrix.matrixOutcome r).run s) Q E := by
  cases r with
  | ok a => exact hok a rfl
  | error e =>
    cases e with
    | exhausted r => cases r <;> exact herr _
    | _ => exact herr _

private theorem holds_matrixLimits (limits : Limits) (columns : Nat) (reducers : Array SparseRow)
    (entries inputBytes : Nat) (s : Workspace)
    (Q : MatrixLimits → Workspace → Prop) (E : ComputeError → Workspace → Prop)
    (h : ∀ ml, Q ml s) :
    Holds ((SymbolicMatrix.matrixLimits limits columns reducers entries inputBytes).run s) Q E :=
  h _

/-- A successful back-substitution returns, in the order of its input rows, the
rows of an echelon form of the reversed input rows with no reducers, one pivot
per input row, keeping each input row's multiplier. -/
private theorem interreduce_ok {context : Context} {limits : Limits} {columns : Nat}
    {rows : Array (SparseRow × UInt64 × Nat)} {s s' : Workspace}
    {out : Array (SparseRow × UInt64 × Nat)}
    (h : (SymbolicMatrix.interreduce context limits columns rows).run s = (.ok out, s')) :
    Frame s s' ∧ ∃ E : Hex.Groebner.Echelon,
      EchelonSpec context.field columns #[] (rows.reverse.map (·.1)) E ∧ E.rows.size = rows.size ∧
      out = (rows.zip E.rows).map fun x => (x.2.row, x.1.2.1, x.2.sugar) := by
  have H : Holds ((SymbolicMatrix.interreduce context limits columns rows).run s)
      (fun out s' => Frame s s' ∧ ∃ E : Hex.Groebner.Echelon,
        EchelonSpec context.field columns #[] (rows.reverse.map (·.1)) E ∧ E.rows.size = rows.size ∧
        out = (rows.zip E.rows).map fun x => (x.2.row, x.1.2.1, x.2.sugar)) (fun _ _ => True) := by
    unfold SymbolicMatrix.interreduce
    refine holds_spend_bind _ _ _ _ (fun s1 h1 => ?_) (fun _ _ => trivial)
    simp only [holds_bind, holds_ite, holds_throw, holds_get, holds_set, holds_pure]
    split
    · trivial
    split
    · trivial
    refine holds_matrixLimits _ _ _ _ _ _ _ _ fun ml => ?_
    refine holds_matrixOutcome _ _ _ _ (fun E hE => ?_) (fun _ => trivial)
    split
    · trivial
    rename_i hsz
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hsz
    exact ⟨⟨h1.1, h1.2⟩, E, eliminateWith_spec _ _ _ _ _ _ _ E hE, hsz, rfl⟩
  exact H.ok h

theorem holds_allocate_lt {α : Type} (limits : Limits) (amount : Nat)
    (f : Unit → Hex.Groebner.Computation α) (s : Workspace) {Q : α → Workspace → Prop}
    {E : ComputeError → Workspace → Prop}
    (hok : ∀ s', Frame s s' → amount < USize.size → Holds ((f ()).run s') Q E)
    (herr : ∀ e s', E e s') :
    Holds ((Computation.allocate limits amount >>= f).run s) Q E := by
  by_cases hu : amount < USize.size
  · exact holds_allocate_bind limits amount f s (fun s' h => hok s' h hu) (fun e s' _ _ => herr e s')
  · unfold Computation.allocate
    simp only [holds_bind, holds_get, holds_ite, holds_throw]
    split
    · exact herr _ _
    · simp only [show amount ≥ USize.size by omega, ite_true]; exact herr _ _

/-- A successful decode of a valid row over ordered columns returns the
decoded polynomial, scaled back by the inverse multiplier when `monic` is off. -/
private theorem decode_ok {context : Context} {limits : Limits} {columns : Array Nat}
    {row : SparseRow} {multiplier : UInt64} {sugar : Nat} {monic : Bool} {s s' : Workspace}
    {b : BasisElement} (hcol : Ordered context s.table columns)
    (hv : RowValid context.field columns.size row)
    (hm : 0 < multiplier ∧ multiplier < context.field.modulus)
    (h : (SymbolicMatrix.decode context limits columns row multiplier sugar monic).run s =
      (.ok b, s')) :
    Frame s s' ∧ b.sugar = sugar ∧ Canonical context s.table b.polynomial ∧
      b.polynomial.size = row.size ∧
      (∀ k < row.size, b.polynomial.monomial k = columns[column row k]!) ∧
      denotePoly context s.table b.polynomial =
        (if monic then 1 else ((multiplier.toNat : ℕ) : K context.field)⁻¹) •
          rowPoly context s.table columns (rowVec context.field row) := by
  have hp : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
  have hdc := decoded_canonical hcol hv
  have hds := decoded_size hcol hv.column_lt
  have hdm := fun k (hk : k < row.size) => decoded_monomial hcol hv.column_lt hk
  have hdd := denote_decoded hcol hv.column_lt
  have H : Holds ((SymbolicMatrix.decode context limits columns row multiplier sugar monic).run s)
      (fun b s' => Frame s s' ∧ b.sugar = sugar ∧ Canonical context s.table b.polynomial ∧
        b.polynomial.size = row.size ∧
        (∀ k < row.size, b.polynomial.monomial k = columns[column row k]!) ∧
        denotePoly context s.table b.polynomial =
          (if monic then 1 else ((multiplier.toNat : ℕ) : K context.field)⁻¹) •
            rowPoly context s.table columns (rowVec context.field row)) (fun _ _ => True) := by
    unfold SymbolicMatrix.decode
    refine holds_spend_bind _ _ _ _ (fun s1 h1 => ?_) (fun _ _ => trivial)
    refine holds_allocate_bind _ _ _ _ (fun s2 h2 => ?_) (fun _ _ _ _ => trivial)
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
      Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, holds_bind,
      holds_pure, ← List.range_eq_range', holds_ite]
    split
    · rename_i hc
      refine ⟨h2.trans h1, by trivial, hdc, hds, hdm, ?_⟩
      change denotePoly context s.table (decoded columns row) = _
      rw [hdd]
      cases monic
      · simp only [Bool.false_or, beq_iff_eq] at hc
        simp [hc]
      · simp
    · rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hc
      obtain ⟨rfl, hc⟩ := hc
      refine holds_mono (inverse_holds context.field limits hm.1 hm.2 s2) ?_ (fun _ _ _ => trivial)
      rintro u s3 ⟨hu, hinv, h3⟩
      have hu0 : 0 < u := by
        refine UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun hz => ?_)
        rw [hz, Nat.cast_zero, mul_zero] at hinv
        exact zero_ne_one hinv
      refine holds_mono (scale_holds context limits hcol.arity hdc hu0 hu s3) ?_ (fun _ _ _ => trivial)
      rintro r s4 ⟨hr, h4⟩
      refine ⟨h4.trans (h3.trans (h2.trans h1)), by trivial, hr.canonical, hr.size.trans hds,
        fun k hk => (hr.monomial k).trans (hdm k hk), ?_⟩
      rw [hr.denote, hdd]
      simp only [Bool.false_eq_true, ite_false]
      congr 1
      exact eq_inv_of_mul_eq_one_right hinv
  exact H.ok h

/-- Loop rule for `for` loops over a list in the computation monad. -/
theorem holds_forIn' {α β : Type} (l : List α) (init : β)
    (f : α → β → Hex.Groebner.Computation (ForInStep β)) (I : List α → β → Workspace → Prop)
    (Q : β → Workspace → Prop) (E : ComputeError → Workspace → Prop)
    (hstep : ∀ x xs b s, I (x :: xs) b s → Holds ((f x b).run s)
      (fun step s' => match step with
        | .yield b' => I xs b' s'
        | .done b' => Q b' s') E)
    (hnil : ∀ b s, I [] b s → Q b s) (s : Workspace) (h : I l init s) :
    Holds ((forIn l init f).run s) Q E := by
  induction l generalizing init s with
  | nil => exact hnil _ _ h
  | cons x xs ih =>
    rw [List.forIn_cons, holds_bind]
    refine holds_mono (hstep x xs init s h) ?_ (fun _ _ h => h)
    intro step s' hs
    cases step with
    | done b => exact hs
    | yield b => exact ih b s' hs

/-- A successful row encoding of a support inside the columns is the row of the
polynomial. -/
private theorem row_ok {context : Context} {limits : Limits} {columns : Array Nat}
    {m : ColumnMap} {sb sb' : Workspace}
    (hb : (ColumnMap.build limits columns).run.run sb = (.ok m, sb')) (hnd : columns.toList.Nodup)
    (hcs : columns.size ≤ 4294967296) {p : Hex.Groebner.Polynomial}
    (hpres : ∀ id ∈ Support.ids p.support, id ∈ columns) (s : Workspace) :
    Holds ((SymbolicMatrix.row context limits m p).run s)
      (fun r s' => Frame s s' ∧ RowOf columns p r) (fun _ _ => True) := by
  unfold SymbolicMatrix.row
  refine holds_spend_bind _ _ _ _ (fun s1 h1 => ?_) (fun _ _ => trivial)
  refine holds_allocate_lt _ _ _ _ (fun s2 h2 hu => ?_) (fun _ _ => trivial)
  obtain ⟨bytes, he, henc⟩ := Columns.encode_some hb hnd hcs hu limits.nativeRows hpres
  simp only [he]
  exact ⟨h2.trans h1, henc, rfl⟩

/-- The row loop of `translate`: rows of the listed polynomials are appended in
order, and so are their sugars. -/
private theorem rows_loop {α : Type} {context : Context} {limits : Limits} {columns : Array Nat}
    {m : ColumnMap} {sb sb' : Workspace}
    (hb : (ColumnMap.build limits columns).run.run sb = (.ok m, sb')) (hnd : columns.toList.Nodup)
    (hcs : columns.size ≤ 4294967296) (pol : α → Hex.Groebner.Polynomial) (sug : α → Nat)
    (xs : List α) (hpres : ∀ x ∈ xs, ∀ id ∈ Support.ids (pol x).support, id ∈ columns)
    (init : Array SparseRow × Nat × Nat × Array Nat) (s : Workspace) :
    Holds ((forIn xs init fun p b => do
        let r ← SymbolicMatrix.row context limits m (pol p)
        pure (ForInStep.yield (b.1.push r, b.2.1 + r.size,
          b.2.2.1 + r.columns.size + r.coefficients.size, b.2.2.2.push (sug p)))).run s)
      (fun out s' => Frame s s' ∧ ∃ rs, out.1.toList = init.1.toList ++ rs ∧
        List.Forall₂ (fun x r => RowOf columns (pol x) r) xs rs ∧
        out.2.2.2.toList = init.2.2.2.toList ++ xs.map sug) (fun _ _ => True) := by
  induction xs generalizing init s with
  | nil => exact ⟨Frame.refl s, [], by simp, .nil, by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons, holds_bind, holds_bind]
    refine holds_mono (row_ok hb hnd hcs (hpres x (by simp)) s) ?_ (fun _ _ _ => trivial)
    rintro r s1 ⟨h1, hr⟩
    rw [holds_pure]
    refine holds_mono (ih (fun y hy => hpres y (by simp [hy])) _ s1) ?_ (fun _ _ h => h)
    rintro out s2 ⟨h2, rs, hrs, hall, hsug⟩
    refine ⟨h2.trans h1, r :: rs, by simp [hrs], .cons hr hall, by simp [hsug]⟩

/-- A successful translation encodes the reducers, and the targets in an order
that is a permutation of theirs (their own order when `independent`), as rows
of their polynomials, with one sugar per row. -/
private theorem translate_ok {context : Context} {limits : Limits} {M : SymbolicMatrix}
    {independent : Bool} {s s' : Workspace} {inp : SymbolicMatrix.Input}
    (h : (SymbolicMatrix.translate context limits M independent).run s = (.ok inp, s'))
    (hnd : M.columns.toList.Nodup)
    (hred : ∀ r ∈ M.reducers, ∀ id ∈ Support.ids r.polynomial.support, id ∈ M.columns)
    (htar : ∀ t ∈ M.targets, ∀ id ∈ Support.ids t.polynomial.support, id ∈ M.columns) :
    Frame s s' ∧ M.columns.size ≤ 4294967295 ∧
      List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) M.reducers.toList inp.reducers.toList ∧
      ∃ ordered : List BasisElement, ordered.Perm M.targets.toList ∧
        (independent = true → ordered = M.targets.toList) ∧
        List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) ordered inp.targets.toList ∧
        inp.sugars.toList = M.reducers.toList.map (·.sugar) ++ ordered.map (·.sugar) := by
  have H : Holds ((SymbolicMatrix.translate context limits M independent).run s)
      (fun inp s' => Frame s s' ∧ M.columns.size ≤ 4294967295 ∧
        List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) M.reducers.toList
          inp.reducers.toList ∧
        ∃ ordered : List BasisElement, ordered.Perm M.targets.toList ∧
          (independent = true → ordered = M.targets.toList) ∧
          List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) ordered inp.targets.toList ∧
          inp.sugars.toList = M.reducers.toList.map (·.sugar) ++ ordered.map (·.sugar))
      (fun _ _ => True) := by
    unfold SymbolicMatrix.translate
    simp only [holds_bind, holds_ite, holds_throw, holds_get, holds_pure, ← Array.forIn_toList]
    split
    · trivial
    rename_i hcs
    rcases hbr : (ColumnMap.build limits M.columns).run s with ⟨_ | m, s1⟩
    · trivial
    obtain ⟨-, -, hch⟩ := Columns.build_ok hbr hnd
    have h1 : Frame s s1 := ⟨hch.1, hch.2.1⟩
    rw [holds_ok]
    refine holds_mono (rows_loop hbr hnd (by omega) (fun x : SymbolicReducer => x.polynomial)
      (fun x => x.sugar) M.reducers.toList (fun x hx => hred x (by simpa using hx)) _ s1) ?_
      (fun _ _ h => h)
    rintro red s2 ⟨h2, rs, hrs, hrall, hrsug⟩
    simp only [List.nil_append] at hrs hrsug
    -- The target loop, for either target order.
    have tail : ∀ (ordered : List BasisElement), ordered.Perm M.targets.toList →
        (independent = true → ordered = M.targets.toList) → ∀ s3, Frame s s3 →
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
            else Frame s s' ∧ M.columns.size ≤ 4294967295 ∧
              List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) M.reducers.toList red.1.toList ∧
              ∃ ordered : List BasisElement, ordered.Perm M.targets.toList ∧
                (independent = true → ordered = M.targets.toList) ∧
                List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) ordered a.1.toList ∧
                a.2.2.2.toList = M.reducers.toList.map (·.sugar) ++ ordered.map (·.sugar))
          (fun _ _ => True) := by
      intro ordered hperm hind s3 h3
      refine holds_mono (rows_loop hbr hnd (by omega) (fun x : BasisElement => x.polynomial)
        (fun x => x.sugar) ordered (fun x hx => htar x (by simpa using hperm.mem_iff.mp hx)) _ s3) ?_
        (fun _ _ h => h)
      rintro tg s4 ⟨h4, ts, hts, htall, htsug⟩
      simp only [List.nil_append] at hts htsug
      split; · trivial
      split; · trivial
      split; · trivial
      split; · trivial
      exact ⟨h4.trans h3, by omega, hrs ▸ hrall, ordered, hperm, hind, hts ▸ htall,
        by rw [htsug, hrsug]⟩
    split
    · rename_i hind
      exact tail M.targets.toList (List.Perm.refl _) (fun _ => rfl) s2 (h2.trans h1)
    · rename_i hind
      refine holds_mono (holds_spend limits _ s2) (fun _ s3 h3 => ?_) (fun _ _ _ => trivial)
      refine tail _ (List.mergeSort_perm _ _) (fun hi => by simp [hi] at hind) s3
        (h3.trans (h2.trans h1))
  exact H.ok h

/-- `b` is the decoded basis element of the solver row `x`: same sugar, the
decoded support, and the row's polynomial, scaled back by the inverse
multiplier when `monic` is off. -/
def Decodes (context : Context) (T : MonomialTable) (columns : Array Nat) (monic : Bool)
    (x : SparseRow × UInt64 × Nat) (b : BasisElement) : Prop :=
  b.sugar = x.2.2 ∧ Canonical context T b.polynomial ∧ b.polynomial.size = x.1.size ∧
    (∀ k < x.1.size, b.polynomial.monomial k = columns[column x.1 k]!) ∧
    denotePoly context T b.polynomial =
      (if monic then 1 else ((x.2.1.toNat : ℕ) : K context.field)⁻¹) •
        rowPoly context T columns (rowVec context.field x.1)

/-- The decode loop of `solve`. -/
private theorem decode_loop {context : Context} {limits : Limits} {T : MonomialTable}
    {columns : Array Nat} {monic : Bool} (hcol : Ordered context T columns)
    (xs : List (SparseRow × UInt64 × Nat))
    (hx : ∀ x ∈ xs, RowValid context.field columns.size x.1 ∧ 0 < x.2.1 ∧
      x.2.1 < context.field.modulus)
    (init : Array BasisElement) (s : Workspace) (hT : s.table = T) :
    Holds ((forIn xs init fun (x : SparseRow × UInt64 × Nat) (b : Array BasisElement) => do
        let d ← SymbolicMatrix.decode context limits columns x.1 x.2.1 x.2.2 monic
        pure (ForInStep.yield (b.push d))).run s)
      (fun out s' => Frame s s' ∧ ∃ ds, out.toList = init.toList ++ ds ∧
        List.Forall₂ (Decodes context T columns monic) xs ds) (fun _ _ => True) := by
  induction xs generalizing init s with
  | nil => exact ⟨Frame.refl s, [], by simp, .nil⟩
  | cons x xs ih =>
    simp only [List.forIn_cons, holds_bind]
    rcases hd : (SymbolicMatrix.decode context limits columns x.1 x.2.1 x.2.2 monic).run s with
      ⟨_ | b, s1⟩
    · trivial
    rw [holds_ok, holds_pure]
    obtain ⟨hx1, hx2, hx3⟩ := hx x (by simp)
    obtain ⟨h1, hb⟩ := decode_ok (hT ▸ hcol) hx1 ⟨hx2, hx3⟩ hd
    rw [hT] at hb
    refine holds_mono (ih (fun y hy => hx y (by simp [hy])) _ s1 (h1.1.trans hT)) ?_
      (fun _ _ h => h)
    rintro out s2 ⟨h2, ds, hds, hall⟩
    exact ⟨h2.trans h1, b :: ds, by simp [hds], .cons hb hall⟩

/-- Row-level outcome of a successful `Symbolic.solve`: the reducers and the
(reordered) targets are encoded as rows of their polynomials, the output decodes
the solver rows, and the solver rows are the independent remainders or the new
pivots of an elimination, back-substituted unless skipped. -/
def Outcome (context : Context) (T : MonomialTable) (M : SymbolicMatrix) (monic independent : Bool)
    (out : Array BasisElement) : Prop :=
  ∃ (reducers targets : Array SparseRow) (ordered : List BasisElement)
    (rows : Array (SparseRow × UInt64 × Nat)),
    List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) M.reducers.toList reducers.toList ∧
    ordered.Perm M.targets.toList ∧ (independent = true → ordered = M.targets.toList) ∧
    List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) ordered targets.toList ∧
    List.Forall₂ (Decodes context T M.columns monic) rows.toList out.toList ∧
    (independent = true → ∃ rs, RemainderSpec context.field M.columns.size reducers targets rs ∧
      rows = rs.map fun r => (r.row, 1, r.sugar)) ∧
    (independent = false → Pivots context.field M.columns.size reducers targets rows ∧
      (monic = false → ∃ E, EchelonSpec context.field M.columns.size reducers targets E ∧
        rows = targetRows E) ∧
      (monic = true → (∀ x ∈ rows, ∀ y ∈ rows, lead x.1 ≠ lead y.1 →
          rowVec context.field x.1 (lead y.1) = 0) ∨
        ∃ x ∈ rows, SymbolicMatrix.unitPivot T M.columns x.1 = true))

private theorem uint_bounds {field : PrimeField} {m : UInt64}
    (h : 0 < m.toNat ∧ m.toNat < field.modulus.toNat) : 0 < m ∧ m < field.modulus :=
  ⟨UInt64.lt_iff_toNat_lt.mpr h.1, UInt64.lt_iff_toNat_lt.mpr h.2⟩

/-- A successful `Symbolic.solve` on canonical rows whose supports lie in
ordered columns has the row-level outcome `Outcome` and leaves the monomial
table and support scratch unchanged. -/
private theorem solve_ok {context : Context} {limits : Limits} {M : SymbolicMatrix}
    {monic independent : Bool} {s s' : Workspace} {out : Array BasisElement}
    (h : (SymbolicMatrix.solve context limits M monic independent).run s = (.ok out, s'))
    (hcol : Ordered context s.table M.columns)
    (hred : ∀ r ∈ M.reducers, ∀ id ∈ Support.ids r.polynomial.support, id ∈ M.columns)
    (htar : ∀ t ∈ M.targets, ∀ id ∈ Support.ids t.polynomial.support, id ∈ M.columns) :
    Frame s s' ∧ Outcome context s.table M monic independent out := by
  have H : Holds ((SymbolicMatrix.solve context limits M monic independent).run s)
      (fun out s' => Frame s s' ∧ Outcome context s.table M monic independent out)
      (fun _ _ => True) := by
    unfold SymbolicMatrix.solve
    simp only [holds_bind, holds_ite, holds_get, holds_set, holds_pure, ← Array.forIn_toList]
    rcases htr : (SymbolicMatrix.translate context limits M independent).run s with ⟨_ | inp, s1⟩
    · trivial
    rw [holds_ok]
    obtain ⟨h1, hcs, hrr, ordered, hperm, hind, htt, -⟩ := translate_ok htr hcol.nodup hred htar
    refine holds_matrixLimits _ _ _ _ _ _ _ _ fun ml => ?_
    have hT1 : s1.table = s.table := h1.1
    cases independent
    · simp only [Bool.false_eq_true, ite_false]
      refine holds_matrixOutcome _ _ _ _ (fun rows hrows => ?_) (fun _ => trivial)
      cases hres : (eliminateWith context.field ml M.columns.size inp.reducers inp.targets false
          inp.sugars limits.nativeRows).result with
      | error e => simp [hres, Except.map] at hrows
      | ok E =>
        simp only [hres, Except.map, Except.ok.injEq] at hrows
        have hE := eliminateWith_spec _ _ _ _ _ _ _ E hres
        have hP := pivots_of_spec hE
        have hrE : rows = targetRows E := hrows.symm
        subst hrE
        have hstate : ∀ s2 : Workspace, Frame s s2 → ∀ rows,
            Pivots context.field M.columns.size inp.reducers inp.targets rows →
            (monic = false → ∃ E, EchelonSpec context.field M.columns.size inp.reducers inp.targets E ∧
              rows = targetRows E) →
            (monic = true → (∀ x ∈ rows, ∀ y ∈ rows, lead x.1 ≠ lead y.1 →
                rowVec context.field x.1 (lead y.1) = 0) ∨
              ∃ x ∈ rows, SymbolicMatrix.unitPivot s.table M.columns x.1 = true) →
            Holds ((forIn rows.toList #[]
                fun (x : SparseRow × UInt64 × Nat) (b : Array BasisElement) => do
                let d ← SymbolicMatrix.decode context limits M.columns x.1 x.2.1 x.2.2 monic
                pure (ForInStep.yield (b.push d))).run s2)
              (fun out s' => Frame s s' ∧ Outcome context s.table M monic false out)
              (fun _ _ => True) := by
          intro s2 hs2 rows hPr hm1 hm2
          refine holds_mono (decode_loop hcol rows.toList (fun x hx => ⟨hPr.valid x (by simpa using hx),
            uint_bounds (hPr.multiplier x (by simpa using hx))⟩) #[] s2 hs2.1) ?_ (fun _ _ h => h)
          rintro out s3 ⟨h3, ds, hds, hall⟩
          simp only [List.nil_append] at hds
          exact ⟨h3.trans hs2, inp.reducers, inp.targets, ordered, rows, hrr, hperm,
            hind, htt, hds ▸ hall, by simp, fun _ => ⟨hPr, hm1, hm2⟩⟩
        split
        · rename_i hskip
          refine hstate _ (by exact h1) _ hP (fun _ => ⟨E, hE, rfl⟩) (fun hm => ?_)
          subst hm
          simp only [Bool.false_or, Bool.not_true, Bool.or_eq_true, decide_eq_true_eq] at hskip
          rcases hskip with hlt | hu
          · left
            intro x hx y hy hne
            exfalso
            obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
            obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
            have : i = j := by omega
            subst this
            exact hne rfl
          · right
            rw [hT1] at hu
            cases hb : (targetRows E).back? with
            | none =>
              simp only [hb, Option.map_none, Option.getD_none] at hu
              simp [SymbolicMatrix.unitPivot, SparseRow.size] at hu
            | some x =>
              simp only [hb, Option.map_some, Option.getD_some] at hu
              exact ⟨x, Array.mem_of_back? hb, hu⟩
        · rename_i hskip
          have hmon : monic = true := by cases monic <;> simp_all
          subst hmon
          rcases hir : (SymbolicMatrix.interreduce context limits M.columns.size (targetRows E)).run
              { table := s1.table, statistics := _, support := s1.support } with ⟨_ | rows', s2⟩
          · trivial
          rw [holds_ok]
          obtain ⟨h2, E', hE', hsz, rfl⟩ := interreduce_ok hir
          obtain ⟨hP', hfull⟩ := pivots_back hP hE' hsz
          exact hstate _ (h2.trans h1) _ hP' (fun h => by cases h) (fun _ => Or.inl hfull)
    · simp only [ite_true, Bool.true_or]
      refine holds_matrixOutcome _ _ _ _ (fun rows hrows => ?_) (fun _ => trivial)
      cases hres : (reduceRowsWith context.field ml M.columns.size inp.reducers inp.targets false
          inp.sugars limits.nativeRows).result with
      | error e => simp [hres, Except.map] at hrows
      | ok R =>
        simp only [hres, Except.map, Except.ok.injEq] at hrows
        obtain ⟨hR, -⟩ := reduceRowsWith_spec _ _ _ _ _ _ _ R hres
        subst hrows
        have two := context.field.prime.two_le
        refine holds_mono (decode_loop hcol _ (fun x hx => ?_) #[] _ hT1) ?_ (fun _ _ h => h)
        · simp only [Array.toList_map, List.mem_map, Array.mem_toList_iff] at hx
          obtain ⟨r, hr, rfl⟩ := hx
          obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hr
          refine ⟨?_, (by decide : (0 : UInt64) < 1), UInt64.lt_iff_toNat_lt.mpr (by simp; omega)⟩
          have := hR.valid k hk
          rwa [getElem!_pos R.rows k hk] at this
        · rintro out s3 ⟨h3, ds, hds, hall⟩
          simp only [List.nil_append] at hds
          exact ⟨h3.trans h1, inp.reducers, inp.targets, ordered, _, hrr, hperm, hind, htt,
            hds ▸ hall, fun _ => ⟨R.rows, hR, rfl⟩, fun h => by cases h⟩
  exact H.ok h

end HexGroebnerTheory.Refines.Solve
