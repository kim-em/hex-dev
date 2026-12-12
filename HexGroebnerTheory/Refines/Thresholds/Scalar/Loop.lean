/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.EliminationKernel
import all HexGroebner.Elimination
import all HexGroebner.EliminationWorkProof
import all HexGroebner.EliminationScanProof
import all HexGroebner.EliminationInputProof
import all HexGroebner.EliminationOrderProof
import all HexGroebnerTheory.Refines.MatrixErrors.Scalar
import all HexGroebnerTheory.Refines.MatrixArith
import all HexGroebnerTheory.Refines.Thresholds.Step
public import HexGroebner.Elimination
public import HexGroebnerTheory.Refines.Thresholds.Scalar.Validate
public import Std.Do
import Mathlib.Tactic.CasesM
meta import Std.Tactic.Do
meta import Lean.Elab.Tactic

/-! Budget of the scalar elimination loop.

`loop_triple` shows that the scalar route of the elimination kernel (no
provenance, `native := false`) never fails on admissible input when the cap `T`
lies below the limits and covers validation, the workspace, `rowWork C` work,
`C` output entries and `rowBytes C w` packed bytes per input row, and the final
ordering. The proof is a potential argument: the counters plus the charges
still owed stay below `T` at every loop point (`Outer`, `ScanInv`,
`GatherInv`). Scan blocks cover disjoint column intervals, every pivot row has
at most `C` entries and its last stored column below `C` (`PivotBounds`), and the
gathered row keeps at most one entry per visited column. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Thresholds.Scalar
open Hex.Groebner Rows Std.Do

/-- Size bounds of a pivot row: at most `C` entries, and its last stored column
index at most `C - 1`. -/
def PivotBounds (C : Nat) (r : SparseRow) : Prop :=
  r.size ≤ C ∧ (Packed.read .u32 r.columns (r.size - 1)).toNat ≤ C - 1

theorem read_size_zero {w : Width} {d : ByteArray} (h : d.size = 0) (i : Nat) :
    Packed.read w d i = 0 := by
  apply Decidable.byContradiction
  intro hne
  have := MatrixErrors.read_lt hne
  omega

theorem bounds_get {C : Nat} {P : Array Pivot} (h : ∀ q ∈ P, PivotBounds C q.row) (i : Nat) :
    PivotBounds C (P[i]!).row := by
  by_cases hi : i < P.size
  · rw [getElem!_pos P i hi]; exact h _ (Array.getElem_mem hi)
  · rw [getElem!_neg P i hi]
    have h0 : (default : Pivot).row.columns.size = 0 := rfl
    refine ⟨by simp [SparseRow.size, h0], ?_⟩
    rw [read_size_zero h0]; simp

theorem bounds_push {C : Nat} {P : Array Pivot} (h : ∀ q ∈ P, PivotBounds C q.row) {p : Pivot}
    (hp : PivotBounds C p.row) : ∀ q ∈ P.push p, PivotBounds C q.row := by
  intro q hq
  rcases Array.mem_push.mp hq with hq | hq
  · exact h q hq
  · exact hq ▸ hp

theorem fine_valid {field : PrimeField} {C : Nat} {r : SparseRow} (hv : RowValid field C r)
    (hr : r.size ≠ 0) : PivotBounds C r := by
  have := hv.column_lt (r.size - 1) (by omega)
  simp only [column] at this
  exact ⟨MatrixErrors.size_le hv, by omega⟩

theorem foldl_proj {α β : Type} (proj : Scan → β) (l : List α) (init : Scan) (f : Scan → α → Scan)
    (hf : ∀ b a, proj (f b a) = proj b) : proj (l.foldl f init) = proj init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, hf]

theorem foldl_last {α : Type} (l : List α) (init : Scan) (f : Scan → α → Scan)
    (hf : ∀ b a, (f b a).last = b.last) : (l.foldl f init).last = init.last :=
  foldl_proj (·.last) l init f hf

theorem foldl_charged {α : Type} (l : List α) (init : Scan) (f : Scan → α → Scan)
    (hf : ∀ b a, (f b a).chargedUntil = b.chargedUntil) :
    (l.foldl f init).chargedUntil = init.chargedUntil :=
  foldl_proj (·.chargedUntil) l init f hf

theorem pre_of_runs {α : Type} {limits : MatrixLimits} {a : Matrix.Work α} {c : Cost}
    (hr : Runs limits a c) {post : PostCond α (.except MatrixError (.arg MatrixStats .pure))}
    {s : MatrixStats} (hf : Fits limits s c)
    (hok : ∀ v s', a.run s = (.ok v, s') → Grows s s' c → (post.1 v s').down) :
    (Matrix.Work.pre a post s).down :=
  MatrixErrors.pre_intro a post s (fun v s' h => hok v s' h (hr.grows hf h))
    (fun _ _ h => (hr.not_error hf h).elim)

theorem u32_bytes : Width.u32.bytes = 4 := rfl

@[simp] theorem read_empty (w : Width) (i : Nat) : Packed.read w ByteArray.empty i = 0 :=
  read_size_zero rfl i

/-- The last scalar of an aligned column buffer after a push is the pushed column. -/
theorem read_push_last {d : ByteArray} (hd : d.size % 4 = 0) {j : Nat} (hj : j < 4294967296) :
    (Packed.read .u32 (Packed.push .u32 d j.toUInt64) ((d.size + 4) / 4 - 1)).toNat = j := by
  have hk : (d.size + 4) / 4 - 1 = d.size / 4 := by omega
  rw [hk, Bytes.read_push_self .u32 (k := d.size / 4) (by simp [Width.bytes]; omega)
    (by simp [Width.bytes]; omega)]
  simp; omega

/-- Remaining rows after the cursor's current one. -/
def restOf {l pref suff : List Nat} {cur : Nat} (_ : l = pref ++ cur :: suff) : Nat := suff.length

set_option linter.deprecated.syntax false in
theorem scale_columns (field : PrimeField) (limits : MatrixLimits) (row : SparseRow) (inv : UInt64)
    (s s' : MatrixStats) (v : SparseRow)
    (h : (Matrix.scaleSparse field field.barrett limits row inv).run s = (.ok v, s')) :
    v.columns = row.columns := by
  refine ok_of_triple _ (fun v => v.columns = row.columns) ?_ s s' v h
  unfold Matrix.scaleSparse Matrix.work Matrix.packedBytes Matrix.charge
  mvcgen invariants
  · (fun _ _ => ⌜True⌝, fun _ _ => ⌜True⌝, PUnit.unit)

open Lean Elab Tactic Meta in
/-- Adds `bounds_get` for every pivot lookup and `preparePivot_bound` for every
dense preparation occurring in the goal or a hypothesis. -/
elab "lookup_facts" C:term : tactic => withMainContext do
  let mut terms : Array Expr := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do terms := terms.push (← instantiateMVars d.type)
  terms := terms.push (← instantiateMVars (← getMainTarget))
  let gets ← IO.mkRef (#[] : Array (Expr × Expr))
  let preps ← IO.mkRef (#[] : Array Expr)
  let muls ← IO.mkRef (#[] : Array (Expr × Expr))
  let target ← instantiateMVars (← getMainTarget)
  let pushes ← IO.mkRef (#[] : Array (Expr × Expr))
  for t in terms do
    t.forEach' fun e => do
      if e.isAppOfArity ``GetElem?.getElem! 8 then
        let args := e.getAppArgs
        if (← isDefEq args[2]! (mkConst ``Hex.Groebner.Pivot)) then
          gets.modify (·.push (args[6]!, args[7]!))
      if e.isAppOfArity ``Hex.Groebner.Matrix.preparePivot 5 then
        preps.modify (·.push e)
      return true
  target.forEach' fun e => do
    if e.isAppOfArity ``HMul.hMul 6 then
      let args := e.getAppArgs
      let numeral := args[4]!.isRawNatLit || args[4]!.nat?.isSome
      if (← isDefEq args[0]! (mkConst ``Nat)) && !numeral then
        muls.modify (·.push (args[4]!, args[5]!))
    if e.isAppOfArity ``Hex.Groebner.Packed.push 3 then
      let args := e.getAppArgs
      if args[2]!.isAppOfArity ``Nat.toUInt64 1 then
        pushes.modify (·.push (args[1]!, args[2]!.appArg!))
    return true
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let hS ← Term.exprToSyntax d.toExpr
      evalTactic (← `(tactic| try have := MatrixErrors.cursor_eq $hS))
  for (d, j) in ← pushes.get do
    let dS ← Term.exprToSyntax d
    let jS ← Term.exprToSyntax j
    evalTactic (← `(tactic| try have := read_push_last (d := $dS) (j := $jS) (by omega) (by omega)))
  for (xs, i) in ← gets.get do
    let xsS ← Term.exprToSyntax xs
    let iS ← Term.exprToSyntax i
    evalTactic (← `(tactic| try have := bounds_get (P := $xsS) ‹_› $iS))
  for (x, y) in ← muls.get do
    let xS ← Term.exprToSyntax x
    let yS ← Term.exprToSyntax y
    evalTactic (← `(tactic| try have := Nat.mul_le_mul_right $yS (show $xS ≤ $C by omega)))
  for e in ← preps.get do
    let args := e.getAppArgs
    let a0 ← Term.exprToSyntax args[0]!
    let a1 ← Term.exprToSyntax args[1]!
    let a2 ← Term.exprToSyntax args[2]!
    let a3 ← Term.exprToSyntax args[3]!
    let a4 ← Term.exprToSyntax args[4]!
    evalTactic (← `(tactic| try have := preparePivot_bound $a0 $a1 $a2 $a3 $a4))

/-- Closes a budget obligation by linear arithmetic over the split invariants. -/
macro "budget" C:term : tactic => `(tactic| (
  (try cases_type* And)
  (try lookup_facts $C)
  (try simp only [PivotBounds] at *)
  (try cases_type* And)
  and_intros <;> first | omega | assumption | trivial |
    (apply bounds_push ‹_›; simp only [PivotBounds, SparseRow.size] at *; omega)))

/-- Counters after the previous rows, with `m` rows left. -/
def Outer (T : MatrixLimits) (C w m : Nat) (P : Array Pivot) (st : MatrixStats) : Prop :=
  st.work + m * rowWork C + C ≤ T.work ∧ st.inputEntries ≤ T.inputEntries ∧
    st.outputEntries + m * C ≤ T.outputEntries ∧ st.packedBytes + m * rowBytes C w ≤ T.packedBytes ∧
    ∀ q ∈ P, PivotBounds C q.row

/-- Counters during the scan of a row with `r` rows after it and `m` columns left. -/
def ScanInv (T : MatrixLimits) (C w r m : Nat) (P : Array Pivot) (sc : Scan) (st : MatrixStats) :
    Prop :=
  sc.last < C ∧ sc.chargedUntil ≤ C ∧
    st.work + (C - sc.chargedUntil) + m * C + (53312 + 2 * C) + r * rowWork C + C ≤ T.work ∧
    st.inputEntries ≤ T.inputEntries ∧ st.outputEntries + C + r * C ≤ T.outputEntries ∧
    st.packedBytes + rowBytes C w + r * rowBytes C w ≤ T.packedBytes ∧ ∀ q ∈ P, PivotBounds C q.row

/-- Counters during the gather of a row with `m` columns left and `r` rows after it. -/
def GatherInv (T : MatrixLimits) (C w r m : Nat) (P : Array Pivot) (out : SparseRow)
    (st : MatrixStats) : Prop :=
  out.columns.size % 4 = 0 ∧ out.columns.size + 4 * m ≤ 4 * C ∧
    out.coefficients.size + m * w ≤ C * w ∧
    (Packed.read .u32 out.columns (out.columns.size / 4 - 1)).toNat ≤ C - 1 ∧
    st.work + m + 53250 + r * rowWork C + C ≤ T.work ∧ st.inputEntries ≤ T.inputEntries ∧
    st.outputEntries + m + r * C ≤ T.outputEntries ∧
    st.packedBytes + m * (4 + w) + 32768 + r * rowBytes C w ≤ T.packedBytes ∧ ∀ q ∈ P, PivotBounds C q.row

set_option linter.deprecated.syntax false in
set_option maxHeartbeats 20000000 in
theorem loop_triple (field : PrimeField) (limits T : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool)
    (hinput : MatrixErrors.Admissible field columns reducers targets sugars)
    (hc : columns ≤ limits.columns) (hr : reducers.size + targets.size ≤ limits.rows)
    (hbelow : Below T limits)
    (hw : reducers.size + targets.size + entries reducers targets +
      columns * (field.width.bytes + 4) + (reducers.size + targets.size) * rowWork columns + columns ≤ T.work)
    (hi : entries reducers targets ≤ T.inputEntries)
    (ho : (reducers.size + targets.size) * columns ≤ T.outputEntries)
    (hp : entries reducers targets * (4 + field.width.bytes) + columns * (field.width.bytes + 4) +
      (reducers.size + targets.size) * rowBytes columns field.width.bytes ≤ T.packedBytes) :
    Triple (m := Matrix.Work) (ps := .except MatrixError (.arg MatrixStats .pure))
      (eliminate field limits columns reducers targets false sugars false independent)
      (fun st => ⌜st.work = 0 ∧ st.inputEntries = 0 ∧ st.outputEntries = 0 ∧ st.packedBytes = 0⌝)
      (fun _ st => ⌜Fits T st {}⌝, fun _ _ => ⌜False⌝, PUnit.unit) := by
  obtain ⟨hcols, hrows, hspace, hlabels, hred, htar⟩ := hinput
  obtain ⟨hbw, hbi, hbo, hbp⟩ := hbelow
  have h4 : 4 * columns ≤ columns * (field.width.bytes + 4) := by
    rw [Nat.mul_add]; omega
  have h4' : columns * field.width.bytes ≤ columns * (field.width.bytes + 4) := by
    rw [Nat.mul_add]; omega
  have hrowc : ∀ {pref suff : List Nat} {cur : Nat},
      List.range' 0 [:reducers.size + targets.size].size = pref ++ cur :: suff →
      (if cur ≥ reducers.size then targets[cur - reducers.size]! else reducers[cur]!).size ≤ columns ∧
      (if cur ≥ reducers.size then targets[cur - reducers.size]! else reducers[cur]!).columns.size +
        (if cur ≥ reducers.size then targets[cur - reducers.size]! else reducers[cur]!).coefficients.size ≤
        columns * (4 + field.width.bytes) ∧
      ((if cur ≥ reducers.size then targets[cur - reducers.size]! else reducers[cur]!).size = 0 ∨
        (PivotBounds columns (if cur ≥ reducers.size then targets[cur - reducers.size]! else reducers[cur]!) ∧
        (Packed.read .u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
          else reducers[cur]!).columns 0).toNat < columns)) := by
    intro pref suff cur hcur
    have hlt := (MatrixErrors.cursor_eq hcur).2
    have hv : RowValid field columns
        (if cur ≥ reducers.size then targets[cur - reducers.size]! else reducers[cur]!) := by
      have := (MatrixErrors.cursor_eq hcur).1
      split
      · have ht : cur - reducers.size < targets.size := by omega
        rw [getElem!_pos targets _ ht]; exact htar _ (Array.getElem_mem ht)
      · have ht : cur < reducers.size := by omega
        rw [getElem!_pos reducers _ ht]; exact hred _ (Array.getElem_mem ht)
    refine ⟨MatrixErrors.size_le hv, bytes_le hv, ?_⟩
    by_cases h0 : (if cur ≥ reducers.size then targets[cur - reducers.size]! else reducers[cur]!).size = 0
    · exact Or.inl h0
    · refine Or.inr ⟨fine_valid hv h0, ?_⟩
      have := hv.column_lt 0 (by omega)
      simpa [column] using this
  have hK : rowWork columns = columns * columns + 4 * columns + 53377 := rfl
  have hQ : rowBytes columns field.width.bytes = columns * (4 + field.width.bytes) + 32768 := rfl
  unfold eliminate
  simp only [record_untraced, scatter_loop, order_loop, Bool.false_eq_true, ite_false]
  simp only [Matrix.work, Matrix.packedBytes, Matrix.charge, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl]
  mvcgen
  case vc1 =>
    rename_i h _ _; simp at h; omega
  case vc2 => exfalso; omega
  case vc3 => exfalso; omega
  case vc4 =>
    rename_i h _ _
    simp at h
    rcases hlabels with h' | h' <;> simp_all
  rename_i hdims hc' hr' hsugars stats hstats
  have hruns := runs_validateRows field limits columns reducers targets sugars
    ⟨hcols, hrows, hspace, hlabels, hred, htar⟩
  have hfit : Fits limits stats ⟨reducers.size + targets.size + entries reducers targets,
      entries reducers targets, 0, entries reducers targets * (4 + field.width.bytes)⟩ := by
    simp only [Fits]; omega
  apply MatrixErrors.pre_intro
  rotate_left
  · intro e s' h; exact hruns.not_error hfit h
  intro u stats1 hval
  have hg := hruns.grows hfit hval
  simp only [Grows] at hg
  mvcgen
  case inv1 =>
    exact (fun ⟨c, b⟩ st => ⌜Outer T columns field.width.bytes c.suffix.length b.2.2.1 st⌝,
      fun _ _ => ⌜False⌝, PUnit.unit)
  case inv2 =>
    exact (fun ⟨c, sc⟩ st => ⌜ScanInv T columns field.width.bytes
        (restOf ‹List.range' 0 [:reducers.size + targets.size].size = _ ++ _ :: _›)
        c.suffix.length ‹(_ × _ × Array Pivot × _)›.2.2.1 sc st⌝,
      fun _ _ => ⌜False⌝, PUnit.unit)
  case inv3 | inv4 | inv5 =>
    exact (fun ⟨c, p⟩ st => ⌜GatherInv T columns field.width.bytes
        (restOf ‹List.range' 0 [:reducers.size + targets.size].size = _ ++ _ :: _›)
        c.suffix.length ‹(_ × _ × Array Pivot × _)›.2.2.1 p.2 st⌝,
      fun _ _ => ⌜False⌝, PUnit.unit)
  case' vc7 =>
    refine pre_of_runs (runs_inverse _ _ _) ?_ (fun a s1 _ hg1 => ?_)
    rotate_left
    mvcgen
    refine pre_of_runs (runs_scaleSparse _ _ _ _) ?_ (fun out s2 hout hg2 => ?_)
    rotate_left
    have hcol := scale_columns _ _ _ _ _ _ _ hout
    obtain ⟨oc, ok⟩ := out
    simp only at hcol
    subst hcol
    mvcgen
  case' vc63 =>
    refine pre_of_runs (runs_inverse _ _ _) ?_ (fun a s1 _ hg1 => ?_)
    rotate_left
    mvcgen
    all_goals try
      exact (fun ⟨c, p⟩ st => ⌜GatherInv T columns field.width.bytes
          (restOf ‹List.range' 0 [:reducers.size + targets.size].size = _ ++ _ :: _›)
          c.suffix.length ‹(_ × _ × Array Pivot × _)›.2.2.1 p.2 st⌝,
          fun _ _ => ⌜False⌝, PUnit.unit)
  all_goals try exact ExceptConds.entails.refl _
  all_goals try (have := hrowc ‹List.range' 0 [:reducers.size + targets.size].size = _ ++ _ :: _›)
  all_goals simp +zetaDelta only [SPred.down_pure, Outer, ScanInv, GatherInv, restOf, Fits, Grows,
    List.length_cons, List.length_nil, Nat.add_one_mul, Nat.zero_mul,
    Nat.add_zero, Nat.zero_add, gt_iff_lt, ge_iff_le, Nat.not_lt, Nat.not_le, beq_iff_eq, bne_iff_ne,
    ne_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.length_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, Array.not_mem_empty, u32_bytes, UInt64.toNat_zero,
    Matrix.cacheStats, scaleCost, Bytes.size_push, ByteArray.size_empty, read_empty, foldl_last,
    foldl_charged, implies_true, IsEmpty.forall_iff, and_true] at *
  all_goals budget columns

end HexGroebnerTheory.Refines.Thresholds.Scalar
