/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.Symbolic
import all HexGroebner.Runtime
import all HexGroebner.Monomial
public import HexGroebner.Symbolic
public import HexGroebnerTheory.Refines.Settle.Stable
public import HexGroebnerTheory.Refines.Solve
public import HexGroebnerTheory.Refines.Settle.Solve.Kernel
public import HexGroebnerTheory.Refines.Settle.Solve.Decode
import all HexGroebnerTheory.Refines.Settle.Solve.Kernel
import all HexGroebnerTheory.Refines.Settle.Solve.Decode
public import HexGroebnerTheory.Refines.Settle.Solve.Translate
public import HexGroebnerTheory.Refines.Thresholds.Scalar
import all HexGroebnerTheory.Refines.Settle.Solve.Translate

/-!
# Stable symbolic solves

The F4 matrix solves `SymbolicMatrix.eliminate` and `SymbolicMatrix.reduce`
are `Stable` (`eliminate_stable`, `reduce_stable`): on a valid symbolic matrix,
their requirement and outcome are functions of the projected workspace, and
above the requirement every run returns that outcome whatever the allowances.
This composes the stable translation (`Settle/Solve/Translate`), the stable
kernel calls and back-substitution (`Settle/Solve/Kernel`) and the stable
decoding (`Settle/Solve/Decode`). The kernel settles above its explicit
threshold on both the native and the scalar route (`Thresholds.run_ok_any`),
and the contracts `Eliminated` and `Reduced` come from `eliminate_spec` and
`reduce_spec`.
-/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner

namespace Stable

variable {α : Type} {f : Flags} {P : Workspace → Prop}

/-- A side condition on the input may be assumed. -/
theorem side {x : Limits → Hex.Groebner.Computation α} {Q : α → Workspace → Prop} {p : Prop}
    (h : p → Stable f P x Q) : Stable f (fun s => P s ∧ p) x Q := by
  by_cases hp : p
  · exact (h hp).weaken (fun s hs => hs.1) (fun _ _ h => h)
  · intro v
    exact ⟨{}, .error (.representation .index), fun s _ hs => absurd hs.2 hp⟩

/-- A property of every successful run may be added to the postcondition. -/
theorem strengthen {x : Limits → Hex.Groebner.Computation α} {Q Q' : α → Workspace → Prop}
    (h : Stable f P x Q)
    (h' : ∀ s L a s', P s → flags L = f → (x L).run s = (.ok a, s') → Q' a s') :
    Stable f P x (fun a s => Q a s ∧ Q' a s) := by
  intro v
  obtain ⟨c, out, h⟩ := h v
  refine ⟨c, out, fun s hv hs L hL hc => ?_⟩
  have hr := h s hv hs L hL hc
  rcases out with e | ⟨a, v'⟩
  · exact hr
  · obtain ⟨h1, h2, h3, h4⟩ := hr
    exact ⟨h1, h2, h3, h4, h' s L a _ hs hL (Prod.ext h1 rfl)⟩

end Stable

open Solve in
/-- The rest of a solve after its kernel call is stable: back-substitution,
when it runs, is applied to valid monic pivots, and decoding only charges. -/
theorem finish_stable (context : Context) (f : Flags) (M : SymbolicMatrix) (monic independent : Bool)
    (rows : Array (SparseRow × UInt64 × Nat))
    (hback : (independent || !monic) = false →
      (∀ x ∈ rows, Rows.RowValid context.field M.columns.size x.1) ∧
      (∀ x ∈ rows, Rows.Monic context.field x.1) ∧
      rows.toList.Pairwise (fun a b => Rows.lead a.1 < Rows.lead b.1) ∧
      KernelOk context.field M.columns.size #[] (rows.reverse.map (·.1)) (rows.reverse.map (·.2.2)))
    {P : Workspace → Prop}
    (hP : ∀ s s', s'.table = s.table → s'.support = s.support → P s → P s') :
    Stable f P (fun L => finishRows context L M monic independent rows) (fun _ s' => P s') := by
  have key : ∀ T : MonomialTable, SymbolicMatrix.unitPivot T = SymbolicMatrix.unitPivot { T with work := 0 } :=
    fun _ => rfl
  unfold finishRows
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
  · have ht : { s.table with work := 0 } = { s'.table with work := 0 } := congrArg Values.table hv
    rw [key s.table, key s'.table, ht]
  refine Stable.weaken (P := P) ?_ (fun s hs => hs.1) (fun _ _ h => h)
  by_cases hk : (independent || !monic || rows.size < 2 ||
      SymbolicMatrix.unitPivot s₀.table M.columns (rows.back?.map (·.1) |>.getD {})) = true
  · simp only [hk, ite_true]
    exact Stable.bind (Stable.pure (Q := fun _ s => P s) rows fun s hs => hs)
      fun rows' => decodeRows_stable context f M.columns rows' monic hP
  · have hb : (independent || !monic) = false := by
      revert hk; cases independent <;> cases monic <;> simp
    obtain ⟨hv, hm, hs, hok⟩ := hback hb
    simp only [Bool.not_eq_true] at hk
    simp only [hk, Bool.false_eq_true, ite_false]
    exact Stable.bind (interreduce_stable context f M.columns.size rows hv hm hs hok hP)
      fun rows' => (decodeRows_stable context f M.columns rows' monic hP).weaken
        (fun s hs => hs.1) (fun _ _ h => h)

open Solve Elimination in
theorem eliminate_frame_of (context : Context) (f : Flags) (M : SymbolicMatrix) (monic : Bool)
    {P : Workspace → Prop}
    (hP : ∀ s s', s'.table = s.table → s'.support = s.support → P s → P s')
    (hok : ∀ C R T S, MatrixErrors.Admissible context.field C R T S → KernelOk context.field C R T S) :
    Stable f (fun s => P s ∧ Valid context s.table M)
      (fun L => SymbolicMatrix.eliminate context L M monic)
      (fun _ s' => P s' ∧ Valid context s'.table M) := by
  have hP' : ∀ s s', s'.table = s.table → s'.support = s.support →
      P s ∧ Valid context s.table M → P s' ∧ Valid context s'.table M :=
    fun s s' ht hs h => ⟨hP s s' ht hs h.1, ht ▸ h.2⟩
  have hfun : (fun L => SymbolicMatrix.eliminate context L M monic) = fun L => (do
      let inp ← SymbolicMatrix.translate context L M false
      let rows ← block (pivotKernel context.field M.columns.size inp) L M.columns.size inp.reducers
        inp.entries inp.inputBytes (inp.reducers.size + inp.targets.size) inp.targets.size
      finishRows context L M monic false rows) := funext fun L => eliminate_eq context L M monic
  rw [hfun]
  refine Stable.bind (translate_stable context f M false hP) fun inp => Stable.side fun hti => ?_
  obtain ⟨hadm, hE, hB, -, -⟩ := hti
  refine Stable.bind (pivots_stable context f _ inp (hok _ _ _ _ hadm) hE hB.ge hP') fun rows => ?_
  refine Stable.side fun ⟨E, hE', hrows⟩ => ?_
  have hp : Pivots context.field M.columns.size inp.reducers inp.targets rows :=
    hrows ▸ pivots_of_spec hE'
  exact finish_stable context f M monic false rows
    (fun _ => ⟨hp.valid, hp.monic, hp.sorted,
      hok _ _ _ _ (back_admissible hadm.column_bound hadm.workspace hp.valid hp.monic hp.sorted)⟩) hP'

open Solve Elimination in
theorem eliminate_stable_of (context : Context) (f : Flags) (M : SymbolicMatrix)
    {P : Workspace → Prop}
    (hP : ∀ s s', s'.table = s.table → s'.support = s.support → P s → P s')
    (hok : ∀ C R T S, MatrixErrors.Admissible context.field C R T S → KernelOk context.field C R T S) :
    Stable f (fun s => P s ∧ Valid context s.table M)
      (fun L => SymbolicMatrix.eliminate context L M)
      (fun out s' => P s' ∧ Eliminated context s'.table M out) := by
  refine ((eliminate_frame_of context f M true hP hok).strengthen
    (Q' := fun out s' => Eliminated context s'.table M out)
    fun s L a s' hs _ hr => ?_).weaken (fun s hs => hs) fun a s h => ⟨h.1.1, h.2⟩
  obtain ⟨hf, hel⟩ := eliminate_spec hs.2 hr
  rw [hf.1]
  exact hel

open Solve Elimination in
theorem reduce_stable_of (context : Context) (f : Flags) (M : SymbolicMatrix)
    {P : Workspace → Prop}
    (hP : ∀ s s', s'.table = s.table → s'.support = s.support → P s → P s')
    (hok : ∀ C R T S, MatrixErrors.Admissible context.field C R T S → KernelOk context.field C R T S) :
    Stable f (fun s => P s ∧ Valid context s.table M)
      (fun L => SymbolicMatrix.reduce context L M)
      (fun out s' => P s' ∧ Reduced context s'.table M out) := by
  have hP' : ∀ s s', s'.table = s.table → s'.support = s.support →
      P s ∧ Valid context s.table M → P s' ∧ Valid context s'.table M :=
    fun s s' ht hs h => ⟨hP s s' ht hs h.1, ht ▸ h.2⟩
  have hfun : (fun L => SymbolicMatrix.reduce context L M) = fun L => (do
      let inp ← SymbolicMatrix.translate context L M true
      let rows ← block (remainderKernel context.field M.columns.size inp) L M.columns.size
        inp.reducers inp.entries inp.inputBytes (inp.reducers.size + inp.targets.size)
        inp.targets.size
      finishRows context L M false true rows) := funext fun L => reduce_eq context L M
  have H : Stable f (fun s => P s ∧ Valid context s.table M)
      (fun L => SymbolicMatrix.reduce context L M)
      (fun _ s' => P s' ∧ Valid context s'.table M) := by
    rw [hfun]
    refine Stable.bind (translate_stable context f M true hP) fun inp => Stable.side fun hti => ?_
    obtain ⟨hadm, hE, hB, -, -⟩ := hti
    refine Stable.bind (remainders_stable context f _ inp (hok _ _ _ _ hadm) hE hB.ge hP')
      fun rows => ?_
    refine Stable.side fun _ => ?_
    exact finish_stable context f M false true
      rows (fun h => absurd h (by simp)) hP'
  refine (H.strengthen (Q' := fun out s' => Reduced context s'.table M out)
    fun s L a s' hs _ hr => ?_).weaken (fun s hs => hs) fun a s h => ⟨h.1.1, h.2⟩
  obtain ⟨hf, hel⟩ := reduce_spec hs.2 hr
  rw [hf.1]
  exact hel

theorem kernelOk_of {field : PrimeField} {C : Nat} {R T : Array SparseRow} {S : Array Nat}
    (h : MatrixErrors.Admissible field C R T S) : KernelOk field C R T S :=
  fun l n i hl => Thresholds.run_ok_any field l C R T S n i h hl

open Solve in
/-- **Joint elimination is stable.** On a valid symbolic matrix, for every
projected workspace there are a requirement and an outcome, independent of the
allowances, such that every run of `SymbolicMatrix.eliminate` under allowances
with flags `f` fitting the requirement returns that outcome, with counters
within the requirement: the translation, the kernel call (lifted through the
remaining parent allowances), back-substitution among the new pivots and the
decoding. A successful result is `Eliminated` over the unchanged table, and
every invariant `P` preserved by an unchanged table and support scratch is
kept. -/
public theorem eliminate_stable (context : Context) (f : Flags) (M : SymbolicMatrix)
    {P : Workspace → Prop}
    (hP : ∀ s s', s'.table = s.table → s'.support = s.support → P s → P s') :
    Stable f (fun s => P s ∧ Valid context s.table M)
      (fun L => SymbolicMatrix.eliminate context L M)
      (fun out s' => P s' ∧ Eliminated context s'.table M out) :=
  eliminate_stable_of context f M hP fun _ _ _ _ h => kernelOk_of h

open Solve in
/-- **Independent reduction is stable**, in the sense of `eliminate_stable`;
a successful result is `Reduced` over the unchanged table. -/
public theorem reduce_stable (context : Context) (f : Flags) (M : SymbolicMatrix)
    {P : Workspace → Prop}
    (hP : ∀ s s', s'.table = s.table → s'.support = s.support → P s → P s') :
    Stable f (fun s => P s ∧ Valid context s.table M)
      (fun L => SymbolicMatrix.reduce context L M)
      (fun out s' => P s' ∧ Reduced context s'.table M out) :=
  reduce_stable_of context f M hP fun _ _ _ _ h => kernelOk_of h

open Solve in
/-- Joint elimination with either normalization is stable and keeps `P` and
validity. -/
public theorem eliminate_stable_frame (context : Context) (f : Flags) (M : SymbolicMatrix)
    (monic : Bool) {P : Workspace → Prop}
    (hP : ∀ s s', s'.table = s.table → s'.support = s.support → P s → P s') :
    Stable f (fun s => P s ∧ Valid context s.table M)
      (fun L => SymbolicMatrix.eliminate context L M monic)
      (fun _ s' => P s' ∧ Valid context s'.table M) :=
  eliminate_frame_of context f M monic hP fun _ _ _ _ h => kernelOk_of h

/--
info: 'HexGroebnerTheory.Refines.Settle.eliminate_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eliminate_stable

/--
info: 'HexGroebnerTheory.Refines.Settle.reduce_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms reduce_stable

/--
info: 'HexGroebnerTheory.Refines.Settle.eliminate_stable_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eliminate_stable_frame

end HexGroebnerTheory.Refines.Settle
