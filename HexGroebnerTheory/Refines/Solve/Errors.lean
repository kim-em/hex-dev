/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Solve.Run
public import HexGroebnerTheory.Refines.Solve
public import HexGroebnerTheory.Refines.MatrixErrors
import all HexGroebnerTheory.Refines.Solve.Run
import all HexGroebnerTheory.Refines.Scale
import all HexGroebner.Symbolic
import all HexGroebner.Runtime
import all HexGroebner.ColumnMap
import all HexGroebner.Polynomial
public import Std.Do
meta import Std.Tactic.Do

/-!
# Symbolic matrix solves report no matrix errors

On a valid symbolic matrix (`Solve.Valid`), `SymbolicMatrix.eliminate` and
`SymbolicMatrix.reduce` never fail with `ComputeError.matrix`
(`eliminate_ne_matrix`, `reduce_ne_matrix`), the error that F4 reports as
internal. They may still fail by exhausting an allowance or with a
representation error. The ingredients are:

* `translate_admissible`: the kernel input that `translate` builds is
  `Admissible`, so by `MatrixErrors` the kernel fails only with
  `.exhausted r` and `r ≠ .traceNodes`, which `matrixOutcome` maps to a
  non-matrix error.
* `echelon_size_eq`: an echelon form of valid nonzero targets with distinct
  leading columns and no reducers has one pivot per target.
* `interreduce_ne_matrix`: hence back-substitution's pivot-count `.dimensions`
  check never fires.
* `solve_clean`: the composition, including the translation, decoding and
  column-map code, none of which throws a matrix error.
-/

noncomputable section

namespace HexGroebnerTheory.Refines.SolveErrors
open Hex.Groebner Std.Do

/-- Every failure of `x` is something other than a matrix error. -/
def NoMatrix {α : Type} (x : Hex.Groebner.Computation α) : Prop :=
  ∀ s e s', x.run s = (.error e, s') → ∀ m, e ≠ .matrix m

abbrev Post (α : Type) : PostCond α (.except ComputeError (.arg Workspace .pure)) :=
  (fun _ _ => ⌜True⌝, fun e _ => ⌜∀ m, e ≠ .matrix m⌝, PUnit.unit)

theorem of_triple {α : Type} {x : Hex.Groebner.Computation α}
    (h : Triple (m := Hex.Groebner.Computation) (ps := .except ComputeError (.arg Workspace .pure)) x
      (fun _ => ⌜True⌝) (Post α)) : NoMatrix x := by
  intro s e s' hr
  rw [Triple.iff] at h
  have result := h s trivial
  change x s = _ at hr
  simpa [Std.Do.WP.wp, ExceptT.run, StateT.run, Id.run, Pure.pure, hr] using result

open Solve in
/-- A successful translation also passes its row-count and workspace checks. -/
theorem translate_bounds {context : Context} {limits : Limits} {M : SymbolicMatrix}
    {independent : Bool} {s s' : Workspace} {inp : SymbolicMatrix.Input}
    (h : (SymbolicMatrix.translate context limits M independent).run s = (.ok inp, s'))
    (hnd : M.columns.toList.Nodup)
    (hred : ∀ r ∈ M.reducers, ∀ id ∈ Support.ids r.polynomial.support, id ∈ M.columns)
    (htar : ∀ t ∈ M.targets, ∀ id ∈ Support.ids t.polynomial.support, id ∈ M.columns) :
    Frame s s' ∧ M.columns.size ≤ 4294967295 ∧
      inp.reducers.size + inp.targets.size ≤ 4294967295 ∧
      M.columns.size * (context.field.width.bytes + 4) < USize.size ∧
      List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) M.reducers.toList inp.reducers.toList ∧
      ∃ ordered : List BasisElement, ordered.Perm M.targets.toList ∧
        (independent = true → ordered = M.targets.toList) ∧
        List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) ordered inp.targets.toList ∧
        inp.sugars.toList = M.reducers.toList.map (·.sugar) ++ ordered.map (·.sugar) := by
  have H : Holds ((SymbolicMatrix.translate context limits M independent).run s)
      (fun inp s' => Frame s s' ∧ M.columns.size ≤ 4294967295 ∧
        inp.reducers.size + inp.targets.size ≤ 4294967295 ∧
        M.columns.size * (context.field.width.bytes + 4) < USize.size ∧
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
              red.1.size + a.1.size ≤ 4294967295 ∧
              M.columns.size * (context.field.width.bytes + 4) < USize.size ∧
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
      rename_i hrows
      split; · trivial
      rename_i hspace
      split; · trivial
      split; · trivial
      exact ⟨h4.trans h3, by omega, by omega, by omega, hrs ▸ hrall, ordered, hperm, hind, hts ▸ htall,
        by rw [htsug, hrsug]⟩
    split
    · rename_i hind
      exact tail M.targets.toList (List.Perm.refl _) (fun _ => rfl) s2 (h2.trans h1)
    · rename_i hind
      refine holds_mono (holds_spend limits _ s2) (fun _ s3 h3 => ?_) (fun _ _ _ => trivial)
      refine tail _ (List.mergeSort_perm _ _) (fun hi => by simp [hi] at hind) s3
        (h3.trans (h2.trans h1))
  exact H.ok h

open Solve Rows Elimination MatrixErrors in
/-- The matrix that `translate` builds from a valid symbolic matrix is admissible
input for the elimination kernel. -/
theorem translate_admissible {context : Context} {limits : Limits} {M : SymbolicMatrix}
    {independent : Bool} {s s' : Workspace} {inp : SymbolicMatrix.Input}
    (h : (SymbolicMatrix.translate context limits M independent).run s = (.ok inp, s'))
    (hM : Valid context s.table M) :
    Admissible context.field M.columns.size inp.reducers inp.targets inp.sugars := by
  obtain ⟨-, hcs, hrows, hspace, hrr, ordered, hperm, -, htt, hsug⟩ :=
    translate_bounds h hM.columns.nodup (fun r hr => ids_cover (hM.reducer_cover r hr))
      (fun t ht => ids_cover (hM.target_cover t ht))
  have l1 := hrr.length_eq
  have l2 := htt.length_eq
  have l3 := congrArg List.length hsug
  simp only [Array.length_toList, List.length_append, List.length_map] at l1 l2 l3
  refine ⟨hcs, hrows, hspace, Or.inr (by omega), fun r hr => ?_, fun t ht => ?_⟩
  · obtain ⟨x, hx, hR⟩ := (forall₂_mem hrr).2 r (by simpa using hr)
    exact hR.valid hM.columns (hM.reducer x (by simpa using hx)).1
  · obtain ⟨x, hx, hR⟩ := (forall₂_mem htt).2 t (by simpa using ht)
    exact hR.valid hM.columns (hM.target x (by simpa using hperm.mem_iff.mp hx))

section
open Solve Rows Elimination
variable {field : PrimeField}

/-- Vectors with pairwise distinct leading columns are linearly independent. -/
theorem independent_of_leads {n : Nat} (u : Fin n → (ℕ →₀ K field)) (l : Fin n → Nat)
    (hinj : Function.Injective l) (hne : ∀ i, u i (l i) ≠ 0)
    (hz : ∀ i, ∀ c < l i, u i c = 0) : LinearIndependent (K field) u := by
  have hp : Fact field.modulus.toNat.Prime := ⟨fieldPrime field⟩
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hcon
  push Not at hcon
  obtain ⟨i1, hi1, hg1⟩ := hcon
  have hS : (s.filter fun i => g i ≠ 0).Nonempty := ⟨i1, by simp [hi1, hg1]⟩
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image _ l hS
  simp only [Finset.mem_filter] at hi0
  have hev := congrArg (fun f => f (l i0)) hsum
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.coe_zero, Pi.zero_apply] at hev
  rw [Finset.sum_eq_single i0] at hev
  · exact mul_ne_zero hi0.2 (hne i0) hev
  · intro j hj hji
    by_cases hgj : g j = 0
    · simp [hgj]
    · have hle := hmin j (by simp [hj, hgj])
      have hlt : l i0 < l j := lt_of_le_of_ne hle (fun h => hji (hinj h.symm))
      rw [hz j _ hlt, mul_zero]
  · intro h; exact absurd hi0.1 h

/-- A strictly increasing map of `[0, m)` into `[0, n)` needs `m ≤ n`. -/
theorem le_of_strictMono {m n : Nat} {f : Nat → Nat} (hf : ∀ i j, i < j → j < m → f i < f j)
    (hlt : ∀ i < m, f i < n) : m ≤ n := by
  have hge : ∀ i < m, i ≤ f i := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih => intro hi; have := ih (by omega); have := hf i (i + 1) (by omega) hi; omega
  rcases m with _ | m
  · omega
  · have := hge m (by omega); have := hlt m (by omega); omega

/-- Back-substitution keeps one pivot per input row: an echelon form, with no
reducers, of valid nonzero rows with pairwise distinct leading columns has as
many rows as the input. -/
theorem echelon_size_eq {columns : Nat} {targets : Array SparseRow} {E : Hex.Groebner.Echelon}
    (hE : EchelonSpec field columns #[] targets E)
    (hvalid : ∀ t ∈ targets, RowValid field columns t ∧ 0 < t.size)
    (hlead : ∀ i j (hi : i < targets.size) (hj : j < targets.size),
      lead targets[i] = lead targets[j] → i = j) :
    E.rows.size = targets.size := by
  have hp : Fact field.modulus.toNat.Prime := ⟨fieldPrime field⟩
  classical
  apply Nat.le_antisymm
  · obtain ⟨order, origin, hperm, hmono, hcr⟩ := hE.created
    have hfilt : E.rows.toList.filter (·.fromTarget) = E.rows.toList :=
      List.filter_eq_self.mpr fun q hq => by simpa using fromTarget_of_empty hE q (by simpa using hq)
    rw [hfilt] at hperm
    have hlen : order.length = E.rows.size := by rw [hperm.length_eq]; simp
    rw [← hlen]
    exact le_of_strictMono hmono fun i hi => (hcr i hi).1
  · let u : Fin targets.size → (ℕ →₀ K field) := fun i => rowVec field targets[i]
    have hind : LinearIndependent (K field) u :=
      independent_of_leads u (fun i => lead targets[i])
        (fun i j h => Fin.ext (hlead i j i.isLt j.isLt h))
        (fun i => rowVec_lead_ne (hvalid _ (Array.getElem_mem i.isLt)).1
          (hvalid _ (Array.getElem_mem i.isLt)).2)
        (fun i c hc => rowVec_apply_lt_lead field columns _ (hvalid _ (Array.getElem_mem i.isLt)).1 c hc)
    let w : Fin E.rows.size → (ℕ →₀ K field) := fun j => rowVec field E.rows[j].row
    have hspan : Set.range u ≤ Submodule.span (K field) (Set.range w) := by
      rintro _ ⟨i, rfl⟩
      have hmem : u i ∈ Submodule.span (K field) (vecs field #[] ∪ vecs field targets) :=
        Submodule.subset_span (Or.inr ⟨_, Array.getElem_mem i.isLt, rfl⟩)
      rw [← hE.span] at hmem
      refine (Submodule.span_le.mpr ?_) hmem
      rintro v (hv | ⟨q, hq, -, rfl⟩)
      · simp [vecs] at hv
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hq
        exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    have h1 := linearIndependent_le_span' u hind (Set.range w) hspan
    have h2 := Fintype.card_range_le w
    rw [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_le] at h1
    simpa using h1.trans h2

end

/-- The error predicate of the solver: anything but a matrix error. -/
abbrev Clean (e : ComputeError) (_ : Workspace) : Prop := ∀ m, e ≠ .matrix m

theorem holds_outcome {α : Type} (r : Except MatrixError α) (s : Workspace)
    (Q : α → Workspace → Prop) (hok : ∀ a, r = .ok a → Q a s)
    (herr : ∀ e, r = .error e → ∃ x, e = .exhausted x ∧ x ≠ .traceNodes) :
    Holds ((SymbolicMatrix.matrixOutcome r).run s) Q Clean := by
  cases r with
  | ok a => exact hok a rfl
  | error e =>
    obtain ⟨x, rfl, hx⟩ := herr e rfl
    cases x <;> first | exact absurd rfl hx | (intro m h; cases h)

section
open Solve Rows Elimination MatrixErrors

/-- Distinct leading columns below `columns` number at most `columns`. -/
theorem size_le_columns {field : PrimeField} {columns : Nat} {rows : Array (SparseRow × UInt64 × Nat)}
    (hvalid : ∀ x ∈ rows, RowValid field columns x.1) (hmonic : ∀ x ∈ rows, Monic field x.1)
    (hsorted : rows.toList.Pairwise fun a b => lead a.1 < lead b.1) : rows.size ≤ columns := by
  have hs := List.pairwise_iff_getElem.mp hsorted
  refine le_of_strictMono (f := fun i => lead (rows[i]!).1) (fun i j hij hj => ?_) (fun i hi => ?_)
  · have := hs i j (by simpa using (by omega : i < rows.size)) (by simpa using hj) hij
    simpa [getElem!_pos rows i (by omega), getElem!_pos rows j hj] using this
  · rw [getElem!_pos rows i hi]
    have hm := hmonic _ (Array.getElem_mem hi)
    exact (hvalid _ (Array.getElem_mem hi)).column_lt 0 hm.1

/-- On valid monic rows in strictly increasing leading-column order, within an
admissible column count, back-substitution never fails with a matrix error:
its kernel call reports none and returns one pivot per row, so its pivot-count
check never fires. -/
theorem interreduce_ne_matrix {context : Context} {limits : Limits} {columns : Nat}
    {rows : Array (SparseRow × UInt64 × Nat)} (s : Workspace)
    (hcols : columns ≤ 4294967295)
    (hspace : columns * (context.field.width.bytes + 4) < USize.size)
    (hvalid : ∀ x ∈ rows, RowValid context.field columns x.1)
    (hmonic : ∀ x ∈ rows, Monic context.field x.1)
    (hsorted : rows.toList.Pairwise fun a b => lead a.1 < lead b.1) :
    Holds ((SymbolicMatrix.interreduce context limits columns rows).run s)
      (fun _ _ => True) Clean := by
  have hsz := size_le_columns hvalid hmonic hsorted
  have hs := List.pairwise_iff_getElem.mp hsorted
  set targets := rows.reverse.map (·.1) with htargets
  have htv : ∀ t ∈ targets, RowValid context.field columns t ∧ 0 < t.size := by
    intro t ht
    simp only [htargets, Array.mem_map, Array.mem_reverse] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    exact ⟨hvalid x hx, (hmonic x hx).1⟩
  have hinput : Admissible context.field columns #[] targets (rows.reverse.map (·.2.2)) :=
    ⟨hcols, by simp [htargets]; omega, hspace, Or.inr (by simp [htargets]),
      fun r hr => by simp at hr, fun t ht => (htv t ht).1⟩
  have hlead : ∀ i j (hi : i < targets.size) (hj : j < targets.size),
      lead targets[i] = lead targets[j] → i = j := by
    intro i j hi hj he
    have hn : targets.size = rows.size := by simp [htargets]
    simp only [htargets, Array.getElem_map, Array.getElem_reverse] at he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hs (rows.size - 1 - j) (rows.size - 1 - i) (by simp; omega) (by simp; omega) (by omega)
      simp only [Array.getElem_toList] at this
      omega
    · have := hs (rows.size - 1 - i) (rows.size - 1 - j) (by simp; omega) (by simp; omega) (by omega)
      simp only [Array.getElem_toList] at this
      omega
  unfold SymbolicMatrix.interreduce
  refine holds_spend_bind _ _ _ _ (fun s1 h1 => ?_) (fun _ _ m h => by cases h)
  simp only [holds_bind, holds_ite, holds_throw, holds_get, holds_set, holds_pure]
  split
  · intro m h; cases h
  split
  · intro m h; cases h
  refine holds_matrixLimits _ _ _ _ _ _ _ _ fun ml => ?_
  refine holds_outcome _ _ _ (fun E hE => ?_) (fun e he => ?_)
  · have hspec := eliminateWith_spec _ _ _ _ _ _ _ E hE
    have hsize := echelon_size_eq hspec htv hlead
    split
    · rename_i hne
      simp only [bne_iff_ne, ne_eq] at hne
      exact absurd (by rw [hsize]; simp) hne
    · trivial
  · exact eliminateWith_exhausted _ _ _ _ _ _ _ hinput e he

end

/-- A sufficient precondition for `Q` after a call that never fails with a matrix
error: `Q` holds after every successful run from this state, and the error part
of `Q` holds for every non-matrix error and every workspace, reachable or not.
It suits error postconditions that ignore the workspace, as here. -/
def Pre {α : Type} (x : Hex.Groebner.Computation α)
    (Q : PostCond α (.except ComputeError (.arg Workspace .pure))) :
    Assertion (.except ComputeError (.arg Workspace .pure)) :=
  fun s => ⌜(∀ a s', x.run s = (.ok a, s') → (Q.1 a s').down) ∧
    ∀ e s', (∀ m, e ≠ .matrix m) → (Q.2.1 e s').down⌝

theorem pre_of {α : Type} {x : Hex.Groebner.Computation α}
    {Q : PostCond α (.except ComputeError (.arg Workspace .pure))} {s : Workspace}
    (hok : ∀ a s', x.run s = (.ok a, s') → (Q.1 a s').down)
    (herr : ∀ e s', (∀ m, e ≠ .matrix m) → (Q.2.1 e s').down) : (Pre x Q s).down :=
  ⟨hok, herr⟩

theorem spec_of {α : Type} {x : Hex.Groebner.Computation α} (hx : NoMatrix x)
    (Q : PostCond α (.except ComputeError (.arg Workspace .pure))) :
    Triple (m := Hex.Groebner.Computation) (ps := .except ComputeError (.arg Workspace .pure)) x
      (Pre x Q) Q := by
  rw [Triple.iff]
  intro s ⟨hok, herr⟩
  cases hr : x.run s with
  | mk r s' =>
    change x s = _ at hr
    cases r with
    | ok a => simpa [Std.Do.WP.wp, ExceptT.run, StateT.run, Id.run, Pure.pure, hr] using hok a s' hr
    | error e =>
      simpa [Std.Do.WP.wp, ExceptT.run, StateT.run, Id.run, Pure.pure, hr] using
        herr e s' (hx s e s' hr)

macro "clean_tac" : tactic => `(tactic| (
  mvcgen
  repeat (
    any_goals refine pre_of (fun _ _ _ => ?_) (fun _ _ _ => ?_)
    all_goals try mvcgen)
  all_goals first
    | exact (fun _ _ => ⌜True⌝, fun e _ => ⌜∀ m, e ≠ ComputeError.matrix m⌝, PUnit.unit)
    | skip
  all_goals first
    | exact ExceptConds.entails.refl _
    | skip
  all_goals simp_all))

set_option linter.deprecated.syntax false in
set_option maxRecDepth 20000 in
theorem zeros_clean (size : Nat) (native : Bool) : NoMatrix (ColumnMap.zeros size native) := by
  apply of_triple
  unfold ColumnMap.zeros
  clean_tac

set_option linter.deprecated.syntax false in
set_option maxRecDepth 20000 in
theorem hash_clean (limits : Limits) (columns : Array Nat) :
    NoMatrix (ColumnMap.buildHash limits columns) := by
  apply of_triple
  unfold ColumnMap.buildHash Computation.spend
  clean_tac

@[spec] theorem zeros_spec (size : Nat) (native : Bool)
    (Q : PostCond ByteArray (.except ComputeError (.arg Workspace .pure))) :
    Triple (ColumnMap.zeros size native) (Pre (ColumnMap.zeros size native) Q) Q := spec_of (zeros_clean size native) Q
@[spec] theorem hash_spec (limits : Limits) (columns : Array Nat)
    (Q : PostCond ColumnMap (.except ComputeError (.arg Workspace .pure))) :
    Triple (ColumnMap.buildHash limits columns) (Pre (ColumnMap.buildHash limits columns) Q) Q := spec_of (hash_clean limits columns) Q

set_option linter.deprecated.syntax false in
set_option maxRecDepth 20000 in
theorem index_clean (limits : Limits) (columns : Array Nat) :
    NoMatrix (ColumnMap.index limits columns) := by
  apply of_triple
  unfold ColumnMap.index Computation.spend Computation.allocate
  clean_tac


@[spec] theorem index_spec (limits : Limits) (columns : Array Nat)
    (Q : PostCond ColumnMap (.except ComputeError (.arg Workspace .pure))) :
    Triple (ColumnMap.index limits columns) (Pre (ColumnMap.index limits columns) Q) Q :=
  spec_of (index_clean limits columns) Q

set_option linter.deprecated.syntax false in
set_option maxRecDepth 20000 in
theorem build_clean (limits : Limits) (columns : Array Nat) :
    NoMatrix (ColumnMap.build limits columns) := by
  apply of_triple
  unfold ColumnMap.build Computation.spend Computation.allocate
  clean_tac

@[spec] theorem build_spec (limits : Limits) (columns : Array Nat)
    (Q : PostCond ColumnMap (.except ComputeError (.arg Workspace .pure))) :
    Triple (ColumnMap.build limits columns) (Pre (ColumnMap.build limits columns) Q) Q :=
  spec_of (build_clean limits columns) Q

set_option linter.deprecated.syntax false in
set_option maxRecDepth 20000 in
theorem row_clean (context : Context) (limits : Limits) (positions : ColumnMap)
    (p : Hex.Groebner.Polynomial) : NoMatrix (SymbolicMatrix.row context limits positions p) := by
  apply of_triple
  unfold SymbolicMatrix.row Computation.spend Computation.allocate
  clean_tac

@[spec] theorem row_spec (context : Context) (limits : Limits) (positions : ColumnMap)
    (p : Hex.Groebner.Polynomial)
    (Q : PostCond SparseRow (.except ComputeError (.arg Workspace .pure))) :
    Triple (SymbolicMatrix.row context limits positions p)
      (Pre (SymbolicMatrix.row context limits positions p) Q) Q :=
  spec_of (row_clean context limits positions p) Q

set_option linter.deprecated.syntax false in
set_option maxRecDepth 20000 in
theorem translate_clean (context : Context) (limits : Limits) (M : SymbolicMatrix)
    (independent : Bool) : NoMatrix (SymbolicMatrix.translate context limits M independent) := by
  apply of_triple
  unfold SymbolicMatrix.translate Computation.spend
  clean_tac

set_option linter.deprecated.syntax false in
set_option maxRecDepth 20000 in
theorem inverse_clean (field : PrimeField) (limits : Limits) (a : UInt64) :
    NoMatrix (Computation.inverse field limits a) := by
  apply of_triple
  unfold Computation.inverse Computation.spend
  clean_tac

@[spec] theorem inverse_spec (field : PrimeField) (limits : Limits) (a : UInt64)
    (Q : PostCond UInt64 (.except ComputeError (.arg Workspace .pure))) :
    Triple (Computation.inverse field limits a) (Pre (Computation.inverse field limits a) Q) Q :=
  spec_of (inverse_clean field limits a) Q

set_option linter.deprecated.syntax false in
set_option maxRecDepth 20000 in
theorem scale_clean (context : Context) (limits : Limits) (p : Hex.Groebner.Polynomial)
    (factor : UInt64) : NoMatrix (p.scale context limits factor) := by
  apply of_triple
  unfold Hex.Groebner.Polynomial.scale Computation.spend Computation.allocate
  clean_tac

@[spec] theorem scale_spec (context : Context) (limits : Limits) (p : Hex.Groebner.Polynomial)
    (factor : UInt64) (Q : PostCond Hex.Groebner.Polynomial (.except ComputeError (.arg Workspace .pure))) :
    Triple (p.scale context limits factor) (Pre (p.scale context limits factor) Q) Q :=
  spec_of (scale_clean context limits p factor) Q

set_option linter.deprecated.syntax false in
set_option maxRecDepth 20000 in
theorem decode_clean (context : Context) (limits : Limits) (columns : Array Nat) (row : SparseRow)
    (multiplier : UInt64) (sugar : Nat) (monic : Bool) :
    NoMatrix (SymbolicMatrix.decode context limits columns row multiplier sugar monic) := by
  apply of_triple
  unfold SymbolicMatrix.decode Computation.spend Computation.allocate
  clean_tac


theorem holds_clean {α : Type} {x : Hex.Groebner.Computation α} (hx : NoMatrix x)
    (s : Workspace) : Holds (x.run s) (fun _ _ => True) Clean := by
  rcases h : x.run s with ⟨_ | a, s'⟩
  · exact hx s _ s' h
  · trivial

theorem decode_loop (context : Context) (limits : Limits) (columns : Array Nat) (monic : Bool)
    (rows : List (SparseRow × UInt64 × Nat)) (init : Array BasisElement) (s : Workspace) :
    Holds ((forIn rows init fun (x : SparseRow × UInt64 × Nat) (b : Array BasisElement) => do
        let d ← SymbolicMatrix.decode context limits columns x.1 x.2.1 x.2.2 monic
        pure (ForInStep.yield (b.push d))).run s) (fun _ _ => True) Clean := by
  refine Solve.holds_forIn' rows init _ (fun _ _ _ => True) _ _ (fun x _ b s _ => ?_)
    (fun _ _ _ => trivial) s trivial
  rw [holds_bind]
  refine holds_mono (holds_clean (decode_clean _ _ _ _ _ _ _) s) (fun _ _ _ => trivial)
    (fun _ _ h => h)

open Solve Rows Elimination MatrixErrors in
/-- On a valid symbolic matrix, the F4 matrix solve never fails with a matrix
error. In particular the
kernel reports no internal error and back-substitution's pivot-count check never
fires. -/
theorem solve_clean {context : Context} {limits : Limits} {M : SymbolicMatrix}
    {monic independent : Bool} (s : Workspace) (hM : Valid context s.table M) :
    Holds ((SymbolicMatrix.solve context limits M monic independent).run s)
      (fun _ _ => True) Clean := by
  unfold SymbolicMatrix.solve
  simp only [holds_bind, holds_ite, holds_get, holds_set, holds_pure, ← Array.forIn_toList]
  rcases htr : (SymbolicMatrix.translate context limits M independent).run s with ⟨_ | inp, s1⟩
  · exact translate_clean _ _ _ _ s _ _ htr
  rw [holds_ok]
  have hadm := translate_admissible htr hM
  obtain ⟨-, hcs, -, hspace, -⟩ :=
    translate_bounds htr hM.columns.nodup (fun r hr => ids_cover (hM.reducer_cover r hr))
      (fun t ht => ids_cover (hM.target_cover t ht))
  refine holds_matrixLimits _ _ _ _ _ _ _ _ fun ml => ?_
  cases independent
  · simp only [Bool.false_eq_true, ite_false]
    cases hres : (eliminateWith context.field ml M.columns.size inp.reducers inp.targets false
        inp.sugars limits.nativeRows).result with
    | error e =>
      refine holds_outcome _ _ _ (fun _ h => by simp [Except.map] at h) (fun e' he => ?_)
      simp only [Except.map, Except.error.injEq] at he
      subst he
      exact eliminateWith_exhausted _ _ _ _ _ _ _ hadm e hres
    | ok E =>
      refine holds_outcome _ _ _ (fun rows hrows => ?_) (fun e' he => by simp [Except.map] at he)
      simp only [Except.map, Except.ok.injEq] at hrows
      subst hrows
      have hP := pivots_of_spec (eliminateWith_spec _ _ _ _ _ _ _ E hres)
      split
      · exact decode_loop _ _ _ _ _ _ _
      · exact holds_mono (interreduce_ne_matrix _ hcs hspace hP.valid hP.monic hP.sorted)
          (fun _ _ _ => decode_loop _ _ _ _ _ _ _) (fun _ _ h => h)
  · simp only [ite_true, Bool.true_or]
    cases hres : (reduceRowsWith context.field ml M.columns.size inp.reducers inp.targets false
        inp.sugars limits.nativeRows).result with
    | error e =>
      refine holds_outcome _ _ _ (fun _ h => by simp [Except.map] at h) (fun e' he => ?_)
      simp only [Except.map, Except.error.injEq] at he
      subst he
      exact reduceRowsWith_exhausted _ _ _ _ _ _ _ hadm e hres
    | ok R =>
      refine holds_outcome _ _ _ (fun rows hrows => ?_) (fun e' he => by simp [Except.map] at he)
      exact decode_loop _ _ _ _ _ _ _


/-- On a valid symbolic matrix, joint target elimination never fails with a
matrix error. -/
public theorem eliminate_ne_matrix {context : Context} {limits : Limits} {M : SymbolicMatrix} {monic : Bool}
    {s s' : Workspace} {e : ComputeError} (hM : Solve.Valid context s.table M)
    (h : (SymbolicMatrix.eliminate context limits M monic).run s = (.error e, s')) :
    ∀ m, e ≠ .matrix m := by
  have H := solve_clean (limits := limits) (monic := monic) (independent := false) s hM
  unfold SymbolicMatrix.eliminate at h
  rw [h] at H
  exact H

/-- On a valid symbolic matrix, independent target reduction never fails with a
matrix error. -/
public theorem reduce_ne_matrix {context : Context} {limits : Limits} {M : SymbolicMatrix}
    {s s' : Workspace} {e : ComputeError} (hM : Solve.Valid context s.table M)
    (h : (SymbolicMatrix.reduce context limits M).run s = (.error e, s')) :
    ∀ m, e ≠ .matrix m := by
  have H := solve_clean (limits := limits) (monic := false) (independent := true) s hM
  unfold SymbolicMatrix.reduce at h
  rw [h] at H
  exact H

/--
info: '_private.HexGroebnerTheory.Refines.Solve.Errors.0.HexGroebnerTheory.Refines.SolveErrors.translate_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms translate_admissible

/--
info: '_private.HexGroebnerTheory.Refines.Solve.Errors.0.HexGroebnerTheory.Refines.SolveErrors.echelon_size_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms echelon_size_eq

/--
info: '_private.HexGroebnerTheory.Refines.Solve.Errors.0.HexGroebnerTheory.Refines.SolveErrors.interreduce_ne_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interreduce_ne_matrix

/--
info: '_private.HexGroebnerTheory.Refines.Solve.Errors.0.HexGroebnerTheory.Refines.SolveErrors.solve_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solve_clean

/--
info: 'HexGroebnerTheory.Refines.SolveErrors.eliminate_ne_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eliminate_ne_matrix

/--
info: 'HexGroebnerTheory.Refines.SolveErrors.reduce_ne_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms reduce_ne_matrix

end HexGroebnerTheory.Refines.SolveErrors
