/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Solve.Errors
public import HexGroebnerTheory.Refines.Preprocess
import all HexGroebnerTheory.Refines.Solve.Errors
import all HexGroebnerTheory.Refines.Solve.Run
import all HexGroebnerTheory.Refines.Scale
import all HexGroebner.Symbolic
import all HexGroebner.Runtime
import all HexGroebner.Polynomial
import all HexGroebner.ReducerCache
import all HexGroebner.Reducer
import all HexGroebner.PairRows
public import Std.Do
meta import Std.Tactic.Do

/-!
# F4 row preparation reports no matrix errors

The two preparation steps before an F4 matrix solve throw `.matrix .dimensions`
on malformed input, which F4 reports as an internal error. On the input the F4
driver supplies they never fail with `ComputeError.matrix`:

* `prepare_ne_matrix`: `PairRows.prepare`, when every pair endpoint indexes the
  basis and every basis member is nonzero;
* `prepareWith_ne_matrix`: `SymbolicMatrix.prepareWith`, when the initial
  reducers are nonzero with pairwise distinct leading monomials.

Every helper they call (`spend`, `allocate`, monomial-table operations, support
scratch, reducer lookup and the reducer cache) fails only with non-matrix
errors.
-/

noncomputable section

namespace HexGroebnerTheory.Refines.PreprocessErrors
open Hex.Groebner Std.Do HexGroebnerTheory.Refines.SolveErrors

theorem tableError_clean (f : MonomialError) (m : MatrixError) :
    Computation.tableError f ≠ .matrix m := by
  cases f <;> simp [Computation.tableError]

theorem tableResult_clean (limits : Limits)
    (operation : MonomialTable → Nat → Nat → Nat → InternResult) :
    NoMatrix (Computation.tableResult limits operation) := by
  intro s e s' h m
  simp only [Computation.tableResult, ExceptT.run, ExceptT.mk] at h
  split at h
  · cases h
  · cases h; exact tableError_clean _ m

theorem products_clean (limits : Limits) (support : ByteArray) (monomial start count : Nat) :
    NoMatrix (Computation.products limits support monomial start count) := by
  intro s e s' h m
  simp only [Computation.products, ExceptT.run, ExceptT.mk] at h
  split at h
  · cases h
  · cases h; exact tableError_clean _ m

theorem supportStep_clean (operation : ByteArray → Array Nat → Option (ByteArray × Array Nat)) :
    NoMatrix (Computation.supportStep operation) := by
  intro s e s' h m
  simp only [Computation.supportStep, ExceptT.run, ExceptT.mk] at h
  split at h
  · cases h
  · cases h; nofun

set_option linter.deprecated.syntax false in
theorem findPortable_clean (context : Context) (index : ReducerIndex) (basis : Array BasisElement)
    (table : MonomialTable) (monomial initialWork maxWork : Nat) (prune : Bool) :
    Triple (m := Id)
      (ReducerIndex.findPortable context index basis table monomial initialWork maxWork prune)
      ⌜True⌝ (PostCond.noThrow fun out => ⌜∀ e, out.1 = .error e → ∀ m, e ≠ .matrix m⌝) := by
  unfold ReducerIndex.findPortable
  dsimp only [Id.run]
  mvcgen
  case inv1 =>
    exact Invariant.withEarlyReturnNewDo (fun _ _ => ⌜True⌝)
      (fun out _ => ⌜∀ e, out.1 = .error e → ∀ m, e ≠ .matrix m⌝)
  case inv2 => exact ⇓ _ => ⌜True⌝
  all_goals simp_all

theorem find_clean (context : Context) (limits : Limits) (index : ReducerIndex)
    (basis : Array BasisElement) (monomial hint : Nat) :
    NoMatrix (ReducerIndex.find context limits index basis monomial hint) := by
  intro s
  have hP : ∀ w e, (ReducerIndex.findPortable context index basis s.table monomial
      w limits.work true).1 = .error e → ∀ m, e ≠ .matrix m := by
    intro w
    have H := findPortable_clean context index basis s.table monomial w limits.work true
    rw [Triple.iff] at H
    simpa [Std.Do.WP.wp, PostCond.noThrow, Id.run] using H trivial
  intro e s' h m
  have h1 := congrArg Prod.fst h
  simp only [ReducerIndex.find, ExceptT.run, ExceptT.mk] at h1
  repeat' split at h1
  all_goals first | exact hP _ e h1 m | (intro hm; rw [hm] at h1; cases h1) | (cases h1; nofun)

theorem combine_clean (limits : Limits) (operation : MonomialTable.Operation) (a b : Nat) :
    NoMatrix (Computation.combine limits operation a b) := tableResult_clean _ _

@[spec] theorem combine_spec (limits : Limits) (operation : MonomialTable.Operation) (a b : Nat)
    (Q : PostCond Nat (.except ComputeError (.arg Workspace .pure))) :
    Triple (Computation.combine limits operation a b) (Pre (Computation.combine limits operation a b) Q) Q :=
  spec_of (combine_clean limits operation a b) Q

@[spec] theorem products_spec (limits : Limits) (support : ByteArray) (monomial start count : Nat)
    (Q : PostCond ByteArray (.except ComputeError (.arg Workspace .pure))) :
    Triple (Computation.products limits support monomial start count) (Pre (Computation.products limits support monomial start count) Q) Q :=
  spec_of (products_clean limits support monomial start count) Q

@[spec] theorem supportStep_spec (operation : ByteArray → Array Nat → Option (ByteArray × Array Nat))
    (Q : PostCond Unit (.except ComputeError (.arg Workspace .pure))) :
    Triple (Computation.supportStep operation) (Pre (Computation.supportStep operation) Q) Q :=
  spec_of (supportStep_clean operation) Q

@[spec] theorem find_spec (context : Context) (limits : Limits) (index : ReducerIndex) (basis : Array BasisElement) (monomial hint : Nat)
    (Q : PostCond (Option Nat) (.except ComputeError (.arg Workspace .pure))) :
    Triple (ReducerIndex.find context limits index basis monomial hint)
      (Pre (ReducerIndex.find context limits index basis monomial hint) Q) Q :=
  spec_of (find_clean context limits index basis monomial hint) Q

set_option linter.deprecated.syntax false in
theorem choose_clean (context : Context) (limits : Limits) (index : ReducerIndex)
    (basis : Array BasisElement) (choices : Std.HashMap Nat Nat) (monomial hint : Nat) :
    NoMatrix (ReducerIndex.choose context limits index basis choices monomial hint) := by
  apply of_triple
  unfold ReducerIndex.choose Computation.spend
  clean_tac

@[spec] theorem choose_spec (context : Context) (limits : Limits) (index : ReducerIndex)
    (basis : Array BasisElement) (choices : Std.HashMap Nat Nat) (monomial hint : Nat)
    (Q : PostCond (Option Nat) (.except ComputeError (.arg Workspace .pure))) :
    Triple (ReducerIndex.choose context limits index basis choices monomial hint)
      (Pre (ReducerIndex.choose context limits index basis choices monomial hint) Q) Q :=
  spec_of (choose_clean context limits index basis choices monomial hint) Q

set_option linter.deprecated.syntax false in
set_option maxRecDepth 20000 in
theorem multiply_clean (context : Context) (limits : Limits) (p : Hex.Groebner.Polynomial) (monomial : Nat) :
    NoMatrix (p.multiply context limits monomial) := by
  apply of_triple
  unfold Hex.Groebner.Polynomial.multiply Computation.allocate
  clean_tac

@[spec] theorem multiply_spec (context : Context) (limits : Limits) (p : Hex.Groebner.Polynomial) (monomial : Nat)
    (Q : PostCond Hex.Groebner.Polynomial (.except ComputeError (.arg Workspace .pure))) :
    Triple (p.multiply context limits monomial) (Pre (p.multiply context limits monomial) Q) Q :=
  spec_of (multiply_clean context limits p monomial) Q

set_option linter.deprecated.syntax false in
set_option maxRecDepth 20000 in
theorem cache_clean (context : Context) (limits : Limits) (cache : ReducerCache) (base : Hex.Groebner.Polynomial) (multiplier : Nat) (keep : Bool := true) :
    NoMatrix (cache.multiply context limits base multiplier keep) := by
  apply of_triple
  unfold ReducerCache.multiply ReducerCache.store Computation.spend Computation.allocate
  clean_tac

@[spec] theorem cache_spec (context : Context) (limits : Limits) (cache : ReducerCache) (base : Hex.Groebner.Polynomial) (multiplier : Nat) (keep : Bool)
    (Q : PostCond (Hex.Groebner.Polynomial × ReducerCache) (.except ComputeError (.arg Workspace .pure))) :
    Triple (cache.multiply context limits base multiplier keep) (Pre (cache.multiply context limits base multiplier keep) Q) Q :=
  spec_of (cache_clean context limits cache base multiplier keep) Q

set_option linter.deprecated.syntax false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem reset_clean (limits : Limits) :
    NoMatrix (Computation.resetSupport limits) := by
  apply of_triple
  unfold Computation.resetSupport Computation.spend
  clean_tac

@[spec] theorem reset_spec (limits : Limits)
    (Q : PostCond Unit (.except ComputeError (.arg Workspace .pure))) :
    Triple (Computation.resetSupport limits) (Pre (Computation.resetSupport limits) Q) Q :=
  spec_of (reset_clean limits) Q

set_option linter.deprecated.syntax false in
theorem spend_clean (limits : Limits) (amount : Nat) : NoMatrix (Computation.spend limits amount) := by
  apply of_triple
  unfold Computation.spend
  clean_tac

set_option linter.deprecated.syntax false in
theorem allocate_clean (limits : Limits) (amount : Nat) :
    NoMatrix (Computation.allocate limits amount) := by
  apply of_triple
  unfold Computation.allocate
  clean_tac

@[spec] theorem spend_spec (limits : Limits) (amount : Nat)
    (Q : PostCond Unit (.except ComputeError (.arg Workspace .pure))) :
    Triple (Computation.spend limits amount) (Pre (Computation.spend limits amount) Q) Q :=
  spec_of (spend_clean limits amount) Q

@[spec] theorem allocate_spec (limits : Limits) (amount : Nat)
    (Q : PostCond Unit (.except ComputeError (.arg Workspace .pure))) :
    Triple (Computation.allocate limits amount) (Pre (Computation.allocate limits amount) Q) Q :=
  spec_of (allocate_clean limits amount) Q

set_option linter.deprecated.syntax false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem queue_clean (limits : Limits) (support : ByteArray) :
    NoMatrix (Computation.queueSupport limits support) := by
  apply of_triple
  unfold Computation.queueSupport
  clean_tac

@[spec] theorem queue_spec (limits : Limits) (support : ByteArray)
    (Q : PostCond Unit (.except ComputeError (.arg Workspace .pure))) :
    Triple (Computation.queueSupport limits support) (Pre (Computation.queueSupport limits support) Q) Q :=
  spec_of (queue_clean limits support) Q

set_option linter.deprecated.syntax false in
set_option maxRecDepth 20000 in
theorem sort_clean (context : Context) (limits : Limits) :
    NoMatrix (Computation.sortSupport context limits) := by
  apply of_triple
  unfold Computation.sortSupport Computation.spend
  clean_tac

@[spec] theorem sort_spec (context : Context) (limits : Limits)
    (Q : PostCond (Array Nat) (.except ComputeError (.arg Workspace .pure))) :
    Triple (Computation.sortSupport context limits) (Pre (Computation.sortSupport context limits) Q) Q :=
  spec_of (sort_clean context limits) Q

set_option linter.deprecated.syntax false in
set_option maxRecDepth 20000 in
theorem rowMultiply_clean (context : Context) (limits : Limits) (basis : Array BasisElement) (cache : ReducerCache) (source lcm sugar : Nat) (keep : Bool) :
    NoMatrix (Hex.Groebner.PairRows.multiply context limits basis cache source lcm sugar keep) := by
  apply of_triple
  unfold Hex.Groebner.PairRows.multiply
  clean_tac

@[spec] theorem rowMultiply_spec (context : Context) (limits : Limits) (basis : Array BasisElement) (cache : ReducerCache) (source lcm sugar : Nat) (keep : Bool)
    (Q : PostCond (SymbolicReducer × ReducerCache) (.except ComputeError (.arg Workspace .pure))) :
    Triple (Hex.Groebner.PairRows.multiply context limits basis cache source lcm sugar keep) (Pre (Hex.Groebner.PairRows.multiply context limits basis cache source lcm sugar keep) Q) Q :=
  spec_of (rowMultiply_clean context limits basis cache source lcm sugar keep) Q

set_option linter.deprecated.syntax false in
open Solve (holds_ite holds_throw holds_forIn') in
/-- With every pair endpoint inside the basis and every basis member nonzero,
`PairRows.prepare` never fails with a matrix error. -/
public theorem prepare_ne_matrix {context : Context} {limits : Limits} {basis : Array BasisElement}
    {pairs : Array CriticalPair} {cache : ReducerCache} {s s' : Workspace} {e : ComputeError}
    (hpairs : ∀ p ∈ pairs, p.left < basis.size ∧ p.right < basis.size)
    (hbasis : ∀ g ∈ basis, 0 < g.polynomial.size)
    (h : (Hex.Groebner.PairRows.prepare context limits basis pairs cache).run s = (.error e, s')) :
    ∀ m, e ≠ .matrix m := by
  have hnz : ∀ i < basis.size, basis[i]!.polynomial.size ≠ 0 := fun i hi => by
    rw [getElem!_pos basis i hi]; exact Nat.pos_iff_ne_zero.mp (hbasis _ (Array.getElem_mem hi))
  have H : Holds ((Hex.Groebner.PairRows.prepare context limits basis pairs cache).run s)
      (fun _ _ => True) Clean := by
    unfold Hex.Groebner.PairRows.prepare
    simp only [← Array.forIn_toList]
    rw [holds_bind]
    refine holds_mono (holds_forIn' _ _ _ (fun xs _ _ => ∃ done, done ++ xs = pairs.toList)
      (fun _ _ => True) Clean ?_ (fun _ _ _ => trivial) s ⟨[], rfl⟩) (fun st w _ => ?_)
      (fun _ _ h => h)
    · rintro pair xs st w ⟨done, hd⟩
      have hp : pair ∈ pairs := by rw [← Array.mem_toList_iff, ← hd]; simp
      obtain ⟨hl, hr⟩ := hpairs pair hp
      refine holds_spend_bind _ _ _ _ (fun w1 _ => ?_) (fun _ _ m h => by cases h)
      rw [holds_ite]
      split
      · rename_i hc; simp at hc; omega
      rw [holds_ite]
      split
      · rename_i hc
        simp only [Bool.or_eq_true, beq_iff_eq] at hc
        exact absurd hc (by simp [hnz _ hl, hnz _ hr])
      split <;> exact ⟨done ++ [pair], by simpa using hd⟩
    · refine holds_clean ?_ w
      apply of_triple
      clean_tac
  rw [h] at H
  exact H

set_option linter.deprecated.syntax false in
open Solve (holds_ite holds_throw holds_forIn') in
/-- With nonzero initial reducers whose leading monomials are pairwise distinct,
`SymbolicMatrix.prepareWith` never fails with a matrix error. -/
public theorem prepareWith_ne_matrix {context : Context} {limits : Limits} {index : ReducerIndex}
    {basis targets : Array BasisElement} {cache : ReducerCache} {initial : Array SymbolicReducer}
    {choices : Std.HashMap Nat Nat} {record : Bool} {s s' : Workspace} {e : ComputeError}
    (hnz : ∀ r ∈ initial, 0 < r.polynomial.size)
    (hdistinct : (initial.toList.map Preprocess.lead).Nodup)
    (h : (SymbolicMatrix.prepareWith context limits index basis targets cache initial choices record).run s =
      (.error e, s')) :
    ∀ m, e ≠ .matrix m := by
  have H : Holds ((SymbolicMatrix.prepareWith context limits index basis targets cache initial
      choices record).run s)
      (fun _ _ => True) Clean := by
    unfold SymbolicMatrix.prepareWith SymbolicMatrix.close SymbolicMatrix.step
    simp only [← Array.forIn_toList]
    rw [holds_bind]
    refine holds_mono (holds_clean (reset_clean limits) s) (fun _ w _ => ?_) (fun _ _ h => h)
    rw [holds_bind]
    refine holds_mono (holds_forIn' _ _ _ (fun xs (closed : Std.HashSet Nat) _ =>
        ∃ done, done ++ xs = initial.toList ∧ ∀ m, closed.contains m = true ↔ m ∈ done.map Preprocess.lead)
      (fun _ _ => True) Clean ?_ (fun _ _ _ => trivial) w ⟨[], rfl, by simp⟩) (fun st w _ => ?_)
      (fun _ _ h => h)
    · rintro r xs closed w ⟨done, hd, hc⟩
      have hr : r ∈ initial := by rw [← Array.mem_toList_iff, ← hd]; simp
      have hnd := hdistinct
      rw [← hd] at hnd
      simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
      have hfresh : closed.contains (r.polynomial.monomial 0) = false := by
        cases hk : closed.contains (r.polynomial.monomial 0)
        · rfl
        · exact absurd ((hc _).mp hk) (fun hm => hnd.2.2 _ hm _ (List.mem_cons_self) rfl)
      rw [holds_ite]
      split
      · rename_i hcond
        simp only [Bool.or_eq_true, beq_iff_eq, hfresh] at hcond
        exact absurd hcond (by have := hnz r hr; simp; omega)
      refine holds_spend_bind _ _ _ _ (fun w1 _ => ?_) (fun _ _ m h => by cases h)
      rw [holds_bind]
      refine holds_mono (holds_clean (queue_clean limits _) w1) (fun _ _ _ => ?_) (fun _ _ h => h)
      refine ⟨done ++ [r], by simpa using hd, fun m => ?_⟩
      simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hc, List.map_append,
        List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, Preprocess.lead]
      tauto
    · refine holds_clean ?_ w
      apply of_triple
      clean_tac
  rw [h] at H
  exact H

/--
info: 'HexGroebnerTheory.Refines.PreprocessErrors.prepare_ne_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prepare_ne_matrix

/--
info: 'HexGroebnerTheory.Refines.PreprocessErrors.prepareWith_ne_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prepareWith_ne_matrix

end HexGroebnerTheory.Refines.PreprocessErrors
