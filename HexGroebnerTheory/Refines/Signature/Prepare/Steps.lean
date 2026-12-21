/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Queue
public import HexGroebnerTheory.Refines.TableRuntime
public import HexGroebnerTheory.Refines.Multiply.Multiple
public import HexGroebnerTheory.Refines.Multiply.Cache
public import HexGroebner.Signature.Symbolic
import all HexGroebner.Signature.Symbolic
import all HexGroebner.Runtime

@[expose] public section

/-! Arena steps of `prepare`: a successful `combine` (`combine_ok`) and the
guarded product `product?` (`product?_spec`) leave a valid extension of the
arena and the support scratch, and return the identifier of the combined
exponents. -/

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Signature HexGroebnerTheory.Refines.Queue

theorem combine_ok {limits : Limits} {op : MonomialTable.Operation} {a b id n : ℕ}
    {w w' : Workspace} (hT : TableValid w.table n)
    (h : (Computation.combine limits op a b).run.run w = (.ok id, w')) :
    TableValid w'.table n ∧ Extends w.table w'.table ∧ w'.support = w.support ∧
      a < w.table.count ∧ b < w.table.count ∧ id < w'.table.count ∧
      vec w'.table n id = combineVec op (vec w.table n a) (vec w.table n b) ∧
      ∀ i : Fin n, Admits op (vec w.table n a)[i] (vec w.table n b)[i] := by
  have hc := Table.run_combine hT limits op a b
  simp only [h] at hc
  obtain ⟨h1, h2, h3, -, h5⟩ := hc
  obtain ⟨h6, h7, h8, h9, h10, -⟩ := h5 id rfl
  exact ⟨h1, h2, h3, h6, h7, h8, h9, h10⟩

theorem run_tryCatch {α : Type} (x : Computation α) (handler : ComputeError → Computation α)
    (w : Workspace) :
    (tryCatch x handler).run.run w = match x.run.run w with
      | (.ok a, w1) => (.ok a, w1)
      | (.error e, w1) => (handler e).run.run w1 := by
  show StateT.run (ExceptT.tryCatch x handler) w = _
  simp only [ExceptT.tryCatch, ExceptT.run, ExceptT.mk, StateT.run, bind, StateT.bind]
  rcases x w with ⟨_ | a, w1⟩ <;> rfl

theorem run_map {α β : Type} (g : α → β) (x : Computation α) (w : Workspace) :
    (g <$> x).run.run w = match x.run.run w with
      | (.ok a, w1) => (.ok (g a), w1)
      | (.error e, w1) => (.error e, w1) := by
  simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk, StateT.run, bind, StateT.bind]
  rcases x w with ⟨_ | a, w1⟩ <;> rfl

end HexGroebnerTheory.Refines.Signature

end

/-! The executable's private steps, available through `import all`. -/

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Signature HexGroebnerTheory.Refines.Queue

/-- `product?` leaves a valid extension of the arena and the support scratch,
and a returned identifier is the product. -/
theorem product?_spec {limits : Limits} {q sc n : ℕ} {w w' : Workspace} {o : Option ℕ}
    (hT : TableValid w.table n)
    (h : (product? limits q sc).run.run w = (.ok o, w')) :
    TableValid w'.table n ∧ Extends w.table w'.table ∧ w'.support = w.support ∧
      ∀ id, o = some id → id < w'.table.count ∧
        vec w'.table n id = combineVec .product (vec w.table n q) (vec w.table n sc) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := Table.run_combine hT limits .product q sc
  unfold product? at h
  rw [run_tryCatch, run_map] at h
  revert h h1 h2 h3 h5
  generalize (Computation.combine limits .product q sc).run.run w = r
  rcases r with ⟨_ | id, w1⟩ <;> intro h h1 h2 h3 h5 <;> dsimp only at h h1 h2 h3 h5
  · rename_i e
    split at h
    · simp only [pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨h1, h2, h3, fun _ h => by cases h⟩
    · simp only [pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨h1, h2, h3, fun _ h => by cases h⟩
    · exact nomatch h
  · cases h
    obtain ⟨-, -, h8, h9, -⟩ := h5 id rfl
    exact ⟨h1, h2, h3, fun id' hid => by cases hid; exact ⟨h8, h9⟩⟩

private theorem run_mk_apply {α : Type} (f : Workspace → Except ComputeError α × Workspace)
    (w : Workspace) : (ExceptT.mk f : Computation α).run.run w = f w := rfl

/-- A native `combine` through `MonomialTable.hit` (`combine_eq_combineHit`). -/
private theorem combine_run_hit {limits : Limits} (hn : limits.nativeMonomials = true)
    (op : MonomialTable.Operation) (a b : ℕ) (w : Workspace) :
    (Computation.combine limits op a b).run.run w =
      match MonomialTable.hit { w.table with work := w.statistics.work } op a b limits.monomials
          (limits.packedBytes - w.statistics.allocatedBytes) limits.work true with
      | ⟨returned, code⟩ =>
        if code != 0 then
          (.ok (code - 1),
            { w with table := returned, statistics := { w.statistics with work := returned.work } })
        else (Computation.combineRefused limits op a b returned).run.run
          { w with table := returned, statistics := { w.statistics with work := returned.work } } := by
  rw [Computation.combine_eq_combineHit]
  unfold Computation.combineHit
  simp only [hn, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

/-- `candidate` runs as `combine .quotient` followed by `product?`. -/
theorem candidate_eq (limits : Limits) (m l sc : ℕ) (w : Workspace) :
    (candidate limits m l sc).run.run w =
      (do let q ← Computation.combine limits .quotient m l
          return (q, ← product? limits q sc)).run.run w := by
  cases hn : limits.nativeMonomials with
  | false => unfold candidate; simp only [hn, Bool.not_false, ite_true]
  | true =>
    rw [run_bind, combine_run_hit hn]
    unfold candidate
    simp only [hn, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [run_mk_apply]
    generalize MonomialTable.hit _ .quotient m l _ _ _ true = H
    obtain ⟨first, code⟩ := H
    dsimp only [MonomialTable.Hit.next]
    by_cases hc : code = 0
    · subst hc
      simp only [beq_self_eq_true, ite_true, bne_self_eq_false, Bool.false_eq_true, ite_false]
      rw [run_bind]
    · have hc' : (code != 0) = true := by simpa using hc
      simp only [hc, beq_iff_eq, ite_false, hc', ite_true]
      conv_rhs => rw [run_bind]; unfold product?; rw [run_tryCatch, run_map, combine_run_hit hn]
      generalize MonomialTable.hit _ .product (code - 1) sc _ _ _ true = H
      obtain ⟨second, found⟩ := H
      by_cases hf : found = 0
      · subst hf
        simp only [ite_true, bne_self_eq_false, Bool.false_eq_true, ite_false]
        unfold productRefused
        rw [run_map, run_tryCatch, run_map]
        generalize (Computation.combineRefused limits .product (code - 1) sc second).run.run _ = R
        rcases R with ⟨_ | _, _⟩
        · dsimp only
          split
          · rename_i h; rw [h]; rfl
          · rename_i h; rw [h]
        · rfl
      · have hf' : (found != 0) = true := by simpa using hf
        simp only [hf, ite_false, hf', ite_true]
        rfl

/-- `candidate` is `combine .quotient` followed by `product?`. -/
theorem candidate_run {limits : Limits} {m l sc q : ℕ} {o : Option ℕ} {w w' : Workspace}
    (h : (candidate limits m l sc).run.run w = (.ok (q, o), w')) :
    ∃ w1, (Computation.combine limits .quotient m l).run.run w = (.ok q, w1) ∧
      (product? limits q sc).run.run w1 = (.ok o, w') := by
  rw [candidate_eq] at h
  simp only [bind_ok, pure_ok] at h
  obtain ⟨q', w1, hq, o', w2, hp, he, rfl⟩ := h
  cases he
  exact ⟨w1, hq, hp⟩

/-- A row multiple `multiplier·basis[source]` through the reducer cache: a valid
extension of the arena and the cache, and a canonical product of the same size
denoting the monomial multiple. -/
theorem multiple_spec {context : Context} {limits : Limits} {state : State} {cache cache' : ReducerCache}
    {source u : ℕ} {w w' : Workspace} {p : Hex.Groebner.Polynomial}
    (hT : TableValid w.table context.variables) (hc : Cache.Valid w.table context.variables cache)
    (hp : Canonical context w.table state.basis[source]!.polynomial) (hu : u < w.table.count)
    (h : (multiple context limits state cache source u).run.run w = (.ok (p, cache'), w')) :
    TableValid w'.table context.variables ∧ Extends w.table w'.table ∧ w'.support = w.support ∧
      Cache.Valid w'.table context.variables cache' ∧ Canonical context w'.table p ∧
      p.size = state.basis[source]!.polynomial.size ∧
      denotePoly context w'.table p = MvPolynomial.monomial (mono w.table context.variables u) 1 *
        denotePoly context w.table state.basis[source]!.polynomial := by
  unfold multiple at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Cache.multiply_spec hT hc hp hu h
  obtain ⟨-, -, -, -, hm⟩ := Cache.multiply_ok hT hc hp.support hp.ids hu h
  exact ⟨h1, h2, h3, h4, h5, hm.size, h6⟩

end HexGroebnerTheory.Refines.Signature
