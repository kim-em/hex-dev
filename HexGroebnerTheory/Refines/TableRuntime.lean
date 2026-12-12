/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.TableCombine
public import HexGroebner.Runtime
import all HexGroebner.Runtime

/-!
# Monomial-arena operations in the bounded runtime

`Computation.intern`, `Computation.combine` and `Computation.products` run a
monomial-table operation against the shared allowance of a `Workspace`. On a
workspace whose table is valid, each leaves a valid extension of that table,
changes nothing else except the work counter, and returns a result that
satisfies the table operation's contract.
-/

@[expose] public section

namespace HexGroebnerTheory.Refines.Table
open Hex.Groebner

theorem same_work (T : MonomialTable) (w : Nat) : Same T { T with work := w } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Computation.intern` on a valid workspace table interns `values`: the new
table is a valid extension, only the work counter changes besides the table,
and a success returns the identifier of `values`, reusing an existing one. -/
theorem run_intern {s : Workspace} {n : Nat} (h : TableValid s.table n) (limits : Limits)
    (values : Array UInt64) :
    let p := (Computation.intern limits values).run.run s
    TableValid p.2.table n ∧ Extends s.table p.2.table ∧ p.2.support = s.support ∧
      p.2.statistics = { s.statistics with work := p.2.statistics.work } ∧
      ∀ id, p.1 = .ok id → values.size = n ∧ id < p.2.table.count ∧
        vec p.2.table n id = ofValues n values ∧
        ∀ id0 < s.table.count, vec s.table n id0 = ofValues n values →
          id = id0 ∧ p.2.table.count = s.table.count := by
  have hw := same_work s.table s.statistics.work
  have hI := intern_spec (hw.valid h) values limits.monomials
    (limits.packedBytes - s.statistics.allocatedBytes) limits.work
  simp only [Computation.intern, Computation.tableResult, ExceptT.run, ExceptT.mk, StateT.run]
  try dsimp only
  generalize MonomialTable.internOwned _ values _ _ _ = r at hI ⊢
  unfold Interned at hI
  cases hres : r.result with
  | error e =>
    rw [hres] at hI
    dsimp only
    refine ⟨hI ▸ hw.valid h, hI ▸ hw.extends, rfl, rfl, fun id hid => by simp at hid⟩
  | ok id =>
    rw [hres] at hI
    obtain ⟨h1, h2, h3, -, hv, hx, -, h4⟩ := hI
    dsimp only
    refine ⟨hv, hw.extends.trans hx, rfl, rfl, fun id' hid => ?_⟩
    simp only [Except.ok.injEq] at hid
    subst hid
    exact ⟨h1, h2, h3, fun id0 h0 e => h4 id0 h0 (by rw [hw.vec]; exact e)⟩

/-- `Computation.combine` on a valid workspace table takes an LCM, product or
quotient: the new table is a valid extension, only the work counter changes
besides the table, and a success returns the identifier of the combined
exponents, reusing an existing one, after every coordinate was admitted. -/
theorem run_combine {s : Workspace} {n : Nat} (h : TableValid s.table n) (limits : Limits)
    (op : MonomialTable.Operation) (a b : Nat) :
    let p := (Computation.combine limits op a b).run.run s
    TableValid p.2.table n ∧ Extends s.table p.2.table ∧ p.2.support = s.support ∧
      p.2.statistics = { s.statistics with work := p.2.statistics.work } ∧
      ∀ id, p.1 = .ok id → a < s.table.count ∧ b < s.table.count ∧ id < p.2.table.count ∧
        vec p.2.table n id = combineVec op (vec s.table n a) (vec s.table n b) ∧
        (∀ i : Fin n, Admits op (vec s.table n a)[i] (vec s.table n b)[i]) ∧
        ∀ id0 < s.table.count, vec s.table n id0 = combineVec op (vec s.table n a) (vec s.table n b) →
          id = id0 ∧ p.2.table.count = s.table.count := by
  have hw := same_work s.table s.statistics.work
  have hC := combine_spec (hw.valid h) op a b limits.monomials
    (limits.packedBytes - s.statistics.allocatedBytes) limits.work limits.nativeMonomials
  simp only [Computation.combine, Computation.tableResult, ExceptT.run, ExceptT.mk, StateT.run]
  try dsimp only
  generalize MonomialTable.combineOwned _ op a b _ _ _ _ = r at hC ⊢
  obtain ⟨hv, hx, -, -, hC⟩ := hC
  cases hres : r.result with
  | error e =>
    dsimp only
    exact ⟨hv, hw.extends.trans hx, rfl, rfl, fun id hid => by simp at hid⟩
  | ok id =>
    rw [hres] at hC
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hC
    dsimp only
    refine ⟨hv, hw.extends.trans hx, rfl, rfl, fun id' hid => ?_⟩
    simp only [Except.ok.injEq] at hid
    subst hid
    rw [hw.vec] at h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- `Computation.products` on a valid workspace table multiplies a support
slice: the new table is a valid extension, only the work counter changes
besides the table, and a success lists, for each support identifier, the
identifier of its product with `monomial`. -/
theorem run_products {s : Workspace} {n : Nat} (h : TableValid s.table n) (limits : Limits)
    (support : ByteArray) (monomial start count : Nat) :
    let p := (Computation.products limits support monomial start count).run.run s
    TableValid p.2.table n ∧ Extends s.table p.2.table ∧ p.2.support = s.support ∧
      p.2.statistics = { s.statistics with work := p.2.statistics.work } ∧
      ∀ output, p.1 = .ok output →
        output.size = 4 * (min (support.size / 4) (start + count) - start) ∧
        ∀ k < min (support.size / 4) (start + count) - start,
          ProductAt p.2.table n support output monomial start k := by
  have hw := same_work s.table s.statistics.work
  have hM := products_spec (hw.valid h) support monomial start count limits.monomials
    (limits.packedBytes - s.statistics.allocatedBytes) limits.work limits.nativeMonomials
  simp only [Computation.products, ExceptT.run, ExceptT.mk, StateT.run]
  try dsimp only
  generalize MonomialTable.productsWith _ support monomial start count _ _ _ _ = r at hM ⊢
  obtain ⟨hv, hx, -, hM⟩ := hM
  cases hres : r.result with
  | error e =>
    dsimp only
    exact ⟨hv, hw.extends.trans hx, rfl, rfl, fun o ho => by simp at ho⟩
  | ok o =>
    rw [hres] at hM
    dsimp only
    refine ⟨hv, hw.extends.trans hx, rfl, rfl, fun o' ho => ?_⟩
    simp only [Except.ok.injEq] at ho
    subst ho
    exact hM

/-- info: 'HexGroebnerTheory.Refines.Table.run_combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_combine

end HexGroebnerTheory.Refines.Table
