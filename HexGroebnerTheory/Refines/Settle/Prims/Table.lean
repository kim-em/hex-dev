/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Prims.Combine
public import HexGroebnerTheory.Refines.Settle.Stable
public import HexGroebnerTheory.Refines.TableRuntime
import all HexGroebner.Runtime

/-! Stability of the arena operations of `Computation`.

`Stable.intern` and `Stable.combine`: interning and combining identifiers are
stable, with requirements and outcomes computed from the arena with zero work,
and with postconditions carrying the arena contracts of `Table.run_intern` and
`Table.run_combine`. -/

@[expose] public section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

/-- Outcome of interning `exps` into the arena `T₀` with support scratch
`support`: a valid extension of `T₀` with the scratch unchanged, holding the
returned identifier of `exps`, which is the existing one if there is one. -/
structure InternPost (T₀ : MonomialTable) (support : SupportWorkspace) (n : Nat) (exps : Array UInt64)
    (id : Nat) (s : Workspace) : Prop where
  valid : TableValid s.table n
  «extends» : Extends T₀ s.table
  support : s.support = support
  lt : id < s.table.count
  eq : vec s.table n id = ofValues n exps
  reuse : ∀ id0 < T₀.count, vec T₀ n id0 = ofValues n exps → id = id0 ∧ s.table.count = T₀.count
  synced : s.table.work = s.statistics.work

/-- **Interning is stable.** The requirement covers the validation, the probe
walk and one append (with widening and rehashing), and the transient byte
peak; the outcome is that of the arena with zero work. -/
theorem Stable.intern (f : Flags) (n : Nat) (exps : Array UInt64) (v₀ : Values) :
    Stable f (fun s => values s = v₀ ∧ TableValid s.table n ∧ exps.size = n)
      (fun L => Computation.intern L exps) (InternPost v₀.table v₀.support n exps) := by
  intro v
  generalize hr : MonomialTable.internOwned (Arena.zero v₀.table) exps (v₀.table.count + 1)
    (Arena.appendPeak v₀.table + v₀.table.bytes) (Arena.internWork v₀.table) = r₀
  refine ⟨({ work := max (Arena.internWork v₀.table) r₀.table.work,
             packedBytes := Arena.appendPeak v₀.table + r₀.table.bytes,
             monomials := v₀.table.count + 1 } : Need),
    match r₀.result with
    | .ok id => .ok (id, ⟨{ r₀.table with work := 0 }, v₀.support⟩)
    | .error e => .error (Computation.tableError e.error), ?_⟩
  rintro s hv ⟨hv₀, hT, hn⟩ L - hc
  subst hv₀
  have hsame : Table.Same { s.table with work := 0 } s.table := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hT0 : TableValid (values s).table n := (Table.same_work s.table 0).valid hT
  have hbytes : s.table.bytes = (values s).table.bytes := (Arena.bytes_work s.table 0).symm
  have hcw := hc.work
  have hcb := hc.packedBytes
  have hcm := hc.monomials
  simp only [packedUsage] at hcw hcb hcm
  obtain ⟨hrun, hsr⟩ := Arena.intern_shift hT0 hn (W := s.statistics.work)
    (mc := L.monomials) (mb := L.packedBytes - s.statistics.allocatedBytes) (mw := L.work)
    (mc' := (values s).table.count + 1) (mb' := Arena.appendPeak (values s).table + (values s).table.bytes)
    (mw' := Arena.internWork (values s).table)
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
  rw [hr] at hrun hsr
  have hpost := Table.run_intern hT L exps
  simp only [Computation.intern, Computation.tableResult, ExceptT.run, ExceptT.mk, StateT.run] at hpost ⊢
  have e : { s.table with work := s.statistics.work } = { (values s).table with work := s.statistics.work } :=
    rfl
  rw [e, hrun] at hpost ⊢
  obtain ⟨res, tab⟩ := r₀
  cases res with
  | error err =>
    simp only [Arena.Settled] at hsr
    simp only [Arena.shift, Except.mapError, Returns]
    rcases hsr with h | h | h | h <;> simp [h, Computation.tableError, Cap]
  | ok id =>
    simp only [Arena.shift, Except.mapError] at hpost ⊢
    obtain ⟨hv1, hx1, hs1, -, hid⟩ := hpost
    obtain ⟨-, h2, h3, h4⟩ := hid id rfl
    simp only at hcw hcb
    refine ⟨rfl, rfl, ?_, ⟨hv1, hsame.extends.trans hx1, rfl, h2, h3, fun id0 h0 e0 => ?_, rfl⟩⟩
    · have hb2 := Arena.bytes_work tab (tab.work + s.statistics.work)
      constructor <;> simp only [packedUsage] <;> omega
    · exact h4 id0 h0 (by rw [hsame.vec n]; exact e0)

/-- Outcome of an LCM, product or quotient of the identifiers `a` and `b` of
the arena `T₀` with support scratch `support`: a valid extension of `T₀` with
the scratch unchanged, holding the returned identifier of the combined
exponents, which is the existing one if there is one, every coordinate having
been admitted. -/
structure CombinePost (T₀ : MonomialTable) (support : SupportWorkspace) (n : Nat)
    (op : MonomialTable.Operation) (a b : Nat) (id : Nat) (s : Workspace) : Prop where
  valid : TableValid s.table n
  «extends» : Extends T₀ s.table
  support : s.support = support
  left : a < T₀.count
  right : b < T₀.count
  lt : id < s.table.count
  eq : vec s.table n id = combineVec op (vec T₀ n a) (vec T₀ n b)
  admits : ∀ i : Fin n, Admits op (vec T₀ n a)[i] (vec T₀ n b)[i]
  reuse : ∀ id0 < T₀.count, vec T₀ n id0 = combineVec op (vec T₀ n a) (vec T₀ n b) →
    id = id0 ∧ s.table.count = T₀.count
  synced : s.table.work = s.statistics.work

/-- **Combining is stable.** The requirement covers validation, preparation,
the probe walk and one append, and the transient byte peak of the packed route;
the outcome is that of the arena with zero work, on either route. -/
theorem Stable.combine (f : Flags) (n : Nat) (op : MonomialTable.Operation) (a b : Nat) (v₀ : Values) :
    Stable f (fun s => values s = v₀ ∧ TableValid s.table n)
      (fun L => Computation.combine L op a b) (CombinePost v₀.table v₀.support n op a b) := by
  intro v
  generalize hr : MonomialTable.combineOwned (Arena.zero v₀.table) op a b (v₀.table.count + 1)
    (Arena.packedPeak v₀.table + v₀.table.bytes) (Arena.combineWork v₀.table) f.nativeMonomials = r₀
  refine ⟨({ work := max (Arena.combineWork v₀.table) r₀.table.work,
             packedBytes := Arena.packedPeak v₀.table + r₀.table.bytes,
             monomials := v₀.table.count + 1 } : Need),
    match r₀.result with
    | .ok id => .ok (id, ⟨{ r₀.table with work := 0 }, v₀.support⟩)
    | .error e => .error (Computation.tableError e.error), ?_⟩
  rintro s hv ⟨hv₀, hT⟩ L hL hc
  subst hv₀
  have hsame : Table.Same { s.table with work := 0 } s.table := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hT0 : TableValid (values s).table n := (Table.same_work s.table 0).valid hT
  have hA : (values s).table.arity = n := hT0.arity
  have hT1 : TableValid (values s).table (values s).table.arity := hA ▸ hT0
  have hbytes : s.table.bytes = (values s).table.bytes := (Arena.bytes_work s.table 0).symm
  have hnat : L.nativeMonomials = f.nativeMonomials := by rw [← hL]; rfl
  have hcw := hc.work
  have hcb := hc.packedBytes
  have hcm := hc.monomials
  simp only [packedUsage] at hcw hcb hcm
  obtain ⟨hrun, hsr⟩ := Arena.combine_shift hT1 op a b f.nativeMonomials (W := s.statistics.work)
    (mc := L.monomials) (mb := L.packedBytes - s.statistics.allocatedBytes) (mw := L.work)
    (mc' := (values s).table.count + 1) (mb' := Arena.packedPeak (values s).table + (values s).table.bytes)
    (mw' := Arena.combineWork (values s).table)
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
  rw [hr] at hrun hsr
  have hpost := Table.run_combine hT L op a b
  simp only [Computation.combine, Computation.tableResult, ExceptT.run, ExceptT.mk, StateT.run, hnat]
    at hpost ⊢
  have e : { s.table with work := s.statistics.work } = { (values s).table with work := s.statistics.work } :=
    rfl
  rw [e, hrun] at hpost ⊢
  obtain ⟨res, tab⟩ := r₀
  cases res with
  | error err =>
    simp only [Arena.Settled] at hsr
    simp only [Arena.shift, Except.mapError, Returns]
    rcases hsr with h | h | h | h <;> simp [h, Computation.tableError, Cap]
  | ok id =>
    simp only [Arena.shift, Except.mapError] at hpost ⊢
    obtain ⟨hv1, hx1, hs1, -, hid⟩ := hpost
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hid id rfl
    simp only at hcw hcb
    refine ⟨rfl, rfl, ?_, ⟨hv1, hsame.extends.trans hx1, rfl, h1, h2, h3, ?_, ?_, fun id0 h0 e0 => ?_, rfl⟩⟩
    · have hb2 := Arena.bytes_work tab (tab.work + s.statistics.work)
      constructor <;> simp only [packedUsage] <;> omega
    · have hv : vec (values s).table n = vec s.table n := (hsame.vec n).symm
      dsimp only; rw [hv]; exact h4
    · have hv : vec (values s).table n = vec s.table n := (hsame.vec n).symm
      rw [hv]; exact h5
    · have hv : vec (values s).table n = vec s.table n := (hsame.vec n).symm
      exact h6 id0 h0 (by rw [← hv]; exact e0)

end HexGroebnerTheory.Refines.Settle
