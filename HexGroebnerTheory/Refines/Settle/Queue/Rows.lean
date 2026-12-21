/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Queue.Basic
public import HexGroebnerTheory.Refines.Rows
import all HexGroebner.Runtime
import all HexGroebner.PairRows

/-! Stability of the multiplied critical-pair rows `PairRows.prepare`.

Every row is a quotient by `combine` followed by the reducer cache
(`Stable.cachedMultiply`), so each loop keeps the arena and the cache valid
and the basis canonical. The two `.matrix .dimensions` exits are excluded by
the hypothesis that every pair has nonzero members in range, which the F4
driver invariant provides; the missing-group exit is a hard cap. The
postcondition carries `PairRows.prepare_spec`. -/

@[expose] public section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

variable {f : Flags}

/-- The arena, cache and basis facts the row loops keep. -/
def RowsValid (context : Context) (basis : Array BasisElement) (cache : ReducerCache)
    (s : Workspace) : Prop :=
  TableValid s.table context.variables ∧ Cache.Valid s.table context.variables cache ∧
    ∀ g ∈ basis, Canonical context s.table g.polynomial

private theorem canonical_get {context : Context} {T : MonomialTable} {basis : Array BasisElement}
    (h : ∀ g ∈ basis, Canonical context T g.polynomial) (i : Nat) :
    Canonical context T basis[i]!.polynomial := by
  by_cases hi : i < basis.size
  · rw [getElem!_pos basis i hi]; exact h _ (Array.getElem_mem hi)
  · rw [getElem!_neg basis i hi]
    exact ⟨rfl, rfl, fun i h => absurd h (Nat.not_lt_zero _), fun i h => absurd h (Nat.not_lt_zero _),
      fun i h => absurd h (Nat.not_lt_zero _), fun _ j _ h => absurd h (Nat.not_lt_zero _)⟩

/-- `combine` keeps the arena valid and extends it. -/
private theorem combine_frame {P : Workspace → Prop} (n : Nat) (op : MonomialTable.Operation)
    (a b : Nat) :
    Stable f (fun s => P s ∧ TableValid s.table n) (fun L => Computation.combine L op a b)
      (fun u s' => TableValid s'.table n ∧ u < s'.table.count ∧
        ∃ s, (P s ∧ TableValid s.table n) ∧ Extends s.table s'.table) := by
  refine (Stable.and_run (R := fun s u s' => u < s'.table.count ∧ Extends s.table s'.table)
    ((combine_valid n op a b).weaken (fun _ h => h.2) fun _ _ h => h)
    fun L s u s' hs _ h => ?_).weaken (fun _ h => h) fun _ _ ⟨h, s, hs, h1, h2⟩ => ⟨h, h1, s, hs, h2⟩
  have hc := Table.run_combine hs.2 L op a b
  simp only [show (Computation.combine L op a b).run.run s = (.ok u, s') from h] at hc
  exact ⟨(hc.2.2.2.2 u rfl).2.2.1, hc.2.1⟩

/-- The reducer cache keeps the arena and the cache valid and extends the arena. -/
private theorem cached_frame {P : Workspace → Prop} (context : Context) (cache : ReducerCache)
    (base : Hex.Groebner.Polynomial) (u : Nat) (keep : Bool) :
    Stable f (fun s => (TableValid s.table context.variables ∧
        Cache.Valid s.table context.variables cache ∧ Canonical context s.table base ∧
        u < s.table.count) ∧ P s)
      (fun L => ReducerCache.multiply context L cache base u keep)
      (fun r s' => TableValid s'.table context.variables ∧
        Cache.Valid s'.table context.variables r.2 ∧ ∃ s, P s ∧ Extends s.table s'.table) := by
  have h₁ : Stable f (fun s => (TableValid s.table context.variables ∧
        Cache.Valid s.table context.variables cache ∧ Canonical context s.table base ∧
        u < s.table.count) ∧ P s)
      (fun L => ReducerCache.multiply context L cache base u keep)
      (fun r s' => TableValid s'.table context.variables ∧
        Cache.Valid s'.table context.variables r.2) :=
    Stable.of_values fun v => (Stable.cachedMultiply f context cache base u v).weaken
      (fun _ h => ⟨h.2, h.1.1⟩) fun _ _ h => ⟨h.1, h.2.2.2.1⟩
  refine (h₁.and_run (R := fun s _ s' => Extends s.table s'.table)
    fun L s r s' hs _ h => ?_).weaken (fun _ h => h)
      fun _ _ ⟨⟨h1, h2⟩, s, hs, h3⟩ => ⟨h1, h2, s, hs.2, h3⟩
  exact (Cache.multiply_spec hs.1.1 hs.1.2.1 hs.1.2.2.1 hs.1.2.2.2 h).2.1

private theorem multiply_stable (context : Context) (basis : Array BasisElement)
    (cache : ReducerCache) (source lcm sugar : Nat) (keep : Bool) :
    Stable f (RowsValid context basis cache)
      (fun L => PairRows.multiply context L basis cache source lcm sugar keep)
      (fun r s => RowsValid context basis r.2 s) := by
  unfold PairRows.multiply
  refine Stable.bind ((combine_frame (P := RowsValid context basis cache) _ _ _ _).weaken
    (fun _ h => ⟨h, h.1⟩) fun _ _ h => h) fun u => ?_
  refine Stable.bind ((cached_frame (P := fun s => TableValid s.table context.variables ∧
      ∀ g ∈ basis, Canonical context s.table g.polynomial) context cache _ u keep).weaken
    (fun s' ⟨hT, hu, s, ⟨⟨hT0, hC, hB⟩, _⟩, hx⟩ => ⟨⟨hT,
      hC.extend hT0.arity hx, (canonical_get hB source).extend hT0.arity hx, hu⟩,
      hT, fun g hg => (hB g hg).extend hT0.arity hx⟩) fun _ _ h => h) fun r => ?_
  exact Stable.pure _ fun s' ⟨hT, hC, s, ⟨hT0, hB⟩, hx⟩ =>
    ⟨hT, hC, fun g hg => (hB g hg).extend hT0.arity hx⟩

/-- Every pair has nonzero basis members in range. -/
def PairsIn (basis : Array BasisElement) (pairs : Array CriticalPair) : Prop :=
  ∀ p ∈ pairs, p.left < basis.size ∧ p.right < basis.size ∧
    basis[p.left]!.polynomial.size ≠ 0 ∧ basis[p.right]!.polynomial.size ≠ 0

private theorem rows_stable (context : Context) (basis : Array BasisElement)
    (pairs : Array CriticalPair) (cache : ReducerCache) (hpairs : PairsIn basis pairs) :
    Stable f (RowsValid context basis cache)
      (fun L => PairRows.prepare context L basis pairs cache)
      (fun rows s => RowsValid context basis rows.cache s) := by
  unfold PairRows.prepare
  refine Stable.bind (Q := fun _ s => RowsValid context basis cache s)
    (Stable.forIn_array (fun _ _ s => RowsValid context basis cache s)
      (fun _ s => RowsValid context basis cache s) (fun pre p suf hxs st => ?_) fun _ _ h => h)
    fun st => ?_
  · have hp := hpairs p (Array.mem_toList_iff.mp (by rw [hxs]; simp))
    refine Stable.bind (Q := fun _ s => RowsValid context basis cache s)
      (Stable.spend _ fun _ h => h) fun _ => ?_
    refine Stable.ite (fun hc => absurd hc (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega))
      fun _ => ?_
    refine Stable.ite (fun hc => absurd hc (by simp only [Bool.or_eq_true, beq_iff_eq]; omega))
      fun _ => ?_
    dsimp only
    repeat (first | exact Stable.pure _ fun _ h => h | split)
  dsimp only
  refine Stable.bind (Q := fun r s => RowsValid context basis r.1 s)
    ((Stable.forIn_array (fun _ (acc : ReducerCache × Array SymbolicReducer) s =>
        RowsValid context basis acc.1 s)
      (fun acc s => RowsValid context basis acc.1 s) (fun _ lcm _ _ acc => ?_) fun _ _ h => h).weaken
        (fun _ h => h) fun _ _ h => h)
    fun st₂ => ?_
  · refine Stable.bind (Q := fun _ s => RowsValid context basis acc.1 s)
      (Stable.spend _ fun _ h => h) fun _ => ?_
    split
    · refine Stable.bind (multiply_stable context basis acc.1 _ lcm _ true) fun r => ?_
      rcases r with ⟨row, next⟩
      exact Stable.pure _ fun _ h => h
    · exact Stable.throw_bind (e := .representation .index) trivial
  refine Stable.bind (Q := fun r s => RowsValid context basis r.1 s)
    ((Stable.forIn_array (fun _ (acc : ReducerCache × Array SymbolicReducer × Std.HashSet (Nat × Nat))
        s => RowsValid context basis acc.1 s)
      (fun acc s => RowsValid context basis acc.1 s) (fun _ p _ _ acc => ?_) fun _ _ h => h).weaken
        (fun _ h => h) fun _ _ h => h)
    fun st₃ => Stable.pure _ fun _ h => h
  refine Stable.bind (Q := fun r s => RowsValid context basis r.1 s)
    ((Stable.forIn (fun _ (acc : ReducerCache × Array SymbolicReducer × Std.HashSet (Nat × Nat))
        s => RowsValid context basis acc.1 s)
      (fun acc s => RowsValid context basis acc.1 s) (fun _ source _ _ acc => ?_) fun _ _ h => h).weaken
        (fun _ h => h) fun _ _ h => h)
    fun _ => Stable.pure _ fun _ h => h
  refine Stable.bind (Q := fun _ s => RowsValid context basis acc.1 s)
    (Stable.spend _ fun _ h => h) fun _ => ?_
  split
  · refine Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => ?_
    refine Stable.bind (multiply_stable context basis acc.1 source p.lcm _ false) fun r => ?_
    rcases r with ⟨row, next⟩
    exact Stable.pure _ fun _ h => h
  · exact Stable.throw_bind (e := .representation .index) trivial

/-- **The multiplied pair rows are stable** for pairs with nonzero basis
members in range (`PairsIn`), from a workspace satisfying the caller's
precondition `P` and `RowsValid`. They keep the arena and the returned cache valid
and the basis canonical, and the run satisfies `PairRows.Prepared`
(`PairRows.prepare_spec`). -/
theorem prepare_stable {P : Workspace → Prop} (context : Context) (basis : Array BasisElement)
    (pairs : Array CriticalPair) (cache : ReducerCache) (hpairs : PairsIn basis pairs) :
    Stable f (fun s => P s ∧ RowsValid context basis cache s)
      (fun L => PairRows.prepare context L basis pairs cache)
      (fun rows s' => RowsValid context basis rows.cache s' ∧
        ∃ s, (P s ∧ RowsValid context basis cache s) ∧
          Refines.PairRows.Prepared context s s' basis pairs rows) :=
  ((rows_stable context basis pairs cache hpairs).weaken (fun _ h => h.2) fun _ _ h => h).and_run
    fun _ _ _ _ hs _ h => Refines.PairRows.prepare_spec hs.2.1 hs.2.2.1 hs.2.2.2 h

end HexGroebnerTheory.Refines.Settle
