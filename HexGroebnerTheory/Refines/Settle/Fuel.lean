/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Fuel.Basic
public import HexGroebnerTheory.Refines.Settle.Fuel.Loop
public import HexGroebnerTheory.Refines.Settle.Fuel.Close
import all HexGroebner.Symbolic
import all HexGroebner.Runtime

@[expose] public section

/-! Enough fuel for symbolic preprocessing.

`SymbolicMatrix.prepareWith` is `Fuel.close` (seeding and the closure loop)
followed by the fuel check `cursor < queue.size`, which throws
`.exhausted .monomials`, and the column sort (`Fuel.prepareWith_eq`). On the
valid input of `Preprocess.prepareWith_spec`, with
`H = Fuel.hull context s.table basis initial targets` the closure of the seed
monomials under reducer supports of the basis denotations:

* `close_card`: when `close` returns, the support queue has at most `H.card`
  entries, for every `limits`;
* `close_complete`: when `H.card ≤ limits.monomials` and `close` returns, the
  cursor equals the queue size, so the fuel check does not fire (failures inside
  `close`, such as arena interning, are separate thresholds);
* `prepareWith_columns`: every successful `prepareWith` has at most `H.card`
  columns.

`H` depends only on the monomial order, the basis denotations and the
denotations of the initial reducers and targets over the starting arena, not on
identifiers or limits. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle.Fuel
open Hex.Groebner Support Preprocess
open Solve (holds_ok holds_ite holds_get holds_throw holds_get_bind)

namespace Ran
variable {context : Context} {T : MonomialTable} {basis targets : Array BasisElement}
  {initial : Array SymbolicReducer} {H : Finset (Fin context.variables →₀ ℕ)} {fuel : Nat}
  {st : ReducerCache × Nat × Array SymbolicReducer} {w : Workspace}

/-- The queue has at most `H.card` entries. -/
theorem card (h : Ran context T basis targets initial H fuel st w) :
    w.support.queue.size ≤ H.card :=
  h.hulled.card h.closing.table.coherent h.closing.support h.closing.lt

/-- With fuel at least `H.card` the cursor is at the end of the queue. -/
theorem complete (h : Ran context T basis targets initial H fuel st w) (hf : H.card ≤ fuel) :
    st.2.1 = w.support.queue.size := by
  have := h.closing.bound
  rcases h.stop with hs | hs
  · omega
  · have := h.card; omega

end Ran

variable {context : Context} {limits : Limits} {index : ReducerIndex}
  {basis targets : Array BasisElement} {cache : ReducerCache} {initial : Array SymbolicReducer}
  {choices : Std.HashMap Nat Nat} {record : Bool}
  {s w : Workspace} {T₀ : MonomialTable} {st : ReducerCache × Nat × Array SymbolicReducer}

/-- **Closure size.** On the valid input of `Preprocess.prepareWith_spec`, the
support queue at the end of the closure loop has at most as many entries as the
closure `Fuel.hull` of the seed, whatever the limits. -/
theorem close_card
    (hT : TableValid s.table context.variables) (hS : SupportValid s.support)
    (hC : Cache.Valid s.table context.variables cache)
    (hT₀ : Coherent T₀ context.variables) (hx₀ : Extends T₀ s.table)
    (hidx : Index.Indexes index T₀ context.variables basis)
    (hB : ∀ g ∈ basis, Canonical context T₀ g.polynomial)
    (hI : ∀ r ∈ initial, RowMultiple s.table context.variables basis r)
    (htar : ∀ t ∈ targets, Canonical context s.table t.polynomial)
    (h : (close context limits index basis targets cache initial choices).run s = (.ok st, w)) :
    w.support.queue.size ≤ (hull context s.table basis initial targets).card :=
  ((close_spec hT hS hC hT₀ hx₀ hidx hB hI htar).ok h).card

/-- **Enough fuel.** On the valid input of `Preprocess.prepareWith_spec`, when
`limits.monomials` is at least the closure size and `close` returns, its at most
`limits.monomials` iterations have processed the whole support queue: the
cursor equals the queue size, so the fuel check of `prepareWith`
(`prepareWith_eq`) does not throw `.exhausted .monomials`. -/
theorem close_complete
    (hT : TableValid s.table context.variables) (hS : SupportValid s.support)
    (hC : Cache.Valid s.table context.variables cache)
    (hT₀ : Coherent T₀ context.variables) (hx₀ : Extends T₀ s.table)
    (hidx : Index.Indexes index T₀ context.variables basis)
    (hB : ∀ g ∈ basis, Canonical context T₀ g.polynomial)
    (hI : ∀ r ∈ initial, RowMultiple s.table context.variables basis r)
    (htar : ∀ t ∈ targets, Canonical context s.table t.polynomial)
    (hf : (hull context s.table basis initial targets).card ≤ limits.monomials)
    (h : (close context limits index basis targets cache initial choices).run s = (.ok st, w)) :
    st.2.1 = w.support.queue.size :=
  ((close_spec hT hS hC hT₀ hx₀ hidx hB hI htar).ok h).complete hf

/-- **Column count.** On the valid input of `Preprocess.prepareWith_spec`, a
successful `prepareWith` has at most as many columns as the closure
`Fuel.hull` of the seed, whatever the limits. -/
theorem prepareWith_columns {s' : Workspace} {M : SymbolicMatrix}
    (hT : TableValid s.table context.variables) (hS : SupportValid s.support)
    (hC : Cache.Valid s.table context.variables cache)
    (hT₀ : Coherent T₀ context.variables) (hx₀ : Extends T₀ s.table)
    (hidx : Index.Indexes index T₀ context.variables basis)
    (hB : ∀ g ∈ basis, Canonical context T₀ g.polynomial)
    (hI : ∀ r ∈ initial, RowMultiple s.table context.variables basis r)
    (htar : ∀ t ∈ targets, Canonical context s.table t.polynomial)
    (h : (SymbolicMatrix.prepareWith context limits index basis targets cache initial choices record).run s =
      (.ok M, s')) :
    M.columns.size ≤ (hull context s.table basis initial targets).card := by
  refine Holds.ok (Q := fun M _ => M.columns.size ≤ (hull context s.table basis initial targets).card)
    (E := fun _ _ => True) ?_ h
  rw [prepareWith_eq]
  simp only [holds_bind]
  rcases hc : (close context limits index basis targets cache initial choices).run s with ⟨_ | st, w⟩
  · trivial
  rw [holds_ok]
  have hR := (close_spec hT hS hC hT₀ hx₀ hidx hB hI htar).ok hc
  obtain ⟨cache', cur, red⟩ := st
  dsimp only
  rw [holds_get, holds_ite]
  split
  · rw [holds_bind, holds_throw]; trivial
  rw [holds_bind]
  rcases hso : (Computation.sortSupport context limits).run w with ⟨_ | cols, w'⟩
  · trivial
  rw [holds_ok]
  refine holds_spend_bind _ _ _ _ (fun _ _ => ?_) (fun _ _ => trivial)
  rw [holds_pure]
  have hI' := hR.closing
  obtain ⟨hmem, -, -, hsv', hq', ht'⟩ := sortSupport_columns hI'.table.coherent hI'.support hI'.lt hso
  have hH : Hulled (hull context s.table basis initial targets) w' := fun id hid => by
    rw [ht']; exact hR.hulled id ((hmem id).mp (hq' ▸ hid))
  have := hH.card (ht' ▸ hI'.table.coherent) hsv' fun id hid => by
    rw [ht']; exact hI'.lt id ((hmem id).mp (hq' ▸ hid))
  rw [hq'] at this
  exact this

/-- info: 'HexGroebnerTheory.Refines.Settle.Fuel.prepareWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prepareWith_eq
/-- info: 'HexGroebnerTheory.Refines.Settle.Fuel.close_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms close_card
/-- info: 'HexGroebnerTheory.Refines.Settle.Fuel.close_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms close_complete
/-- info: 'HexGroebnerTheory.Refines.Settle.Fuel.prepareWith_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prepareWith_columns

end HexGroebnerTheory.Refines.Settle.Fuel
