/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Preprocess
public import HexGroebnerTheory.Refines.Settle.Measure.Reducers
import all HexGroebner.Runtime

@[expose] public section

/-! The closure size of symbolic preprocessing, in denotations.

`Fuel.hull context T basis initial targets` is the closure
`Hull.hull (Reducers.out m G) seed` of `Settle.Reducers`, for the order `m` of
the context, the basis denotations `G` over the arena `T` and the seed of the
supports of the initial reducers and targets. It depends only on these
denotations. `Fuel.Hulled H w` says that every queued identifier of `w` denotes
a monomial of `H`; on valid support scratch the queue then has at most
`H.card` entries (`Hulled.card`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle.Fuel
open Hex.Groebner Support Classical

/-- The basis denotations over the arena `T`. -/
def generators (context : Context) (T : MonomialTable) (basis : Array BasisElement) :
    Finset (Solve.Poly context) :=
  (Solve.denotes context T basis).toFinset

/-- The monomials of the initial reducers and targets over the arena `T`. -/
def seed (context : Context) (T : MonomialTable) (initial : Array SymbolicReducer)
    (targets : Array BasisElement) : Finset (Fin context.variables →₀ ℕ) :=
  ((initial.toList.map fun r => denotePoly context T r.polynomial) ++
    Solve.denotes context T targets).toFinset.biUnion MvPolynomial.support

/-- The closure size bound of symbolic preprocessing: the monomials reachable
from the seed through reducer supports of the basis denotations. -/
def hull (context : Context) (T : MonomialTable) (basis : Array BasisElement)
    (initial : Array SymbolicReducer) (targets : Array BasisElement) :
    Finset (Fin context.variables →₀ ℕ) :=
  Hull.hull (Reducers.out (order context) (generators context T basis))
    (seed context T initial targets)

/-- Every queued identifier denotes a monomial of `H`. -/
def Hulled {n : Nat} (H : Finset (Fin n →₀ ℕ)) (w : Workspace) : Prop :=
  ∀ id ∈ w.support.queue, mono w.table n id ∈ H

variable {context : Context} {n : Nat} {H : Finset (Fin n →₀ ℕ)} {w w' : Workspace}

/-- A duplicate-free queue of distinct arena identifiers that denote monomials
of `H` has at most `H.card` entries. -/
theorem Hulled.card (h : Hulled H w) (hT : Coherent w.table n) (hS : SupportValid w.support)
    (hlt : ∀ id ∈ w.support.queue, id < w.table.count) : w.support.queue.size ≤ H.card := by
  have hinj : ∀ a ∈ w.support.queue.toList, ∀ b ∈ w.support.queue.toList,
      mono w.table n a = mono w.table n b → a = b := fun a ha b hb he =>
    hT.injective a (hlt a (Array.mem_toList_iff.mp ha)) b (hlt b (Array.mem_toList_iff.mp hb))
      (HexMvPolyTheory.monoEquiv.injective he)
  have hnd : (w.support.queue.toList.map (mono w.table n)).Nodup :=
    List.Nodup.map_on hinj hS.nodup
  rw [← Array.length_toList, ← List.length_map (f := mono w.table n),
    ← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun m hm => ?_
  obtain ⟨id, hid, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  exact h id (Array.mem_toList_iff.mp hid)

/-- `Hulled` survives an arena extension that keeps every queued identifier and
only queues new identifiers that denote monomials of `H`. -/
theorem Hulled.step (h : Hulled H w) (hA : w.table.arity = n) (hx : Extends w.table w'.table)
    (hlt : ∀ id ∈ w.support.queue, id < w.table.count)
    (hq : ∀ id ∈ w'.support.queue, id ∈ w.support.queue ∨ mono w'.table n id ∈ H) :
    Hulled H w' := by
  intro id hid
  rcases hq id hid with hid | hid
  · rw [Preprocess.mono_ext hA hx (hlt id hid)]; exact h id hid
  · exact hid

/-- Every identifier of a canonical polynomial denotes a monomial of its
support. -/
theorem mem_support {T : MonomialTable} {p : Hex.Groebner.Polynomial} (hp : Canonical context T p)
    (hA : T.arity = context.variables) {id : Nat} (hid : id ∈ Support.ids p.support) :
    mono T context.variables id ∈ (denotePoly context T p).support := by
  simp only [Support.ids, List.mem_map, List.mem_range] at hid
  obtain ⟨i, hi, rfl⟩ := hid
  rw [hp.denote_support hA]
  exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩

theorem mem_seed {T : MonomialTable} {initial : Array SymbolicReducer}
    {targets : Array BasisElement} {f : Solve.Poly context}
    (hf : f ∈ (initial.toList.map fun r => denotePoly context T r.polynomial) ++
      Solve.denotes context T targets) {m : Fin context.variables →₀ ℕ} (hm : m ∈ f.support) :
    m ∈ seed context T initial targets :=
  Finset.mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf, hm⟩

theorem mem_generators {T : MonomialTable} {basis : Array BasisElement} {g : BasisElement}
    (hg : g ∈ basis) : denotePoly context T g.polynomial ∈ generators context T basis :=
  List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun x => denotePoly context T x.polynomial)
    (Array.mem_toList_iff.mpr hg))

end HexGroebnerTheory.Refines.Settle.Fuel
