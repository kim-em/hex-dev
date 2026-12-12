/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Multiply
public import HexGroebnerTheory.Refines.Index
public import HexGroebner.Symbolic

@[expose] public section

/-! Basis-multiple rows of F4 symbolic preprocessing.

A symbolic row over a basis and an arena is a basis multiple (`RowMultiple`)
when it is the monomial multiple, by its multiplier, of the nonzero basis
member it names. Its polynomial is then canonical whenever the basis is (`RowMultiple.canonical`),
denotes `X^u · ⟦basis[b]⟧` (`RowMultiple.denote`), lies in the ideal of the basis
(`RowMultiple.mem_ideal`), and has leading monomial the product of the basis
member's leading monomial with the multiplier (`RowMultiple.mono_lead`). The
relation survives every extension of the arena (`RowMultiple.extend`). A row
lifting `basis[src]` to an arena monomial `L` (`Lift`) has leading identifier
`L` (`Lift.lead_eq`) and denotes `X^(L - lm) · ⟦basis[src]⟧` (`Lift.denote`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Preprocess
open Hex.Groebner

/-- The leading identifier of a symbolic row. -/
abbrev lead (r : SymbolicReducer) : Nat := r.polynomial.monomial 0

/-- Arena identifiers keep their exponents as the arena grows. -/
theorem mono_ext {T T' : MonomialTable} {n : Nat} (hT : T.arity = n) (hx : Extends T T') {id : Nat}
    (hid : id < T.count) : mono T' n id = mono T n id := by
  simp only [mono, Table.Extends.vec hT hx hid]

/-- `r` is the monomial multiple, over `T` at arity `n`, of the nonzero basis
member `basis[r.basis]` by the identifier `r.multiplier`. -/
structure RowMultiple (T : MonomialTable) (n : Nat) (basis : Array BasisElement)
    (r : SymbolicReducer) : Prop where
  lt : r.basis < basis.size
  nonzero : 0 < basis[r.basis]!.polynomial.size
  multiple : Multiply.Multiple T n basis[r.basis]!.polynomial r.multiplier r.polynomial

namespace RowMultiple
variable {T T' : MonomialTable} {n : Nat} {basis : Array BasisElement} {r : SymbolicReducer}

theorem mem (h : RowMultiple T n basis r) : basis[r.basis]! ∈ basis := by
  rw [getElem!_pos basis _ h.lt]; exact Array.getElem_mem _

theorem size (h : RowMultiple T n basis r) : 0 < r.polynomial.size := by
  rw [h.multiple.size]; exact h.nonzero

theorem extend (hT : T.arity = n) (hx : Extends T T') (h : RowMultiple T n basis r) :
    RowMultiple T' n basis r :=
  ⟨h.lt, h.nonzero, h.multiple.extend hT hx⟩

variable {context : Context}

theorem canonical (h : RowMultiple T context.variables basis r)
    (hB : ∀ g ∈ basis, Canonical context T g.polynomial) :
    Canonical context T r.polynomial :=
  h.multiple.canonical (hB _ h.mem)

theorem denote (hT : T.arity = context.variables) (h : RowMultiple T context.variables basis r) :
    denotePoly context T r.polynomial =
      MvPolynomial.monomial (mono T context.variables r.multiplier) 1 *
        denotePoly context T basis[r.basis]!.polynomial :=
  h.multiple.denote hT

/-- The polynomial of a reducer lies in the ideal of the basis. -/
theorem mem_ideal (hT : T.arity = context.variables) (h : RowMultiple T context.variables basis r) :
    denotePoly context T r.polynomial ∈
      Ideal.span {x | x ∈ basis.toList.map fun g => denotePoly context T g.polynomial} := by
  rw [h.denote hT]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (List.mem_map.mpr ⟨_, by simpa using h.mem, rfl⟩))

/-- The leading monomial of a basis multiple is the product of the basis member's
leading monomial with the multiplier. -/
theorem mono_lead (h : RowMultiple T n basis r) :
    mono T n (lead r) = mono T n (Index.lead basis r.basis) + mono T n r.multiplier :=
  h.multiple.mono h.nonzero

end RowMultiple

/-- The quotient of an arena monomial `a` by a dividing monomial `l`, as
`Computation.combine .quotient` returns it, times `l` is `a`. -/
theorem mono_quotient {T T' : MonomialTable} {n a l u : Nat}
    (hv : vec T' n u = combineVec .quotient (vec T n a) (vec T n l))
    (hadm : ∀ i : Fin n, Admits .quotient (vec T n a)[i] (vec T n l)[i]) :
    mono T' n u + mono T n l = mono T n a := by
  apply Finsupp.ext
  intro i
  simp only [mono, Finsupp.add_apply, HexMvPolyTheory.monoEquiv_apply, hv, Fin.getElem_fin]
  rw [Table.getElem_combineVec _ _ _ _ i.isLt]
  have := (hadm i).2 rfl
  simp only [Fin.getElem_fin] at this ⊢
  simp only [combineNat]
  omega

/-- `r` lifts the basis member `basis[src]` to the arena monomial `L`: it is
the multiple of `basis[src]` by the quotient of `L` by its leading monomial. -/
structure Lift (T : MonomialTable) (n : Nat) (basis : Array BasisElement) (r : SymbolicReducer)
    (src L : Nat) : Prop where
  reducer : RowMultiple T n basis r
  source : r.basis = src
  lt : L < T.count
  quotient : mono T n r.multiplier + mono T n (Index.lead basis src) = mono T n L

namespace Lift
variable {T T' : MonomialTable} {n : Nat} {basis : Array BasisElement} {r : SymbolicReducer}
  {src L : Nat}

theorem extend (hT : T.arity = n) (hx : Extends T T') (h : Lift T n basis r src L) :
    Lift T' n basis r src L := by
  obtain ⟨hr, rfl, hL, hq⟩ := h
  have h0 := hr.nonzero
  refine ⟨hr.extend hT hx, rfl, Nat.lt_of_lt_of_le hL hx.count, ?_⟩
  have hb : Index.lead basis r.basis < T.count := hr.multiple.base 0 h0
  simp only [mono, Table.Extends.vec hT hx hL, Table.Extends.vec hT hx hr.multiple.multiplier,
    Table.Extends.vec hT hx hb]
  exact hq

/-- Over a coherent arena the leading identifier of a lift is the lifted monomial. -/
theorem lead_eq (hT : Coherent T n) (h : Lift T n basis r src L) : lead r = L := by
  have hm := h.reducer.mono_lead
  rw [h.source, add_comm, h.quotient] at hm
  have hv : vec T n (lead r) = vec T n L := HexMvPolyTheory.monoEquiv.injective hm
  exact hT.injective _ (h.reducer.multiple.ids 0 h.reducer.nonzero) _ h.lt hv

/-- A row lifting a canonical basis member to `L` denotes its monomial multiple
by `X^(L - lm)`, over the arena where `L` and the basis live. -/
theorem denote {context : Context} {T T' : MonomialTable} {basis : Array BasisElement}
    {r : SymbolicReducer} {src L : Nat} (hT : T.arity = context.variables) (hx : Extends T T')
    (hB : ∀ g ∈ basis, Canonical context T g.polynomial) (hL : L < T.count)
    (h : Lift T' context.variables basis r src L) :
    denotePoly context T' r.polynomial =
      MvPolynomial.monomial (mono T context.variables L -
        (order context).degree (denotePoly context T basis[src]!.polynomial)) 1 *
        denotePoly context T basis[src]!.polynomial := by
  obtain ⟨hr, rfl, -, hq⟩ := h
  have hf := hB _ hr.mem
  have h0 := hr.nonzero
  rw [hr.denote (hx.arity.trans hT), denotePoly_extend context hT hx hf.ids, hf.degree hT h0,
    ← mono_ext hT hx hL, ← mono_ext hT hx (hf.ids 0 h0)]
  change _ = MvPolynomial.monomial (_ - mono T' _ (Index.lead basis r.basis)) 1 * _
  rw [← hq, add_tsub_cancel_right]

end Lift

end HexGroebnerTheory.Refines.Preprocess
