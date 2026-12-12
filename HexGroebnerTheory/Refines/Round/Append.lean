/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Round.Chain
public import HexGroebnerTheory.Refines.Preprocess

@[expose] public section

/-! Appending the new rows of a round to the basis.

Leading identifiers, denotations and leading monomials of old entries are
unchanged by appending (`lead_append`, `den_append`, `lm_append`), and so are
standard representations (`Resolved.append`, by `RepBelow.subset`).
`Basis.append` keeps the basis invariant when the new rows form a basis and no
new leading identifier is an old one. `fresh` derives that from the symbolic
preprocessing closure: a new leading monomial equal to an old one is a column
divisible by a basis leading monomial, hence the leading monomial of a reducer,
at which no new row has a term (`Eliminated.reduced`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Round
open Hex.Groebner Solve
open scoped Solve

variable {context : Context}

theorem holds_bind_ok {α β : Type} {x : Hex.Groebner.Computation α} {f : α → Hex.Groebner.Computation β} {s : Workspace}
    {Q : β → Workspace → Prop}
    (h : ∀ a s', x.run s = (.ok a, s') → Holds ((f a).run s') Q (fun _ _ => True)) :
    Holds ((x >>= f).run s) Q (fun _ _ => True) := by
  rw [holds_bind]
  rcases hx : x.run s with ⟨_ | a, s'⟩
  · trivial
  · exact h a s' hx

theorem holds_modify {f : Workspace → Workspace} {s : Workspace} {Q : PUnit → Workspace → Prop}
    {E : ComputeError → Workspace → Prop} (hf : ∀ t, Frame t (f t)) (h : ∀ s', Frame s s' → Q () s') :
    Holds ((modify f : Hex.Groebner.Computation PUnit).run s) Q E :=
  h _ (hf s)

theorem getElem!_append_left {B N : Array BasisElement} {i : ℕ} (hi : i < B.size) :
    (B ++ N)[i]! = B[i]! := by
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos B i hi, Array.getElem_append_left hi]

theorem getElem!_append_right {B N : Array BasisElement} {j : ℕ} (hj : j < N.size) :
    (B ++ N)[B.size + j]! = N[j]! := by
  rw [getElem!_pos _ _ (by simp; omega), getElem!_pos N j hj, Array.getElem_append_right (by simp)]
  simp

theorem lead_append {B N : Array BasisElement} {i : ℕ} (hi : i < B.size) :
    Index.lead (B ++ N) i = Index.lead B i := by
  unfold Index.lead; rw [getElem!_append_left hi]

theorem den_append {T : MonomialTable} {B N : Array BasisElement} {i : ℕ} (hi : i < B.size) :
    den context T (B ++ N) i = den context T B i := by
  unfold den; rw [getElem!_append_left hi]

theorem lm_append {T : MonomialTable} {B N : Array BasisElement} {i : ℕ} (hi : i < B.size) :
    lm context T (B ++ N) i = lm context T B i := by
  unfold lm; rw [lead_append hi]

theorem Resolved.append {T : MonomialTable} {B N : Array BasisElement} {k : ℕ × ℕ}
    (h1 : k.1 < B.size) (h2 : k.2 < B.size) (h : Resolved context T B k) :
    Resolved context T (B ++ N) k := by
  unfold Resolved at h ⊢
  rw [den_append h1, den_append h2]
  refine RepBelow.subset h fun x hx => ?_
  simp only [Set.mem_ofPred_eq, denotes_append, List.mem_append] at hx ⊢
  exact .inl hx

/-- Appending new rows with fresh leading identifiers keeps the basis invariant. -/
theorem Basis.append {T : MonomialTable} {B N : Array BasisElement} (hB : Basis context T B)
    (hN : Basis context T N) (hx : ∀ i < B.size, ∀ j < N.size, Index.lead B i ≠ Index.lead N j) :
    Basis context T (B ++ N) where
  canonical g hg := (Array.mem_append.mp hg).elim (hB.canonical g) (hN.canonical g)
  nonzero g hg := (Array.mem_append.mp hg).elim (hB.nonzero g) (hN.nonzero g)
  monic g hg := (Array.mem_append.mp hg).elim (hB.monic g) (hN.monic g)
  distinct i hi j hj he := by
    rw [Array.size_append] at hi hj
    have split : ∀ a, a < B.size + N.size → a < B.size ∨ ∃ a', a' < N.size ∧ a = B.size + a' :=
      fun a ha => (Nat.lt_or_ge a B.size).imp id fun h => ⟨a - B.size, by omega, by omega⟩
    rcases split i hi with hi' | ⟨i', hi', rfl⟩ <;> rcases split j hj with hj' | ⟨j', hj', rfl⟩
    · rw [lead_append hi', lead_append hj'] at he; exact hB.distinct i hi' j hj' he
    · unfold Index.lead at he
      rw [getElem!_append_left hi', getElem!_append_right hj'] at he
      exact absurd he (hx i hi' j' hj')
    · unfold Index.lead at he
      rw [getElem!_append_left hj', getElem!_append_right hi'] at he
      exact absurd he.symm (hx j hj' i' hi')
    · unfold Index.lead at he
      rw [getElem!_append_right hi', getElem!_append_right hj'] at he
      have := hN.distinct i' hi' j' hj' he
      omega

/-- **Fresh leading monomials.** After closed symbolic preprocessing over a
basis, no new row of the elimination has the leading identifier of a basis
element. -/
theorem fresh {s₀ s : Workspace} {B targets N : Array BasisElement} {initial : Array SymbolicReducer}
    {M : SymbolicMatrix} (hP : Preprocess.Prepared context s₀ s B targets initial M)
    (hE : Eliminated context s.table M N) (hB : Basis context s.table B) :
    ∀ i < B.size, ∀ j < N.size, Index.lead B i ≠ Index.lead N j := by
  intro i hi j hj he
  have hA := hP.table.arity
  have hg := Array.getElem_mem hj
  have h0 := hE.nonzero _ hg
  obtain ⟨c, hc, hcol⟩ := Array.mem_iff_getElem.mp (hE.columns _ hg 0 h0)
  have hlead : Index.lead N j = N[j].polynomial.monomial 0 := by
    unfold Index.lead; rw [getElem!_pos N j hj]
  have hcol' : M.columns[c]! = Index.lead N j := by rw [getElem!_pos _ c hc, hcol, hlead]
  obtain ⟨r, hr, hrl⟩ := hP.closed c hc i ⟨hi, by
    have := hB.nonzero _ (Array.getElem_mem hi); rw [getElem!_pos B i hi]; omega⟩
    (by rw [hcol', he])
  have hz := hE.reduced _ hg r hr
  obtain ⟨hrc, hr0⟩ := hP.valid.reducer r hr
  rw [hrc.degree hA hr0, show r.polynomial.monomial 0 = Preprocess.lead r from rfl, hrl, hcol', hlead,
    ← (hE.canonical _ hg).degree hA h0] at hz
  have h1 := hE.monic _ hg
  rw [MonomialOrder.leadingCoeff, hz] at h1
  exact zero_ne_one h1

end HexGroebnerTheory.Refines.Round
