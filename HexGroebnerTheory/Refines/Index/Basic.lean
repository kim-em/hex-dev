/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Reducer
public import HexGroebnerTheory.Refines.Basic

@[expose] public section

/-! Shared vocabulary for the reducer-index proofs.

`lead basis r` is the leading identifier `monomial 0` of a basis element,
`Leads T basis` says every nonzero basis element has a valid leading
identifier, and `Charges s s'` says a computation left the monomial table and
support scratch unchanged and only increased the work and allocation counters.

For identifiers of a coherent table, divisibility of exponent vectors implies
the cached degree and support-mask filters pass (`degree_le`, `mask_sub`). -/

namespace HexGroebnerTheory.Refines.Index
open Hex.Groebner

/-- Leading identifier of a basis element. -/
def lead (basis : Array BasisElement) (r : Nat) : Nat := basis[r]!.polynomial.monomial 0

/-- `basis[r]` exists and has a nonzero polynomial. -/
def Nonzero (basis : Array BasisElement) (r : Nat) : Prop :=
  r < basis.size ∧ basis[r]!.polynomial.size ≠ 0

/-- Every nonzero basis element has a leading identifier of the table. -/
def Leads (T : MonomialTable) (basis : Array BasisElement) : Prop :=
  ∀ r, Nonzero basis r → lead basis r < T.count

/-- The computation kept the table and support scratch, and changed only the
work and allocation counters, neither of which decreased. -/
structure Charges (s s' : Workspace) : Prop where
  table : s'.table = s.table
  support : s'.support = s.support
  work : s.statistics.work ≤ s'.statistics.work
  allocated : s.statistics.allocatedBytes ≤ s'.statistics.allocatedBytes
  statistics : s'.statistics = { s.statistics with
    work := s'.statistics.work, allocatedBytes := s'.statistics.allocatedBytes }

theorem Charges.refl (s : Workspace) : Charges s s :=
  ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, rfl⟩

theorem Charges.trans {s s' s'' : Workspace} (h : Charges s s') (h' : Charges s' s'') :
    Charges s s'' where
  table := h'.table.trans h.table
  support := h'.support.trans h.support
  work := Nat.le_trans h.work h'.work
  allocated := Nat.le_trans h.allocated h'.allocated
  statistics := by rw [h'.statistics, h.statistics]

theorem getElem_vec (T : MonomialTable) (n id : Nat) (i : Nat) (hi : i < n) :
    (vec T n id)[i] = (T.exponent id i).toNat := by
  simp only [vec]
  rw [Hex.Vector.getElem_ofFn' _ i hi]

/-- Divisibility of arena monomials is coordinatewise comparison of exponents. -/
theorem mono_le_iff (T : MonomialTable) (n a b : Nat) :
    mono T n a ≤ mono T n b ↔ ∀ i < n, (T.exponent a i).toNat ≤ (T.exponent b i).toNat := by
  simp only [mono, Finsupp.le_def, HexMvPolyTheory.monoEquiv_apply]
  constructor
  · intro h i hi
    have := h ⟨i, hi⟩
    simpa [Fin.getElem_fin, getElem_vec T n _ i hi] using this
  · intro h i
    simpa [Fin.getElem_fin, getElem_vec T n _ i.val i.isLt] using h i.val i.isLt

/-- Monomials with equal exponents have equal exponent vectors. -/
theorem mono_eq_of (T T' : MonomialTable) (n a b : Nat)
    (h : ∀ i < n, (T.exponent a i).toNat = (T'.exponent b i).toNat) :
    mono T n a = mono T' n b := by
  simp only [mono]
  congr 1
  apply Vector.ext
  intro i hi
  rw [getElem_vec T n a i hi, getElem_vec T' n b i hi, h i hi]

private theorem foldl_mask_sub {n : Nat} (L : List (Fin n)) (p q : Fin n → Prop)
    [DecidablePred p] [DecidablePred q] (bit : Fin n → UInt64)
    (hpq : ∀ i ∈ L, p i → q i) (a b : UInt64) (hab : a &&& b = a) :
    L.foldl (fun m i => if p i then m ||| bit i else m) a &&&
        L.foldl (fun m i => if q i then m ||| bit i else m) b =
      L.foldl (fun m i => if p i then m ||| bit i else m) a := by
  induction L generalizing a b with
  | nil => simpa using hab
  | cons i L ih =>
    simp only [List.foldl_cons]
    apply ih (fun j hj => hpq j (List.mem_cons_of_mem _ hj))
    have key : ∀ x y z : UInt64, x &&& y = x → (x ||| z) &&& (y ||| z) = x ||| z ∧
        x &&& (y ||| z) = x := by
      intro x y z h
      have h' := congrArg UInt64.toBitVec h
      constructor <;> apply UInt64.toBitVec_inj.mp <;> apply BitVec.eq_of_getElem_eq <;>
        intro k hk <;> have := congrArg (·[k]) h' <;>
        simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getElem_and,
          BitVec.getElem_or] at this ⊢ <;> grind
    by_cases hp : p i
    · simp only [hp, ite_true, hpq i List.mem_cons_self hp]
      exact (key a b (bit i) hab).1
    · simp only [hp, ite_false]
      split
      · exact (key a b (bit i) hab).2
      · exact hab

/-- Coordinatewise divisibility implies the support-mask subset test. -/
theorem maskOf_sub {n : Nat} (v w : Hex.Mono n) (h : ∀ i : Fin n, v[i] ≤ w[i]) :
    maskOf v &&& maskOf w = maskOf v := by
  unfold maskOf
  apply foldl_mask_sub
  · intro i _ hv
    have := h i
    omega
  · simp

variable {T : MonomialTable} {n : Nat}

/-- A coherent table's cached degrees respect divisibility. -/
theorem degree_le (hT : Coherent T n) {a b : Nat} (ha : a < T.count) (hb : b < T.count)
    (h : mono T n a ≤ mono T n b) : T.degree a ≤ T.degree b := by
  rw [hT.degree a ha, hT.degree b hb]
  apply Finset.sum_le_sum
  intro i _
  have := (mono_le_iff T n a b).mp h i.val i.isLt
  simpa [Fin.getElem_fin, getElem_vec T n _ i.val i.isLt] using this

/-- A coherent table's cached support masks respect divisibility. -/
theorem mask_sub (hT : Coherent T n) {a b : Nat} (ha : a < T.count) (hb : b < T.count)
    (h : mono T n a ≤ mono T n b) : T.mask a &&& T.mask b = T.mask a := by
  rw [hT.mask a ha, hT.mask b hb]
  apply maskOf_sub
  intro i
  have := (mono_le_iff T n a b).mp h i.val i.isLt
  simpa [Fin.getElem_fin, getElem_vec T n _ i.val i.isLt] using this

end HexGroebnerTheory.Refines.Index
