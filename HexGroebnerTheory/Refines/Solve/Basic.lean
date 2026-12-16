/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Columns
public import HexGroebnerTheory.Refines.MatrixSpec
public import HexGroebnerTheory.Refines.Scale
public import HexGroebnerTheory.Echelon
import all HexGroebner.Runtime
import all HexGroebner.Packed

@[expose] public section

/-! Polynomials of Macaulay-matrix rows.

The matrix columns of a symbolic matrix are arena identifiers in strictly
decreasing monomial order (`Ordered`). A column vector `v : ℕ →₀ K` denotes the
polynomial `rowPoly v` whose coefficient at the monomial of column `c` is `v c`;
`rowPoly` is `K`-linear and, on ordered columns, recovers every entry
(`coeff_poly`). The row of a packed polynomial (`RowOf`, as built by
`ColumnMap.encode`) denotes that polynomial (`RowOf.poly_eq`) and is a valid row
(`RowOf.valid`); the packed polynomial `decoded` of a valid row, as built by
`Symbolic.decode`, is canonical (`decoded_canonical`) and denotes the row's
polynomial (`denote_decoded`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Solve
open Hex.Groebner Rows

variable (context : Context) (T : MonomialTable) (columns : Array Nat)

/-- Column vectors as polynomials: entry `c` is the coefficient of the
monomial of column `c`. -/
def rowPoly : (ℕ →₀ K context.field) →ₗ[K context.field]
    MvPolynomial (Fin context.variables) (K context.field) :=
  Finsupp.linearCombination (K context.field) fun c =>
    if c < columns.size then MvPolynomial.monomial (mono T context.variables columns[c]!) 1 else 0

/-- Matrix columns of an arena: valid identifiers whose monomials strictly
decrease. -/
structure Ordered : Prop where
  coherent : Coherent T context.variables
  ids : ∀ c < columns.size, columns[c]! < T.count
  decreasing : ∀ a b, a < b → b < columns.size →
    (order context).toSyn (mono T context.variables columns[b]!) <
      (order context).toSyn (mono T context.variables columns[a]!)

variable {context T columns}

theorem Ordered.mono_inj (h : Ordered context T columns) {a b : Nat} (ha : a < columns.size)
    (hb : b < columns.size)
    (he : mono T context.variables columns[a]! = mono T context.variables columns[b]!) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | rfl | hab
  · exact absurd (congrArg (order context).toSyn he) (ne_of_gt (h.decreasing a b hab hb))
  · rfl
  · exact absurd (congrArg (order context).toSyn he) (ne_of_lt (h.decreasing b a hab ha))

theorem Ordered.nodup (h : Ordered context T columns) : columns.toList.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro ⟨a, ha⟩ ⟨b, hb⟩ he
  simp only [List.get_eq_getElem, Array.getElem_toList, Array.length_toList] at he ha hb
  have := h.mono_inj ha hb (by rw [getElem!_pos columns a ha, getElem!_pos columns b hb, he])
  exact Fin.ext this

theorem Ordered.lt_two_pow (h : Ordered context T columns) {c : Nat} (hc : c < columns.size) :
    columns[c]! < 2 ^ 32 := by
  have := h.ids c hc; have := h.coherent.count; omega

theorem Ordered.arity (h : Ordered context T columns) : T.arity = context.variables :=
  h.coherent.arity

/-- The decreasing hypothesis in the shape `Columns.encode_canonical` reads. -/
theorem Ordered.decreasing' (h : Ordered context T columns) :
    ∀ a b (_ : a < b) (hb : b < columns.size),
      (order context).toSyn (mono T context.variables columns[b]) <
        (order context).toSyn (mono T context.variables (columns[a]'(by omega))) := by
  intro a b hab hb
  have := h.decreasing a b hab hb
  rwa [getElem!_pos columns b hb, getElem!_pos columns a (by omega)] at this

/-! The linear map `rowPoly`. -/

theorem poly_single (c : Nat) (a : K context.field) :
    rowPoly context T columns (Finsupp.single c a) =
      if c < columns.size then MvPolynomial.monomial (mono T context.variables columns[c]!) a
      else 0 := by
  simp only [rowPoly, Finsupp.linearCombination_single]
  split <;> simp [MvPolynomial.smul_monomial]

/-- The coefficient of `rowPoly v` at a monomial. -/
theorem coeff_poly_eq (v : ℕ →₀ K context.field) (μ : Fin context.variables →₀ ℕ) :
    (rowPoly context T columns v).coeff μ = ∑ c ∈ v.support,
      if c < columns.size ∧ mono T context.variables columns[c]! = μ then v c else 0 := by
  simp only [rowPoly, Finsupp.linearCombination_apply, Finsupp.sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split
  · rename_i h
    simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, h, true_and, smul_eq_mul,
      @eq_comm _ μ]
    split <;> simp
  · rename_i h
    simp [h]

/-- On ordered columns, `rowPoly` recovers every entry at its column's monomial. -/
theorem coeff_poly (h : Ordered context T columns) (v : ℕ →₀ K context.field) {c : Nat}
    (hc : c < columns.size) :
    (rowPoly context T columns v).coeff (mono T context.variables columns[c]!) = v c := by
  rw [coeff_poly_eq]
  by_cases hv : c ∈ v.support
  · rw [Finset.sum_eq_single c]
    · simp [hc]
    · intro b _ hb
      simp only [ite_eq_right_iff, and_imp]
      intro hb' he
      exact absurd (h.mono_inj hb' hc he) hb
    · intro hn; exact absurd hv hn
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hv).symm
    · intro b hb
      simp only [ite_eq_right_iff, and_imp]
      intro hb' he
      exact absurd (h.mono_inj hb' hc he ▸ hb) hv

/-- Every monomial of `rowPoly v` is the monomial of a column where `v` is nonzero. -/
theorem mem_support_poly {v : ℕ →₀ K context.field} {μ : Fin context.variables →₀ ℕ}
    (hμ : μ ∈ (rowPoly context T columns v).support) :
    ∃ c < columns.size, mono T context.variables columns[c]! = μ ∧ v c ≠ 0 := by
  rw [MvPolynomial.mem_support_iff, coeff_poly_eq] at hμ
  obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  split at hc
  · rename_i h; exact ⟨c, h.1, h.2, hc⟩
  · exact absurd rfl hc

/-- The polynomial of a row whose columns are in range. -/
theorem poly_rowVec (r : SparseRow)
    (hc : ∀ k < r.size, column r k < columns.size) :
    rowPoly context T columns (rowVec context.field r) = ∑ k ∈ Finset.range r.size,
      MvPolynomial.monomial (mono T context.variables columns[column r k]!)
        ((coeff context.field r k : Nat) : K context.field) := by
  simp only [rowVec, prefixVec, map_sum, poly_single]
  exact Finset.sum_congr rfl fun k hk => by simp only [hc k (Finset.mem_range.mp hk), ite_true]

/-! Rows of packed polynomials. -/

/-- `r` is the row of the packed polynomial `p` over `columns`, as
`ColumnMap.encode` builds it: the support encoded as column indices, and the
coefficients unchanged. -/
def RowOf (columns : Array Nat) (p : Hex.Groebner.Polynomial) (r : SparseRow) : Prop :=
  Columns.Encodes columns p.support r.columns ∧ r.coefficients = p.coefficients

namespace RowOf
variable {p : Hex.Groebner.Polynomial} {r : SparseRow}

theorem size (h : RowOf columns p r) : r.size = p.size := by
  simp only [SparseRow.size, h.1.1, Hex.Groebner.Polynomial.size]; omega

theorem column_lt (h : RowOf columns p r) {k : Nat} (hk : k < p.size) : column r k < columns.size :=
  (h.1.2 k hk).1

theorem get (h : RowOf columns p r) {k : Nat} (hk : k < p.size) :
    columns[column r k]! = p.monomial k := by
  obtain ⟨hlt, he⟩ := h.1.2 k hk
  rw [getElem!_pos columns _ hlt]; exact he

theorem coeff (h : RowOf columns p r) (k : Nat) :
    Rows.coeff context.field r k = (p.coefficient context.field k).toNat := by
  simp only [Rows.coeff, Hex.Groebner.Polynomial.coefficient, h.2]

/-- The row of a packed polynomial denotes it. -/
theorem poly_eq (hT : T.arity = context.variables) (h : RowOf columns p r) :
    rowPoly context T columns (rowVec context.field r) = denotePoly context T p := by
  rw [poly_rowVec (r := r) (fun k hk => h.column_lt (h.size ▸ hk)), denotePoly_eq_sum context hT,
    h.size, Finset.sum_range (fun k => MvPolynomial.monomial
      (mono T context.variables columns[column r k]!)
      ((Rows.coeff context.field r k : Nat) : K context.field))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h.get k.isLt, h.coeff]

/-- The row of a canonical polynomial over ordered columns is valid. -/
theorem valid (hcol : Ordered context T columns) (hp : Canonical context T p)
    (h : RowOf columns p r) : RowValid context.field columns.size r where
  columns_size := by rw [h.1.1, h.size]; rfl
  coefficients_size := by rw [h.2, hp.coefficients, h.size, Nat.mul_comm]
  column_lt k hk := h.column_lt (h.size ▸ hk)
  increasing i j hij hj :=
    Columns.encode_canonical hp hcol.decreasing' h.1 hij (h.size ▸ hj)
  coeff_pos k hk := by
    rw [h.coeff]
    have := hp.nonzero k (h.size ▸ hk)
    exact Nat.pos_of_ne_zero fun h0 => this (UInt64.toNat_inj.mp (by simpa using h0))
  coeff_lt k hk := by
    rw [h.coeff]; exact UInt64.lt_iff_toNat_lt.mp (hp.residue k (h.size ▸ hk))

end RowOf

/-! Decoded rows. -/

/-- The packed polynomial of a row, as `Symbolic.decode` builds it: each column
index replaced by its identifier, the coefficients unchanged. -/
def decoded (columns : Array Nat) (r : SparseRow) : Hex.Groebner.Polynomial where
  support := (List.range r.size).foldl
    (fun b i => Packed.push .u32 b (columns[column r i]!).toUInt64)
    (ByteArray.emptyWithCapacity r.columns.size)
  coefficients := r.coefficients

section decoded
variable {r : SparseRow}

private theorem decoded_push (hcol : Ordered context T columns) (hr : ∀ k < r.size, column r k < columns.size) :
    (decoded columns r).support.size = 4 * r.size ∧ ∀ k < r.size,
      Packed.read .u32 (decoded columns r).support k = (columns[column r k]!).toUInt64 :=
  Refines.foldl_push .u32 (fun i => (columns[column r i]!).toUInt64) rfl r.size fun i hi => by
    have := hcol.lt_two_pow (hr i hi)
    simp only [Width.bytes]
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega

theorem decoded_size (hcol : Ordered context T columns)
    (hr : ∀ k < r.size, column r k < columns.size) : (decoded columns r).size = r.size := by
  simp only [Hex.Groebner.Polynomial.size, (decoded_push hcol hr).1]; omega

theorem decoded_monomial (hcol : Ordered context T columns)
    (hr : ∀ k < r.size, column r k < columns.size) {k : Nat} (hk : k < r.size) :
    (decoded columns r).monomial k = columns[column r k]! := by
  simp only [Hex.Groebner.Polynomial.monomial, (decoded_push hcol hr).2 k hk]
  have := hcol.lt_two_pow (hr k hk)
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem decoded_coefficient (k : Nat) :
    ((decoded columns r).coefficient context.field k).toNat = Rows.coeff context.field r k := by
  simp only [Hex.Groebner.Polynomial.coefficient, Rows.coeff, decoded]

/-- The decoded polynomial of a valid row over ordered columns is canonical. -/
theorem decoded_canonical (hcol : Ordered context T columns)
    (hv : RowValid context.field columns.size r) : Canonical context T (decoded columns r) := by
  have hs := decoded_size hcol hv.column_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact (decoded_push hcol hv.column_lt).1
  · show r.coefficients.size = _; rw [hs, hv.coefficients_size, Nat.mul_comm]
  · intro i hi; rw [hs] at hi
    rw [decoded_monomial hcol hv.column_lt hi]; exact hcol.ids _ (hv.column_lt i hi)
  · intro i hi h0; rw [hs] at hi
    have := hv.coeff_pos i hi
    rw [← decoded_coefficient, h0] at this; simp at this
  · intro i hi; rw [hs] at hi
    have := hv.coeff_lt i hi
    rw [← decoded_coefficient] at this
    exact UInt64.lt_iff_toNat_lt.mpr this
  · intro i j hij hj; rw [hs] at hj
    rw [decoded_monomial hcol hv.column_lt hj, decoded_monomial hcol hv.column_lt (by omega)]
    exact hcol.decreasing _ _ (hv.increasing i j hij hj) (hv.column_lt j hj)

/-- The decoded polynomial of a row denotes the row's polynomial. -/
theorem denote_decoded (hcol : Ordered context T columns)
    (hr : ∀ k < r.size, column r k < columns.size) :
    denotePoly context T (decoded columns r) = rowPoly context T columns (rowVec context.field r) := by
  rw [poly_rowVec r hr, denotePoly_eq_sum context hcol.arity, decoded_size hcol hr,
    Finset.sum_range (fun k => MvPolynomial.monomial
      (mono T context.variables columns[column r k]!)
      ((Rows.coeff context.field r k : Nat) : K context.field))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [decoded_monomial hcol hr k.isLt, decoded_coefficient]

end decoded

end HexGroebnerTheory.Refines.Solve
