/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Ordered.Run
public import HexGroebnerTheory.Refines.Solve
public import HexGroebnerTheory.Refines.Ordered.Label
import all HexGroebnerTheory.Refines.Solve.Run

@[expose] public section

/-! The ordered elimination contract of the signature route.

`SymbolicMatrix.ordered` processes the reducer rows of a matrix with no targets
in order. Over `f k`, the denotation of reducer `k`, and `V k`, the span of the
`f j` with `j < k`, a completed run returns the pivot rows in increasing order,
with pairwise distinct leading monomials;
each pivot is a monic `g = c • (f k - v)` with `c ≠ 0` and `v ∈ V k`, whose
leading monomial is the returned one and at most that of `f k`, decoded when
`keep` asks for it; and every non-duplicate row without a pivot lies in `V k`
(`ordered_spec`). A duplicate row's pivot is the row itself, scaled.

With exact labels `s k` of the rows, and each non-duplicate row of strictly
larger signature than every earlier row, each pivot has the exact label of its
row (`pivot_label`) and each non-duplicate row without a pivot gives a syzygy
of its signature (`OrderedSpec.syzygy`). A skipped duplicate need not lie in `V k`: of the rows
`x + 1, x`, the second a duplicate, it skips `x`. -/

noncomputable section

namespace HexGroebnerTheory.Refines
open Hex.Groebner Rows Solve Ordered

variable (context : Context) (T : MonomialTable) (M : SymbolicMatrix)

/-- The denotation of reducer `k`. -/
def rowAt (k : Nat) : Poly context :=
  if h : k < M.reducers.size then denotePoly context T M.reducers[k].polynomial else 0

/-- The span of the reducers before `k`. -/
def rowsBelow (k : Nat) : Submodule (K context.field) (Poly context) :=
  Submodule.span (K context.field) {g | ∃ j < k, g = rowAt context T M j}

/-- The contract of a completed ordered elimination returning `out`. -/
structure OrderedSpec (modes : ByteArray) (keep : Nat → Nat → Bool → Bool)
    (out : Array (Nat × Nat × Option Hex.Groebner.Polynomial)) : Prop where
  /-- The output rows are strictly increasing. -/
  sorted : (out.toList.map (·.1)).Pairwise (· < ·)
  /-- Distinct pivots have distinct leading monomials. -/
  leads : (out.toList.map (·.2.1)).Nodup
  lt : ∀ x ∈ out, x.1 < M.reducers.size
  /-- Each entry `(k, lead, p?)` is a pivot of row `k`. -/
  entry : ∀ x ∈ out, ∃ g : Poly context, (order context).leadingCoeff g = 1 ∧
    (∃ c : K context.field, c ≠ 0 ∧ ∃ v ∈ rowsBelow context T M x.1,
      g = c • (rowAt context T M x.1 - v)) ∧
    (modes[x.1]! = Native.Signature.duplicateMode →
      ∃ c : K context.field, c ≠ 0 ∧ g = c • rowAt context T M x.1) ∧
    (order context).toSyn ((order context).degree g) ≤
      (order context).toSyn ((order context).degree (rowAt context T M x.1)) ∧
    mono T context.variables x.2.1 = (order context).degree g ∧ x.2.1 ∈ M.columns ∧
    ∃ reduced, (keep x.1 x.2.1 reduced = true → ∃ p, x.2.2 = some p ∧ Canonical context T p ∧
      denotePoly context T p = g ∧ ∀ i < p.size, p.monomial i ∈ M.columns) ∧
    (keep x.1 x.2.1 reduced = false → x.2.2 = none)
  /-- Every non-duplicate row without a pivot lies in the span of the earlier rows. -/
  zero : ∀ k < M.reducers.size, modes[k]! ≠ Native.Signature.duplicateMode → (∀ x ∈ out, x.1 ≠ k) →
    rowAt context T M k ∈ rowsBelow context T M k

variable {context T M}

private theorem map_get {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) {xs : Array α} {k : Nat}
    (hk : k < xs.size) : (xs.map f)[k]! = f xs[k]! := by
  rw [getElem!_pos (xs.map f) k (by simpa using hk), getElem!_pos xs k hk, Array.getElem_map]

section
variable {modes : ByteArray} {reducers : Array SparseRow}

/-- Row vectors of the translated reducers denote the reducers. -/
private theorem vec_poly (hT : T.arity = context.variables)
    (hrr : List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) M.reducers.toList reducers.toList)
    {j : Nat} (hj : j < reducers.size) :
    rowPoly context T M.columns ((base context M modes reducers).vec j) = rowAt context T M j := by
  have hlen := hrr.length_eq
  simp only [Array.length_toList] at hlen
  have hrow := forall₂_getElem hrr (i := j) (by simp; omega) (by simpa using hj)
  simp only [Array.getElem_toList] at hrow
  unfold Call.vec
  simp only [base]
  rw [map_get _ hj, map_get _ hj, ← rowVec_eq]
  rw [rowAt, dite_eq_left (by omega), getElem!_pos reducers j hj]
  exact hrow.poly_eq hT

private theorem V_poly (hT : T.arity = context.variables)
    (hrr : List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) M.reducers.toList reducers.toList)
    {k : Nat} (hk : k ≤ reducers.size) {v : ℕ →₀ K context.field}
    (hv : v ∈ (base context M modes reducers).V k) :
    rowPoly context T M.columns v ∈ rowsBelow context T M k := by
  have hmap := Submodule.mem_map_of_mem (f := rowPoly context T M.columns) hv
  unfold Call.V at hmap
  rw [Submodule.map_span] at hmap
  refine Submodule.span_le.mpr ?_ hmap
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨j, hj, vec_poly (modes := modes) hT hrr (by omega)⟩

end

/-- A completed ordered elimination on canonical reducers over ordered columns
covering their supports satisfies `OrderedSpec`, and leaves the monomial table
and support scratch unchanged. -/
theorem ordered_spec {limits : Limits} {modes : ByteArray} {keep : Nat → Nat → Bool → Bool}
    {cap : Option Nat}
    {s s' : Workspace} {out : Option (Array (Nat × Nat × Option Hex.Groebner.Polynomial)) × Nat}
    (h : (SymbolicMatrix.ordered context limits M modes keep cap).run s = (.ok out, s'))
    (hcol : Solve.Ordered context s.table M.columns)
    (hcan : ∀ r ∈ M.reducers, Canonical context s.table r.polynomial)
    (hcover : ∀ r ∈ M.reducers, ∀ i < r.polynomial.size, r.polynomial.monomial i ∈ M.columns) :
    Frame s s' ∧ ∀ o, out.1 = some o → OrderedSpec context s.table M modes keep o := by
  obtain ⟨hF, reducers, hrr, hout⟩ := ordered_ok h hcol fun r hr => ids_cover (hcover r hr)
  refine ⟨hF, fun o ho => ?_⟩
  obtain ⟨ps, pvs, sl, ks, hG, hmap, hent⟩ := hout o ho
  have hT := hcol.arity
  have hlen := hrr.length_eq
  simp only [Array.length_toList] at hlen
  set C0 := base context M modes reducers with hC0
  have hrows : C0.rows.size = reducers.size := by simp [hC0, base]
  -- Membership in the output is having a pivot outcome.
  have hmem : ∀ x ∈ o, x.1 < reducers.size ∧ isPivot ks[x.1]! = true := fun x hx => by
    have : x.1 ∈ o.toList.map (·.1) := List.mem_map.mpr ⟨x, by simpa using hx, rfl⟩
    rw [hmap] at this
    simp only [List.mem_filter, List.mem_range] at this
    exact this
  have hsort : (o.toList.map (·.1)).Pairwise (· < ·) := by
    rw [hmap]; exact (List.pairwise_lt_range).filter _
  -- The leading column of the pivot of an output row.
  have hlead : ∀ x ∈ o, rank ks x.1 < ps.size ∧
      col ps[rank ks x.1]! 0 < M.columns.size ∧ x.2.1 = M.columns[col ps[rank ks x.1]! 0]! := by
    intro x hx
    obtain ⟨hk, hp⟩ := hmem x hx
    have hP : C0.Pivot x.1 ps[rank ks x.1]! pvs[rank ks x.1]! :=
      hG.pivot x.1 hk hp
    refine ⟨?_, hP.canon.col_lt 0 hP.pos, (hent x hx).lead⟩
    rw [hG.count]; exact rank_lt hk hp
  have hleads : (o.toList.map (·.2.1)).Nodup := by
    refine List.pairwise_map.mpr ((List.pairwise_map.mp hsort).imp_of_mem
      (S := fun x y : Nat × Nat × Option Hex.Groebner.Polynomial => x.2.1 ≠ y.2.1) ?_)
    intro x y hx hy hxy he
    have hx' : x ∈ o := by simpa using hx
    have hy' : y ∈ o := by simpa using hy
    obtain ⟨_, hcx, hex⟩ := hlead x hx'
    obtain ⟨hby, hcy, hey⟩ := hlead y hy'
    have hrk := rank_lt (ks := ks) hxy (hmem x hx').2
    have hc := hcol.mono_inj hcx hcy (by rw [← hex, ← hey, he])
    have h1 := hG.table.slot_lead _ (lt_trans hrk hby)
    have h2 := hG.table.slot_lead _ hby
    rw [hc, h2] at h1
    omega
  refine ⟨hsort, hleads, fun x hx => by rw [hlen]; exact (hmem x hx).1, fun x hx => ?_,
    fun k hk hd hno => ?_⟩
  · obtain ⟨hk, hp⟩ := hmem x hx
    have E := hent x hx
    set a := rank ks x.1
    have hP : C0.Pivot x.1 ps[a]! pvs[a]! := hG.pivot x.1 (by rw [hrows] at *; omega) hp
    have hv : RowValid context.field M.columns.size ⟨ps[a]!, pvs[a]!⟩ := Canon.valid hP.canon
    have hc : col ps[a]! 0 < M.columns.size := hP.canon.col_lt 0 hP.pos
    have hpos : 0 < (⟨ps[a]!, pvs[a]!⟩ : SparseRow).size := hP.pos
    set d := decoded M.columns (⟨ps[a]!, pvs[a]!⟩ : SparseRow)
    have hdc : Canonical context s.table d := decoded_canonical hcol hv
    have hds : d.size = (⟨ps[a]!, pvs[a]!⟩ : SparseRow).size := decoded_size hcol hv.column_lt
    have hdd : denotePoly context s.table d =
        rowPoly context s.table M.columns (packedVec C0.p C0.w ps[a]! pvs[a]!) := by
      rw [denote_decoded hcol hv.column_lt, rowVec_eq]
    have hd0 : d.monomial 0 = M.columns[col ps[a]! 0]! := by
      rw [decoded_monomial hcol hv.column_lt hpos, column_eq]
    have hdeg : (order context).degree (denotePoly context s.table d) =
        mono s.table context.variables M.columns[col ps[a]! 0]! := by
      rw [hdc.degree hT (by rw [hds]; exact hpos), hd0]
    -- The reducer row.
    have hrow := forall₂_getElem hrr (i := x.1) (by simp; omega) (by simpa using hk)
    simp only [Array.getElem_toList] at hrow
    have hkM : x.1 < M.reducers.size := by omega
    have hrcan := hcan _ (Array.getElem_mem hkM)
    have hrpos : 0 < M.reducers[x.1].polynomial.size := by
      have := hP.row
      simp only [hC0, base, map_get _ hk] at this
      rw [← hrow.size]
      rw [getElem!_pos reducers x.1 hk] at this
      exact this
    have hfdeg : (order context).degree (rowAt context s.table M x.1) =
        mono s.table context.variables M.columns[lead reducers[x.1]]! := by
      rw [rowAt, dite_eq_left hkM]
      exact rowOf_degree hcol hrcan hrpos hrow
    have hhead : lead reducers[x.1] ≤ col ps[a]! 0 := by
      have := hP.head_le
      simp only [Call.head, hC0, base, map_get _ hk] at this
      rw [lead, column_eq]
      rw [getElem!_pos reducers x.1 hk] at this
      exact this
    refine ⟨denotePoly context s.table d, ?_, ?_, fun hd => ?_, ?_, ?_, ?_, _, fun hkp => ?_, E.drop⟩
    · rw [hdc.leadingCoeff hT (by rw [hds]; exact hpos)]
      have := decoded_coefficient (context := context) (columns := M.columns)
        (r := (⟨ps[a]!, pvs[a]!⟩ : SparseRow)) 0
      rw [this, coeff_eq]
      have hm : val C0.w pvs[a]! 0 = 1 := hP.monic
      simp only [hC0, base] at hm
      rw [hm, Nat.cast_one]
    · obtain ⟨c, hc0, hcv⟩ := hP.vec
      have hw := V_poly (modes := modes) hT hrr (k := x.1) (by omega) hcv
      rw [map_sub, map_smul, vec_poly hT hrr hk] at hw
      refine ⟨c, hc0, -(c⁻¹ • (rowPoly context s.table M.columns (packedVec C0.p C0.w ps[a]! pvs[a]!) -
        c • rowAt context s.table M x.1)), Submodule.neg_mem _ (Submodule.smul_mem _ _ hw), ?_⟩
      rw [hdd, sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hc0, one_smul, add_sub_cancel]
    · obtain ⟨c, hc0, hpv⟩ := hP.dup hd
      refine ⟨c, hc0, ?_⟩
      rw [hdd, hpv, map_smul, vec_poly hT hrr hk]
    · rw [hdeg, hfdeg]
      rcases Nat.lt_or_eq_of_le hhead with hlt | heq
      · exact (hcol.decreasing _ _ hlt hc).le
      · rw [heq]
    · rw [E.lead, hdeg]
    · rw [E.lead]; exact mem_columns hc
    · obtain ⟨b, hb, hdec⟩ := E.decode hkp
      refine ⟨b.polynomial, hb, hdec.2.1, ?_, ?_⟩
      · rw [hdec.2.2.2.2, ite_eq_left rfl, one_smul, hdd, ← rowVec_eq]
      · exact decodes_columns hv hdec
  · have hkr : k < reducers.size := by omega
    have hnp : isPivot ks[k]! = false := by
      by_contra hp
      simp only [Bool.not_eq_false] at hp
      have : k ∈ o.toList.map (·.1) := by
        rw [hmap]; simp [hkr, hp]
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp this
      exact hno x (by simpa using hx) rfl
    have := hG.rest k hkr hnp hd
    have hz := V_poly (modes := modes) hT hrr (k := k) hkr.le this
    rwa [vec_poly hT hrr hkr] at hz

/-! Signatures of the pivots. -/

section
open HexGroebnerTheory.Signature
variable {modes : ByteArray} {r : ℕ} {f : Fin r → Poly context} {s : ℕ → Term (order context) f}

/-- A pivot of row `k` has the exact label of row `k` when the row is a
duplicate, installed unreduced, or when every earlier row has a strictly
smaller signature. -/
theorem pivot_label {k : ℕ} (hl : ∀ j ≤ k, Labelled (order context) f (s j) (rowAt context T M j))
    (hlt : modes[k]! ≠ Native.Signature.duplicateMode → ∀ j < k, s j < s k) {g : Poly context}
    (hg : ∃ c : K context.field, c ≠ 0 ∧ ∃ v ∈ rowsBelow context T M k, g = c • (rowAt context T M k - v))
    (hd : modes[k]! = Native.Signature.duplicateMode →
      ∃ c : K context.field, c ≠ 0 ∧ g = c • rowAt context T M k) :
    Labelled (order context) f (s k) g := by
  by_cases hk : modes[k]! = Native.Signature.duplicateMode
  · obtain ⟨c, hc, rfl⟩ := hd hk
    exact label_scale (hl k le_rfl) hc
  · obtain ⟨c, hc, v, hv, rfl⟩ := hg
    exact label_pivot hl (hlt hk) hc hv

/-- A non-duplicate row without a pivot, of strictly larger signature than
every earlier row, gives a syzygy of its signature. -/
theorem OrderedSpec.syzygy {keep : Nat → Nat → Bool → Bool} {out : Array (Nat × Nat × Option Hex.Groebner.Polynomial)}
    (h : OrderedSpec context T M modes keep out) {k : ℕ} (hk : k < M.reducers.size)
    (hl : ∀ j ≤ k, Labelled (order context) f (s j) (rowAt context T M j)) (hlt : ∀ j < k, s j < s k)
    (hd : modes[k]! ≠ Native.Signature.duplicateMode) (hno : ∀ x ∈ out, x.1 ≠ k) :
    Syzygy (order context) f (s k) :=
  label_zero hl hlt (h.zero k hk hd hno)

end

end HexGroebnerTheory.Refines
