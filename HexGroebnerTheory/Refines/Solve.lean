/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Solve.Run
import all HexGroebnerTheory.Refines.Solve.Run
import all HexGroebner.Symbolic
import all HexGroebner.Runtime

@[expose] public section

/-! The elimination contract lifted to polynomials.

A symbolic matrix whose columns are strictly decreasing arena identifiers,
covering the supports of canonical reducer and target rows, with nonzero
reducers of pairwise distinct leading identifiers (`Valid`), is solved as
follows; all statements are over `K = ZMod p` and the unchanged arena.

* `eliminate_spec`: `SymbolicMatrix.eliminate` returns canonical, nonzero, monic
  polynomials `N`. The reducers followed by `N` form an echelon list spanning the
  same `K`-space as the reducers and targets; every member of `N` lies in that
  space; no member of `N` has a term at a reducer's leading monomial; and either
  no member of `N` has a term at another member's leading monomial
  (back-substitution) or `N` contains a member of degree zero. `Eliminated.repBelow`
  feeds these facts to `Reference.repBelow_of_mem`.
* `reduce_spec`: `SymbolicMatrix.reduce` returns, position by position, each
  target minus a `K`-combination of reducers, with no term at a reducer's
  leading monomial, hence (`Reduced.bound`) no term above the target's leading
  monomial.
* `remainderWith_spec`: `Polynomial.remainderWith` returns `p` minus a member of
  the ideal of the basis with no term divisible by a basis leading monomial,
  provided symbolic preprocessing returns a closed matrix (`RemainderInput`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Solve
open Hex.Groebner Rows Elimination

/-- The modulus of a prime field record is prime, so `K` is a field. -/
scoped instance fact (field : PrimeField) : Fact field.modulus.toNat.Prime := ⟨fieldPrime field⟩

/-- Polynomials over the context field. -/
abbrev Poly (context : Context) := MvPolynomial (Fin context.variables) (K context.field)

/-- Denotations of the reducers of a symbolic matrix. -/
def reducerPolys (context : Context) (T : MonomialTable) (M : SymbolicMatrix) : List (Poly context) :=
  M.reducers.toList.map fun r => denotePoly context T r.polynomial

/-- Denotations of an array of basis elements. -/
def denotes (context : Context) (T : MonomialTable) (xs : Array BasisElement) : List (Poly context) :=
  xs.toList.map fun x => denotePoly context T x.polynomial

/-- Hypotheses on a symbolic matrix over the arena `T`, as symbolic
preprocessing establishes them: ordered columns covering every row support,
canonical rows, and nonzero reducers with pairwise distinct leading identifiers. -/
structure Valid (context : Context) (T : MonomialTable) (M : SymbolicMatrix) : Prop where
  columns : Ordered context T M.columns
  reducer : ∀ r ∈ M.reducers, Canonical context T r.polynomial ∧ 0 < r.polynomial.size
  target : ∀ t ∈ M.targets, Canonical context T t.polynomial
  reducer_cover : ∀ r ∈ M.reducers, ∀ i < r.polynomial.size, r.polynomial.monomial i ∈ M.columns
  target_cover : ∀ t ∈ M.targets, ∀ i < t.polynomial.size, t.polynomial.monomial i ∈ M.columns
  distinct : (M.reducers.toList.map fun r => r.polynomial.monomial 0).Nodup

/-- The result of F4 elimination, in denotations. -/
structure Eliminated (context : Context) (T : MonomialTable) (M : SymbolicMatrix)
    (out : Array BasisElement) : Prop where
  canonical : ∀ g ∈ out, Canonical context T g.polynomial
  nonzero : ∀ g ∈ out, 0 < g.polynomial.size
  columns : ∀ g ∈ out, ∀ i < g.polynomial.size, g.polynomial.monomial i ∈ M.columns
  monic : ∀ g ∈ out, (order context).leadingCoeff (denotePoly context T g.polynomial) = 1
  /-- The reducers followed by the new rows are an echelon list. -/
  echelon : HexGroebnerTheory.Reference.Echelon (order context) (reducerPolys context T M ++ denotes context T out)
  /-- Row-space preservation. -/
  span : HexGroebnerTheory.span (reducerPolys context T M ++ denotes context T out) =
    HexGroebnerTheory.span (reducerPolys context T M ++ denotes context T M.targets)
  mem : ∀ g ∈ denotes context T out,
    g ∈ HexGroebnerTheory.span (reducerPolys context T M ++ denotes context T M.targets)
  /-- No new row has a term at a reducer's leading monomial. -/
  reduced : ∀ g ∈ out, ∀ r ∈ M.reducers,
    (denotePoly context T g.polynomial).coeff
      ((order context).degree (denotePoly context T r.polynomial)) = 0
  /-- Back-substitution, unless a new row has degree zero. -/
  back : (∀ g ∈ out, ∀ g' ∈ out,
      (order context).degree (denotePoly context T g.polynomial) ≠
        (order context).degree (denotePoly context T g'.polynomial) →
      (denotePoly context T g.polynomial).coeff
        ((order context).degree (denotePoly context T g'.polynomial)) = 0) ∨
    ∃ g ∈ out, (order context).degree (denotePoly context T g.polynomial) = 0

/-- The result of independent reduction, in denotations. -/
structure Reduced (context : Context) (T : MonomialTable) (M : SymbolicMatrix)
    (out : Array BasisElement) : Prop where
  size : out.size = M.targets.size
  canonical : ∀ g ∈ out, Canonical context T g.polynomial
  columns : ∀ g ∈ out, ∀ i < g.polynomial.size, g.polynomial.monomial i ∈ M.columns
  /-- Output `k` is target `k` minus a combination of reducers. -/
  sub : ∀ k (hk : k < out.size), ∃ v ∈ Submodule.span (K context.field) {x | x ∈ reducerPolys context T M},
    denotePoly context T out[k].polynomial =
      denotePoly context T (M.targets[k]'(size ▸ hk)).polynomial - v
  reduced : ∀ g ∈ out, ∀ r ∈ M.reducers,
    (denotePoly context T g.polynomial).coeff
      ((order context).degree (denotePoly context T r.polynomial)) = 0

/-! Generic facts. -/

theorem forall₂_mem {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : (∀ a ∈ l₁, ∃ b ∈ l₂, R a b) ∧ (∀ b ∈ l₂, ∃ a ∈ l₁, R a b) := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨b, hb, h⟩ := ih.1 a ha; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨a, ha, h⟩ := ih.2 b hb; exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem forall₂_pairwise {α β : Type} {R : α → β → Prop} {P : α → α → Prop} {Q : β → β → Prop}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (hp : l₁.Pairwise P)
    (hPQ : ∀ a ∈ l₁, ∀ b ∈ l₁, ∀ a' b', R a a' → R b b' → P a b → Q a' b') : l₂.Pairwise Q := by
  induction h with
  | nil => exact .nil
  | cons hab hrest ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    refine List.pairwise_cons.mpr ⟨fun b' hb' => ?_,
      ih htail fun a ha b hb => hPQ a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    obtain ⟨b, hb, hR⟩ := (forall₂_mem hrest).2 b' hb'
    exact hPQ _ List.mem_cons_self _ (List.mem_cons_of_mem _ hb) _ _ hab hR (hhead b hb)

theorem ids_cover {columns : Array Nat} {p : Hex.Groebner.Polynomial}
    (h : ∀ i < p.size, p.monomial i ∈ columns) : ∀ id ∈ Support.ids p.support, id ∈ columns := by
  intro id hid
  simp only [Support.ids, List.mem_map, List.mem_range] at hid
  obtain ⟨i, hi, rfl⟩ := hid
  exact h i hi

theorem mem_columns {columns : Array Nat} {c : Nat} (hc : c < columns.size) : columns[c]! ∈ columns := by
  rw [getElem!_pos columns c hc]; exact Array.getElem_mem _

/-! Polynomials of rows. -/

section
variable {context : Context} {T : MonomialTable} {columns : Array Nat}

theorem image_vecs {α : Type} (hT : T.arity = context.variables) (pol : α → Hex.Groebner.Polynomial)
    {xs : List α} {rows : Array SparseRow}
    (h : List.Forall₂ (fun x r => RowOf columns (pol x) r) xs rows.toList) :
    rowPoly context T columns '' vecs context.field rows = {y | ∃ x ∈ xs, y = denotePoly context T (pol x)} := by
  obtain ⟨h1, h2⟩ := forall₂_mem h
  ext y
  simp only [vecs, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    obtain ⟨x, hx, hxr⟩ := h2 r (by simpa using hr)
    exact ⟨x, hx, hxr.poly_eq hT⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨r, hr, hxr⟩ := h1 x hx
    exact ⟨_, ⟨r, by simpa using hr, rfl⟩, hxr.poly_eq hT⟩

theorem image_rowSet {rows : Array (SparseRow × UInt64 × Nat)} {out : Array BasisElement}
    (h : List.Forall₂ (Decodes context T columns true) rows.toList out.toList) :
    rowPoly context T columns '' rowSet context.field rows = {y | y ∈ denotes context T out} := by
  obtain ⟨h1, h2⟩ := forall₂_mem h
  ext y
  simp only [rowSet, denotes, Set.mem_image, Set.mem_ofPred_eq, List.mem_map, Array.mem_toList_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨b, hb, hd⟩ := h1 x (by simpa using hx)
    exact ⟨b, by simpa using hb, by rw [hd.2.2.2.2]; simp⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨x, hx, hd⟩ := h2 b (by simpa using hb)
    exact ⟨_, ⟨x, by simpa using hx, rfl⟩, by rw [hd.2.2.2.2]; simp⟩

/-- The leading monomial of a row's decoded polynomial is its leading column's. -/
theorem decodes_degree (hcol : Ordered context T columns) {monic : Bool}
    {x : SparseRow × UInt64 × Nat} {b : BasisElement} (hpos : 0 < x.1.size)
    (hd : Decodes context T columns monic x b) :
    (order context).degree (denotePoly context T b.polynomial) =
      mono T context.variables columns[lead x.1]! := by
  rw [hd.2.1.degree hcol.arity (by rw [hd.2.2.1]; exact hpos), hd.2.2.2.1 0 hpos]; rfl

theorem decodes_coeff (hcol : Ordered context T columns) {monic : Bool}
    {x : SparseRow × UInt64 × Nat} {b : BasisElement} (hd : Decodes context T columns monic x b)
    {c : Nat} (hc : c < columns.size) :
    (denotePoly context T b.polynomial).coeff (mono T context.variables columns[c]!) =
      (if monic then 1 else ((x.2.1.toNat : ℕ) : K context.field)⁻¹) * rowVec context.field x.1 c := by
  rw [hd.2.2.2.2, MvPolynomial.coeff_smul, coeff_poly hcol _ hc, smul_eq_mul]

theorem decodes_columns {monic : Bool} {x : SparseRow × UInt64 × Nat} {b : BasisElement}
    (hv : RowValid context.field columns.size x.1) (hd : Decodes context T columns monic x b) :
    ∀ i < b.polynomial.size, b.polynomial.monomial i ∈ columns := by
  intro i hi
  rw [hd.2.2.1] at hi
  rw [hd.2.2.2.1 i hi]; exact mem_columns (hv.column_lt i hi)

/-- The leading monomial of a reducer is its row's leading column's. -/
theorem rowOf_degree (hcol : Ordered context T columns) {p : Hex.Groebner.Polynomial} {r : SparseRow}
    (hp : Canonical context T p) (hpos : 0 < p.size) (h : RowOf columns p r) :
    (order context).degree (denotePoly context T p) = mono T context.variables columns[lead r]! := by
  rw [hp.degree hcol.arity hpos, ← h.get hpos]; rfl

theorem decodes_ne_zero (hcol : Ordered context T columns) {monic : Bool}
    {x : SparseRow × UInt64 × Nat} {b : BasisElement} (hpos : 0 < x.1.size)
    (hd : Decodes context T columns monic x b) : denotePoly context T b.polynomial ≠ 0 := fun h0 => by
  have := (hd.2.1.size_eq_zero hcol.arity).mpr h0
  rw [hd.2.2.1] at this; omega

end

theorem forall₂_getElem {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {i : Nat} (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    R l₁[i] l₂[i] := by
  induction h generalizing i with
  | nil => simp at h₁
  | cons hab _ ih =>
    cases i with
    | zero => exact hab
    | succ i => exact ih (by simp at h₁; omega) (by simp at h₂; omega)

theorem reducer_image {context : Context} {T : MonomialTable} {M : SymbolicMatrix}
    (hT : T.arity = context.variables) {reducers : Array SparseRow}
    (hrr : List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) M.reducers.toList reducers.toList) :
    {y | y ∈ reducerPolys context T M} = rowPoly context T M.columns '' vecs context.field reducers := by
  rw [image_vecs hT (fun x : SymbolicReducer => x.polynomial) hrr]
  ext y; simp [reducerPolys, eq_comm]

/-- The reducers of a valid matrix are an echelon list. -/
theorem Valid.echelon {context : Context} {T : MonomialTable} {M : SymbolicMatrix}
    (hM : Valid context T M) : Reference.Echelon (order context) (reducerPolys context T M) := by
  have hT := hM.columns.arity
  refine ⟨fun e he => ?_, ?_⟩
  · simp only [reducerPolys, List.mem_map, Array.mem_toList_iff] at he
    obtain ⟨r, hr, rfl⟩ := he
    exact fun h0 => absurd ((hM.reducer r hr).1.size_eq_zero hT |>.mpr h0)
      (by have := (hM.reducer r hr).2; omega)
  · simp only [reducerPolys, List.pairwise_map]
    refine (List.pairwise_map.mp hM.distinct).imp_of_mem fun {a b} ha hb hab => ?_
    have ha' := (hM.reducer a (by simpa using ha))
    have hb' := (hM.reducer b (by simpa using hb))
    rw [ha'.1.degree hT ha'.2, hb'.1.degree hT hb'.2]
    intro he
    apply hab
    have hinj := hM.columns.coherent.injective _ (ha'.1.ids 0 ha'.2) _ (hb'.1.ids 0 hb'.2)
    exact hinj (HexMvPolyTheory.monoEquiv.injective he)

/-- A target minus a combination of echelon rows, with no term at any row's
leading monomial, has every term at or below the target's leading monomial. -/
theorem support_le_of_sub {σ K : Type*} [Field K] (m : MonomialOrder σ)
    {R : List (MvPolynomial σ K)} (hR : Reference.Echelon m R) {t v : MvPolynomial σ K}
    (hv : v ∈ HexGroebnerTheory.span R) (hred : ∀ r ∈ R, (t - v).coeff (m.degree r) = 0) :
    ∀ μ ∈ (t - v).support, m.toSyn μ ≤ m.toSyn (m.degree t) := by
  intro μ hμ
  have hq0 : t - v ≠ 0 := fun h => by simp [h] at hμ
  refine (m.le_degree hμ).trans ?_
  by_contra hlt
  rw [not_le] at hlt
  have hlq : (t - v).coeff (m.degree (t - v)) ≠ 0 := by
    rw [← MonomialOrder.leadingCoeff, Ne, m.leadingCoeff_eq_zero_iff]; exact hq0
  have hqt : t.coeff (m.degree (t - v)) = 0 := m.coeff_eq_zero_of_lt hlt
  have hvq : v.coeff (m.degree (t - v)) ≠ 0 := by
    intro h; apply hlq; rw [MvPolynomial.coeff_sub, hqt, h, sub_zero]
  have hv0 : v ≠ 0 := fun h => hvq (by subst h; simp)
  have hdv : m.degree v = m.degree (t - v) := by
    apply m.toSyn.injective
    refine le_antisymm ?_ (m.le_degree (MvPolynomial.mem_support_iff.mpr hvq))
    by_contra hgt
    rw [not_le] at hgt
    have h1 : t.coeff (m.degree v) = 0 := m.coeff_eq_zero_of_lt (hlt.trans hgt)
    have h2 : (t - v).coeff (m.degree v) = 0 := m.coeff_eq_zero_of_lt hgt
    rw [MvPolynomial.coeff_sub, h1, zero_sub, neg_eq_zero] at h2
    exact (m.leadingCoeff_ne_zero_iff.mpr hv0) h2
  obtain ⟨e, he, hde⟩ := Reference.degree_mem m hR hv hv0
  have := hred e he
  rw [hde, hdv] at this
  exact hlq this

/-! F4 elimination. -/

section
variable {context : Context} {T : MonomialTable} {M : SymbolicMatrix}

/-- Shared part of the elimination paths: from the row-level outcome to
denotations, for monic output. -/
private theorem eliminated_of_outcome (hM : Valid context T M) {out : Array BasisElement}
    {reducers targets : Array SparseRow} {ordered : List BasisElement}
    {rows : Array (SparseRow × UInt64 × Nat)}
    (hrr : List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) M.reducers.toList reducers.toList)
    (hperm : ordered.Perm M.targets.toList)
    (htt : List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) ordered targets.toList)
    (hdec : List.Forall₂ (Decodes context T M.columns true) rows.toList out.toList)
    (hP : Pivots context.field M.columns.size reducers targets rows)
    (hback : (∀ x ∈ rows, ∀ y ∈ rows, lead x.1 ≠ lead y.1 → rowVec context.field x.1 (lead y.1) = 0) ∨
      ∃ x ∈ rows, SymbolicMatrix.unitPivot T M.columns x.1 = true) :
    Eliminated context T M out := by
  have hcol := hM.columns
  have hT := hcol.arity
  obtain ⟨hd1, hd2⟩ := forall₂_mem hdec
  obtain ⟨hr1, hr2⟩ := forall₂_mem hrr
  -- Each output decodes a valid monic row.
  have hout : ∀ g ∈ out, ∃ x ∈ rows, Decodes context T M.columns true x g ∧
      RowValid context.field M.columns.size x.1 ∧ 0 < x.1.size := fun g hg => by
    obtain ⟨x, hx, hd⟩ := hd2 g (by simpa using hg)
    have hx' : x ∈ rows := by simpa using hx
    exact ⟨x, hx', hd, hP.valid x hx', (hP.monic x hx').1⟩
  have hcoeff1 : ∀ x ∈ rows, rowVec context.field x.1 (lead x.1) = 1 := fun x hx => by
    rw [show lead x.1 = column x.1 0 from rfl,
      rowVec_apply_column _ _ _ (hP.valid x hx) 0 (hP.monic x hx).1, (hP.monic x hx).2]
    simp
  have hlead_lt : ∀ x ∈ rows, lead x.1 < M.columns.size := fun x hx =>
    (hP.valid x hx).column_lt 0 (hP.monic x hx).1
  -- Reducer leading monomials.
  have hred : ∀ r ∈ M.reducers, ∃ row ∈ reducers, RowOf M.columns r.polynomial row ∧
      0 < row.size ∧ (order context).degree (denotePoly context T r.polynomial) =
        mono T context.variables M.columns[lead row]! := fun r hr => by
    obtain ⟨row, hrow, hro⟩ := hr1 r (by simpa using hr)
    have ⟨hc, hpos⟩ := hM.reducer r hr
    exact ⟨row, by simpa using hrow, hro, by rw [hro.size]; exact hpos, rowOf_degree hcol hc hpos hro⟩
  have hreduced : ∀ g ∈ out, ∀ r ∈ M.reducers, (denotePoly context T g.polynomial).coeff
      ((order context).degree (denotePoly context T r.polynomial)) = 0 := by
    intro g hg r hr
    obtain ⟨x, hx, hd, -, -⟩ := hout g hg
    obtain ⟨row, hrow, hro, hpos, hdeg⟩ := hred r hr
    rw [hdeg, decodes_coeff hcol hd (c := lead row)
      ((hro.valid hcol (hM.reducer r hr).1).column_lt 0 hpos),
      hP.reduced x hx row hrow hpos]
    simp
  -- Sets of denotations as images of row sets.
  have hRset := reducer_image hT hrr
  have hTset : {y | y ∈ denotes context T M.targets} = rowPoly context T M.columns '' vecs context.field targets := by
    rw [image_vecs hT (fun x : BasisElement => x.polynomial) htt]
    ext y; simp only [denotes, Set.mem_ofPred_eq, List.mem_map, Array.mem_toList_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hperm.mem_iff.mpr (by simpa using hx), rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, by simpa using hperm.mem_iff.mp hx, rfl⟩
  have hNset := image_rowSet hdec
  have happ : ∀ L L' : List (Poly context), {y | y ∈ L ++ L'} = {y | y ∈ L} ∪ {y | y ∈ L'} := by
    intro L L'; ext y; simp
  have hspan : HexGroebnerTheory.span (reducerPolys context T M ++ denotes context T out) =
      HexGroebnerTheory.span (reducerPolys context T M ++ denotes context T M.targets) := by
    simp only [HexGroebnerTheory.span, happ, hRset, hTset, ← hNset, ← Set.image_union,
      Submodule.span_image, hP.span]
  refine ⟨fun g hg => ?_, fun g hg => ?_, fun g hg => ?_, fun g hg => ?_, ⟨?_, ?_⟩, hspan,
    fun g hg => hspan ▸ HexGroebnerTheory.mem_span_of_mem (List.mem_append_right _ hg), hreduced, ?_⟩
  · obtain ⟨x, -, hd, -⟩ := hout g hg; exact hd.2.1
  · obtain ⟨x, -, hd, -, hpos⟩ := hout g hg; rw [hd.2.2.1]; exact hpos
  · obtain ⟨x, -, hd, hv, -⟩ := hout g hg; exact decodes_columns hv hd
  · obtain ⟨x, hx, hd, -, hpos⟩ := hout g hg
    rw [MonomialOrder.leadingCoeff, decodes_degree hcol hpos hd,
      decodes_coeff hcol hd (hlead_lt x hx), hcoeff1 x hx]
    simp
  · intro e he
    rcases List.mem_append.mp he with he | he
    · simp only [reducerPolys, List.mem_map, Array.mem_toList_iff] at he
      obtain ⟨r, hr, rfl⟩ := he
      exact fun h0 => absurd ((hM.reducer r hr).1.size_eq_zero hT |>.mpr h0)
        (by have := (hM.reducer r hr).2; omega)
    · simp only [denotes, List.mem_map, Array.mem_toList_iff] at he
      obtain ⟨g, hg, rfl⟩ := he
      obtain ⟨x, -, hd, -, hpos⟩ := hout g hg
      exact decodes_ne_zero hcol hpos hd
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact hM.echelon.distinct
    · -- New rows: strictly increasing leading columns.
      simp only [denotes, List.pairwise_map]
      refine forall₂_pairwise hdec hP.sorted fun a ha b hb a' b' hda hdb hab => ?_
      have ha' : a ∈ rows := by simpa using ha
      have hb' : b ∈ rows := by simpa using hb
      rw [decodes_degree hcol (hP.monic a ha').1 hda, decodes_degree hcol (hP.monic b hb').1 hdb]
      intro he
      exact absurd (hcol.mono_inj (hlead_lt a ha') (hlead_lt b hb') he) (Nat.ne_of_lt hab)
    · intro a ha b hb heq
      simp only [reducerPolys, denotes, List.mem_map, Array.mem_toList_iff] at ha hb
      obtain ⟨r, hr, rfl⟩ := ha
      obtain ⟨g, hg, rfl⟩ := hb
      obtain ⟨x, hx, hd, -, hpos⟩ := hout g hg
      have h0 := hreduced g hg r hr
      rw [heq, MonomialOrder.coeff_degree_eq_zero_iff] at h0
      exact decodes_ne_zero hcol hpos hd h0
  · rcases hback with hfull | ⟨x, hx, hu⟩
    · left
      intro g hg g' hg' hne
      obtain ⟨x, hx, hd, -, hpos⟩ := hout g hg
      obtain ⟨y, hy, hd', -, hpos'⟩ := hout g' hg'
      rw [decodes_degree hcol hpos' hd', decodes_coeff hcol hd (hlead_lt y hy)]
      rw [decodes_degree hcol hpos hd, decodes_degree hcol hpos' hd'] at hne
      rw [hfull x hx y hy fun h => hne (by rw [h]), mul_zero]
    · right
      obtain ⟨g, hg, hd⟩ := hd1 x (by simpa using hx)
      refine ⟨g, by simpa using hg, ?_⟩
      have hpos := (hP.monic x hx).1
      rw [decodes_degree hcol hpos hd]
      have hl := hlead_lt x hx
      simp only [SymbolicMatrix.unitPivot, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hu
      rw [show (Packed.read .u32 x.1.columns 0).toNat = lead x.1 from rfl, Array.getElem?_eq_getElem hl,
        Option.getD_some, ← getElem!_pos M.columns _ hl,
        hcol.coherent.degree _ (hcol.ids _ hl)] at hu
      ext i
      simp only [mono, HexMvPolyTheory.monoEquiv_apply, Finsupp.coe_zero, Pi.zero_apply]
      exact (Finset.sum_eq_zero_iff.mp hu.2) i (Finset.mem_univ _)

/-- A successful `SymbolicMatrix.eliminate` on a valid matrix returns
canonical, nonzero, monic new rows in echelon form with the reducers, spanning
with them the space of the reducers and targets, reduced at every reducer's
leading monomial and, unless one is a unit, back-substituted; the monomial table
and support scratch are unchanged. -/
theorem eliminate_spec {limits : Limits} {s s' : Workspace} {out : Array BasisElement}
    (hM : Valid context s.table M) (h : (M.eliminate context limits).run s = (.ok out, s')) :
    Frame s s' ∧ Eliminated context s.table M out := by
  obtain ⟨hf, reducers, targets, ordered, rows, hrr, hperm, -, htt, hdec, -, hel⟩ :=
    solve_ok h hM.columns (fun r hr => ids_cover (hM.reducer_cover r hr))
      (fun t ht => ids_cover (hM.target_cover t ht))
  obtain ⟨hP, -, hb⟩ := hel rfl
  exact ⟨hf, eliminated_of_outcome hM hrr hperm htt hdec hP (hb rfl)⟩

/-- Standard representations from an elimination: if every reducer is a
multiple of a member of `G`, every member of the span of the reducers and
targets has a representation over `G` and the new rows strictly below any bound
above its leading monomial (`Reference.repBelow_of_mem` on the echelon list of
reducers and new rows). -/
theorem Eliminated.repBelow {out : Array BasisElement} (h : Eliminated context T M out)
    {G : List (Poly context)} (hR : ∀ r ∈ reducerPolys context T M, ∃ g ∈ G, ∃ c, r = c * g)
    {p : Poly context}
    (hp : p ∈ HexGroebnerTheory.span (reducerPolys context T M ++ denotes context T M.targets))
    {d : (order context).syn} (hd : p ≠ 0 → (order context).toSyn ((order context).degree p) < d) :
    RepBelow (order context) {x | x ∈ G ++ denotes context T out} d p := by
  have hp' := h.span ▸ hp
  have := Reference.repBelow_of_mem (order context) (G := G ++ denotes context T out) (N := [])
    (fun r hr => ?_) h.echelon rfl
    (fun e he hnot => absurd ⟨e, he, h.echelon.ne e he, rfl⟩ hnot) hp' hd
  · simpa using this
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨g, hg, c, rfl⟩ := hR r hr
      exact ⟨g, List.mem_append_left _ hg, c, rfl⟩
    · exact ⟨r, List.mem_append_right _ hr, 1, (one_mul r).symm⟩

/-- A successful `SymbolicMatrix.reduce` on a valid matrix returns, for each
target in order, the target minus a combination of reducers, canonical and with
no term at a reducer's leading monomial; the monomial table and support scratch
are unchanged. -/
theorem reduce_spec {limits : Limits} {s s' : Workspace} {out : Array BasisElement}
    (hM : Valid context s.table M) (h : (M.reduce context limits).run s = (.ok out, s')) :
    Frame s s' ∧ Reduced context s.table M out := by
  have hcol := hM.columns
  have hT := hcol.arity
  obtain ⟨hf, reducers, targets, ordered, rows, hrr, -, hind, htt, hdec, hrem, -⟩ :=
    solve_ok h hM.columns (fun r hr => ids_cover (hM.reducer_cover r hr))
      (fun t ht => ids_cover (hM.target_cover t ht))
  obtain ⟨rs, hR, rfl⟩ := hrem rfl
  have hord := hind rfl
  subst hord
  have hlr := hdec.length_eq
  have hlt := htt.length_eq
  simp only [Array.length_toList, Array.size_map] at hlr hlt
  have hsize : out.size = M.targets.size := by rw [← hlr, hR.size, ← hlt]
  -- Output `k` decodes remainder `k`, which is the remainder of target `k`.
  have hk : ∀ k (hk : k < out.size), ∃ (hr : k < rs.size) (ht : k < targets.size),
      Decodes context s.table M.columns false (rs[k].row, 1, rs[k].sugar) out[k] ∧
      RowValid context.field M.columns.size rs[k].row ∧
      RowOf M.columns (M.targets[k]'(hsize ▸ hk)).polynomial targets[k] := by
    intro k hk
    have hr : k < rs.size := by omega
    have ht : k < targets.size := by omega
    refine ⟨hr, ht, ?_, ?_, ?_⟩
    · have := forall₂_getElem hdec (i := k) (by simp; omega) (by simp; omega)
      simpa using this
    · have := hR.valid k hr; rwa [getElem!_pos rs k hr] at this
    · have := forall₂_getElem htt (i := k) (by simp; omega) (by simp; omega)
      simpa using this
  have hone : ∀ v : Poly context,
      (if false = true then 1 else (((1 : UInt64).toNat : ℕ) : K context.field)⁻¹) • v = v := by
    intro v; simp
  refine ⟨hf, hsize, fun g hg => ?_, fun g hg => ?_, fun k hk' => ?_, fun g hg r hr => ?_⟩
  · obtain ⟨k, hk', rfl⟩ := Array.mem_iff_getElem.mp hg
    obtain ⟨_, _, hd, _⟩ := hk k hk'
    exact hd.2.1
  · obtain ⟨k, hk', rfl⟩ := Array.mem_iff_getElem.mp hg
    obtain ⟨_, _, hd, hv, _⟩ := hk k hk'
    exact decodes_columns hv hd
  · obtain ⟨hr, ht, hd, -, hro⟩ := hk k hk'
    obtain ⟨v, hv, heq⟩ := hR.vec k hr
    rw [getElem!_pos rs k hr, getElem!_pos targets k ht] at heq
    refine ⟨rowPoly context s.table M.columns v, ?_, ?_⟩
    · rw [reducer_image hT hrr, Submodule.span_image]
      exact Submodule.mem_map_of_mem hv
    · rw [hd.2.2.2.2, hone, heq, map_sub, hro.poly_eq hT]
  · obtain ⟨k, hk', rfl⟩ := Array.mem_iff_getElem.mp hg
    obtain ⟨hr', _, hd, _⟩ := hk k hk'
    obtain ⟨row, hrow, hro⟩ := (forall₂_mem hrr).1 r (by simpa using hr)
    have hrow' : row ∈ reducers := by simpa using hrow
    have ⟨hc, hpos⟩ := hM.reducer r hr
    have hv := hro.valid hcol hc
    have hpos' : 0 < row.size := by rw [hro.size]; exact hpos
    rw [rowOf_degree hcol hc hpos hro, decodes_coeff hcol hd (c := lead row) (hv.column_lt 0 hpos')]
    have := hR.zero_at_reducer_lead k hr' row hrow' hv hpos'
    rw [getElem!_pos rs k hr'] at this
    simp [this]

/-- Every term of each independent remainder lies at or below the leading
monomial of its target. -/
theorem Reduced.bound {out : Array BasisElement} (h : Reduced context T M out)
    (hM : Valid context T M) : ∀ k (hk : k < out.size), ∀ μ ∈ (denotePoly context T out[k].polynomial).support,
      (order context).toSyn μ ≤ (order context).toSyn
        ((order context).degree (denotePoly context T (M.targets[k]'(h.size ▸ hk)).polynomial)) := by
  intro k hk μ hμ
  obtain ⟨v, hv, heq⟩ := h.sub k hk
  rw [heq] at hμ
  refine support_le_of_sub _ hM.echelon hv (fun e he => ?_) μ hμ
  rw [← heq]
  simp only [reducerPolys, List.mem_map, Array.mem_toList_iff] at he
  obtain ⟨r, hr, rfl⟩ := he
  exact h.reduced _ (Array.getElem_mem hk) r hr

end

/-! Remainders. -/

/-- What `Polynomial.remainderWith` needs of the symbolic preprocessing of `p`
over `basis`, which grows the arena `T` to `T'`: a valid matrix whose only
target is `p`, whose reducers lie in the ideal of the basis, which is closed
(every column divisible by a basis leading monomial is a reducer's leading
monomial). -/
structure RemainderInput (context : Context) (T T' : MonomialTable) (basis : Array BasisElement)
    (p : Hex.Groebner.Polynomial) (M : SymbolicMatrix) : Prop where
  extend : Extends T T'
  valid : Valid context T' M
  size : M.targets.size = 1
  target : ∀ t ∈ M.targets, t.polynomial = p
  ideal : ∀ r ∈ M.reducers,
    denotePoly context T' r.polynomial ∈ Ideal.span {x | x ∈ denotes context T' basis}
  closure : ∀ c < M.columns.size, ∀ g ∈ basis, 0 < g.polynomial.size →
    (order context).degree (denotePoly context T' g.polynomial) ≤
      mono T' context.variables M.columns[c]! →
    ∃ r ∈ M.reducers, (order context).degree (denotePoly context T' r.polynomial) =
      mono T' context.variables M.columns[c]!

/-- The `K`-span of the reducers lies in the ideal of the basis. -/
theorem span_le_ideal {T' : MonomialTable} {basis : Array BasisElement}
    (h : ∀ r ∈ M.reducers,
      denotePoly context T' r.polynomial ∈ Ideal.span {x | x ∈ denotes context T' basis})
    {v : Poly context} (hv : v ∈ Submodule.span (K context.field) {x | x ∈ reducerPolys context T' M}) :
    v ∈ Ideal.span {x | x ∈ denotes context T' basis} := by
  refine (Submodule.span_le (p := (Ideal.span {x | x ∈ denotes context T' basis}).restrictScalars
    (K context.field))).mpr ?_ hv
  intro x hx
  simp only [reducerPolys, Set.mem_ofPred_eq, List.mem_map, Array.mem_toList_iff] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  exact h r hr

/-- A successful `Polynomial.remainderWith` of a canonical polynomial `p`, whose
symbolic preprocessing is `RemainderInput`, returns a canonical `q` with `p - q` in
the ideal of the basis, no term divisible by the leading monomial of a nonzero
basis member, and every term at or below the leading monomial of `p`, over the
extended arena. -/
theorem remainderWith_spec {limits : Limits} {index : ReducerIndex} {basis : Array BasisElement}
    {p q : Hex.Groebner.Polynomial} {s s' : Workspace} (hp : Canonical context s.table p)
    (hprep : ∀ s₀ s₁ sugar M, Frame s s₀ →
      (SymbolicMatrix.prepareWith context limits index basis #[⟨p, sugar⟩]).run s₀ = (.ok M, s₁) →
      RemainderInput context s.table s₁.table basis p M)
    (h : (Hex.Groebner.Polynomial.remainderWith context limits index basis p).run s = (.ok q, s')) :
    Extends s.table s'.table ∧ Canonical context s'.table q ∧
      denotePoly context s'.table p - denotePoly context s'.table q ∈
        Ideal.span {x | x ∈ denotes context s'.table basis} ∧
      ∀ μ ∈ (denotePoly context s'.table q).support,
        (∀ g ∈ basis, 0 < g.polynomial.size →
          ¬ (order context).degree (denotePoly context s'.table g.polynomial) ≤ μ) ∧
        (order context).toSyn μ ≤
          (order context).toSyn ((order context).degree (denotePoly context s'.table p)) := by
  have H : Holds ((Hex.Groebner.Polynomial.remainderWith context limits index basis p).run s)
      (fun q s' => Extends s.table s'.table ∧ Canonical context s'.table q ∧
        denotePoly context s'.table p - denotePoly context s'.table q ∈
          Ideal.span {x | x ∈ denotes context s'.table basis} ∧
        ∀ μ ∈ (denotePoly context s'.table q).support,
          (∀ g ∈ basis, 0 < g.polynomial.size →
            ¬ (order context).degree (denotePoly context s'.table g.polynomial) ≤ μ) ∧
          (order context).toSyn μ ≤
            (order context).toSyn ((order context).degree (denotePoly context s'.table p)))
      (fun _ _ => True) := by
    unfold Hex.Groebner.Polynomial.remainderWith
    simp only [holds_bind, holds_ite, holds_get, holds_pure]
    split
    · rename_i h0
      have h0 : p.size = 0 := by simpa using h0
      refine ⟨Extends.refl _, hp, by simp, fun μ hμ => ?_⟩
      rw [denotePoly_of_size context s.table h0] at hμ
      simp at hμ
    refine holds_mono (holds_spend limits _ s) (fun _ s1 h1 => ?_) (fun _ _ _ => trivial)
    rcases hpw : (SymbolicMatrix.prepareWith context limits index basis _).run s1 with
      ⟨_ | M, s2⟩
    · trivial
    rw [holds_ok]
    have hP := hprep _ _ _ _ h1 hpw
    rcases hel : (SymbolicMatrix.eliminate context limits M false).run s2 with ⟨_ | out, s3⟩
    · trivial
    rw [holds_ok]
    have hM := hP.valid
    have hcol := hM.columns
    have hT := hcol.arity
    obtain ⟨hf, reducers, targets, ordered, rows, hrr, hperm, -, htt, hdec, -, hel'⟩ :=
      solve_ok hel hM.columns (fun r hr => ids_cover (hM.reducer_cover r hr))
        (fun t ht => ids_cover (hM.target_cover t ht))
    obtain ⟨hPv, hEx, -⟩ := hel' rfl
    obtain ⟨E, hE, hrowsE⟩ := hEx rfl
    subst hrowsE
    rw [hf.1]
    -- The single target row.
    have hlt := htt.length_eq
    have hlo := hperm.length_eq
    simp only [Array.length_toList] at hlt hlo
    have hts : targets.size = 1 := by rw [← hlt, hlo, hP.size]
    have hrow0 : RowOf M.columns p targets[0]! := by
      have := forall₂_getElem htt (i := 0) (by omega) (by simp; omega)
      rw [hP.target _ (by simpa using hperm.mem_iff.mp (List.getElem_mem (by omega)))] at this
      rw [getElem!_pos targets 0 (by omega)]; simpa using this
    have hpt : rowPoly context s2.table M.columns (rowVec context.field targets[0]!) =
        denotePoly context s2.table p := hrow0.poly_eq hT
    obtain ⟨hsz, hsingle⟩ := single_target hE hts
    have hlr := hdec.length_eq
    simp only [Array.length_toList] at hlr
    have hRset := reducer_image (context := context) (T := s2.table) hT hrr
    have hRspan : ∀ v ∈ Submodule.span (K context.field) (vecs context.field reducers),
        rowPoly context s2.table M.columns v ∈ Ideal.span {x | x ∈ denotes context s2.table basis} := by
      intro v hv
      refine span_le_ideal hP.ideal ?_
      rw [hRset, Submodule.span_image]
      exact Submodule.mem_map_of_mem hv
    refine ⟨hf.1 ▸ hP.extend, ?_⟩
    rcases Nat.lt_or_ge 0 out.size with hpos | hzero
    · -- One new row: the residual of the target.
      have h0 : (out[0]?.map BasisElement.polynomial).getD {} = out[0].polynomial := by
        simp [Array.getElem?_eq_getElem hpos]
      rw [h0]
      have hx0 : 0 < (targetRows E).size := by omega
      have hd := forall₂_getElem hdec (i := 0) (by simp; omega) (by simp; omega)
      simp only [Array.getElem_toList] at hd
      have hxmem := Array.getElem_mem hx0
      obtain ⟨v, hv, heq⟩ := hsingle _ hxmem
      obtain ⟨hm0, hm1⟩ := hPv.multiplier _ hxmem
      have hm : (((targetRows E)[0].2.1.toNat : ℕ) : K context.field) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdv; exact absurd (Nat.le_of_dvd hm0 hdv) (by omega)
      have hq : denotePoly context s2.table out[0].polynomial =
          denotePoly context s2.table p - rowPoly context s2.table M.columns v := by
        rw [hd.2.2.2.2, heq, map_smul, map_sub, hpt]
        simp only [Bool.false_eq_true, ite_false, smul_smul, inv_mul_cancel₀ hm, one_smul]
      refine ⟨hd.2.1, by rw [hq, sub_sub_cancel]; exact hRspan v hv, fun μ hμ => ?_⟩
      have hμ' : μ ∈ (rowPoly context s2.table M.columns (rowVec context.field (targetRows E)[0].1)).support := by
        rw [hd.2.2.2.2] at hμ
        exact MvPolynomial.support_smul hμ
      obtain ⟨c, hc, rfl, hne⟩ := mem_support_poly hμ'
      refine ⟨fun g hg hgpos hdiv => ?_, ?_⟩
      swap
      · rw [hq] at hμ
        refine support_le_of_sub (order context) hM.echelon (t := denotePoly context s2.table p)
          (v := rowPoly context s2.table M.columns v) ?_ (fun e he => ?_) _ hμ
        · rw [HexGroebnerTheory.span, hRset, Submodule.span_image]
          exact Submodule.mem_map_of_mem hv
        · rw [← hq]
          simp only [reducerPolys, List.mem_map, Array.mem_toList_iff] at he
          obtain ⟨r, hr, rfl⟩ := he
          obtain ⟨row, hrow, hro⟩ := (forall₂_mem hrr).1 r (by simpa using hr)
          have ⟨hrc, hrpos⟩ := hM.reducer r hr
          have hpos' : 0 < row.size := by rw [hro.size]; exact hrpos
          rw [rowOf_degree hcol hrc hrpos hro, decodes_coeff hcol hd (c := lead row)
            ((hro.valid hcol hrc).column_lt 0 hpos'), hPv.reduced _ hxmem row (by simpa using hrow) hpos',
            mul_zero]
      obtain ⟨r, hr, hrdeg⟩ := hP.closure c hc g hg hgpos hdiv
      obtain ⟨row, hrow, hro⟩ := (forall₂_mem hrr).1 r (by simpa using hr)
      have ⟨hrc, hrpos⟩ := hM.reducer r hr
      have hpos' : 0 < row.size := by rw [hro.size]; exact hrpos
      have hl := (hro.valid hcol hrc).column_lt 0 hpos'
      rw [rowOf_degree hcol hrc hrpos hro] at hrdeg
      have hlc : lead row = c := hcol.mono_inj hl hc hrdeg
      exact hne (hlc ▸ hPv.reduced _ hxmem row (by simpa using hrow) hpos')
    · -- No new row: the target lies in the reducer span.
      have h0 : (out[0]?.map BasisElement.polynomial).getD {} = {} := by
        simp [Array.getElem?_eq_none (by omega : out.size ≤ 0)]
      rw [h0, denotePoly_empty, sub_zero]
      have hempty : rowSet context.field (targetRows E) = ∅ := by
        ext v; simp only [rowSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨x, hx, -⟩
        obtain ⟨i, hi, -⟩ := Array.mem_iff_getElem.mp hx
        omega
      have hspan := hPv.span
      rw [hempty, Set.union_empty] at hspan
      have ht : rowVec context.field targets[0]! ∈
          Submodule.span (K context.field) (vecs context.field reducers) := by
        rw [hspan, getElem!_pos targets 0 (by omega)]
        exact Submodule.subset_span (Or.inr ⟨_, Array.getElem_mem _, rfl⟩)
      have he : ({} : Hex.Groebner.Polynomial).size = 0 := size_empty
      refine ⟨⟨by rw [he]; rfl, by rw [he]; rfl, fun i hi => by omega, fun i hi => by omega,
          fun i hi => by omega, fun i j _ hj => by omega⟩, ?_, fun μ hμ => by simp at hμ⟩
      rw [← hpt]; exact hRspan _ ht
  exact H.ok h

/--
info: 'HexGroebnerTheory.Refines.Solve.eliminate_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eliminate_spec

/--
info: 'HexGroebnerTheory.Refines.Solve.Eliminated.repBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Eliminated.repBelow

/--
info: 'HexGroebnerTheory.Refines.Solve.reduce_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms reduce_spec

/--
info: 'HexGroebnerTheory.Refines.Solve.Reduced.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reduced.bound

/--
info: 'HexGroebnerTheory.Refines.Solve.remainderWith_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms remainderWith_spec

end HexGroebnerTheory.Refines.Solve
