/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Signature.Inv
public import HexGroebnerTheory.Refines.Signature.Reducers
public import HexGroebnerTheory.Refines.Solve
public import HexGroebnerTheory.Refines.Signature.Prepare.Mark
public import HexGroebnerTheory.Refines.Signature.Prepare.Rewrite
public import HexGroebnerTheory.Refines.Preprocess.Reducer
public import HexGroebnerTheory.Refines.Support
import all HexGroebnerTheory.Refines.Signature.Prepare.Steps
import all HexGroebner.Signature.Basic
import all HexGroebner.Runtime
import all HexGroebner.Signature.Symbolic

@[expose] public section

/-! Rewriting and signature symbolic preprocessing (`PLAN-refines-signature.md`
§2.4, D2).

`Signature.prepare` builds the rows of a round. `prepare_spec` describes a
successful run (`Prepared`):

* every row is a monomial multiple `X^q·B[k]` of a labelled element, with the
  label `q·sig(k)` (`RowSpec`); the rows are sorted by label, a row not marked
  `duplicate` has a label larger than every earlier row's, and no selected row
  is a duplicate;
* the columns are ordered and cover every row;
* for every selected signature `A`, its rewriter `g` is an element of maximal
  rank among those whose signature divides `A`, and either the 1-singular rule
  consumed `A` (no element of smaller rank than `g` has a leading monomial
  dividing that of `(A / sig g)·g`), or a selected row of label `A` is the
  multiple of `g`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Signature HexGroebnerTheory.Signature Solve
open HexGroebnerTheory.Refines.Queue
open scoped Solve

variable (context : Context)

/-- Row `row` is the multiple `X^q·B[source]`, `q` its multiplier, with label
`S = q·sig(source)`, which its stored signature represents. -/
structure RowSpec (T : MonomialTable) {r : ℕ} (f : Fin r → Poly context)
    (lab : ℕ → Label (order context) f) (state : State) (row : Row) (S : Term (order context) f) :
    Prop where
  source : row.source < state.basis.size
  multiplier : row.multiplier < T.count
  schreyer : row.sig.schreyer < T.count
  sig : Represents T row.sig S
  label : S = Term.shift (mono T context.variables row.multiplier) (lab row.source).sig
  canonical : Canonical context T row.polynomial
  nonzero : 0 < row.polynomial.size
  poly : denotePoly context T row.polynomial =
    MvPolynomial.monomial (mono T context.variables row.multiplier) 1 * (lab row.source).poly

/-- A successful `prepare` from `s` to `s'` on the labelled state `state` and
the selected signatures `selected`, returning the round `R`. -/
structure Prepared (s s' : Workspace) {r : ℕ} (f : Fin r → Poly context)
    (lab : ℕ → Label (order context) f) (state : State) (selected : Array Sig) (R : Round) :
    Prop where
  table : TableValid s'.table context.variables
  extend : Extends s.table s'.table
  support : Support.SupportValid s'.support
  cache : Cache.Valid s'.table context.variables R.cache
  columns : Solve.Ordered context s'.table R.columns
  cover : ∀ row ∈ R.rows, ∀ i < row.polynomial.size, row.polynomial.monomial i ∈ R.columns
  labels : ∃ S : ℕ → Term (order context) f,
    (∀ k < R.rows.size, RowSpec context s'.table f lab state R.rows[k]! (S k)) ∧
    (∀ j k, j < k → k < R.rows.size → S j ≤ S k) ∧
    (∀ k < R.rows.size, R.rows[k]!.duplicate = false → ∀ j < k, S j < S k) ∧
    (∀ k < R.rows.size, R.rows[k]!.selected = true → R.rows[k]!.duplicate = false) ∧
    ∀ a ∈ selected, ∀ A : Term (order context) f, Represents s.table a A →
      ∃ g < state.basis.size, (lab g).sig ∣ A ∧
        (∀ x < state.basis.size, (lab x).sig ∣ A → state.rank[x]! ≤ state.rank[g]!) ∧
        ((∀ d < state.basis.size, (order context).degree (lab d).poly ≤
            A.mono - (lab g).sig.mono + (order context).degree (lab g).poly →
            state.rank[g]! ≤ state.rank[d]!) ∨
          ∃ k < R.rows.size, R.rows[k]!.selected = true ∧ S k = A ∧ R.rows[k]!.source = g)

variable {context}

section Lemmas

variable {r : ℕ} {f : Fin r → Poly context} {lab : ℕ → Label (order context) f} {state : State}
  {T T' : MonomialTable}

theorem RowSpec.extend (hT : T.arity = context.variables) (hx : Extends T T') {row : Row}
    {S : Term (order context) f} (h : RowSpec context T f lab state row S) :
    RowSpec context T' f lab state row S where
  source := h.source
  multiplier := Nat.lt_of_lt_of_le h.multiplier hx.count
  schreyer := Nat.lt_of_lt_of_le h.schreyer hx.count
  sig := represents_extend hT hx h.schreyer h.sig
  label := by rw [Normalize.mono_extend context hT hx h.multiplier]; exact h.label
  canonical := h.canonical.extend hT hx
  nonzero := h.nonzero
  poly := by
    rw [denotePoly_extend context hT hx h.canonical.ids,
      Normalize.mono_extend context hT hx h.multiplier]
    exact h.poly

/-- The `duplicate` flag does not enter the row description. -/
theorem RowSpec.flag {row : Row} {S : Term (order context) f} (b : Bool)
    (h : RowSpec context T f lab state row S) : RowSpec context T f lab state (Mark.flag row b) S :=
  ⟨h.source, h.multiplier, h.schreyer, h.sig, h.label, h.canonical, h.nonzero, h.poly⟩

/-- A stored signature represents at most one module term. -/
theorem represents_unique {a : Sig} {A B : Term (order context) f} (hA : Represents T a A)
    (hB : Represents T a B) : A = B := by
  have hi : A.index = B.index := Fin.ext (hA.1.trans hB.1.symm)
  have hs : A.schreyer = B.schreyer := hA.2.trans hB.2.symm
  unfold Term.schreyer at hs
  rw [hi] at hs
  exact Term.ext hi (add_right_cancel hs)

/-- Over a coherent arena, stored signatures of the same module term are equal. -/
theorem represents_inj (hT : Coherent T context.variables) {a b : Sig}
    {A : Term (order context) f} (ha : a.schreyer < T.count) (hb : b.schreyer < T.count)
    (hA : Represents T a A) (hB : Represents T b A) : a = b := by
  have hi : a.index = b.index := hA.1.symm.trans hB.1
  have hm : mono T context.variables a.schreyer = mono T context.variables b.schreyer :=
    hA.2.symm.trans hB.2
  have hs : a.schreyer = b.schreyer :=
    hT.injective _ ha _ hb (HexMvPolyTheory.monoEquiv.injective hm)
  cases a; cases b
  simp_all

/-- Interned signatures are equal exactly when the module terms they
represent are, so comparing identifiers decides equality of terms. -/
theorem test_eq (hT : Coherent T context.variables) {a b : Sig}
    {A B : Term (order context) f} (ha : a.schreyer < T.count) (hb : b.schreyer < T.count)
    (hA : Represents T a A) (hB : Represents T b B) :
    (a.index == b.index && a.schreyer == b.schreyer) = (compare A B == .eq) := by
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true, beq_iff_eq, compare_eq_iff_eq]
  constructor
  · rintro ⟨hi, hs⟩
    obtain ⟨ai, as⟩ := a
    obtain ⟨bi, bs⟩ := b
    dsimp only at hi hs
    subst hi hs
    exact represents_unique hA hB
  · rintro rfl
    obtain rfl := represents_inj hT ha hb hA hB
    exact ⟨rfl, rfl⟩

end Lemmas

/-- The rewrite clause of `Prepared` for the selected signature `a` and the
module term `A` it represents, with the selected rows `rows`. -/
def Rewritten {r : ℕ} (f : Fin r → Poly context) (lab : ℕ → Label (order context) f)
    (state : State) (rows : List Row) (a : Sig) (A : Term (order context) f) : Prop :=
  ∃ g < state.basis.size, (lab g).sig ∣ A ∧
    (∀ x < state.basis.size, (lab x).sig ∣ A → state.rank[x]! ≤ state.rank[g]!) ∧
    ((∀ d < state.basis.size, (order context).degree (lab d).poly ≤
        A.mono - (lab g).sig.mono + (order context).degree (lab g).poly →
        state.rank[g]! ≤ state.rank[d]!) ∨
      ∃ row ∈ rows, row.sig = a ∧ row.source = g)

/-- The selected loop of `prepare` after the selected signatures `pref`, from
the workspace `s`: a valid extension of the arena with the support scratch of
`s`, a valid cache, selected rows with distinct signatures from `pref`, each a
multiple with its label, and the rewrite clause for every signature of `pref`. -/
structure Picked (s : Workspace) {r : ℕ} (f : Fin r → Poly context)
    (lab : ℕ → Label (order context) f) (state : State) (pref : List Sig) (cache : ReducerCache)
    (rows : Array Row) (w : Workspace) : Prop where
  table : TableValid w.table context.variables
  extend : Extends s.table w.table
  support : w.support = s.support
  cache : Cache.Valid w.table context.variables cache
  index : ∀ a ∈ pref, a.index < r
  sigs : (rows.toList.map (·.sig)).Sublist pref
  spec : ∀ row ∈ rows, row.selected = true ∧ row.duplicate = false ∧
    ∃ S, RowSpec context w.table f lab state row S
  rewritten : ∀ a ∈ pref, ∀ A, Represents s.table a A → Rewritten f lab state rows.toList a A

section Steps

variable {r : ℕ} {f : Fin r → Poly context} {lab : ℕ → Label (order context) f} {state : State}

theorem Rewritten.mono {rows rows' : List Row} {a : Sig} {A : Term (order context) f}
    (h : Rewritten f lab state rows a A) (hr : ∀ x ∈ rows, x ∈ rows') :
    Rewritten f lab state rows' a A := by
  obtain ⟨g, hg, h1, h2, h3⟩ := h
  refine ⟨g, hg, h1, h2, h3.imp id fun ⟨row, hrow, h4⟩ => ⟨row, hr row hrow, h4⟩⟩

theorem Picked.frame {s : Workspace} {pref : List Sig} {cache : ReducerCache} {rows : Array Row}
    {w w' : Workspace} (h : Picked s f lab state pref cache rows w) (ht : w'.table = w.table)
    (hs : w'.support = w.support) : Picked s f lab state pref cache rows w' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨ht ▸ h1, ht ▸ h2, hs.trans h3, ht ▸ h4, h5, h6, ht ▸ h7, h8⟩

/-- `Picked` on a valid extension of the arena. -/
theorem Picked.grow {s : Workspace} {pref : List Sig} {cache : ReducerCache} {rows : Array Row}
    {w w' : Workspace} (h : Picked s f lab state pref cache rows w)
    (ht : TableValid w'.table context.variables) (hx : Extends w.table w'.table)
    (hs : w'.support = w.support) : Picked s f lab state pref cache rows w' :=
  ⟨ht, h.extend.trans hx, hs.trans h.support, h.cache.extend h.table.arity hx, h.index, h.sigs,
    fun row hr => by
      obtain ⟨h1, h2, S, h3⟩ := h.spec row hr
      exact ⟨h1, h2, S, h3.extend h.table.arity hx⟩, h.rewritten⟩

/-- One selected signature `a`: its rewriter `k`, the quotient `q`, the leading
monomial `lead` of `q·B[k]` and the first reducer `d` dividing it. The
1-singular rule either consumes `a`, or the selected row `q·B[k]` is pushed. -/
private theorem pick_step {limits : Limits} {s s₁ : Workspace} {R0 : Reducers}
    (hb : (Reducers.build context limits state).run.run s = (.ok R0, s₁))
    (hT : TableValid s.table context.variables) (hv : Valid context s.table f lab state)
    {pref : List Sig} {a : Sig} {cache : ReducerCache} {rows : Array Row}
    {w w1 w2 w3 w4 : Workspace} {k q lead : ℕ} {d : ℕ}
    (hI : Picked s f lab state pref cache rows w) (ha : a.schreyer < s.table.count)
    (hk : (rewriter context limits state a).run.run w = (.ok k, w1))
    (hq : (Computation.combine limits .quotient a.schreyer (state.labels.schreyerAt k)).run.run w1 =
      (.ok q, w2))
    (hl : (Computation.combine limits .product q (state.leadingAt k)).run.run w2 = (.ok lead, w3))
    (hf : (Reducers.find context limits R0 lead).run.run w3 = (.ok (some d), w4)) :
    (state.rank[d]! ≥ state.rank[k]! → ∀ w5 : Workspace, w5.table = w4.table →
      w5.support = w4.support → Picked s f lab state (pref ++ [a]) cache rows w5) ∧
    (¬ state.rank[d]! ≥ state.rank[k]! → ∀ (p : Hex.Groebner.Polynomial) (cache' : ReducerCache)
      (w5 : Workspace), (multiple context limits state cache k q).run.run w4 = (.ok (p, cache'), w5) →
      Picked s f lab state (pref ++ [a]) cache'
        (rows.push ⟨a, p, true, k, q, false⟩) w5) := by
  have hA := hT.arity
  -- the rewriter
  obtain ⟨hw1, m, hm, hkm, hdk, hmax⟩ := rewriter_spec hk
  have ht1 : w1.table = w.table := hw1.table
  have hidx : a.index < state.members.size := by
    rcases h : state.members[a.index]? with _ | _
    · simp [h] at hm
    · exact (Array.getElem?_eq_some_iff.1 h).1
  have hm' : m = state.members[a.index]! := by
    rw [getElem!_def, hm]
  have hmem : ∀ x, x ∈ m ↔ x < state.basis.size ∧ state.labels.indexAt x = a.index := by
    intro x; rw [hm']; exact hv.aligned.members a.index hidx x
  have hkn : k < state.basis.size := ((hmem k).1 hkm).1
  have hkidx : state.labels.indexAt k = a.index := ((hmem k).1 hkm).2
  have hvw := hv.extend hT hI.table hI.extend
  have haw : a.schreyer < w.table.count := Nat.lt_of_lt_of_le ha hI.extend.count
  have hsig : ∀ x < state.basis.size,
      (lab x).sig.schreyer = mono s.table context.variables (state.labels.schreyerAt x) :=
    fun x hx => (hv.sig x hx).2.2
  have hsidx : ∀ x < state.basis.size, (lab x).sig.index.val = state.labels.indexAt x :=
    fun x hx => (hv.sig x hx).2.1
  have hdiv : ∀ x < state.basis.size, (w.table.divides (state.labels.schreyerAt x) a.schreyer = true ↔
      (lab x).sig.schreyer ≤ mono s.table context.variables a.schreyer) := by
    intro x hx
    rw [divides_iff hI.table.coherent (hvw.sig x hx).1 haw,
      Normalize.mono_extend context hA hI.extend (hv.sig x hx).1,
      Normalize.mono_extend context hA hI.extend ha, hsig x hx]
  -- the quotient
  obtain ⟨hv2, hx2, hs2, -, -, hq2, hqv, hqa⟩ := combine_ok (ht1 ▸ hI.table) hq
  have hx2' : Extends w.table w2.table := ht1 ▸ hx2
  have hqm := Preprocess.mono_quotient hqv hqa
  rw [ht1, Normalize.mono_extend context hA hI.extend ha,
    Normalize.mono_extend context hA hI.extend (hv.sig k hkn).1, ← hsig k hkn] at hqm
  -- the leading monomial of `q·B[k]`
  obtain ⟨hv3, hx3, hs3, -, -, hl3, hlv, -⟩ := combine_ok hv2 hl
  have hx13 : Extends w.table w3.table := hx2'.trans hx3
  have hlm : mono w3.table context.variables lead =
      mono w2.table context.variables q + mono w2.table context.variables (state.leadingAt k) := by
    apply Finsupp.ext; intro i
    simp only [mono, hlv, Finsupp.add_apply, HexMvPolyTheory.monoEquiv_apply]
    exact Table.getElem_combineVec _ _ _ _ i.isLt
  have hvw2 := hv.extend hT hv2 (hI.extend.trans hx2')
  rw [(hvw2.coherent_lead hv2.coherent hkn).2] at hlm
  have hvw3 := hv.extend hT hv3 (hI.extend.trans hx13)
  -- the first reducer dividing it
  obtain ⟨hw4, hL⟩ := Lookup.find_least hb hv3.arity hT.exponents (hI.extend.trans hx13)
    (by have := hv3.count; omega) hf
  obtain ⟨-, -, hdmin⟩ := hL
  -- the rewrite clause of `a`
  have hrw : ∀ rows' : List Row, (state.rank[d]! ≥ state.rank[k]! ∨
      ∃ row ∈ rows', row.sig = a ∧ row.source = k) →
      ∀ A, Represents s.table a A → Rewritten f lab state rows' a A := by
    intro rows' hcase A hA'
    have hAi : A.index.val = a.index := hA'.1
    have hAs : A.schreyer = mono s.table context.variables a.schreyer := hA'.2
    have hki : (lab k).sig.index = A.index := Fin.ext ((hsidx k hkn).trans (hkidx.trans hAi.symm))
    have hqA : A.mono - (lab k).sig.mono = mono w2.table context.variables q := by
      have h1 := hqm
      rw [← hAs] at h1
      unfold Term.schreyer at h1
      rw [hki, ← add_assoc] at h1
      rw [← add_right_cancel h1, add_tsub_cancel_right]
    refine ⟨k, hkn, Term.dvd_iff_schreyer.2 ⟨hki, ?_⟩, fun x hx hxA => ?_, ?_⟩
    · rw [hAs]; exact (hdiv k hkn).1 hdk
    · obtain ⟨hxi, hxs⟩ := Term.dvd_iff_schreyer.1 hxA
      refine hmax x ((hmem x).2 ⟨hx, ?_⟩) ((hdiv x hx).2 (hAs ▸ hxs))
      rw [← hsidx x hx, hxi, hAi]
    · rcases hcase with hsing | hrow
      · refine .inl fun e he hle => le_trans hsing (hdmin e he ?_)
        rw [(hvw3.coherent_lead hv3.coherent he).2, hlm]
        rwa [hqA] at hle
      · exact .inr hrow
  have hidx' : ∀ a' ∈ pref ++ [a], a'.index < r := by
    intro a' ha'
    rcases List.mem_append.1 ha' with ha' | ha'
    · exact hI.index a' ha'
    · simp only [List.mem_singleton] at ha'; subst ha'; rw [← hv.members]; exact hidx
  have hI3 : Picked s f lab state pref cache rows w3 :=
    hI.grow hv3 hx13 (hs3.trans (hs2.trans hw1.support))
  constructor
  · intro hge w5 ht5 hs5
    have hI5 := hI3.frame (ht5.trans hw4.table) (hs5.trans hw4.support)
    refine ⟨hI5.table, hI5.extend, hI5.support, hI5.cache, hidx',
      hI5.sigs.trans (List.sublist_append_left _ _), hI5.spec, fun a' ha' A hA' => ?_⟩
    rcases List.mem_append.1 ha' with ha' | ha'
    · exact hI5.rewritten a' ha' A hA'
    · simp only [List.mem_singleton] at ha'; subst ha'; exact hrw _ (.inl hge) A hA'
  · intro hlt p cache' w5 hmul
    have hI4 := hI3.frame hw4.table hw4.support
    have hvw4 := hv.extend hT hI4.table hI4.extend
    obtain ⟨hv5, hx5, hs5, hc5, hcan, hsz, hden⟩ := multiple_spec hI4.table hI4.cache
      (hvw4.canonical k hkn).1 (by rw [hw4.table]; exact Nat.lt_of_lt_of_le hq2 hx3.count) hmul
    have hI5 := hI4.grow hv5 hx5 hs5
    have hq5 : q < w5.table.count := Nat.lt_of_lt_of_le hq2 (hx3.trans (hw4.table ▸ hx5)).count
    have hmq : mono w5.table context.variables q = mono w2.table context.variables q :=
      Normalize.mono_extend context hv2.arity (hx3.trans (hw4.table ▸ hx5)) hq2
    have hspec : RowSpec context w5.table f lab state ⟨a, p, true, k, q, false⟩
        (Term.shift (mono w5.table context.variables q) (lab k).sig) := by
      refine ⟨hkn, hq5, Nat.lt_of_lt_of_le ha hI5.extend.count, ⟨?_, ?_⟩, rfl, hcan,
        by rw [hsz]; exact (hv.canonical k hkn).2, ?_⟩
      · rw [Term.shift_index, hsidx k hkn, hkidx]
      · rw [Term.schreyer_shift, hmq, hqm, Normalize.mono_extend context hA hI5.extend ha]
      · rw [hden, hvw4.poly k hkn]
        dsimp only
        rw [Normalize.mono_extend context hI4.table.arity hx5 (by rw [hw4.table]; exact Nat.lt_of_lt_of_le hq2 hx3.count)]
    refine ⟨hI5.table, hI5.extend, hI5.support, hc5, hidx', ?_, fun row hr => ?_,
      fun a' ha' A hA' => ?_⟩
    · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
      exact hI5.sigs.append (List.Sublist.refl _)
    · rcases Array.mem_push.1 hr with hr | rfl
      · exact hI5.spec row hr
      · exact ⟨rfl, rfl, _, hspec⟩
    · have hsub : ∀ x ∈ rows.toList, x ∈ (rows.push ⟨a, p, true, k, q, false⟩).toList :=
        fun x hx => by simp [Array.mem_toList_iff.1 hx]
      rcases List.mem_append.1 ha' with ha' | ha'
      · exact (hI5.rewritten a' ha' A hA').mono hsub
      · simp only [List.mem_singleton] at ha'; rw [ha'] at hA' ⊢
        exact hrw _ (.inr ⟨⟨a, p, true, k, q, false⟩, by simp, rfl, rfl⟩) A hA'

/-- The closure loop of `prepare` from the selected rows `rows1`, from the
workspace `s`: a valid extension of the arena, valid support scratch queueing
only arena identifiers, a valid cache, the rows extending `rows1` by reducer
rows, each row a multiple with its label and every support monomial queued. -/
structure Queued (s : Workspace) (f : Fin r → Poly context) (lab : ℕ → Label (order context) f)
    (state : State) (rows1 : Array Row) (cache : ReducerCache) (rows : Array Row)
    (w : Workspace) : Prop where
  table : TableValid w.table context.variables
  extend : Extends s.table w.table
  support : Support.SupportValid w.support
  lt : ∀ id ∈ w.support.queue, id < w.table.count
  cache : Cache.Valid w.table context.variables cache
  base : rows1.toList <+: rows.toList
  spec : ∀ row ∈ rows, row.duplicate = false ∧ ∃ S, RowSpec context w.table f lab state row S
  extra : ∀ i, rows1.size ≤ i → i < rows.size → rows[i]!.selected = false
  cover : ∀ row ∈ rows, ∀ i < row.polynomial.size, row.polynomial.monomial i ∈ w.support.queue

theorem Queued.frame {s : Workspace} {rows1 : Array Row} {cache : ReducerCache} {rows : Array Row}
    {w w' : Workspace} (h : Queued s f lab state rows1 cache rows w) (ht : w'.table = w.table)
    (hs : w'.support = w.support) : Queued s f lab state rows1 cache rows w' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨ht ▸ h1, ht ▸ h2, hs ▸ h3, hs ▸ ht ▸ h4, ht ▸ h5, h6, ht ▸ h7, h8, hs ▸ h9⟩

/-- `Queued` on a valid extension of the arena with the same scratch. -/
theorem Queued.grow {s : Workspace} {rows1 : Array Row} {cache : ReducerCache} {rows : Array Row}
    {w w' : Workspace} (h : Queued s f lab state rows1 cache rows w)
    (ht : TableValid w'.table context.variables) (hx : Extends w.table w'.table)
    (hs : w'.support = w.support) : Queued s f lab state rows1 cache rows w' :=
  ⟨ht, h.extend.trans hx, hs ▸ h.support,
    fun id hid => Nat.lt_of_lt_of_le (h.lt id (hs ▸ hid)) hx.count,
    h.cache.extend h.table.arity hx, h.base,
    fun row hr => by
      obtain ⟨h1, S, h3⟩ := h.spec row hr
      exact ⟨h1, S, h3.extend h.table.arity hx⟩, h.extra,
    fun row hr i hi => hs ▸ h.cover row hr i hi⟩

theorem mem_ids (p : Hex.Groebner.Polynomial) {i : ℕ} (hi : i < p.size) :
    p.monomial i ∈ Support.ids p.support :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

/-- A kept reducer row `q·B[d]` of signature `⟨index d, sc⟩`, `sc = q·sig(d)`:
its multiple, charge and support queueing keep `Queued`. -/
theorem prefix_get {α : Type} [Inhabited α] {xs ys : Array α} (h : xs.toList <+: ys.toList)
    {i : ℕ} (hi : i < xs.size) : ys[i]! = xs[i]! := by
  have hi' : i < ys.size := Nat.lt_of_lt_of_le hi (by simpa using h.length_le)
  rw [getElem!_pos xs i hi, getElem!_pos ys i hi', ← Array.getElem_toList, ← Array.getElem_toList]
  exact (h.getElem (by simpa using hi)).symm

theorem mono_product_ext {Ta Tb : MonomialTable} (hA : Ta.arity = context.variables)
    (hx : Extends Ta Tb) {q l sc : ℕ} (hq : q < Ta.count) (hl : l < Ta.count)
    (hv : vec Tb context.variables sc =
      combineVec .product (vec Ta context.variables q) (vec Ta context.variables l)) :
    mono Tb context.variables sc = mono Tb context.variables q + mono Tb context.variables l := by
  rw [Normalize.mono_extend context hA hx hq, Normalize.mono_extend context hA hx hl]
  apply Finsupp.ext; intro i
  simp only [mono, hv, Finsupp.add_apply, HexMvPolyTheory.monoEquiv_apply]
  exact Table.getElem_combineVec _ _ _ _ i.isLt

private theorem keep_step {limits : Limits} {s : Workspace} (hT : TableValid s.table context.variables)
    (hv : Valid context s.table f lab state) {rows1 : Array Row} {cache cache' : ReducerCache}
    {rows : Array Row} {w w1 w2 w3 : Workspace} {d q sc : ℕ} {p : Hex.Groebner.Polynomial}
    (hI : Queued s f lab state rows1 cache rows w) (hd : d < state.basis.size)
    (hq : q < w.table.count) (hsc : sc < w.table.count)
    (hscm : mono w.table context.variables sc = mono w.table context.variables q +
      mono w.table context.variables (state.labels.schreyerAt d))
    (hmul : (multiple context limits state cache d q).run.run w = (.ok (p, cache'), w1))
    (hsp : (Computation.spend limits p.size).run.run w1 = (.ok (), w2))
    (hqs : (Computation.queueSupport limits p.support).run.run w2 = (.ok (), w3)) :
    Queued s f lab state rows1 cache'
      (rows.push ⟨⟨state.labels.indexAt d, sc⟩, p, false, d, q, false⟩) w3 := by
  have hA := hT.arity
  have hvw := hv.extend hT hI.table hI.extend
  obtain ⟨hv1, hx1, hs1, hc1, hcan, hsz, hden⟩ :=
    multiple_spec hI.table hI.cache (hvw.canonical d hd).1 hq hmul
  have hw2 := (Queue.spend_workOnly hsp).1
  obtain ⟨hsv3, hq3, hids3, ht3, -⟩ := Support.queueSupport_ok (hw2.support ▸ hs1 ▸ hI.support) hqs
  have ht13 : w3.table = w1.table := ht3.trans hw2.table
  have hx3 : Extends w.table w3.table := ht13 ▸ hx1
  have hv3 : TableValid w3.table context.variables := ht13 ▸ hv1
  have hsup : w2.support = w.support := hw2.support.trans hs1
  have hmem : ∀ id ∈ w.support.queue, id ∈ w3.support.queue := fun id hid => by
    rw [Array.mem_def, hq3, hsup, Support.mem_enqueue]; exact .inl (Array.mem_def.1 hid)
  have hmq : mono w3.table context.variables q = mono w.table context.variables q :=
    Normalize.mono_extend context hI.table.arity hx3 hq
  have hspec : RowSpec context w3.table f lab state ⟨⟨state.labels.indexAt d, sc⟩, p, false, d, q, false⟩
      (Term.shift (mono w3.table context.variables q) (lab d).sig) := by
    refine ⟨hd, Nat.lt_of_lt_of_le hq hx3.count, Nat.lt_of_lt_of_le hsc hx3.count, ⟨?_, ?_⟩, rfl,
      ht13 ▸ hcan, by rw [hsz]; exact (hv.canonical d hd).2, ?_⟩
    · rw [Term.shift_index]; exact (hv.sig d hd).2.1
    · rw [Term.schreyer_shift, hmq, (hv.sig d hd).2.2]
      dsimp only
      rw [Normalize.mono_extend context hI.table.arity hx3 hsc, hscm,
        Normalize.mono_extend context hA hI.extend (hv.sig d hd).1]
      rfl
    · rw [ht13, hden, hvw.poly d hd]
      dsimp only
      rw [← ht13, hmq]
  refine ⟨hv3, hI.extend.trans hx3, hsv3, fun id hid => ?_, ht13 ▸ hc1, ?_, fun row hr => ?_,
    fun i hi hi' => ?_, fun row hr i hi => ?_⟩
  · rw [Array.mem_def, hq3, hsup, Support.mem_enqueue] at hid
    rcases hid with hid | hid
    · exact Nat.lt_of_lt_of_le (hI.lt id (Array.mem_def.2 hid)) hx3.count
    · rw [ht3]; exact hids3 id hid
  · rw [Array.toList_push]; exact hI.base.trans (List.prefix_append _ _)
  · rcases Array.mem_push.1 hr with hr | rfl
    · obtain ⟨h1, S, h2⟩ := hI.spec row hr
      exact ⟨h1, S, h2.extend hI.table.arity hx3⟩
    · exact ⟨rfl, _, hspec⟩
  · rw [Array.size_push] at hi'
    rcases Nat.lt_or_ge i rows.size with hlt | hge
    · rw [Mark.getElem!_push_lt hlt]; exact hI.extra i hi hlt
    · obtain rfl : i = rows.size := by omega
      rw [Mark.getElem!_push_eq]
  · rcases Array.mem_push.1 hr with hr | rfl
    · exact hmem _ (hI.cover row hr i hi)
    · rw [Array.mem_def, hq3, Support.mem_enqueue]; exact .inr (mem_ids p hi)

end Steps

/-- **Signature symbolic preprocessing.** `prepare` is called on a nonempty
selection (`round` returns the empty round otherwise); a successful run on one
shows the generators are indexed by a nonempty `Fin r`, so labels exist. -/
theorem prepare_spec {r : ℕ} {f : Fin r → Poly context} {lab : ℕ → Label (order context) f}
    {limits : Limits} {state : State} {cache : ReducerCache} {selected : Array Sig} {R : Round}
    {s s' : Workspace}
    (hT : TableValid s.table context.variables) (hS : Support.SupportValid s.support)
    (hc : Cache.Valid s.table context.variables cache) (hv : Valid context s.table f lab state)
    (hsel : ∀ a ∈ selected, a.schreyer < s.table.count) (hnd : selected.toList.Nodup)
    (hne : selected.isEmpty = false)
    (h : (prepare context limits state cache selected).run.run s = (.ok R, s')) :
    Prepared context s s' f lab state selected R := by
  have hA' := hT.arity
  unfold prepare at h
  simp only [bind_ok] at h
  obtain ⟨R0, s1, hb, ⟨cache1, rows1⟩, s2, hloop, h⟩ := h
  have hch := (Lookup.build_spec hb).1
  -- the selected loop
  rw [← Array.forIn_toList] at hloop
  have hP := forIn_inv (fun pref (st : ReducerCache × Array Row) t =>
      Picked s f lab state pref st.1 st.2 t) ?_
    (⟨hch.table ▸ hT, hch.table ▸ Extends.refl _, hch.support, hch.table ▸ hc,
      fun _ h => by simp at h, by simp, fun _ h => by simp at h, fun _ h => by simp at h⟩ :
      Picked s f lab state [] cache #[] s1) hloop
  swap
  · intro pref x suff hxs st t r t' hI hbody
    have hx : x ∈ selected := by
      rw [← Array.mem_toList_iff, hxs]; simp
    simp only [bind_ok] at hbody
    obtain ⟨k, w1, hk, q, w2, hq, lead, w3, hl, o, w4, hf, hbody⟩ := hbody
    rcases o with _ | d
    · simp only [bind_ok, throw_ok, false_and, exists_false] at hbody
    have hstep := pick_step hb hT hv hI (hsel x hx) hk hq hl hf
    dsimp only at hbody
    split at hbody
    · rename_i hge
      simp only [bind_ok, modify_ok, pure_ok] at hbody
      obtain ⟨_, w5, rfl, rfl, rfl⟩ := hbody
      exact hstep.1 hge _ rfl rfl
    · rename_i hge
      simp only [bind_ok, pure_ok] at hbody
      obtain ⟨⟨p, c'⟩, w5, hmul, rfl, rfl⟩ := hbody
      exact hstep.2 hge p c' w5 hmul
  dsimp only at hP
  -- a module term, from the first selected signature
  obtain ⟨a0, ha0⟩ : ∃ a, a ∈ selected := by
    rcases selected with ⟨_ | ⟨a, _⟩⟩
    · simp at hne
    · exact ⟨a, by simp⟩
  have t0 : Term (order context) f := ⟨⟨a0.index, hP.index a0 (Array.mem_toList_iff.2 ha0)⟩, 0⟩
  rcases hback : rows1.back? with _ | last
  · -- every selected signature was consumed: no rows
    have hr0 : rows1 = #[] := Array.back?_eq_none_iff.1 hback
    simp only [hback, Option.map_none, pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hP.table, hP.extend, hP.support ▸ hS, hP.cache,
      ⟨hP.table.coherent, fun c hc => by simp at hc, fun a b _ hb => by simp at hb⟩,
      fun row hr => by simp at hr, fun _ => t0, fun k hk => by simp at hk,
      fun j k _ hk => by simp at hk, fun k hk => by simp at hk, fun k hk => by simp at hk,
      fun a ha A hA => ?_⟩
    obtain ⟨g, hg, h1, h2, h3⟩ := hP.rewritten a (Array.mem_toList_iff.2 ha) A hA
    refine ⟨g, hg, h1, h2, h3.imp_right ?_⟩
    rintro ⟨row, hrow, -⟩
    simp [hr0] at hrow
  simp only [hback, Option.map_some, bind_ok] at h
  obtain ⟨_, s3, hreset, _, s4, hqueue, ⟨cache2, rows2, cursor, visited⟩, s5, hclose, h⟩ := h
  -- queue the supports of the selected rows
  obtain ⟨hsv3, hq3, -, -, ht3, -⟩ := Support.resetSupport_ok (hP.support ▸ hS) hreset
  rw [← Array.forIn_toList] at hqueue
  have hQ0 := forIn_inv (fun pref (_ : PUnit) t => t.table = s2.table ∧
      Support.SupportValid t.support ∧ (∀ id ∈ t.support.queue, id < t.table.count) ∧
      ∀ row ∈ pref, ∀ i < row.polynomial.size, row.polynomial.monomial i ∈ t.support.queue) ?_
    ⟨ht3, hsv3, by simp [hq3], by simp⟩ hqueue
  swap
  · intro pref x suff _ _ t _ t' ⟨ht, hsv, hlt, hcov⟩ hbody
    simp only [bind_ok, pure_ok] at hbody
    obtain ⟨_, t1, hsp, _, t2, hqs, rfl, rfl⟩ := hbody
    have hw1 := (Queue.spend_workOnly hsp).1
    obtain ⟨hsv2, hq2, hids2, ht2, -⟩ := Support.queueSupport_ok (hw1.support ▸ hsv) hqs
    have ht21 : t2.table = t.table := ht2.trans hw1.table
    have hmem : ∀ id ∈ t.support.queue, id ∈ t2.support.queue := fun id hid => by
      rw [Array.mem_def, hq2, hw1.support, Support.mem_enqueue]; exact .inl (Array.mem_def.1 hid)
    refine ⟨ht21.trans ht, hsv2, fun id hid => ?_, fun row hr i hi => ?_⟩
    · rw [Array.mem_def, hq2, hw1.support, Support.mem_enqueue] at hid
      rcases hid with hid | hid
      · rw [ht21]; exact hlt id (Array.mem_def.2 hid)
      · rw [ht2, hw1.table]; exact hw1.table ▸ hids2 id hid
    · rcases List.mem_append.1 hr with hr | hr
      · exact hmem _ (hcov row hr i hi)
      · simp only [List.mem_singleton] at hr; subst hr
        rw [Array.mem_def, hq2, Support.mem_enqueue]; exact .inr (mem_ids _ hi)
  obtain ⟨ht4, hsv4, hlt4, hcov4⟩ := hQ0
  have hI4 : Queued s f lab state rows1 cache1 rows1 s4 :=
    ⟨ht4 ▸ hP.table, ht4 ▸ hP.extend, hsv4, hlt4, ht4 ▸ hP.cache, List.prefix_refl _,
      fun row hr => by
        obtain ⟨-, h2, S, h3⟩ := hP.spec row hr
        exact ⟨h2, S, ht4 ▸ h3⟩,
      fun i h1 h2 => absurd h2 (by omega), fun row hr i hi => hcov4 row (Array.mem_toList_iff.2 hr) i hi⟩
  -- the closure loop
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at hclose
  have hQ := forIn_inv (fun _ (st : ReducerCache × Array Row × ℕ × ℕ) t =>
      Queued s f lab state rows1 st.1 st.2.1 t) ?_ hI4 hclose
  swap
  · intro _ _ _ _ ⟨c, rs, cur, vis⟩ t r t' hI hbody
    dsimp only at hI
    simp only [bind_ok, get_ok] at hbody
    obtain ⟨_, _, ⟨rfl, rfl⟩, hbody⟩ := hbody
    split at hbody
    · simp only [pure_ok] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      exact hI
    simp only [bind_ok, pure_ok] at hbody
    obtain ⟨found, t1, hfind, ⟨c', rs'⟩, t2, hinner, rfl, rfl⟩ := hbody
    have hwave := Lookup.findPacked_wave hb hI.table.arity hT.exponents hI.extend (fun j hj => by
      have hm : (t.support.queue.extract cur
          (min t.support.queue.size (cur + min 16777216 (limits.monomials - vis))))[j]! ∈ t.support.queue := by
        rw [getElem!_pos _ j hj, Array.getElem_extract]; exact Array.getElem_mem _
      have := hI.lt _ hm
      have := hI.table.count
      omega) hfind
    obtain ⟨hw1, hleast⟩ := hwave
    unfold addReducers at hinner
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_sub_cancel, Nat.div_one, bind_ok, pure_ok] at hinner
    obtain ⟨⟨c'', rs''⟩, t2', hinner, he⟩ := hinner
    have hIn := forIn_inv (fun _ (st : ReducerCache × Array Row) t =>
        Queued s f lab state rows1 st.1 st.2 t) ?_ (hI.frame hw1.table hw1.support) hinner
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      exact hIn
    intro pref j suff hjs ⟨c, rs⟩ t r t' hI hbody
    dsimp only at hI
    have hj : j < (t1.support.queue.extract cur
        (min t1.support.queue.size (cur + min 16777216 (limits.monomials - vis)))).size := by
      have := (List.mem_range'_1.1 (by rw [hjs]; simp : j ∈ List.range' 0 _)).2
      rw [hw1.support]; omega
    split at hbody
    · rename_i d hfd
      have hdl := hleast j (by rw [← hw1.support]; exact hj)
      rw [hfd] at hdl
      obtain ⟨hd, -, -⟩ := hdl
      simp only [bind_ok, get_ok] at hbody
      obtain ⟨⟨q, sc?⟩, w2, hcand, _, w3, hsp, _, _, ⟨rfl, rfl⟩, hbody⟩ := hbody
      obtain ⟨w1, hq, hprod⟩ := candidate_run hcand
      obtain ⟨hv1, hx1, hs1, -, -, hq1, -, -⟩ := combine_ok hI.table hq
      obtain ⟨hv2, hx2, hs2, hsc2⟩ := product?_spec hv1 hprod
      have hw3 := (Queue.spend_workOnly hsp).1
      have hI3 : Queued s f lab state rows1 c rs w3 :=
        ((hI.grow hv1 hx1 hs1).grow hv2 hx2 hs2).frame hw3.table hw3.support
      have hsd1 : state.labels.schreyerAt d < w1.table.count :=
        Nat.lt_of_lt_of_le (hv.sig d hd).1 (hI.extend.trans hx1).count
      have hq3 : q < w3.table.count := by rw [hw3.table]; exact Nat.lt_of_lt_of_le hq1 hx2.count
      rcases sc? with _ | sc
      · dsimp only at hbody
        split at hbody
        · simp only [bind_ok, modify_ok, pure_ok] at hbody
          obtain ⟨_, _, rfl, rfl, rfl⟩ := hbody
          exact hI3.frame rfl rfl
        simp only [bind_ok, pure_ok] at hbody
        obtain ⟨sc, w4, hsc, ⟨p, c''⟩, w5, hmul, _, w6, hsp', _, w7, hqs, rfl, rfl⟩ := hbody
        obtain ⟨hv4, hx4, hs4, -, -, hsc4, hscv, -⟩ := combine_ok hI3.table hsc
        have hI4 := hI3.grow hv4 hx4 hs4
        exact keep_step hT hv hI4 hd (Nat.lt_of_lt_of_le hq3 hx4.count) hsc4
          (mono_product_ext hI3.table.arity hx4 hq3
            (by rw [hw3.table]; exact Nat.lt_of_lt_of_le hsd1 hx2.count) hscv) hmul hsp' hqs
      · obtain ⟨hsc', hscv⟩ := hsc2 sc rfl
        dsimp only at hbody
        split at hbody
        · simp only [bind_ok, modify_ok, pure_ok] at hbody
          obtain ⟨_, _, rfl, rfl, rfl⟩ := hbody
          exact hI3.frame rfl rfl
        simp only [bind_ok, pure_ok] at hbody
        obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨p, c''⟩, w5, hmul, _, w6, hsp', _, w7, hqs, rfl, rfl⟩ := hbody
        have hscm := mono_product_ext hv1.arity hx2 hq1 hsd1 hscv
        rw [← hw3.table] at hscm hsc'
        exact keep_step hT hv hI3 hd hq3 hsc' hscm hmul hsp' hqs
    · simp only [pure_ok] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      exact hI
  dsimp only at hQ
  -- the final check, the columns and the sort
  simp only [get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  split at h
  · simp only [bind_ok, throw_ok, false_and, exists_false] at h
  simp only [bind_ok, get_ok, pure_ok] at h
  obtain ⟨cols, s6, hsort, _, s7, hsp, _, _, ⟨rfl, rfl⟩, sorted, s8, hmark, rfl, rfl⟩ := h
  rw [← Array.forIn_toList, Mark.sortPositions_toList] at hmark
  obtain ⟨hcmem, -, hdec, hsv6, -, ht6⟩ :=
    Support.sortSupport_columns hQ.table.coherent hQ.support hQ.lt hsort
  have hw7 := (Queue.spend_workOnly hsp).1
  have ht7 : s7.table = s5.table := hw7.table.trans ht6
  have hTv : TableValid s5.table context.variables := hQ.table
  -- the labels of the rows
  have hspec : ∀ i < rows2.size, ∃ S, RowSpec context s5.table f lab state rows2[i]! S :=
    fun i hi => (hQ.spec rows2[i]! (by rw [getElem!_pos rows2 i hi]; exact Array.getElem_mem hi)).2
  let key : ℕ → Term (order context) f := fun i =>
    if hi : i < rows2.size then Classical.choose (hspec i hi) else t0
  have hkey : ∀ i (hi : i < rows2.size), RowSpec context s5.table f lab state rows2[i]! (key i) :=
    fun i hi => by simp only [key, hi, dite_true]; exact Classical.choose_spec (hspec i hi)
  have hcmp : ∀ i < rows2.size, ∀ j < rows2.size,
      compareSig s7.table context.order rows2[i]!.sig rows2[j]!.sig = compare (key i) (key j) :=
    fun i hi j hj => by rw [ht7]; exact compareSig_eq hTv.coherent (hkey i hi).sig (hkey j hj).sig
  have hrs : rows1.size ≤ rows2.size := by simpa using hQ.base.length_le
  have hnd1 : (rows1.toList.map (·.sig)).Nodup := hP.sigs.nodup hnd
  have hdist : ∀ i < rows1.size, ∀ j < rows1.size, key i = key j → i = j := by
    intro i hi j hj he
    have h1 := hkey i (by omega)
    have h2 := hkey j (by omega)
    rw [prefix_get hQ.base hi] at h1
    rw [prefix_get hQ.base hj, ← he] at h2
    have heq := represents_inj hTv.coherent h1.schreyer h2.schreyer h1.sig h2.sig
    rw [getElem!_pos rows1 i hi, getElem!_pos rows1 j hj] at heq
    have hi' : i < (rows1.toList.map (·.sig)).length := by simpa using hi
    have hj' : j < (rows1.toList.map (·.sig)).length := by simpa using hj
    exact (List.Nodup.getElem_inj_iff hnd1 (hi := hi') (hj := hj')).1 (by simpa using heq)
  have hsel2 : ∀ i < rows2.size, rows2[i]!.selected = true → i < rows1.size := by
    intro i hi hs
    by_contra hge
    rw [hQ.extra i (by omega) hi] at hs
    exact absurd hs (by simp)
  have htest : ∀ i < rows2.size, ∀ j < rows2.size,
      (rows2[i]!.sig.index == rows2[j]!.sig.index && rows2[i]!.sig.schreyer == rows2[j]!.sig.schreyer) =
        (compareSig s7.table context.order rows2[i]!.sig rows2[j]!.sig == .eq) := fun i hi j hj => by
    rw [hcmp i hi j hj]
    exact test_eq hTv.coherent (hkey i hi).schreyer (hkey j hj).schreyer (hkey i hi).sig (hkey j hj).sig
  obtain ⟨ht8, hs8, hsz8, σ, hσ, hsurj, hle, hlt, hseld⟩ :=
    Mark.sorted_spec key (cmp := compareSig s7.table context.order)
      (test := fun a b => a.index == b.index && a.schreyer == b.schreyer) hcmp htest
      (fun i hi => (hQ.spec rows2[i]! (by rw [getElem!_pos rows2 i hi]; exact Array.getElem_mem hi)).1)
      hsel2 hdist (by intro w; exact ⟨rfl, rfl⟩) hmark
  have ht8' : s8.table = s5.table := ht8.trans ht7
  have hs8' : s8.support = s6.support := hs8.trans hw7.support
  have hRs : ({ columns := cols, rows := sorted, cache := cache2 } : Round).rows.size = rows2.size :=
    hsz8
  refine ⟨by rw [ht8']; exact hTv, by rw [ht8']; exact hQ.extend, by rw [hs8']; exact hsv6,
    by rw [ht8']; exact hQ.cache, ?_, ?_, fun p => key (σ p), fun k hk => ?_,
    fun j k hjk hk => hle j k hjk (by omega), fun k hk hd j hj => hlt k (by omega) hd j hj,
    fun k hk hs => hseld k (by omega) hs, fun a ha A hA => ?_⟩
  · rw [ht8']
    refine ⟨hTv.coherent, fun c hc => hQ.lt _ ((hcmem _).1 ?_), fun a b hab hb => ?_⟩
    · rw [getElem!_pos cols c hc]; exact Array.getElem_mem hc
    · dsimp only at hb ⊢
      rw [getElem!_pos cols b hb, getElem!_pos cols a (by omega)]
      exact hdec a b hab hb
  · intro row hr i hi
    obtain ⟨p, hp, rfl⟩ := Array.mem_iff_getElem.1 hr
    rw [← getElem!_pos sorted p hp, (hσ p (by omega)).2] at hi ⊢
    exact (hcmem _).2 (hQ.cover rows2[σ p]! (by
      rw [getElem!_pos rows2 _ (hσ p (by omega)).1]; exact Array.getElem_mem _) i (by exact hi))
  · change k < sorted.size at hk
    have hk' : k < rows2.size := by omega
    change RowSpec context s8.table f lab state sorted[k]! _
    rw [(hσ k hk').2, ht8']
    exact (hkey _ (hσ k hk').1).flag _
  · obtain ⟨g, hg, h1, h2, h3⟩ := hP.rewritten a (Array.mem_toList_iff.2 ha) A hA
    refine ⟨g, hg, h1, h2, h3.imp_right ?_⟩
    rintro ⟨row, hrow, hra, hrg⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hrow
    have hi1 : i < rows1.size := by simpa using hi
    have hrow1 : rows1.toList[i] = rows1[i]! := by rw [getElem!_pos rows1 i hi1]; simp
    have hrow2 : rows2[i]! = rows1.toList[i] := by rw [hrow1]; exact prefix_get hQ.base hi1
    obtain ⟨p, hp, hpi⟩ := hsurj i (by omega)
    refine ⟨p, show p < sorted.size by omega, ?_, ?_, ?_⟩
    · dsimp only
      rw [(hσ p hp).2, hpi, hrow2]
      exact (hP.spec _ (Array.mem_toList_iff.1 hrow)).1
    · dsimp only
      rw [hpi]
      have hk := (hkey i (by omega)).sig
      rw [hrow2, hra] at hk
      exact represents_unique hk (represents_extend hA' hQ.extend (hsel a ha) hA)
    · dsimp only
      rw [(hσ p hp).2, hpi, hrow2]
      exact hrg

end HexGroebnerTheory.Refines.Signature
