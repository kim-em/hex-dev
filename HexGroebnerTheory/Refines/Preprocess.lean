/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Preprocess.Reducer
public import HexGroebnerTheory.Refines.Rows
public import HexGroebnerTheory.Refines.Solve
public import HexGroebnerTheory.Refines.TableRuntime
import all HexGroebner.Symbolic
import all HexGroebner.Runtime

@[expose] public section

/-! F4 symbolic preprocessing.

`prepareWith_spec`: from a valid arena (`TableValid`), valid support scratch
(`SupportValid`) and a valid reducer cache, with a reducer index of a canonical
basis built over an arena `T₀` that the current one extends (`Index.Indexes`),
initial reducers that are basis multiples (`RowMultiple`) and canonical targets,
and any recorded reducer choices, a successful `SymbolicMatrix.prepareWith` returns a matrix `M` described by
`Prepared`:

* `M` is `Solve.Valid`: its columns are the queued support identifiers in
  strictly decreasing order, every reducer and target support lies in the
  columns, reducers are canonical and nonzero with pairwise distinct leading
  identifiers, and targets are canonical;
* the targets are unchanged, the reducers extend the initial reducers, and every
  reducer is a monomial multiple of a nonzero basis member;
* **closure**: every column divisible by the leading monomial of a nonzero basis
  member is the leading identifier of a reducer. A recorded choice is used only
  after the executable rechecks that its basis member is nonzero and divides the
  column, and otherwise the index answers (`Index.choose_answer`). The
  executable checks that the
  support queue is exhausted after its `limits.monomials` iterations, so closure
  holds on every successful run;
* the arena is a valid extension, the scratch and the returned cache are valid.

Derived forms: `Prepared.closure` (closure in denotations), `Prepared.mem_ideal`
and `Prepared.multiples` (the reducer hypotheses of `Solve.RemainderInput` and
`Solve.Eliminated.repBelow`), `prepare_spec` (with a freshly built index), and
`remainder_input`, the preprocessing hypothesis of `Solve.remainderWith_spec`.
For an F4 round seeded with the rows of `PairRows.prepare`, `span_rows` puts
every pair row in the span of the matrix reducers and targets, `spoly_mem`
puts every selected S-polynomial there, and `span_ideal` keeps that span in the
ideal of the basis. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Preprocess
open Hex.Groebner Support
open scoped Solve
open Solve (holds_ok holds_ite holds_get holds_throw holds_get_bind holds_forIn')

/-- The support scratch over the fixed arena `T`: valid, with every queued
identifier in the arena. -/
def Scratch (T : MonomialTable) (w : Workspace) : Prop :=
  w.table = T ∧ SupportValid w.support ∧ ∀ id ∈ w.support.queue, id < T.count

theorem Scratch.frame {T : MonomialTable} {w w' : Workspace} (h : Scratch T w) (hf : Frame w w') :
    Scratch T w' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨hf.1.trans h1, hf.2 ▸ h2, hf.2 ▸ h3⟩

/-- A successful `queueSupport` keeps the scratch, extends the queue and queues
every identifier of the support. -/
theorem queue_step {limits : Limits} {support : ByteArray} {T : MonomialTable} {w w' : Workspace}
    (h : Scratch T w) (hq : (Computation.queueSupport limits support).run w = (.ok (), w')) :
    Scratch T w' ∧ w.support.queue.toList <+: w'.support.queue.toList ∧
      ∀ id ∈ Support.ids support, id ∈ w'.support.queue := by
  obtain ⟨hT, hv, hlt⟩ := h
  obtain ⟨hv', hq', hids, ht, -⟩ := queueSupport_ok hv hq
  refine ⟨⟨ht.trans hT, hv', fun id hid => ?_⟩, hq' ▸ prefix_enqueue _ _, fun id hid => ?_⟩
  · rw [Array.mem_def, hq', mem_enqueue] at hid
    rcases hid with hid | hid
    · exact hlt id (Array.mem_def.mpr hid)
    · exact hT ▸ hids id hid
  · rw [Array.mem_def, hq', mem_enqueue]; exact .inr hid

theorem prefix_get {q q' : Array Nat} (h : q.toList <+: q'.toList) {k : Nat} (hk : k < q.size) :
    q'[k]! = q[k]! := by
  have hk' : k < q'.size := Nat.lt_of_lt_of_le hk (by simpa using h.length_le)
  rw [getElem!_pos q k hk, getElem!_pos q' k hk', ← Array.getElem_toList, ← Array.getElem_toList]
  exact (h.getElem (by simpa using hk)).symm

theorem nodup_get {q : Array Nat} (h : q.toList.Nodup) {a b : Nat} (ha : a < q.size) (hb : b < q.size)
    (he : q[a]! = q[b]!) : a = b := by
  rw [getElem!_pos q a ha, getElem!_pos q b hb, ← Array.getElem_toList, ← Array.getElem_toList] at he
  exact (List.Nodup.getElem_inj_iff h).mp he

/-- Invariant of the closure loop of `SymbolicMatrix.prepareWith` after `cursor`
queued monomials: a valid extension of the arena `T`, valid scratch and cache,
reducers extending `initial` by multiples whose leading identifiers are
processed queue entries outside the initial leads, every row support queued, and
every processed monomial divisible by a basis leading monomial the leading
identifier of a reducer. -/
structure Closing (context : Context) (T : MonomialTable) (basis targets : Array BasisElement)
    (initial : Array SymbolicReducer) (w : Workspace) (cache : ReducerCache) (cursor : Nat)
    (reducers : Array SymbolicReducer) : Prop where
  table : TableValid w.table context.variables
  extend : Extends T w.table
  support : SupportValid w.support
  cached : Cache.Valid w.table context.variables cache
  leads : Index.Leads w.table basis
  lt : ∀ id ∈ w.support.queue, id < w.table.count
  bound : cursor ≤ w.support.queue.size
  extra : ∃ extra, reducers.toList = initial.toList ++ extra ∧ ∀ r ∈ extra,
    (∃ k < cursor, w.support.queue[k]! = lead r) ∧ lead r ∉ initial.toList.map lead
  distinct : (reducers.toList.map lead).Nodup
  reducer : ∀ r ∈ reducers, RowMultiple w.table context.variables basis r
  reducer_cover : ∀ r ∈ reducers, ∀ id ∈ Support.ids r.polynomial.support, id ∈ w.support.queue
  target_cover : ∀ t ∈ targets, ∀ id ∈ Support.ids t.polynomial.support, id ∈ w.support.queue
  closed : ∀ k < cursor, ∀ b, Index.Nonzero basis b →
    mono w.table context.variables (Index.lead basis b) ≤
      mono w.table context.variables w.support.queue[k]! →
    ∃ r ∈ reducers, lead r = w.support.queue[k]!

namespace Closing
variable {context : Context} {T : MonomialTable} {basis targets : Array BasisElement}
  {initial : Array SymbolicReducer} {w w' : Workspace} {cache cache' : ReducerCache} {cursor : Nat}
  {reducers : Array SymbolicReducer}

/-- Remembering a reducer in the cache keeps the invariant. -/
theorem remember (h : Closing context T basis targets initial w cache cursor reducers) (m v t : Nat) :
    Closing context T basis targets initial w (cache.remember m v t) cursor reducers :=
  { h with cached := h.cached.remember m v t }

/-- The invariant reads only the arena and the support scratch. -/
theorem congr (h : Closing context T basis targets initial w cache cursor reducers)
    (ht : w'.table = w.table) (hs : w'.support = w.support) :
    Closing context T basis targets initial w' cache cursor reducers := by
  obtain ⟨⟩ := w; obtain ⟨⟩ := w'
  simp only at ht hs
  subst ht hs
  exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13⟩

/-- Advance past a monomial that already has a reducer or no divisor. -/
theorem skip (h : Closing context T basis targets initial w cache cursor reducers)
    (hcur : cursor < w.support.queue.size) (ht : w'.table = w.table) (hs : w'.support = w.support)
    (hk : ∀ b, Index.Nonzero basis b →
      mono w.table context.variables (Index.lead basis b) ≤
        mono w.table context.variables w.support.queue[cursor]! →
      ∃ r ∈ reducers, lead r = w.support.queue[cursor]!) :
    Closing context T basis targets initial w' cache (cursor + 1) reducers := by
  refine congr ?_ ht hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, ⟨extra, he, hex⟩, h9, h10, h11, h12, h13⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, by omega, ⟨extra, he, fun r hr => ?_⟩, h9, h10, h11, h12,
    fun k hk' b hb hd => ?_⟩
  · obtain ⟨⟨k, hk1, hk2⟩, hk3⟩ := hex r hr
    exact ⟨⟨k, by omega, hk2⟩, hk3⟩
  · rcases Nat.lt_or_ge k cursor with hlt | hge
    · exact h13 k hlt b hb hd
    · obtain rfl : k = cursor := by omega
      exact hk b hb hd

/-- Advance past a monomial by appending its reducer `r`. -/
theorem push (h : Closing context T basis targets initial w cache cursor reducers)
    (hcur : cursor < w.support.queue.size)
    (hnew : w.support.queue[cursor]! ∉ initial.toList.map lead)
    (ht : TableValid w'.table context.variables) (hx : Extends w.table w'.table)
    (hsv : SupportValid w'.support) (hpre : w.support.queue.toList <+: w'.support.queue.toList)
    (hlt : ∀ id ∈ w'.support.queue, id < w'.table.count)
    (hc : Cache.Valid w'.table context.variables cache') {r : SymbolicReducer}
    (hr : RowMultiple w'.table context.variables basis r) (hlead : lead r = w.support.queue[cursor]!)
    (hcov : ∀ id ∈ Support.ids r.polynomial.support, id ∈ w'.support.queue) :
    Closing context T basis targets initial w' cache' (cursor + 1) (reducers.push r) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, ⟨extra, he, hex⟩, h9, h10, h11, h12, h13⟩ := h
  have hT := h1.arity
  have hq : ∀ k < w.support.queue.size, w'.support.queue[k]! = w.support.queue[k]! :=
    fun k hk => prefix_get hpre hk
  have hsub : ∀ id ∈ w.support.queue, id ∈ w'.support.queue := fun id hid => by
    rw [Array.mem_def] at hid ⊢; exact hpre.subset hid
  have hlen : w.support.queue.size ≤ w'.support.queue.size := by
    have := hpre.length_le; simpa using this
  refine ⟨ht, h2.trans hx, hsv, hc, fun b hb => Nat.lt_of_lt_of_le (h5 b hb) hx.count, hlt,
    by omega, ⟨extra ++ [r], by simp [he], fun r' hr' => ?_⟩,
    ?_, fun r' hr' => ?_, fun r' hr' id hid => ?_, fun t ht' id hid => hsub _ (h12 t ht' id hid),
    fun k hk b hb hd => ?_⟩
  · rcases List.mem_append.mp hr' with hr' | hr'
    · obtain ⟨⟨k, hk1, hk2⟩, hk3⟩ := hex r' hr'
      exact ⟨⟨k, by omega, by rw [hq k (by omega), hk2]⟩, hk3⟩
    · simp only [List.mem_singleton] at hr'; subst hr'
      exact ⟨⟨cursor, by omega, by rw [hq cursor hcur, hlead]⟩, hlead ▸ hnew⟩
  · rw [Array.toList_push, List.map_append, List.nodup_append]
    refine ⟨h9, List.nodup_singleton _, fun a ha b hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    intro hab
    obtain ⟨r', hr', hr'a⟩ := List.mem_map.mp ha
    rw [← hr'a] at hab
    rw [he] at hr'
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact hnew (hlead ▸ hab ▸ List.mem_map_of_mem hr')
    · obtain ⟨⟨k, hk1, hk2⟩, -⟩ := hex r' hr'
      have := nodup_get h3.nodup (by omega) hcur (hk2.trans (hab.trans hlead))
      omega
  · rcases Array.mem_push.mp hr' with hr' | rfl
    · exact (h10 r' hr').extend hT hx
    · exact hr
  · rcases Array.mem_push.mp hr' with hr' | rfl
    · exact hsub _ (h11 r' hr' id hid)
    · exact hcov id hid
  · rcases Nat.lt_or_ge k cursor with hlt' | hge
    · have hk' : k < w.support.queue.size := by omega
      rw [hq k hk'] at hd ⊢
      rw [mono_ext hT hx (h5 b hb), mono_ext hT hx (h6 _ (Solve.mem_columns hk'))] at hd
      obtain ⟨r', hr', hl⟩ := h13 k hlt' b hb hd
      exact ⟨r', Array.mem_push_of_mem _ hr', hl⟩
    · obtain rfl : k = cursor := by omega
      exact ⟨r, Array.mem_push_self, by rw [hq k hcur, hlead]⟩

end Closing

/-- A successful `SymbolicMatrix.prepareWith` from the workspace `s`, as
`prepareWith_spec` describes it: the closed symbolic matrix `M`, over the arena of
`s'`. -/
structure Prepared (context : Context) (s s' : Workspace) (basis targets : Array BasisElement)
    (initial : Array SymbolicReducer) (M : SymbolicMatrix) : Prop where
  table : TableValid s'.table context.variables
  extend : Extends s.table s'.table
  support : SupportValid s'.support
  /-- The support scratch holds exactly the columns. -/
  queue : s'.support.queue = M.columns
  cache : Cache.Valid s'.table context.variables M.cache
  valid : Solve.Valid context s'.table M
  targets : M.targets = targets
  initial : ∃ extra, M.reducers.toList = initial.toList ++ extra
  reducer : ∀ r ∈ M.reducers, RowMultiple s'.table context.variables basis r
  /-- Symbolic preprocessing closure: every column divisible by the leading
  monomial of a nonzero basis member is the leading identifier of a reducer. -/
  closed : ∀ c < M.columns.size, ∀ b, Index.Nonzero basis b →
    mono s'.table context.variables (Index.lead basis b) ≤
      mono s'.table context.variables M.columns[c]! →
    ∃ r ∈ M.reducers, lead r = M.columns[c]!

/-- `Prepared` reads only the arena and the support scratch of the final workspace. -/
theorem Prepared.frame {context : Context} {s w w' : Workspace} {basis targets : Array BasisElement}
    {initial : Array SymbolicReducer} {M : SymbolicMatrix}
    (h : Prepared context s w basis targets initial M) (hf : Frame w w') :
    Prepared context s w' basis targets initial M := by
  obtain ⟨e1, e2⟩ := hf
  exact ⟨e1 ▸ h.table, e1 ▸ h.extend, e2 ▸ h.support, e2 ▸ h.queue, e1 ▸ h.cache, e1 ▸ h.valid,
    h.targets, h.initial, e1 ▸ h.reducer, e1 ▸ h.closed⟩

theorem product_quotient {n : Nat} {a l q : Hex.Mono n} (hq : q = combineVec .quotient a l)
    (hadm : ∀ i : Fin n, Admits .quotient a[i] l[i]) : combineVec .product l q = a := by
  apply Vector.ext
  intro i hi
  rw [Table.getElem_combineVec _ _ _ _ hi, hq, Table.getElem_combineVec _ _ _ _ hi]
  have := (hadm ⟨i, hi⟩).2 rfl
  simp only [Fin.getElem_fin] at this
  simp only [combineNat]
  omega

/-- **Symbolic preprocessing.** Run on a valid arena, valid support scratch and
a valid reducer cache, with a reducer index of the canonical basis built over an
arena `T₀` that the current one extends, initial reducers that are multiples of
basis members and canonical targets, a successful `prepareWith` returns a
`Solve.Valid` matrix whose reducers extend the initial ones by basis multiples
and which is closed: every column divisible by a basis leading monomial is a
reducer's leading identifier. -/
theorem prepareWith_spec {context : Context} {limits : Limits} {index : ReducerIndex}
    {basis targets : Array BasisElement} {cache : ReducerCache} {initial : Array SymbolicReducer}
    {choices : Std.HashMap Nat Nat} {record : Bool} {s s' : Workspace} {M : SymbolicMatrix} {T₀ : MonomialTable}
    (hT : TableValid s.table context.variables) (hS : SupportValid s.support)
    (hC : Cache.Valid s.table context.variables cache)
    (hT₀ : Coherent T₀ context.variables) (hx₀ : Extends T₀ s.table)
    (hidx : Index.Indexes index T₀ context.variables basis)
    (hB : ∀ g ∈ basis, Canonical context T₀ g.polynomial)
    (hI : ∀ r ∈ initial, RowMultiple s.table context.variables basis r)
    (htar : ∀ t ∈ targets, Canonical context s.table t.polynomial)
    (h : (SymbolicMatrix.prepareWith context limits index basis targets cache initial choices record).run s =
      (.ok M, s')) :
    Prepared context s s' basis targets initial M := by
  have hA₀ : T₀.arity = context.variables := hT₀.arity
  have hL : Index.Leads T₀ basis := fun b hb =>
    (hB _ (by rw [getElem!_pos basis b hb.1]; exact Array.getElem_mem _)).ids 0
      (Nat.pos_of_ne_zero hb.2)
  have hBs : ∀ {T' : MonomialTable}, Extends T₀ T' → ∀ g ∈ basis, Canonical context T' g.polynomial :=
    fun hx g hg => (hB g hg).extend hA₀ hx
  refine Holds.ok (Q := fun M s' => Prepared context s s' basis targets initial M)
    (E := fun _ _ => True) ?_ h
  unfold SymbolicMatrix.prepareWith SymbolicMatrix.close SymbolicMatrix.step
  simp only [holds_bind, ← Array.forIn_toList]
  rcases hr : (Computation.resetSupport limits).run s with ⟨_ | _, s1⟩
  · trivial
  rw [holds_ok]
  obtain ⟨hv1, hq1, -, -, ht1, -⟩ := resetSupport_ok hS hr
  have hs1 : Scratch s.table s1 := ⟨ht1, hv1, by simp [hq1]⟩
  refine holds_mono (Q := fun c w => ∃ done, done = initial.toList ∧ Scratch s.table w ∧
    (∀ m, c.contains m ↔ m ∈ done.map lead) ∧ (done.map lead).Nodup ∧
    ∀ r ∈ done, ∀ id ∈ Support.ids r.polynomial.support, id ∈ w.support.queue)
    (holds_forIn' _ _ _ (fun xs c w => ∃ done, done ++ xs = initial.toList ∧ Scratch s.table w ∧
    (∀ m, c.contains m ↔ m ∈ done.map lead) ∧ (done.map lead).Nodup ∧
    ∀ r ∈ done, ∀ id ∈ Support.ids r.polynomial.support, id ∈ w.support.queue) _ (fun _ _ => True)
    ?_ (fun c w ⟨done, hd, h⟩ => ⟨done, by simpa using hd, h⟩) s1
    ⟨[], rfl, hs1, by simp, by simp, by simp⟩) ?_ (fun _ _ _ => trivial)
  · rintro x xs c w ⟨done, hd, hw, hc, hnd, hcov⟩
    rw [holds_ite]
    split
    · rw [holds_bind, holds_throw]; trivial
    rename_i hx
    simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hx
    refine holds_spend_bind _ _ _ _ (fun w1 h1 => ?_) (fun _ _ => trivial)
    rw [holds_bind]
    rcases hq : (Computation.queueSupport limits x.polynomial.support).run w1 with ⟨_ | _, w2⟩
    · trivial
    rw [holds_ok, holds_pure]
    obtain ⟨hw2, hpre, hids⟩ := queue_step (hw.frame h1) hq
    refine ⟨done ++ [x], by simpa using hd, hw2, fun m => ?_, ?_, fun r hr id hid => ?_⟩
    · rw [Std.HashSet.contains_insert, Bool.or_eq_true, hc]
      simp only [beq_iff_eq, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton]
      constructor <;> rintro (h | h) <;> first | exact .inl h.symm | exact .inr h | exact .inr h.symm | exact .inl h
    · rw [List.map_append, List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      intro he; subst he
      exact absurd ((hc _).mpr ha) (by simpa using hx.2)
    · rcases List.mem_append.mp hr with hr | hr
      · have := hcov r hr id hid
        rw [Array.mem_def] at this ⊢
        exact hpre.subset (h1.2 ▸ this)
      · simp only [List.mem_singleton] at hr; subst hr; exact hids id hid
  · rintro c w ⟨done, rfl, hw, hc, hnd, hcov⟩
    refine holds_mono (Q := fun _ w => Scratch s.table w ∧
        (∀ r ∈ initial.toList, ∀ id ∈ Support.ids r.polynomial.support, id ∈ w.support.queue) ∧
        ∀ t ∈ targets.toList, ∀ id ∈ Support.ids t.polynomial.support, id ∈ w.support.queue)
      (holds_forIn' _ _ _ (fun xs _ w => ∃ done, done ++ xs = targets.toList ∧ Scratch s.table w ∧
        (∀ r ∈ initial.toList, ∀ id ∈ Support.ids r.polynomial.support, id ∈ w.support.queue) ∧
        ∀ t ∈ done, ∀ id ∈ Support.ids t.polynomial.support, id ∈ w.support.queue) _ (fun _ _ => True)
        ?_ (fun _ w ⟨done, hd, h1, h2, h3⟩ => ⟨h1, h2, by simp at hd; subst hd; exact h3⟩) w
        ⟨[], rfl, hw, hcov, by simp⟩) ?_ (fun _ _ _ => trivial)
    · rintro x xs _ w ⟨done, hd, hw, hcov, htc⟩
      refine holds_spend_bind _ _ _ _ (fun w1 h1 => ?_) (fun _ _ => trivial)
      rw [holds_bind]
      rcases hq : (Computation.queueSupport limits x.polynomial.support).run w1 with ⟨_ | _, w2⟩
      · trivial
      rw [holds_ok, holds_pure]
      obtain ⟨hw2, hpre, hids⟩ := queue_step (hw.frame h1) hq
      have mono : ∀ id ∈ w.support.queue, id ∈ w2.support.queue := fun id hid => by
        rw [Array.mem_def] at hid ⊢; exact hpre.subset (h1.2 ▸ hid)
      refine ⟨done ++ [x], by simpa using hd, hw2, fun r hr id hid => mono _ (hcov r hr id hid),
        fun t ht id hid => ?_⟩
      rcases List.mem_append.mp ht with ht | ht
      · exact mono _ (htc t ht id hid)
      · simp only [List.mem_singleton] at ht; subst ht; exact hids id hid
    rintro _ w ⟨hw, hcov, htc⟩
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    refine holds_mono (Q := fun (st : ReducerCache × Nat × Array SymbolicReducer) w => Closing context s.table basis targets initial w st.1 st.2.1 st.2.2)
      (holds_forIn' _ _ _ (fun _ (st : ReducerCache × Nat × Array SymbolicReducer) w => Closing context s.table basis targets initial w st.1 st.2.1 st.2.2)
        _ (fun _ _ => True) ?_ (fun _ _ h => h) w ?_) ?_ (fun _ _ _ => trivial)
    · rintro _ _ ⟨cache, cur, red⟩ w hI
      dsimp only
      rw [holds_get_bind, holds_ite]
      split
      · rw [holds_pure]; exact hI
      rename_i hcur
      have hcur : cur < w.support.queue.size := by omega
      have hmq : w.support.queue[cur]! ∈ w.support.queue := Solve.mem_columns hcur
      rw [holds_get_bind, holds_ite]
      split
      · rename_i hsd
        rw [holds_pure]
        refine hI.skip hcur rfl rfl fun _ _ _ => ?_
        simp only [Bool.and_eq_true] at hsd
        obtain ⟨r, hr, hl⟩ := List.mem_map.mp ((hc _).mp hsd.2)
        obtain ⟨extra, he, -⟩ := hI.extra
        exact ⟨r, by rw [← Array.mem_toList_iff, he]; exact List.mem_append_left _ hr, hl⟩
      rename_i hsd
      have hnew : w.support.queue[cur]! ∉ initial.toList.map lead := by
        intro hm
        apply hsd
        have hne : initial.isEmpty = false := by
          rcases initial with ⟨_ | _⟩
          · simp at hm
          · rfl
        simp [hne, (hc _).mpr hm]
      have hA : w.table.arity = context.variables := hI.table.arity
      rw [holds_bind]
      rcases hf : (ReducerIndex.choose context limits index basis choices w.support.queue[cur]!
          (cache.hint w.support.queue[cur]!) (cache.stamp w.support.queue[cur]!)).run w with
        ⟨_ | o, w1⟩
      · trivial
      rw [holds_ok]
      obtain ⟨hch, -, hans⟩ := Index.choose_answer hidx rfl hT₀ hI.table.coherent
        (hx₀.trans hI.extend) hL (hI.lt _ hmq) hf
      have hans := hans o rfl
      cases o with
      | none =>
        dsimp only
        rw [holds_pure]
        exact (hI.skip hcur hch.table hch.support fun b hb hd => absurd hd (hans b hb)).remember _ _ _
      | some b =>
        dsimp only
        obtain ⟨hb, hdiv⟩ := hans
        have hgm : basis[b]! ∈ basis := by rw [getElem!_pos basis b hb.1]; exact Array.getElem_mem _
        have hv1 : TableValid w1.table context.variables := hch.table ▸ hI.table
        rw [holds_bind]
        rcases hcb : (Computation.combine limits .quotient w.support.queue[cur]!
            (basis[b]!.polynomial.monomial 0)).run w1 with ⟨_ | u, w2⟩
        · trivial
        rw [holds_ok, holds_bind]
        have hcomb := Table.run_combine hv1 limits .quotient w.support.queue[cur]!
          (basis[b]!.polynomial.monomial 0)
        simp only [StateT.run, hcb] at hcomb
        obtain ⟨hv2, hx2, hs2, -, hu⟩ := hcomb
        obtain ⟨hm1, hl1, hu2, hvec, hadm, -⟩ := hu u rfl
        have hx02 : Extends T₀ w2.table := (hx₀.trans hI.extend).trans (hch.table ▸ hx2)
        have hg2 := hBs hx02 _ hgm
        rcases hmu : (ReducerCache.multiply context limits
            (cache.remember w.support.queue[cur]! (b + 1) index.newest) basis[b]!.polynomial u).run w2 with
          ⟨_ | ⟨p, cache'⟩, w3⟩
        · trivial
        rw [holds_ok, holds_get_bind]
        obtain ⟨hv3, hx3, hs3, hc3, hmul⟩ := Cache.multiply_ok hv2
          ((hI.cached.extend hA (hch.table ▸ hx2)).remember _ _ _) hg2.support hg2.ids hu2 hmu
        refine holds_spend_bind _ _ _ _ (fun w4 h4 => ?_) (fun _ _ => trivial)
        rw [holds_bind]
        rcases hq : (Computation.queueSupport limits p.support).run w4 with ⟨_ | _, w5⟩
        · trivial
        rw [holds_ok, holds_pure]
        have hsup : w4.support = w.support := h4.2.trans (hs3.trans (hs2.trans hch.support))
        obtain ⟨hsv5, hq5, hids5, ht5, -⟩ := queueSupport_ok (hsup ▸ hI.support) hq
        have ht35 : w5.table = w3.table := ht5.trans h4.1
        have hx5 : Extends w.table w5.table := by
          rw [ht35]; exact (hch.table ▸ hx2).trans hx3
        have hpre : w.support.queue.toList <+: w5.support.queue.toList := by
          rw [hq5, hsup]; exact prefix_enqueue _ _
        refine hI.push hcur hnew (ht35 ▸ hv3) hx5 hsv5 hpre (fun id hid => ?_) (ht35 ▸ hc3)
          (r := ⟨b, u, p, _⟩) ⟨hb.1, Nat.pos_of_ne_zero hb.2, ht35 ▸ hmul⟩ ?_ (fun id hid => ?_)
        · rw [Array.mem_def, hq5, mem_enqueue, hsup] at hid
          rcases hid with hid | hid
          · exact Nat.lt_of_lt_of_le (hI.lt id (Array.mem_def.mpr hid)) hx5.count
          · rw [ht5]; exact hids5 id hid
        · -- the reducer's leading identifier is the processed monomial
          have h0 : 0 < basis[b]!.polynomial.size := Nat.pos_of_ne_zero hb.2
          have hpv := hmul.vec 0 h0
          rw [Table.Extends.vec hv2.arity hx3 hu2, Table.Extends.vec hv1.arity (hx2.trans hx3) hl1,
            product_quotient hvec hadm, ← Table.Extends.vec hv1.arity (hx2.trans hx3) hm1] at hpv
          have hm3 : w.support.queue[cur]! < w3.table.count :=
            Nat.lt_of_lt_of_le hm1 (hx2.trans hx3).count
          exact hv3.injective _ (hmul.ids 0 h0) _ hm3 hpv
        · rw [Array.mem_def, hq5]; exact mem_enqueue.mpr (.inr hid)
    · have hwt : w.table = s.table := hw.1
      refine ⟨hwt ▸ hT, hwt ▸ Extends.refl _, hw.2.1, hwt ▸ hC,
        fun b hb => hwt ▸ Nat.lt_of_lt_of_le (hL b hb) hx₀.count, fun id hid => hwt ▸ hw.2.2 id hid,
        Nat.zero_le _, ⟨[], by simp, by simp⟩, hnd, fun r hr => hwt ▸ hI r hr,
        fun r hr => hcov r (Array.mem_toList_iff.mpr hr), fun t ht => htc t (Array.mem_toList_iff.mpr ht),
        fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    · rintro ⟨cache, cur, red⟩ w hI
      dsimp only at hI ⊢
      rw [holds_get, holds_ite]
      split
      · rw [holds_bind, holds_throw]; trivial
      rename_i hge
      rw [holds_bind]
      rcases hso : (Computation.sortSupport context limits).run w with ⟨_ | cols, w'⟩
      · trivial
      rw [holds_ok]
      refine holds_spend_bind _ _ _ _ (fun w'' h'' => ?_) (fun _ _ => trivial)
      rw [holds_pure]
      refine Prepared.frame ?_ h''
      clear h''
      obtain ⟨hmem, -, hdec, hsv', hq', ht'⟩ :=
        sortSupport_columns hI.table.coherent hI.support hI.lt hso
      have hA := hI.table.arity
      have hcol : ∀ c < cols.size, cols[c]! ∈ w.support.queue := fun c hc =>
        (hmem _).mp (Solve.mem_columns hc)
      have hid : ∀ (p : Hex.Groebner.Polynomial) i, i < p.size → p.monomial i ∈ Support.ids p.support :=
        fun p i hi => List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      obtain ⟨T', st', sup'⟩ := w'
      simp only at ht' hsv' hq'
      subst ht'
      refine ⟨hI.table, hI.extend, hsv', hq', hI.cached, ⟨⟨hI.table.coherent,
        fun c hc => hI.lt _ (hcol c hc), fun a b hab hb => ?_⟩, fun r hr => ?_,
        fun t ht => (htar t ht).extend hT.arity hI.extend,
        fun r hr i hi => (hmem _).mpr (hI.reducer_cover r hr _ (hid _ i hi)),
        fun t ht i hi => (hmem _).mpr (hI.target_cover t ht _ (hid _ i hi)), hI.distinct⟩, rfl,
        hI.extra.imp fun _ h => h.1, hI.reducer, fun c hc b hb hd => ?_⟩
      · dsimp only at hb ⊢
        rw [getElem!_pos cols b hb, getElem!_pos cols a (by omega)]
        exact hdec a b hab hb
      · exact ⟨(hI.reducer r hr).canonical (hBs (hx₀.trans hI.extend)), (hI.reducer r hr).size⟩
      · dsimp only at hc hd ⊢
        obtain ⟨k, hk, hke⟩ := Array.mem_iff_getElem.mp (hcol c hc)
        have hke' : w.support.queue[k]! = cols[c]! := by rw [getElem!_pos _ k hk]; exact hke
        rw [← hke'] at hd ⊢
        exact hI.closed k (by omega) b hb hd

namespace Prepared
variable {context : Context} {s₀ s s' : Workspace} {basis targets : Array BasisElement}
  {initial : Array SymbolicReducer} {M : SymbolicMatrix}

/-- The statement reads only the arena of the starting workspace. -/
theorem source (h : Prepared context s₀ s' basis targets initial M) (ht : s₀.table = s.table) :
    Prepared context s s' basis targets initial M :=
  ⟨h.1, ht ▸ h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩

/-- Every reducer lies in the ideal of the basis. -/
theorem mem_ideal (h : Prepared context s s' basis targets initial M) :
    ∀ r ∈ M.reducers, denotePoly context s'.table r.polynomial ∈
      Ideal.span {x | x ∈ Solve.denotes context s'.table basis} :=
  fun r hr => (h.reducer r hr).mem_ideal h.table.arity

/-- Every reducer is a monomial multiple of a basis member, the hypothesis of
`Solve.Eliminated.repBelow` for the basis. -/
theorem multiples (h : Prepared context s s' basis targets initial M) :
    ∀ r ∈ Solve.reducerPolys context s'.table M, ∃ g ∈ Solve.denotes context s'.table basis,
      ∃ c, r = c * g := by
  intro x hx
  simp only [Solve.reducerPolys, List.mem_map, Array.mem_toList_iff] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  have hR := h.reducer r hr
  exact ⟨_, List.mem_map_of_mem (f := fun g => denotePoly context s'.table g.polynomial)
    (Array.mem_toList_iff.mpr hR.mem), _, hR.denote h.table.arity⟩

/-- Closure in denotations, as `Solve.RemainderInput.closure` states it: every
column divisible by the leading monomial of a nonzero basis member is the
leading monomial of a reducer. -/
theorem closure (h : Prepared context s s' basis targets initial M)
    (hB : ∀ g ∈ basis, Canonical context s'.table g.polynomial) :
    ∀ c < M.columns.size, ∀ g ∈ basis, 0 < g.polynomial.size →
      (order context).degree (denotePoly context s'.table g.polynomial) ≤
        mono s'.table context.variables M.columns[c]! →
      ∃ r ∈ M.reducers, (order context).degree (denotePoly context s'.table r.polynomial) =
        mono s'.table context.variables M.columns[c]! := by
  intro c hc g hg h0 hd
  have hA := h.table.arity
  obtain ⟨b, hb, rfl⟩ := Array.mem_iff_getElem.mp hg
  have hb' : basis[b]! = basis[b] := getElem!_pos basis b hb
  rw [(hB _ hg).degree hA h0] at hd
  obtain ⟨r, hr, hl⟩ := h.closed c hc b ⟨hb, by rw [hb']; omega⟩ (by
    simp only [Index.lead, hb']; exact hd)
  obtain ⟨hrc, hr0⟩ := h.valid.reducer r hr
  exact ⟨r, hr, by rw [hrc.degree hA hr0]; exact congrArg _ hl⟩

end Prepared

/-- **Symbolic preprocessing with a fresh index.** `SymbolicMatrix.prepare`
builds the reducer index of a canonical basis over the current arena and closes
the targets as `prepareWith_spec` describes, with no initial reducers. -/
theorem prepare_spec {context : Context} {limits : Limits} {basis targets : Array BasisElement}
    {s s' : Workspace} {M : SymbolicMatrix}
    (hT : TableValid s.table context.variables) (hS : SupportValid s.support)
    (hB : ∀ g ∈ basis, Canonical context s.table g.polynomial)
    (htar : ∀ t ∈ targets, Canonical context s.table t.polynomial)
    (h : (SymbolicMatrix.prepare context limits basis targets).run s = (.ok M, s')) :
    Prepared context s s' basis targets #[] M := by
  refine Holds.ok (Q := fun M s' => Prepared context s s' basis targets #[] M)
    (E := fun _ _ => True) ?_ h
  unfold SymbolicMatrix.prepare
  rw [holds_bind]
  rcases hb : (ReducerIndex.build context limits basis).run s with ⟨_ | index, s1⟩
  · trivial
  rw [holds_ok]
  have hidx := Index.build_indexes hb
  have hch := Index.build_charges hb
  rcases hp : (SymbolicMatrix.prepareWith context limits index basis targets).run s1 with
    ⟨_ | M, s2⟩
  · trivial
  have hct := hch.table
  exact (prepareWith_spec (hct ▸ hT) (hch.support ▸ hS) (hct ▸ Cache.Valid.empty _ _) hT.coherent
    (hct ▸ Extends.refl _) hidx hB (by simp) (hct ▸ htar) hp).source hct

/-- **Remainder preprocessing.** The callback hypothesis of
`Solve.remainderWith_spec`: from a valid arena and support scratch, with a
reducer index of the canonical basis built over an arena `T₀` that the current
one extends, symbolic preprocessing of a canonical `p` returns a
`RemainderInput`. -/
theorem remainder_input {context : Context} {limits : Limits} {index : ReducerIndex}
    {basis : Array BasisElement} {p : Hex.Groebner.Polynomial} {s : Workspace} {T₀ : MonomialTable}
    (hT : TableValid s.table context.variables) (hS : SupportValid s.support)
    (hT₀ : Coherent T₀ context.variables) (hx₀ : Extends T₀ s.table)
    (hidx : Index.Indexes index T₀ context.variables basis)
    (hB : ∀ g ∈ basis, Canonical context T₀ g.polynomial) (hp : Canonical context s.table p) :
    ∀ s₀ s₁ sugar M, Frame s s₀ →
      (SymbolicMatrix.prepareWith context limits index basis #[⟨p, sugar⟩]).run s₀ = (.ok M, s₁) →
      Solve.RemainderInput context s.table s₁.table basis p M := by
  intro s₀ s₁ sugar M hf h
  have hP := prepareWith_spec (hf.1 ▸ hT) (hf.2 ▸ hS) (Cache.Valid.empty _ _) hT₀ (hf.1 ▸ hx₀) hidx
    hB (by simp) (by simpa [hf.1] using hp) h
  have hP := hP.source hf.1
  refine ⟨hP.extend, hP.valid, by rw [hP.targets]; rfl, fun t ht => ?_, hP.mem_ideal,
    hP.closure fun g hg => (hB g hg).extend hT₀.arity (hx₀.trans hP.extend)⟩
  rw [hP.targets] at ht
  simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht; rfl

/-- The target rows of an F4 round: the multiplied pair rows as basis elements. -/
def roundTargets (rows : Hex.Groebner.PairRows) : Array BasisElement :=
  rows.targets.map fun row => BasisElement.mk row.polynomial row.sugar

/-- **The F4 round matrix spans the pair rows.** When the reducer and target
rows of `PairRows.prepare` seed symbolic preprocessing, as `F4.select` does,
every row lies in the `K`-span of the matrix reducers and targets. -/
theorem span_rows {context : Context} {s s₁ s₂ s₃ : Workspace} {basis : Array BasisElement}
    {pairs : Array CriticalPair} {rows : Hex.Groebner.PairRows} {M : SymbolicMatrix}
    (hR : PairRows.Prepared context s s₁ basis pairs rows)
    (hM : Prepared context s₂ s₃ basis (roundTargets rows) rows.reducers M)
    (hx : Extends s₁.table s₂.table) :
    HexGroebnerTheory.span (PairRows.rowPolys context s₁.table rows) ≤
      HexGroebnerTheory.span (Solve.reducerPolys context s₃.table M ++
        Solve.denotes context s₃.table M.targets) := by
  have hA := hR.table.arity
  have hx' := hx.trans hM.extend
  have hden : ∀ r : SymbolicReducer, RowMultiple s₁.table context.variables basis r →
      denotePoly context s₃.table r.polynomial = denotePoly context s₁.table r.polynomial :=
    fun r hr => denotePoly_extend context hA hx' fun i hi =>
      hr.multiple.ids i (hr.multiple.size ▸ hi)
  refine Submodule.span_le.mpr fun x hx => Submodule.subset_span ?_
  simp only [PairRows.rowPolys, Set.mem_ofPred_eq, List.mem_map, List.mem_append,
    Array.mem_toList_iff] at hx
  obtain ⟨r, hr | hr, rfl⟩ := hx
  · obtain ⟨extra, he⟩ := hM.initial
    refine List.mem_append_left _ ?_
    rw [← hden r (hR.reducer r hr)]
    refine List.mem_map_of_mem (f := fun r : SymbolicReducer => denotePoly context s₃.table r.polynomial) ?_
    rw [he]; exact List.mem_append_left _ (Array.mem_toList_iff.mpr hr)
  · refine List.mem_append_right _ ?_
    rw [← hden r (hR.target r hr), hM.targets]
    exact List.mem_map_of_mem (f := fun g : BasisElement => denotePoly context s₃.table g.polynomial)
      (Array.mem_toList_iff.mpr (Array.mem_map_of_mem (f := fun row : SymbolicReducer =>
        BasisElement.mk row.polynomial row.sugar) hr))

/-- **The F4 round matrix lies in the basis ideal.** With the matrix of
`span_rows`, the `K`-span of the matrix reducers and targets lies in the ideal of
the basis. -/
theorem span_ideal {context : Context} {s s₁ s₂ s₃ : Workspace} {basis : Array BasisElement}
    {pairs : Array CriticalPair} {rows : Hex.Groebner.PairRows} {M : SymbolicMatrix}
    (hR : PairRows.Prepared context s s₁ basis pairs rows)
    (hM : Prepared context s₂ s₃ basis (roundTargets rows) rows.reducers M)
    (hx : Extends s₁.table s₂.table) :
    (HexGroebnerTheory.span (Solve.reducerPolys context s₃.table M ++
        Solve.denotes context s₃.table M.targets) : Set (Solve.Poly context)) ⊆
      Ideal.span {x | x ∈ Solve.denotes context s₃.table basis} := by
  have hA := hR.table.arity
  have hx' := hx.trans hM.extend
  intro v hv
  refine (Submodule.span_le (p := (Ideal.span {x | x ∈ Solve.denotes context s₃.table basis}).restrictScalars
    (Rows.K context.field))).mpr ?_ hv
  intro x hx
  simp only [Solve.reducerPolys, Solve.denotes, Set.mem_ofPred_eq, List.mem_append, List.mem_map,
    Array.mem_toList_iff] at hx
  rcases hx with ⟨r, hr, rfl⟩ | ⟨t, ht, rfl⟩
  · exact hM.mem_ideal r hr
  · rw [hM.targets] at ht
    obtain ⟨r, hr, rfl⟩ := Array.mem_map.mp ht
    exact ((hR.target r hr).extend hA hx').mem_ideal (hx'.arity.trans hA)

/-- **S-polynomials of an F4 round.** With the matrix of `span_rows`, every
selected pair whose LCM identifier denotes the LCM of the leading monomials of
its two members, over a canonical basis, has its S-polynomial in the
`K`-span of the matrix reducers and targets: the `hp` hypothesis of
`Solve.Eliminated.repBelow`. -/
theorem spoly_mem {context : Context} {s s₁ s₂ s₃ : Workspace} {basis : Array BasisElement}
    {pairs : Array CriticalPair} {rows : Hex.Groebner.PairRows} {M : SymbolicMatrix}
    (hR : PairRows.Prepared context s s₁ basis pairs rows)
    (hM : Prepared context s₂ s₃ basis (roundTargets rows) rows.reducers M)
    (hx : Extends s₁.table s₂.table) (hT : s.table.arity = context.variables)
    (hB : ∀ g ∈ basis, Canonical context s.table g.polynomial)
    {pair : CriticalPair} (hp : pair ∈ pairs) (hL : pair.lcm < s.table.count)
    (hlcm : mono s.table context.variables pair.lcm =
      (order context).degree (denotePoly context s.table basis[pair.left]!.polynomial) ⊔
        (order context).degree (denotePoly context s.table basis[pair.right]!.polynomial)) :
    (order context).sPolynomial (denotePoly context s.table basis[pair.left]!.polynomial)
        (denotePoly context s.table basis[pair.right]!.polynomial) ∈
      HexGroebnerTheory.span (Solve.reducerPolys context s₃.table M ++
        Solve.denotes context s₃.table M.targets) :=
  span_rows hR hM hx (hR.spoly_mem hT hB hp hL hlcm)

/-- info: 'HexGroebnerTheory.Refines.Preprocess.prepareWith_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prepareWith_spec
/-- info: 'HexGroebnerTheory.Refines.Preprocess.prepare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prepare_spec
/-- info: 'HexGroebnerTheory.Refines.Preprocess.remainder_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms remainder_input
/-- info: 'HexGroebnerTheory.Refines.Preprocess.span_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span_rows
/-- info: 'HexGroebnerTheory.Refines.Preprocess.span_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span_ideal
/-- info: 'HexGroebnerTheory.Refines.Preprocess.spoly_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spoly_mem

end HexGroebnerTheory.Refines.Preprocess
