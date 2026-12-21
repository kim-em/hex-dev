/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Preprocess.Reducer
public import HexGroebnerTheory.Refines.Solve
public import HexGroebnerTheory.Refines.TableRuntime
public import HexGroebner.PairRows
import all HexGroebner.PairRows
import all HexGroebner.Runtime

@[expose] public section

/-! Multiplied critical-pair rows of an F4 round.

`prepare_spec`: from a valid arena and reducer cache and a canonical basis, a
successful `PairRows.prepare` returns reducer and target rows, all monomial
multiples of nonzero basis members (`Preprocess.RowMultiple`), with pairwise distinct
reducer leading identifiers (one known reducer per LCM), a valid extension of the
arena with the same support scratch, and a valid cache; both members of every
pair are lifted to the pair's LCM identifier by a reducer or a target
(`Preprocess.Lift`). `Prepared.spoly_mem`: for a monic canonical basis and a pair
whose LCM identifier denotes the LCM of the two leading monomials, the
S-polynomial of the pair is the difference of its two lifted rows, so it lies in
the `K`-span of the rows. -/

noncomputable section

namespace HexGroebnerTheory.Refines.PairRows
open Hex.Groebner Preprocess
open scoped Solve
open Solve (holds_ok holds_ite holds_get holds_throw holds_get_bind holds_forIn')

/-- One multiplied row: a successful `PairRows.multiply` of a canonical
nonzero basis member `basis[src]` by the quotient of `L` by its leading
monomial returns its lift to `L`, a valid extension of the arena with the same
support scratch, and a valid cache. -/
private theorem multiply_ok {context : Context} {limits : Limits} {basis : Array BasisElement}
    {cache cache' : ReducerCache} {src L sugar : Nat} {store : Bool} {s s' : Workspace}
    {r : SymbolicReducer}
    (hT : TableValid s.table context.variables) (hc : Cache.Valid s.table context.variables cache)
    (hsrc : src < basis.size) (hnz : basis[src]!.polynomial.size ≠ 0)
    (hf : Canonical context s.table basis[src]!.polynomial)
    (h : (Hex.Groebner.PairRows.multiply context limits basis cache src L sugar store).run s =
      (.ok (r, cache'), s')) :
    TableValid s'.table context.variables ∧ Extends s.table s'.table ∧ s'.support = s.support ∧
      Cache.Valid s'.table context.variables cache' ∧ Lift s'.table context.variables basis r src L ∧
      r.sugar = sugar := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun x s' =>
    TableValid s'.table context.variables ∧ Extends s.table s'.table ∧ s'.support = s.support ∧
      Cache.Valid s'.table context.variables x.2 ∧ Lift s'.table context.variables basis x.1 src L ∧
      x.1.sugar = sugar) ?_ h
  unfold Hex.Groebner.PairRows.multiply
  simp only [holds_bind]
  rcases hcb : (Computation.combine limits .quotient L (basis[src]!.polynomial.monomial 0)).run s with
    ⟨_ | u, s1⟩
  · trivial
  rw [holds_ok]
  have hcomb := Table.run_combine hT limits .quotient L (basis[src]!.polynomial.monomial 0)
  simp only [StateT.run, hcb] at hcomb
  obtain ⟨hv1, hx1, hs1, -, hu⟩ := hcomb
  obtain ⟨hL, hl, hu1, hvec, hadm, -⟩ := hu u rfl
  have hf1 := hf.extend hT.arity hx1
  rcases hmu : (ReducerCache.multiply context limits cache basis[src]!.polynomial u store).run s1 with
    ⟨_ | ⟨p, cache'⟩, s2⟩
  · trivial
  rw [holds_ok, holds_pure]
  obtain ⟨hv2, hx2, hs2, hc2, hmul⟩ := Cache.multiply_ok hv1 (hc.extend hT.arity hx1) hf1.support
    hf1.ids hu1 hmu
  have hq := mono_quotient hvec hadm
  refine ⟨hv2, hx1.trans hx2, hs2.trans hs1, hc2, ⟨⟨hsrc, Nat.pos_of_ne_zero hnz, hmul⟩, rfl,
    Nat.lt_of_lt_of_le hL (hx1.trans hx2).count, ?_⟩, rfl⟩
  dsimp only
  rw [mono_ext hv1.arity hx2 hu1, Index.lead, mono_ext hT.arity (hx1.trans hx2) hl,
    mono_ext hT.arity (hx1.trans hx2) hL]
  exact hq

/-- The LCM groups of `PairRows.prepare` after its first pass over `done`:
every group names a nonzero basis member and is listed once in `order`, and every
processed pair has nonzero members in range. -/
private def Groups (basis : Array BasisElement) (done : List CriticalPair)
    (groups : Std.HashMap Nat Hex.Groebner.PairRows.Group) (order : Array Nat) : Prop :=
  (∀ L g, groups[L]? = some g →
    g.basis < basis.size ∧ basis[g.basis]!.polynomial.size ≠ 0 ∧ L ∈ order) ∧
  (∀ pair ∈ done, pair.left < basis.size ∧ pair.right < basis.size ∧
    basis[pair.left]!.polynomial.size ≠ 0 ∧ basis[pair.right]!.polynomial.size ≠ 0 ∧
    (groups[pair.lcm]?).isSome) ∧
  order.toList.Nodup ∧ ∀ L ∈ order, (groups[L]?).isSome

/-- A successful `PairRows.prepare` from the workspace `s`, as `prepare_spec`
describes it, over the arena of `s'`. -/
structure Prepared (context : Context) (s s' : Workspace) (basis : Array BasisElement)
    (pairs : Array CriticalPair) (rows : Hex.Groebner.PairRows) : Prop where
  table : TableValid s'.table context.variables
  extend : Extends s.table s'.table
  support : s'.support = s.support
  cache : Cache.Valid s'.table context.variables rows.cache
  reducer : ∀ r ∈ rows.reducers, RowMultiple s'.table context.variables basis r
  target : ∀ r ∈ rows.targets, RowMultiple s'.table context.variables basis r
  /-- At most one known reducer per LCM. -/
  distinct : (rows.reducers.toList.map lead).Nodup
  /-- Every pair LCM has a known reducer, which lifts a basis member to it. -/
  known : ∀ pair ∈ pairs, ∃ r ∈ rows.reducers, ∃ src,
    Lift s'.table context.variables basis r src pair.lcm
  /-- Both members of every pair are lifted to the pair's LCM by a row. -/
  lift : ∀ pair ∈ pairs, ∀ src ∈ [pair.left, pair.right],
    ∃ r ∈ rows.reducers.toList ++ rows.targets.toList,
      Lift s'.table context.variables basis r src pair.lcm

/-- The arena, scratch and cache facts of the row loops, with the reducer rows
lifting each group's basis member to its LCM. -/
private def Base (context : Context) (s w : Workspace) (basis : Array BasisElement)
    (groups : Std.HashMap Nat Hex.Groebner.PairRows.Group) (order : List Nat)
    (cache : ReducerCache) (reducers : Array SymbolicReducer) : Prop :=
  TableValid w.table context.variables ∧ Extends s.table w.table ∧ w.support = s.support ∧
    Cache.Valid w.table context.variables cache ∧
    (∀ r ∈ reducers, RowMultiple w.table context.variables basis r) ∧
    ∀ L ∈ order, ∀ g, groups[L]? = some g → ∃ r ∈ reducers,
      Lift w.table context.variables basis r g.basis L

private theorem Base.extend {context : Context} {s w w' : Workspace} {basis : Array BasisElement}
    {groups : Std.HashMap Nat Hex.Groebner.PairRows.Group} {order : List Nat}
    {cache : ReducerCache} {reducers : Array SymbolicReducer}
    (h : Base context s w basis groups order cache reducers)
    (ht : TableValid w'.table context.variables) (hx : Extends w.table w'.table)
    (hs : w'.support = w.support) {cache' : ReducerCache}
    (hc : Cache.Valid w'.table context.variables cache') :
    Base context s w' basis groups order cache' reducers := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := h
  refine ⟨ht, h2.trans hx, hs.trans h3, hc, fun r hr => (h5 r hr).extend h1.arity hx,
    fun L hL g hg => ?_⟩
  obtain ⟨r, hr, hl⟩ := h6 L hL g hg
  exact ⟨r, hr, hl.extend h1.arity hx⟩

private theorem Base.frame {context : Context} {s w w' : Workspace} {basis : Array BasisElement}
    {groups : Std.HashMap Nat Hex.Groebner.PairRows.Group} {order : List Nat}
    {cache : ReducerCache} {reducers : Array SymbolicReducer}
    (h : Base context s w basis groups order cache reducers) (hf : Frame w w') :
    Base context s w' basis groups order cache reducers := by
  unfold Base at h ⊢; rw [hf.1, hf.2]; exact h

/-- The target rows after handling the (LCM, source) entries `done`: basis
multiples, every emitted entry lifted by a target, and every handled entry
lifted by a reducer or a target. -/
private def Targets (context : Context) (w : Workspace) (basis : Array BasisElement)
    (reducers targets : Array SymbolicReducer) (emitted : Std.HashSet (Nat × Nat))
    (done : List (Nat × Nat)) : Prop :=
  (∀ r ∈ targets, RowMultiple w.table context.variables basis r) ∧
  (∀ L src, emitted.contains (L, src) → ∃ r ∈ targets,
    Lift w.table context.variables basis r src L) ∧
  ∀ x ∈ done, ∃ r ∈ reducers.toList ++ targets.toList, Lift w.table context.variables basis r x.2 x.1

private theorem Targets.frame {context : Context} {w w' : Workspace} {basis : Array BasisElement}
    {reducers targets : Array SymbolicReducer} {emitted : Std.HashSet (Nat × Nat)}
    {done : List (Nat × Nat)} (h : Targets context w basis reducers targets emitted done)
    (hf : w'.table = w.table) : Targets context w' basis reducers targets emitted done := by
  unfold Targets at h ⊢; rw [hf]; exact h

/-- Handle an entry already lifted by a row. -/
private theorem Targets.skip {context : Context} {w : Workspace} {basis : Array BasisElement}
    {reducers targets : Array SymbolicReducer} {emitted : Std.HashSet (Nat × Nat)}
    {done : List (Nat × Nat)} (h : Targets context w basis reducers targets emitted done)
    {L src : Nat}
    (hx : ∃ r ∈ reducers.toList ++ targets.toList, Lift w.table context.variables basis r src L) :
    Targets context w basis reducers targets emitted (done ++ [(L, src)]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun x hx' => ?_⟩
  rcases List.mem_append.mp hx' with hx' | hx'
  · exact h3 x hx'
  · simp only [List.mem_singleton] at hx'; subst hx'; exact hx

/-- Emit a new target lifting `basis[src]` to `L`, over an extended arena. -/
private theorem Targets.push {context : Context} {w w' : Workspace} {basis : Array BasisElement}
    {reducers targets : Array SymbolicReducer} {emitted : Std.HashSet (Nat × Nat)}
    {done : List (Nat × Nat)} (h : Targets context w basis reducers targets emitted done)
    (hT : w.table.arity = context.variables) (hx : Extends w.table w'.table)
    {L src : Nat} {r : SymbolicReducer} (hr : Lift w'.table context.variables basis r src L) :
    Targets context w' basis reducers (targets.push r) (emitted.insert (L, src))
      (done ++ [(L, src)]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun r' hr' => ?_, fun L' src' he => ?_, fun x hx' => ?_⟩
  · rcases Array.mem_push.mp hr' with hr' | rfl
    · exact (h1 r' hr').extend hT hx
    · exact hr.reducer
  · rw [Std.HashSet.contains_insert, Bool.or_eq_true] at he
    rcases he with he | he
    · simp only [beq_iff_eq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨r, Array.mem_push_self, hr⟩
    · obtain ⟨r', hr', hl⟩ := h2 L' src' he
      exact ⟨r', Array.mem_push_of_mem _ hr', hl.extend hT hx⟩
  · rcases List.mem_append.mp hx' with hx' | hx'
    · obtain ⟨r', hr', hl⟩ := h3 x hx'
      refine ⟨r', ?_, hl.extend hT hx⟩
      rw [Array.toList_push]
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact List.mem_append_left _ hr'
      · exact List.mem_append_right _ (List.mem_append_left _ hr')
    · simp only [List.mem_singleton] at hx'; subst hx'
      exact ⟨r, by simp, hr⟩

/-- The (LCM, source) entries of a list of pairs. -/
private def entries (pairs : List CriticalPair) : List (Nat × Nat) :=
  pairs.flatMap fun p => [(p.lcm, p.left), (p.lcm, p.right)]

/-- **Multiplied critical-pair rows.** From a valid arena and reducer cache and
a canonical basis, a successful `PairRows.prepare` returns basis multiples as
reducers and targets, with one reducer per LCM, such that both members of every
pair are lifted to the pair's LCM by a reducer or a target. -/
theorem prepare_spec {context : Context} {limits : Limits} {basis : Array BasisElement}
    {pairs : Array CriticalPair} {cache : ReducerCache} {s s' : Workspace}
    {rows : Hex.Groebner.PairRows}
    (hT : TableValid s.table context.variables) (hC : Cache.Valid s.table context.variables cache)
    (hB : ∀ g ∈ basis, Canonical context s.table g.polynomial)
    (h : (Hex.Groebner.PairRows.prepare context limits basis pairs cache).run s = (.ok rows, s')) :
    Prepared context s s' basis pairs rows := by
  have hBw : ∀ {w : Workspace}, Extends s.table w.table → ∀ b < basis.size,
      Canonical context w.table basis[b]!.polynomial := fun hx b hb =>
    (hB _ (by rw [getElem!_pos basis b hb]; exact Array.getElem_mem _)).extend hT.arity hx
  refine Holds.ok (Q := fun rows s' => Prepared context s s' basis pairs rows)
    (E := fun _ _ => True) ?_ h
  unfold Hex.Groebner.PairRows.prepare
  simp only [holds_bind, ← Array.forIn_toList]
  refine holds_mono (Q := fun (st : Std.HashMap Nat Hex.Groebner.PairRows.Group × Array Nat) w =>
      Frame s w ∧ Groups basis pairs.toList st.1 st.2)
    (holds_forIn' _ _ _ (fun xs (st : Std.HashMap Nat Hex.Groebner.PairRows.Group × Array Nat) w =>
      ∃ done, done ++ xs = pairs.toList ∧ Frame s w ∧ Groups basis done st.1 st.2) _ (fun _ _ => True)
      ?_ (fun _ _ ⟨done, hd, h⟩ => by simp at hd; subst hd; exact h) s
      ⟨[], rfl, Frame.refl s, by simp [Groups]⟩) ?_ (fun _ _ _ => trivial)
  · rintro pair xs ⟨groups, order⟩ w ⟨done, hd, hw, hg, hp, hnd, hord⟩
    refine holds_spend_bind _ _ _ _ (fun w1 h1 => ?_) (fun _ _ => trivial)
    rw [holds_ite]
    split
    · rw [holds_bind, holds_throw]; trivial
    rename_i hlr
    rw [holds_ite]
    split
    · rw [holds_bind, holds_throw]; trivial
    rename_i hnz
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hlr
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnz
    have hsrc : ∀ src, (src = pair.left ∨ src = pair.right) →
        src < basis.size ∧ basis[src]!.polynomial.size ≠ 0 := by
      rintro src (rfl | rfl)
      exacts [⟨hlr.1, hnz.1⟩, ⟨hlr.2, hnz.2⟩]
    have hpick : ∀ (c : Bool), (if c = true then pair.left else pair.right) < basis.size ∧
        basis[if c = true then pair.left else pair.right]!.polynomial.size ≠ 0 := fun c => by
      split
      exacts [hsrc _ (.inl rfl), hsrc _ (.inr rfl)]
    have hp' : ∀ v, ∀ q ∈ done ++ [pair], q.left < basis.size ∧ q.right < basis.size ∧
        basis[q.left]!.polynomial.size ≠ 0 ∧ basis[q.right]!.polynomial.size ≠ 0 ∧
        ((groups.insert pair.lcm v)[q.lcm]?).isSome := by
      intro v q hq
      rw [Std.HashMap.getElem?_insert]
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨a, b, c, d, e⟩ := hp q hq
        refine ⟨a, b, c, d, ?_⟩
        split
        · rfl
        · exact e
      · simp only [List.mem_singleton] at hq; subst hq
        exact ⟨hlr.1, hlr.2, hnz.1, hnz.2, by simp⟩
    split
    · rename_i old hold
      rw [holds_pure]
      refine ⟨done ++ [pair], by simpa using hd, h1.trans hw, fun L g hgL => ?_, hp' _, hnd,
        fun L hL => ?_⟩
      · rw [Std.HashMap.getElem?_insert] at hgL
        split at hgL
        · rename_i he
          simp only [beq_iff_eq] at he; subst he
          cases hgL
          refine ⟨?_, ?_, (hg _ _ hold).2.2⟩ <;> dsimp only <;> split_ifs
          all_goals first
            | exact (hsrc _ (.inl rfl)).1 | exact (hsrc _ (.inr rfl)).1
            | exact (hsrc _ (.inl rfl)).2 | exact (hsrc _ (.inr rfl)).2
            | exact (hg _ _ hold).1 | exact (hg _ _ hold).2.1
        · exact hg L g hgL
      · rw [Std.HashMap.getElem?_insert]
        split
        · rfl
        · exact hord L hL
    · rename_i hnone
      rw [holds_pure]
      have hnone' : groups[pair.lcm]? = none := by
        cases h : groups[pair.lcm]?
        · rfl
        · exact absurd h (hnone _)
      refine ⟨done ++ [pair], by simpa using hd, h1.trans hw, fun L g hgL => ?_, hp' _, ?_,
        fun L hL => ?_⟩
      · rw [Std.HashMap.getElem?_insert] at hgL
        split at hgL
        · rename_i he
          simp only [beq_iff_eq] at he; subst he
          cases hgL
          exact ⟨(hpick _).1, (hpick _).2, Array.mem_push_self⟩
        · obtain ⟨a, b, c⟩ := hg L g hgL
          exact ⟨a, b, Array.mem_push_of_mem _ c⟩
      · rw [Array.toList_push, List.nodup_append]
        refine ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb
        intro hab
        have := hord a (Array.mem_toList_iff.mp ha)
        rw [hab, hnone'] at this; cases this
      · rw [Std.HashMap.getElem?_insert]
        split
        · rfl
        · rcases Array.mem_push.mp hL with hL | rfl
          · exact hord L hL
          · rename_i hne; simp at hne
  rintro ⟨groups, order⟩ w ⟨hw, hg, hp, hnd, hord⟩
  dsimp only at hg hp hnd hord ⊢
  refine holds_mono (Q := fun (st : ReducerCache × Array SymbolicReducer) w =>
      Base context s w basis groups order.toList st.1 st.2 ∧ st.2.toList.map lead = order.toList)
    (holds_forIn' _ _ _ (fun xs (st : ReducerCache × Array SymbolicReducer) w =>
      ∃ done, done ++ xs = order.toList ∧ Base context s w basis groups done st.1 st.2 ∧
        st.2.toList.map lead = done) _ (fun _ _ => True)
      ?_ (fun _ _ ⟨done, hd, h⟩ => by simp at hd; subst hd; exact h) w
      ⟨[], rfl, ⟨hw.1 ▸ hT, hw.1 ▸ Extends.refl _, hw.2, hw.1 ▸ hC, by simp, by simp⟩, rfl⟩) ?_
      (fun _ _ _ => trivial)
  · rintro L xs ⟨cache, reducers⟩ w ⟨done, hd, ⟨h1, h2, h3, h4, h5, h6⟩, hlead⟩
    refine holds_spend_bind _ _ _ _ (fun w1 hw1 => ?_) (fun _ _ => trivial)
    split
    · rename_i g hgL
      rw [holds_bind]
      rcases hm : (Hex.Groebner.PairRows.multiply context limits basis cache g.basis L g.sugar
          true).run w1
        with ⟨_ | ⟨r, cache'⟩, w2⟩
      · trivial
      rw [holds_ok, holds_pure]
      obtain ⟨hgb, hgz, -⟩ := hg L g hgL
      obtain ⟨hv2, hx2, hs2, hc2, hl2, -⟩ := multiply_ok (hw1.1 ▸ h1) (hw1.1 ▸ h4) hgb hgz
        (hBw (hw1.1 ▸ h2) _ hgb) hm
      have hx : Extends w.table w2.table := hw1.1 ▸ hx2
      have hb := (Base.extend ⟨h1, h2, h3, h4, h5, h6⟩ hv2 hx (hs2.trans hw1.2) hc2)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
      refine ⟨done ++ [L], by simpa using hd, ⟨b1, b2, b3, b4, fun r' hr' => ?_,
        fun L' hL' g' hg' => ?_⟩, ?_⟩
      · rcases Array.mem_push.mp hr' with hr' | rfl
        · exact b5 r' hr'
        · exact hl2.reducer
      · rcases List.mem_append.mp hL' with hL' | hL'
        · obtain ⟨r', hr', hl'⟩ := b6 L' hL' g' hg'
          exact ⟨r', Array.mem_push_of_mem _ hr', hl'⟩
        · simp only [List.mem_singleton] at hL'; subst hL'
          rw [hgL] at hg'; cases hg'
          exact ⟨r, Array.mem_push_self, hl2⟩
      · rw [Array.toList_push, List.map_append, hlead]
        simp only [List.map_cons, List.map_nil, hl2.lead_eq hv2.coherent]
    · rw [holds_bind, holds_throw]; trivial
  rintro ⟨cache, reducers⟩ w ⟨hb, hlead⟩
  dsimp only at hb hlead ⊢
  have hlt : ∀ pair ∈ pairs.toList, ∀ src ∈ [pair.left, pair.right],
      src < basis.size ∧ basis[src]!.polynomial.size ≠ 0 := fun pair hp' src hs => by
    obtain ⟨a, b, c, d, -⟩ := hp pair hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    exacts [⟨a, c⟩, ⟨b, d⟩]
  refine holds_mono (Q := fun (st : ReducerCache × Array SymbolicReducer × Std.HashSet (Nat × Nat)) w =>
      Base context s w basis groups order.toList st.1 reducers ∧
      Targets context w basis reducers st.2.1 st.2.2 (entries pairs.toList))
    (holds_forIn' _ _ _ (fun xs (st : ReducerCache × Array SymbolicReducer × Std.HashSet (Nat × Nat)) w =>
      ∃ done, done ++ xs = pairs.toList ∧ Base context s w basis groups order.toList st.1 reducers ∧
        Targets context w basis reducers st.2.1 st.2.2 (entries done)) _ (fun _ _ => True)
      ?_ (fun _ _ ⟨done, hd, h⟩ => by simp at hd; subst hd; exact h) w
      ⟨[], rfl, hb, by simp [Targets, entries]⟩) ?_ (fun _ _ _ => trivial)
  · rintro pair xs ⟨cache, targets, emitted⟩ w ⟨done, hd, hb, ht⟩
    have hpair : pair ∈ pairs.toList := by rw [← hd]; simp
    rw [holds_bind]
    refine holds_mono (Q := fun (st : ReducerCache × Array SymbolicReducer × Std.HashSet (Nat × Nat)) w =>
        Base context s w basis groups order.toList st.1 reducers ∧
        Targets context w basis reducers st.2.1 st.2.2 (entries done ++
          [pair.left, pair.right].map (pair.lcm, ·)))
      (holds_forIn' _ _ _ (fun ys (st : ReducerCache × Array SymbolicReducer × Std.HashSet (Nat × Nat)) w =>
        ∃ dsrc, dsrc ++ ys = [pair.left, pair.right] ∧
          Base context s w basis groups order.toList st.1 reducers ∧
          Targets context w basis reducers st.2.1 st.2.2 (entries done ++ dsrc.map (pair.lcm, ·))) _
        (fun _ _ => True) ?_ (fun _ _ ⟨dsrc, hd, h⟩ => by simp at hd; subst hd; exact h) w
        ⟨[], rfl, hb, by simpa using ht⟩) ?_ (fun _ _ _ => trivial)
    · rintro src ys ⟨cache, targets, emitted⟩ w ⟨dsrc, hds, hb, ht⟩
      have hsrc : src ∈ [pair.left, pair.right] := by rw [← hds]; simp
      refine holds_spend_bind _ _ _ _ (fun w1 hw1 => ?_) (fun _ _ => trivial)
      have hb1 := hb.frame hw1
      have ht1 := ht.frame hw1.1
      have hds' : dsrc ++ [src] ++ ys = [pair.left, pair.right] := by simpa using hds
      split
      · rename_i g hgL
        rw [holds_ite]
        split
        · rename_i hc
          rw [holds_pure]
          refine ⟨dsrc ++ [src], hds', hb1, ?_⟩
          rw [List.map_append, ← List.append_assoc]
          refine ht1.skip ?_
          simp only [Bool.or_eq_true, beq_iff_eq] at hc
          rcases hc with rfl | hc
          · obtain ⟨r, hr, hl⟩ := hb1.2.2.2.2.2 pair.lcm
              (Array.mem_toList_iff.mpr (hg _ _ hgL).2.2) g hgL
            exact ⟨r, List.mem_append_left _ (Array.mem_toList_iff.mpr hr), hl⟩
          · obtain ⟨r, hr, hl⟩ := ht1.2.1 _ _ hc
            exact ⟨r, List.mem_append_right _ (Array.mem_toList_iff.mpr hr), hl⟩
        · rw [holds_bind]
          rcases hm : (Hex.Groebner.PairRows.multiply context limits basis cache src pair.lcm
              g.sugar false).run w1 with ⟨_ | ⟨r, cache'⟩, w2⟩
          · trivial
          rw [holds_ok, holds_pure]
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb1
          obtain ⟨hl1, hl2⟩ := hlt pair hpair src hsrc
          obtain ⟨hv2, hx2, hs2, hc2, hlift, -⟩ := multiply_ok h1 h4 hl1 hl2 (hBw h2 _ hl1) hm
          refine ⟨dsrc ++ [src], hds', Base.extend ⟨h1, h2, h3, h4, h5, h6⟩ hv2 hx2 hs2 hc2, ?_⟩
          rw [List.map_append, ← List.append_assoc]
          exact ht1.push h1.arity hx2 hlift
      · rw [holds_bind, holds_throw]; trivial
    · rintro ⟨cache, targets, emitted⟩ w ⟨hb, ht⟩
      rw [holds_pure]
      refine ⟨done ++ [pair], by simpa using hd, hb, ?_⟩
      simpa [entries] using ht
  · rintro ⟨cache, targets, emitted⟩ w ⟨hb, ht⟩
    rw [holds_pure]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
    obtain ⟨t1, -, t3⟩ := ht
    refine ⟨h1, h2, h3, h4, h5, t1, by rw [hlead]; exact hnd, fun pair hp' => ?_,
      fun pair hp' src hs => ?_⟩
    · obtain ⟨-, -, -, -, hs⟩ := hp pair (Array.mem_toList_iff.mpr hp')
      obtain ⟨g, hgL⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨r, hr, hl⟩ := h6 _ (Array.mem_toList_iff.mpr (hg _ _ hgL).2.2) g hgL
      exact ⟨r, hr, _, hl⟩
    have hm : (pair.lcm, src) ∈ entries pairs.toList := by
      refine List.mem_flatMap.mpr ⟨pair, Array.mem_toList_iff.mpr hp', ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
      rcases hs with rfl | rfl <;> simp
    exact t3 _ hm

/-- Denotations of the reducer rows followed by the target rows. -/
def rowPolys (context : Context) (T : MonomialTable) (rows : Hex.Groebner.PairRows) :
    List (MvPolynomial (Fin context.variables) (ZMod context.field.modulus.toNat)) :=
  (rows.reducers.toList ++ rows.targets.toList).map fun r => denotePoly context T r.polynomial

theorem sup_tsub {n : Nat} (f g : Fin n →₀ ℕ) : (f ⊔ g) - f = g - f := by
  ext i
  simp only [Finsupp.tsub_apply, Finsupp.sup_apply]
  omega

/-- **S-polynomials of the selected pairs.** For a canonical basis and a pair
whose LCM identifier denotes the LCM of the two leading monomials, the
S-polynomial of the pair is a combination of the two rows lifting its members
to the LCM (their difference, for a monic basis), so it lies in the `K`-span of
the rows. -/
theorem Prepared.spoly_mem {context : Context} {s s' : Workspace} {basis : Array BasisElement}
    {pairs : Array CriticalPair} {rows : Hex.Groebner.PairRows}
    (h : Prepared context s s' basis pairs rows)
    (hT : s.table.arity = context.variables)
    (hB : ∀ g ∈ basis, Canonical context s.table g.polynomial)
    {pair : CriticalPair} (hp : pair ∈ pairs) (hL : pair.lcm < s.table.count)
    (hlcm : mono s.table context.variables pair.lcm =
      (order context).degree (denotePoly context s.table basis[pair.left]!.polynomial) ⊔
        (order context).degree (denotePoly context s.table basis[pair.right]!.polynomial)) :
    (order context).sPolynomial (denotePoly context s.table basis[pair.left]!.polynomial)
        (denotePoly context s.table basis[pair.right]!.polynomial) ∈
      HexGroebnerTheory.span (rowPolys context s'.table rows) := by
  obtain ⟨rl, hrl, hl⟩ := h.lift pair hp pair.left (by simp)
  obtain ⟨rr, hrr, hr⟩ := h.lift pair hp pair.right (by simp)
  have el := hl.denote hT h.extend hB hL
  have er := hr.denote hT h.extend hB hL
  rw [hlcm, sup_tsub] at el
  rw [hlcm, sup_comm, sup_tsub] at er
  have hc : ∀ (a : Fin context.variables →₀ ℕ) (c : ZMod context.field.modulus.toNat) f,
      MvPolynomial.monomial a c * f = c • (MvPolynomial.monomial a 1 * f) := fun a c f => by
    rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, MvPolynomial.C_mul_monomial, mul_one]
  rw [MonomialOrder.sPolynomial,
    hc _ ((order context).leadingCoeff (denotePoly context s.table basis[pair.right]!.polynomial)),
    hc _ ((order context).leadingCoeff (denotePoly context s.table basis[pair.left]!.polynomial)),
    ← el, ← er]
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  · exact List.mem_map_of_mem (f := fun r => denotePoly context s'.table r.polynomial) hrl
  · exact List.mem_map_of_mem (f := fun r => denotePoly context s'.table r.polynomial) hrr

/-- info: 'HexGroebnerTheory.Refines.PairRows.prepare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prepare_spec
/-- info: 'HexGroebnerTheory.Refines.PairRows.Prepared.spoly_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Prepared.spoly_mem

end HexGroebnerTheory.Refines.PairRows
