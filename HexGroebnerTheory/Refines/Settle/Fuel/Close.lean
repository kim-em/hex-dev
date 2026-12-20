/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Fuel.Basic
public import HexGroebnerTheory.Refines.Settle.Fuel.Loop
import all HexGroebner.Symbolic
import all HexGroebner.Runtime

@[expose] public section

/-! The closure loop stays inside the closure size.

`close_spec`: on the valid input of `Preprocess.prepareWith_spec`, a successful
`Fuel.close` ends in a state described by `Fuel.Ran`: the closure-loop
invariant `Preprocess.Closing`, every queued identifier denoting a monomial of
`Fuel.hull` (`Hulled`), and the loop stopped because the queue was exhausted or
the `limits.monomials` iterations were used up. The bridge to the model
`Settle.Closure.Run` is the reducer step: a queued reducer of the column `x`
for the basis member `g` is `X^(x - lm g) · g` (`Preprocess.Lift.denote`), so
its support lies in `Reducers.out` of `x` and the hull is closed under it
(`Reducers.hull_spec`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle.Fuel
open Hex.Groebner Support Preprocess
open scoped Solve
open Solve (holds_ok holds_ite holds_get holds_throw holds_get_bind holds_forIn')

/-- The end state of `Fuel.close` over the arena `T`: the closure-loop
invariant, the queue inside `H`, and the loop stopped on an exhausted queue or
on spent fuel. -/
structure Ran (context : Context) (T : MonomialTable) (basis targets : Array BasisElement)
    (initial : Array SymbolicReducer) (H : Finset (Fin context.variables →₀ ℕ)) (fuel : Nat)
    (st : ReducerCache × Nat × Array SymbolicReducer) (w : Workspace) : Prop where
  closing : Closing context T basis targets initial w st.1 st.2.1 st.2.2
  hulled : Hulled H w
  stop : w.support.queue.size ≤ st.2.1 ∨ st.2.1 = fuel

/-- **The closure loop stays inside the closure size.** On the valid input of
`Preprocess.prepareWith_spec`, every successful run of `Fuel.close` ends in a
state described by `Ran`, for the closure `Fuel.hull` of the seed over the
starting arena. -/
theorem close_spec {context : Context} {limits : Limits} {index : ReducerIndex}
    {basis targets : Array BasisElement} {cache : ReducerCache} {initial : Array SymbolicReducer}
    {choices : Std.HashMap Nat Nat} {s : Workspace} {T₀ : MonomialTable}
    (hT : TableValid s.table context.variables) (hS : SupportValid s.support)
    (hC : Cache.Valid s.table context.variables cache)
    (hT₀ : Coherent T₀ context.variables) (hx₀ : Extends T₀ s.table)
    (hidx : Index.Indexes index T₀ context.variables basis)
    (hB : ∀ g ∈ basis, Canonical context T₀ g.polynomial)
    (hI : ∀ r ∈ initial, RowMultiple s.table context.variables basis r)
    (htar : ∀ t ∈ targets, Canonical context s.table t.polynomial) :
    Holds ((close context limits index basis targets cache initial choices).run s)
      (Ran context s.table basis targets initial (hull context s.table basis initial targets)
        limits.monomials) (fun _ _ => True) := by
  have hA₀ : T₀.arity = context.variables := hT₀.arity
  have hAs : s.table.arity = context.variables := hT.arity
  have hL : Index.Leads T₀ basis := fun b hb =>
    (hB _ (by rw [getElem!_pos basis b hb.1]; exact Array.getElem_mem _)).ids 0
      (Nat.pos_of_ne_zero hb.2)
  have hBs : ∀ {T' : MonomialTable}, Extends T₀ T' → ∀ g ∈ basis, Canonical context T' g.polynomial :=
    fun hx g hg => (hB g hg).extend hA₀ hx
  have hB₀ := hBs hx₀
  have hspec := Reducers.hull_spec (m := order context)
    (generators context s.table basis) (seed context s.table initial targets)
  have hseedH : seed context s.table initial targets ⊆ hull context s.table basis initial targets :=
    hspec.1
  have hclosedH : ∀ x ∈ hull context s.table basis initial targets,
      ∀ g ∈ generators context s.table basis, (order context).degree g ≤ x →
        (MvPolynomial.monomial (x - (order context).degree g) (1 : Rows.K context.field) * g).support ⊆
          hull context s.table basis initial targets := hspec.2
  clear hspec
  generalize hull context s.table basis initial targets = H at hseedH hclosedH ⊢
  unfold close
  simp only [holds_bind, ← Array.forIn_toList]
  rcases hr : (Computation.resetSupport limits).run s with ⟨_ | _, s1⟩
  · trivial
  rw [holds_ok]
  obtain ⟨hv1, hq1, -, -, ht1, -⟩ := resetSupport_ok hS hr
  have hs1 : Scratch s.table s1 := ⟨ht1, hv1, by simp [hq1]⟩
  refine holds_mono (Q := fun c w => ∃ done, done = initial.toList ∧ Scratch s.table w ∧
    (∀ m, c.contains m ↔ m ∈ done.map lead) ∧ (done.map lead).Nodup ∧
    (∀ r ∈ done, ∀ id ∈ Support.ids r.polynomial.support, id ∈ w.support.queue) ∧ Hulled H w)
    (holds_forIn' _ _ _ (fun xs c w => ∃ done, done ++ xs = initial.toList ∧ Scratch s.table w ∧
    (∀ m, c.contains m ↔ m ∈ done.map lead) ∧ (done.map lead).Nodup ∧
    (∀ r ∈ done, ∀ id ∈ Support.ids r.polynomial.support, id ∈ w.support.queue) ∧ Hulled H w)
    _ (fun _ _ => True)
    ?_ (fun c w ⟨done, hd, h⟩ => ⟨done, by simpa using hd, h⟩) s1
    ⟨[], rfl, hs1, by simp, by simp, by simp, fun id hid => by simp [hq1] at hid⟩) ?_
    (fun _ _ _ => trivial)
  · rintro x xs c w ⟨done, hd, hw, hc, hnd, hcov, hH⟩
    have hxI : x ∈ initial := Array.mem_toList_iff.mp (hd ▸ List.mem_append_right _ List.mem_cons_self)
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
    obtain ⟨-, hq2, -, ht2, -⟩ := queueSupport_ok (h1.2 ▸ hw.2.1) hq
    refine ⟨done ++ [x], by simpa using hd, hw2, fun m => ?_, ?_, fun r hr id hid => ?_,
      fun id hid => ?_⟩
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
    · rw [Array.mem_def, hq2, mem_enqueue] at hid
      rw [ht2, h1.1]
      rcases hid with hid | hid
      · exact hH id (h1.2 ▸ Array.mem_def.mpr hid)
      · rw [hw.1]
        exact hseedH (mem_seed (List.mem_append_left _ (List.mem_map_of_mem
          (f := fun r => denotePoly context s.table r.polynomial) (Array.mem_toList_iff.mpr hxI)))
          (mem_support ((hI x hxI).canonical hB₀) hAs hid))
  · rintro c w ⟨done, rfl, hw, hc, hnd, hcov, hH⟩
    refine holds_mono (Q := fun _ w => Scratch s.table w ∧
        (∀ r ∈ initial.toList, ∀ id ∈ Support.ids r.polynomial.support, id ∈ w.support.queue) ∧
        (∀ t ∈ targets.toList, ∀ id ∈ Support.ids t.polynomial.support, id ∈ w.support.queue) ∧
        Hulled H w)
      (holds_forIn' _ _ _ (fun xs _ w => ∃ done, done ++ xs = targets.toList ∧ Scratch s.table w ∧
        (∀ r ∈ initial.toList, ∀ id ∈ Support.ids r.polynomial.support, id ∈ w.support.queue) ∧
        (∀ t ∈ done, ∀ id ∈ Support.ids t.polynomial.support, id ∈ w.support.queue) ∧
        Hulled H w) _ (fun _ _ => True)
        ?_ (fun _ w ⟨done, hd, h1, h2, h3, h4⟩ => ⟨h1, h2, by simp at hd; subst hd; exact h3, h4⟩) w
        ⟨[], rfl, hw, hcov, by simp, hH⟩) ?_ (fun _ _ _ => trivial)
    · rintro x xs _ w ⟨done, hd, hw, hcov, htc, hH⟩
      have hxT : x ∈ targets :=
        Array.mem_toList_iff.mp (hd ▸ List.mem_append_right _ List.mem_cons_self)
      refine holds_spend_bind _ _ _ _ (fun w1 h1 => ?_) (fun _ _ => trivial)
      rw [holds_bind]
      rcases hq : (Computation.queueSupport limits x.polynomial.support).run w1 with ⟨_ | _, w2⟩
      · trivial
      rw [holds_ok, holds_pure]
      obtain ⟨hw2, hpre, hids⟩ := queue_step (hw.frame h1) hq
      obtain ⟨-, hq2, -, ht2, -⟩ := queueSupport_ok (h1.2 ▸ hw.2.1) hq
      have mono : ∀ id ∈ w.support.queue, id ∈ w2.support.queue := fun id hid => by
        rw [Array.mem_def] at hid ⊢; exact hpre.subset (h1.2 ▸ hid)
      refine ⟨done ++ [x], by simpa using hd, hw2, fun r hr id hid => mono _ (hcov r hr id hid),
        fun t ht id hid => ?_, fun id hid => ?_⟩
      · rcases List.mem_append.mp ht with ht | ht
        · exact mono _ (htc t ht id hid)
        · simp only [List.mem_singleton] at ht; subst ht; exact hids id hid
      · rw [Array.mem_def, hq2, mem_enqueue] at hid
        rw [ht2, h1.1]
        rcases hid with hid | hid
        · exact hH id (h1.2 ▸ Array.mem_def.mpr hid)
        · rw [hw.1]
          exact hseedH (mem_seed (List.mem_append_right _ (List.mem_map_of_mem
            (f := fun x : BasisElement => denotePoly context s.table x.polynomial)
            (Array.mem_toList_iff.mpr hxT))) (mem_support (htar x hxT) hAs hid))
    rintro _ w ⟨hw, hcov, htc, hH⟩
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    refine holds_mono (Q := Ran context s.table basis targets initial H limits.monomials)
      (holds_forIn' _ _ _ (fun xs (st : ReducerCache × Nat × Array SymbolicReducer) w =>
        Closing context s.table basis targets initial w st.1 st.2.1 st.2.2 ∧ Hulled H w ∧
          st.2.1 + xs.length = limits.monomials)
        _ (fun _ _ => True) ?_ (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, .inr (by simpa using h3)⟩) w ?_)
      (fun _ _ h => h) (fun _ _ _ => trivial)
    · rintro _ xs ⟨cache, cur, red⟩ w ⟨hI, hH, hlen⟩
      dsimp only at hlen ⊢
      rw [holds_get_bind, holds_ite]
      split
      · rename_i hge
        rw [holds_pure]; exact ⟨hI, hH, .inl (by omega)⟩
      rename_i hcur
      have hcur : cur < w.support.queue.size := by omega
      have hlen' : cur + 1 + xs.length = limits.monomials := by simp at hlen; omega
      have hmq : w.support.queue[cur]! ∈ w.support.queue := Solve.mem_columns hcur
      rw [holds_get_bind, holds_ite]
      split
      · rename_i hsd
        rw [holds_pure]
        refine ⟨hI.skip hcur rfl rfl fun _ _ _ => ?_, hH, hlen'⟩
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
        refine ⟨(hI.skip hcur hch.table hch.support fun b hb hd => absurd hd (hans b hb)).remember _ _ _,
          ?_, hlen'⟩
        intro id hid
        rw [hch.table]; exact hH id (hch.support ▸ hid)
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
        have h0 : 0 < basis[b]!.polynomial.size := Nat.pos_of_ne_zero hb.2
        have hm3 : w.support.queue[cur]! < w3.table.count :=
          Nat.lt_of_lt_of_le hm1 (hx2.trans hx3).count
        have hred : RowMultiple w3.table context.variables basis ⟨b, u, p,
            basis[b]!.sugar + w3.table.degree u⟩ := ⟨hb.1, h0, hmul⟩
        -- the reducer lifts `basis[b]` to the processed monomial
        have hlift : Lift w3.table context.variables basis ⟨b, u, p,
            basis[b]!.sugar + w3.table.degree u⟩ b w.support.queue[cur]! := by
          refine ⟨hred, rfl, hm3, ?_⟩
          have hq := mono_quotient hvec hadm
          rw [← mono_ext hv2.arity hx3 hu2, ← mono_ext hv1.arity (hx2.trans hx3) hl1,
            ← mono_ext hv1.arity (hx2.trans hx3) hm1] at hq
          exact hq
        have hx03 : Extends T₀ w3.table := hx02.trans hx3
        have hxs3 : Extends s.table w3.table := hI.extend.trans (hch.table ▸ (hx2.trans hx3))
        have hden := Lift.denote hv3.arity (Extends.refl _) (hBs hx03) hm3 hlift
        rw [denotePoly_extend context hAs hxs3 (hB₀ _ hgm).ids,
          mono_ext hA (hch.table ▸ (hx2.trans hx3)) (hI.lt _ hmq)] at hden
        have hdeg : (order context).degree (denotePoly context s.table basis[b]!.polynomial) ≤
            mono w.table context.variables w.support.queue[cur]! := by
          rw [(hB₀ _ hgm).degree hAs h0, ← mono_ext hAs hI.extend ((hB₀ _ hgm).ids 0 h0)]
          exact hdiv
        have hsub := hclosedH _ (hH _ hmq) _ (mem_generators hgm) hdeg
        refine ⟨hI.push hcur hnew (ht35 ▸ hv3) hx5 hsv5 hpre (fun id hid => ?_) (ht35 ▸ hc3)
          (r := ⟨b, u, p, basis[b]!.sugar + w3.table.degree u⟩) (by rw [ht35]; exact hred) ?_ (fun id hid => ?_),
          hH.step hA hx5 hI.lt fun id hid => ?_, hlen'⟩
        · rw [Array.mem_def, hq5, mem_enqueue, hsup] at hid
          rcases hid with hid | hid
          · exact Nat.lt_of_lt_of_le (hI.lt id (Array.mem_def.mpr hid)) hx5.count
          · rw [ht5]; exact hids5 id hid
        · exact hlift.lead_eq hv3.coherent
        · rw [Array.mem_def, hq5]; exact mem_enqueue.mpr (.inr hid)
        · rw [Array.mem_def, hq5, mem_enqueue, hsup] at hid
          rcases hid with hid | hid
          · exact .inl (Array.mem_def.mpr hid)
          · refine .inr ?_
            rw [ht35]
            have := mem_support (hred.canonical (hBs hx03)) hv3.arity hid
            rw [hden] at this
            exact hsub this
    · have hwt : w.table = s.table := hw.1
      refine ⟨⟨hwt ▸ hT, hwt ▸ Extends.refl _, hw.2.1, hwt ▸ hC,
        fun b hb => hwt ▸ Nat.lt_of_lt_of_le (hL b hb) hx₀.count, fun id hid => hwt ▸ hw.2.2 id hid,
        Nat.zero_le _, ⟨[], by simp, by simp⟩, hnd, fun r hr => hwt ▸ hI r hr,
        fun r hr => hcov r (Array.mem_toList_iff.mpr hr), fun t ht => htc t (Array.mem_toList_iff.mpr ht),
        fun k hk => absurd hk (Nat.not_lt_zero _)⟩, hH, by simp⟩

/-- info: 'HexGroebnerTheory.Refines.Settle.Fuel.close_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms close_spec

end HexGroebnerTheory.Refines.Settle.Fuel
