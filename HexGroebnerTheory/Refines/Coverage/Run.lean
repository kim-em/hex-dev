/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.Pairs
import all HexGroebner.Runtime
public import HexGroebnerTheory.Refines.Buchberger
public import HexGroebnerTheory.Refines.Install
public import HexGroebnerTheory.Refines.Compare
public import HexGroebnerTheory.Refines.Coverage.Basic

@[expose] public section

/-! Run semantics of Gebauer–Möller pair installation.

`install_gm`: with `gebauerMoller` enabled and `new` at or beyond the
frontier, a successful `PairQueue.install` satisfies `Installation`. The
considered indices are the active ones followed by the gap `[frontier, new)`
(`considered`), and the plan is the reference `planWith` under `orderLess`,
which agrees with the term order for every order including block orders
(`agrees_orderLess`). A successful scan charge leaves room for every considered
pair, so the plan covers all of them (`chargeScan_ok`). The resolved set gains
exactly the product pairs, the heap gains the pairs of the LCM groups with zero
flags, the active indices become the considered ones not divided by the new
leading monomial followed by `new`, and the frontier becomes `new + 1`. Queued
LCMs come from successful `combine` runs along a `Combines` chain of tables. -/

namespace HexGroebnerTheory.Refines.Coverage
open Hex.Groebner Hex.Groebner.PairQueue PairHeap Queue

namespace Run

theorem range_split {a n : Nat} {pref suff : List Nat} {x : Nat}
    (h : List.range' a n = pref ++ x :: suff) : x = a + pref.length ∧ pref.length < n := by
  have hlen := congrArg List.length h
  simp only [List.length_range', List.length_append, List.length_cons] at hlen
  have hx := congrArg (fun l => l[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero] at hx
  rw [List.getElem?_range' (by omega)] at hx
  simp only [Option.some.injEq] at hx
  omega

theorem spendEach_ok {limits : Limits} {count unit : Nat} {s s' : Workspace} {u : Unit}
    (h : (Computation.spendEach limits count unit).run.run s = (.ok u, s')) : WorkOnly s s' := by
  unfold Computation.spendEach at h
  split at h
  · simp only [pure_ok] at h; rw [h.2]; exact WorkOnly.refl _
  · simp only [bind_ok, get_ok] at h
    obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
    split at h
    · simp only [set_ok] at h; subst h; rfl
    · simp only [bind_ok, set_ok, throw_ok, exists_false, and_false] at h

/-- The gap loop of the installation appends `[frontier, new)` to the active indices. -/
theorem gap_ok {f new : Nat} {A act : Array Nat} {s s' : Workspace}
    (h : (forIn (m := Computation) [f:new] A fun i r => pure (ForInStep.yield (r.push i))).run.run s =
      (.ok act, s')) :
    act = A ++ (List.range' f (new - f)).toArray ∧ s' = s := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.div_one,
    Nat.add_sub_cancel] at h
  have := forIn_inv (fun pref (r : Array Nat) t => r = A ++ pref.toArray ∧ t = s) ?_
    ⟨by simp, rfl⟩ h
  · exact this
  · rintro pref x suff - r t res t' ⟨rfl, rfl⟩ hb
    simp only [pure_ok] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp

/-- A successful scan charge leaves room for every considered pair in both the
pair and the work allowances, and changes only statistics. -/
private theorem chargeScan_ok {limits : Limits} {plan : Native.Install.Plan} {n unit : Nat}
    {s s' : Workspace} {u : Unit}
    (h : (chargeScan limits plan n unit).run.run s = (.ok u, s')) :
    n ≤ limits.pairs - s.statistics.pairs ∧ n * unit ≤ limits.work - s.statistics.work ∧
      s'.table = s.table ∧ s'.support = s.support := by
  unfold chargeScan at h
  simp only [bind_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  generalize (if plan.retire < n then plan.retire else 0) = r at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [bind_ok, set_ok, pure_ok] at h
    obtain ⟨_, _, rfl, -, rfl⟩ := h
    exact ⟨by omega, by omega, rfl, rfl⟩
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.div_one,
      Nat.sub_zero, Nat.add_sub_cancel] at h
    obtain ⟨⟨⟩, t, hloop, hfin⟩ := bind_ok.1 h
    simp only [pure_ok] at hfin
    obtain ⟨-, rfl⟩ := hfin
    have inv := forIn_inv (fun pref (_ : PUnit) t =>
        t.statistics.pairs = s.statistics.pairs + pref.length ∧
        s.statistics.work + pref.length * unit ≤ t.statistics.work ∧
        (pref ≠ [] → s.statistics.pairs + pref.length ≤ limits.pairs ∧
          t.statistics.work ≤ limits.work) ∧
        t.table = s.table ∧ t.support = s.support) ?_ ⟨by simp, by simp, by simp, rfl, rfl⟩ hloop
    · obtain ⟨-, hw, hne, ht, hs⟩ := inv
      simp only [List.length_range'] at hw hne
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨Nat.zero_le _, by simp, ht, hs⟩
      · obtain ⟨h1, h2⟩ := hne (by simp [List.range'_eq_nil_iff]; omega)
        exact ⟨by omega, by omega, ht, hs⟩
    · rintro pref x suff hxs ⟨⟩ t res t' ⟨hp, hw, -, ht, hs⟩ hb
      simp only [bind_ok, get_ok] at hb
      obtain ⟨_, _, ⟨rfl, rfl⟩, hb⟩ := hb
      split at hb
      · simp only [bind_ok, throw_ok, false_and, exists_false] at hb
      rename_i hlt
      split at hb
      · simp only [bind_ok, set_ok, throw_ok, false_and, and_false, exists_false] at hb
      rename_i hwk
      simp only [bind_ok, set_ok] at hb
      obtain ⟨_, t₁, rfl, hb⟩ := hb
      simp only [List.length_append, List.length_singleton]
      split at hb
      · obtain ⟨_, t₂, hsp, hb⟩ := bind_ok.1 hb
        obtain ⟨hle, rfl⟩ := spend_ok.1 hsp
        split at hb
        · simp only [bind_ok, modify_ok, pure_ok] at hb
          obtain ⟨_, _, rfl, rfl, rfl⟩ := hb
          simp only at hle ⊢
          refine ⟨by omega, by rw [Nat.add_mul]; omega, fun _ => ⟨by omega, by omega⟩, ht, hs⟩
        · simp only [pure_ok] at hb
          obtain ⟨rfl, rfl⟩ := hb
          simp only at hle ⊢
          refine ⟨by omega, by rw [Nat.add_mul]; omega, fun _ => ⟨by omega, by omega⟩, ht, hs⟩
      · split at hb
        · simp only [bind_ok, modify_ok, pure_ok] at hb
          obtain ⟨_, _, rfl, rfl, rfl⟩ := hb
          simp only
          refine ⟨by omega, by rw [Nat.add_mul]; omega, fun _ => ⟨by omega, by omega⟩, ht, hs⟩
        · simp only [pure_ok] at hb
          obtain ⟨rfl, rfl⟩ := hb
          simp only
          refine ⟨by omega, by rw [Nat.add_mul]; omega, fun _ => ⟨by omega, by omega⟩, ht, hs⟩


theorem combine_support {limits : Limits} {operation : MonomialTable.Operation}
    {a b lcm : Nat} {v v' : Workspace}
    (h : (Computation.combine limits operation a b).run.run v = (.ok lcm, v')) :
    v'.support = v.support := by
  simp only [Computation.combine, Computation.tableResult] at h
  obtain rfl := congrArg Prod.snd h
  simp only [ExceptT.run, ExceptT.mk, StateT.run]
  split <;> rfl

/-- Invalid geometry makes the plan report status 0. -/
theorem valid_of_status {less : Array Nat → Array Nat → Bool} {width arity count new : Nat}
    {arena : ByteArray} {leads : Array Nat}
    (h : (Native.Install.planWith less width arity count new arena leads).status = 1) :
    Install.Valid width arity count new arena leads := by
  by_contra hv
  have hc : ((width != 1 && width != 2 && width != 4) || arena.size != count * arity * width ||
      decide (new ≥ count) || leads.any (fun x => decide (x ≥ count))) = true := by
    simp only [Install.Valid, not_and_or, not_forall] at hv
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
      Array.any_eq_true]
    rcases hv with hw | ha | hn | ⟨x, hx, hlt⟩
    · exact .inl (.inl (.inl (by omega)))
    · exact .inl (.inl (.inr ha))
    · exact .inl (.inr (by omega))
    · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hx
      exact .inr ⟨i, hi, by omega⟩
  unfold Native.Install.planWith at h
  simp only [hc, Id.run, ↓reduceIte] at h
  cases h

end Run

/-- The strict order the installation plan uses for a term order: the native
order codes for lex, grlex and grevlex, and the portable exponent comparison for
block orders. -/
def orderLess : TermOrder → Array Nat → Array Nat → Bool
  | .lex => Native.Install.less 0
  | .grlex => Native.Install.less 1
  | .grevlex => Native.Install.less 2
  | order@(.block ..) => fun x y => order.compareExponents x y == .lt

/-- The plan order is the strict part of the term order on exponent arrays. -/
theorem agrees_orderLess (order : TermOrder) (n : Nat) :
    Install.Agrees (orderLess order) n (order.cmp n) := by
  cases order with
  | lex => exact Install.agrees_lex n
  | grlex => exact Install.agrees_grlex n
  | grevlex => exact Install.agrees_grevlex n
  | block blocks rest valid =>
    intro x y hx hy
    simp only [orderLess]
    rw [compareExponents_eq _ hx hy]
    rfl

/-- The indices considered at a Gebauer–Möller installation of `new`: the
active indices, then the indices `[frontier, new)` installed by the Buchberger
route since the last Gebauer–Möller installation. -/
def considered (Q : PairQueue) (new : Nat) : Array Nat :=
  Q.active ++ (List.range' Q.frontier (new - Q.frontier)).toArray

/-- The plan input of a Gebauer–Möller installation of `new` over table `T`. -/
def input (T : MonomialTable) (basis : Array BasisElement) (Q : PairQueue) (new : Nat) :
    Install.Input where
  width := T.width.bytes
  arity := T.arity
  count := T.count
  new := lead basis new
  arena := T.exponents
  leads := (considered Q new).map (lead basis)

/-- Tables related by a sequence of successful LCM interning steps. -/
inductive Combines (limits : Limits) : MonomialTable → MonomialTable → Prop
  | refl (T : MonomialTable) : Combines limits T T
  | step {T T' : MonomialTable} {v v' : Workspace} {a b l : Nat} : v.table = T →
      (Computation.combine limits .lcm a b).run.run v = (.ok l, v') →
      Combines limits v'.table T' → Combines limits T T'

theorem Combines.trans {limits : Limits} {T T' T'' : MonomialTable}
    (h : Combines limits T T') (h' : Combines limits T' T'') : Combines limits T T'' := by
  induction h with
  | refl => exact h'
  | step hv hc _ ih => exact .step hv hc (ih h')

theorem Combines.single {limits : Limits} {v v' : Workspace} {a b l : Nat}
    (hc : (Computation.combine limits .lcm a b).run.run v = (.ok l, v')) :
    Combines limits v.table v'.table :=
  .step rfl hc (.refl _)

open Install.Input in
/-- The contract of a successful Gebauer–Möller installation of `new` from
`(Q, s)` to `(Q', s')`, for the considered indices `act := considered Q new`,
the plan input `F := input s.table basis Q new` and its order
`orderLess context.order`:

* the new frontier is `new + 1`, and the new active indices are the considered
  indices whose leading monomial the new one does not divide, then `new`;
* the resolved set gains exactly the product pairs;
* the heap gains only pairs `(act[rep j], new)` for LCM groups `j` whose flags
  are zero (no product pair, not dominated), at least one for each such group,
  each with its LCM interned by a successful `combine`;
* the heap stays well formed and ordered, the table changes only by LCM
  interning, and the support scratch is unchanged. -/
structure Installation (context : Context) (limits : Limits) (basis : Array BasisElement)
    (new : Nat) (Q : PairQueue) (s : Workspace) (Q' : PairQueue) (s' : Workspace) : Prop where
  frontier : Q'.frontier = new + 1
  active : Q'.active.toList =
    ((List.range (considered Q new).size).filter
      fun p => !(input s.table basis Q new).divided p).map (fun p => (considered Q new)[p]!) ++ [new]
  resolved : ∀ k, k ∈ Q'.resolved ↔ k ∈ Q.resolved ∨
    ∃ p < (considered Q new).size, (input s.table basis Q new).product p = true ∧
      k = key (considered Q new)[p]! new
  heap : ∃ pushed : List CriticalPair,
    toMultiset Q'.heap = toMultiset Q.heap + (pushed : Multiset CriticalPair) ∧
    (∀ x ∈ pushed, ∃ j < (input s.table basis Q new).firsts.length,
      (input s.table basis Q new).groupFlags (orderLess context.order) j = 0 ∧
      x.left = (considered Q new)[(input s.table basis Q new).rep (orderLess context.order) j]! ∧
      x.right = new ∧
      ∃ v v', Combines limits s.table v.table ∧
        (Computation.combine limits .lcm (lead basis x.left) (lead basis new)).run.run v =
          (.ok x.lcm, v') ∧ Combines limits v'.table s'.table) ∧
    ∀ j < (input s.table basis Q new).firsts.length,
      (input s.table basis Q new).groupFlags (orderLess context.order) j = 0 →
      ∃ x ∈ pushed,
        x.left = (considered Q new)[(input s.table basis Q new).rep (orderLess context.order) j]! ∧
        x.right = new
  wf : WF Q.heap → WF Q'.heap
  ordered : Ordered Q.heap → Ordered Q'.heap
  table : Combines limits s.table s'.table
  support : s'.support = s.support

/-- Semantics of Gebauer–Möller installation: with Gebauer–Möller enabled and
`new` at or beyond the frontier, a successful `install` satisfies
`Installation`. -/
theorem install_gm {context : Context} {limits : Limits} {Q Q' : PairQueue}
    {basis : Array BasisElement} {new : Nat} {s s' : Workspace}
    (hgm : limits.gebauerMoller = true) (hf : Q.frontier ≤ new)
    (hsize : (considered Q new).size ≤ 2 ^ 32)
    (h : (install context limits Q basis new).run.run s = (.ok Q', s')) :
    Installation context limits basis new Q s Q' s' := by
  unfold install at h
  simp only [hgm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    show ¬ new < Q.frontier by omega] at h
  simp only [bind_ok] at h
  obtain ⟨_, s₁, hs₁, act, s₂, hact, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, h⟩ := h
  obtain ⟨hA, rfl⟩ := Run.gap_ok hact
  clear hact
  change act = considered Q new at hA
  subst hA
  have hs₁' := (spend_workOnly hs₁).1
  have hag := agrees_orderLess context.order s₂.table.arity
  obtain hord | hord | hord | ⟨blocks, rest, valid, hord⟩ : context.order = .lex ∨
      context.order = .grlex ∨ context.order = .grevlex ∨
      ∃ blocks rest valid, context.order = .block blocks rest valid := by
    cases context.order with
    | lex => exact .inl rfl
    | grlex => exact .inr (.inl rfl)
    | grevlex => exact .inr (.inr (.inl rfl))
    | block b r v => exact .inr (.inr (.inr ⟨b, r, v, rfl⟩))
  all_goals simp only [hord] at h
  on_goal 1 =>
    rw [Install.plan_eq, show Native.Install.less 0 = orderLess context.order by rw [hord]; rfl] at h
  on_goal 2 =>
    rw [Install.plan_eq, show Native.Install.less 1 = orderLess context.order by rw [hord]; rfl] at h
  on_goal 3 =>
    rw [Install.plan_eq, show Native.Install.less 2 = orderLess context.order by rw [hord]; rfl] at h
  on_goal 4 =>
    rw [show (fun x y => (TermOrder.block blocks rest valid).compareExponents x y == Ordering.lt) =
      orderLess context.order by rw [hord]; rfl] at h
  all_goals
    generalize hP : Native.Install.planWith _ _ _ _ _ _ _ = plan at h
    split at h
    · simp only [bind_ok, throw_ok, false_and, exists_false] at h
    rename_i hstat
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hstat
    obtain ⟨_, s₃, hcs, h⟩ := bind_ok.1 h
    obtain ⟨hpairs, hwork, hct, hcsu⟩ := Run.chargeScan_ok hcs
    have hfit : ¬ min (limits.pairs - s₂.statistics.pairs)
        ((limits.work - s₂.statistics.work) / (2 * (context.variables + 1))) <
          (considered Q new).size := by
      have : (considered Q new).size ≤
          (limits.work - s₂.statistics.work) / (2 * (context.variables + 1)) :=
        (Nat.le_div_iff_mul_le (by omega)).2 hwork
      omega
    simp only [hfit, ↓reduceIte] at hP
    have htab : s₂.table = s.table := hs₁'.table
    have hPF : (input s.table basis Q new).plan (orderLess context.order) = plan := by
      rw [← hP, htab]; rfl
    have hv : (input s.table basis Q new).Valid :=
      Run.valid_of_status (less := orderLess context.order) (by rw [← hstat, ← hPF]; rfl)
    have hsz : (input s.table basis Q new).leads.size = (considered Q new).size := by
      simp [input]
    have hsize' : (input s.table basis Q new).leads.size ≤ 2 ^ 32 := by rw [hsz]; exact hsize
    -- product resolutions
    obtain ⟨q₁, s₄, hprod, h⟩ := bind_ok.1 h
    obtain ⟨hpsz, hpread⟩ := (input s.table basis Q new).products_read
      (orderLess context.order) hv hsize'
    rw [hPF] at hpsz hpread
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.div_one,
      Nat.sub_zero, Nat.add_sub_cancel] at hprod
    have iprod := forIn_inv (fun pref (qu : PairQueue) t => qu.heap = Q.heap ∧
        (∀ k, k ∈ qu.resolved ↔ k ∈ Q.resolved ∨ ∃ i < pref.length,
          k = key (considered Q new)[(Packed.read .u32 plan.products i).toNat]! new) ∧
        t.table = s₃.table ∧ t.support = s₃.support) ?_ ?_ hprod
    rotate_left
    · rintro pref x suff hxs qu t res t' ⟨hh, hres, ht, hsu⟩ hb
      obtain ⟨rfl, -⟩ := Run.range_split hxs
      simp only [bind_ok, modify_ok, pure_ok] at hb
      obtain ⟨q', t₁, hr, _, t₂, rfl, rfl, rfl⟩ := hb
      obtain ⟨rfl, hw, -⟩ := resolve_ok hr
      refine ⟨hh, fun k => ?_, by simp only; rw [hw.table, ht], by simp only; rw [hw.support, hsu]⟩
      simp only [mem_insert_iff, hres, List.length_append, List.length_singleton, Nat.zero_add]
      constructor
      · rintro (rfl | hk | ⟨i, hi, rfl⟩)
        · exact .inr ⟨pref.length, by omega, rfl⟩
        · exact .inl hk
        · exact .inr ⟨i, by omega, rfl⟩
      · rintro (hk | ⟨i, hi, rfl⟩)
        · exact .inr (.inl hk)
        · by_cases hil : i = pref.length
          · exact .inl (by rw [hil])
          · exact .inr (.inr ⟨i, by omega, rfl⟩)
    · exact ⟨rfl, by simp, rfl, rfl⟩
    obtain ⟨hq₁h, hq₁r, hs₄t, hs₄s⟩ := iprod
    -- group pass
    obtain ⟨_, s₅, hsp₅, h⟩ := bind_ok.1 h
    have hw₅ := (spend_workOnly hsp₅).1
    obtain ⟨q₂, s₆, hgrp, h⟩ := bind_ok.1 h
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.div_one,
      Nat.sub_zero, Nat.add_sub_cancel] at hgrp
    have igrp := forIn_inv (fun pref (qu : PairQueue) t => qu.resolved = q₁.resolved ∧
        (WF Q.heap → WF qu.heap) ∧ (Ordered Q.heap → Ordered qu.heap) ∧
        Combines limits s.table t.table ∧ t.support = s.support ∧
        ∃ pushed : List CriticalPair,
          toMultiset qu.heap = toMultiset Q.heap + (pushed : Multiset CriticalPair) ∧
          (∀ x ∈ pushed, ∃ g < pref.length,
            ¬ ((Packed.read .u32 plan.groups (3 * g + 2)).toNat % 2 == 1) = true ∧
            ¬ ((Packed.read .u32 plan.groups (3 * g + 2)).toNat / 2 % 2 == 1) = true ∧
            x.left = (considered Q new)[(Packed.read .u32 plan.groups (3 * g)).toNat]! ∧
            x.right = new ∧
            ∃ v v', Combines limits s.table v.table ∧
              (Computation.combine limits .lcm
                ((considered Q new).map (lead basis))[(Packed.read .u32 plan.groups (3 * g)).toNat]!
                (lead basis new)).run.run v = (.ok x.lcm, v') ∧ Combines limits v'.table t.table) ∧
          (∀ g < pref.length,
            ¬ ((Packed.read .u32 plan.groups (3 * g + 2)).toNat % 2 == 1) = true →
            ¬ ((Packed.read .u32 plan.groups (3 * g + 2)).toNat / 2 % 2 == 1) = true →
            ∃ x ∈ pushed, x.left = (considered Q new)[(Packed.read .u32 plan.groups (3 * g)).toNat]! ∧
              x.right = new)) ?_ ?_ hgrp
    rotate_left
    · rintro pref x suff hxs qu t res t' ⟨hres, hwf, hord, hcomb, hsup, pushed, hheap, hpu, hcov⟩ hb
      obtain ⟨rfl, -⟩ := Run.range_split hxs
      simp only [Nat.zero_add] at hb ⊢
      obtain ⟨_, t₁, hse, hb⟩ := bind_ok.1 hb
      have hw₁ := Run.spendEach_ok hse
      simp only [List.length_append, List.length_singleton]
      split at hb
      · rename_i hprodg
        simp only [pure_ok] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine ⟨hres, hwf, hord, by rw [hw₁.table]; exact hcomb, by rw [hw₁.support]; exact hsup,
          pushed, hheap, ?_, ?_⟩
        · intro y hy
          obtain ⟨g, hg, h1, h2, h3, h4, v, v', hv1, hv2, hv3⟩ := hpu y hy
          exact ⟨g, by omega, h1, h2, h3, h4, v, v', hv1, hv2, by rw [hw₁.table]; exact hv3⟩
        · intro g hg h1 h2
          by_cases hgl : g < pref.length
          · exact hcov g hgl h1 h2
          · have : g = pref.length := by omega
            subst this; exact absurd hprodg h1
      split at hb
      · rename_i hprodg hdomg
        simp only [bind_ok, modify_ok, pure_ok] at hb
        obtain ⟨_, _, rfl, rfl, rfl⟩ := hb
        refine ⟨hres, hwf, hord, by simp only; rw [hw₁.table]; exact hcomb,
          by simp only; rw [hw₁.support]; exact hsup, pushed, hheap, ?_, ?_⟩
        · intro y hy
          obtain ⟨g, hg, h1, h2, h3, h4, v, v', hv1, hv2, hv3⟩ := hpu y hy
          exact ⟨g, by omega, h1, h2, h3, h4, v, v', hv1, hv2, by simp only; rw [hw₁.table]; exact hv3⟩
        · intro g hg h1 h2
          by_cases hgl : g < pref.length
          · exact hcov g hgl h1 h2
          · have : g = pref.length := by omega
            subst this; exact absurd hdomg h2
      · rename_i hprodg hdomg
        simp only [bind_ok, get_ok, pure_ok] at hb
        obtain ⟨lcm, t₂, hc, _, _, ⟨rfl, rfl⟩, q', t₃, hpush, rfl, rfl⟩ := hb
        obtain ⟨y, hyl, hyr, hylcm, hpush⟩ : ∃ y : CriticalPair,
            y.left = (considered Q new)[(Packed.read .u32 plan.groups (3 * pref.length)).toNat]! ∧
            y.right = new ∧ y.lcm = lcm ∧ (push limits qu y).run.run t₂ = (.ok q', t₃) :=
          ⟨_, rfl, rfl, rfl, hpush⟩
        obtain ⟨hpm, hpo, hpw⟩ := push_heap hpush
        obtain ⟨hq', hw₃, -⟩ := push_ok hpush
        have hc₂ : Combines limits t.table t₂.table := by
          rw [← hw₁.table]; exact Combines.single hc
        refine ⟨by rw [hq']; exact hres, fun w => hpw (hwf w), fun o => hpo (hord o),
          by rw [hw₃.table]; exact hcomb.trans hc₂,
          by rw [hw₃.support, Run.combine_support hc, hw₁.support]; exact hsup, y :: pushed, ?_, ?_, ?_⟩
        · rw [hpm, hheap, ← Multiset.cons_coe, Multiset.add_cons]
        · intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · exact ⟨pref.length, by omega, hprodg, hdomg, hyl, hyr, t₁, t₂,
              by rw [hw₁.table]; exact hcomb, by rw [hylcm]; exact hc, by rw [hw₃.table]; exact .refl _⟩
          · obtain ⟨g, hg, h1, h2, h3, h4, v, v', hv1, hv2, hv3⟩ := hpu z hz
            exact ⟨g, by omega, h1, h2, h3, h4, v, v', hv1, hv2,
              by rw [hw₃.table]; exact hv3.trans hc₂⟩
        · intro g hg h1 h2
          by_cases hgl : g < pref.length
          · obtain ⟨y, hy, hy'⟩ := hcov g hgl h1 h2
            exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩
          · have : g = pref.length := by omega
            subst this
            exact ⟨y, List.mem_cons_self, hyl, hyr⟩
    · refine ⟨rfl, by rw [hq₁h]; exact id, by rw [hq₁h]; exact id, ?_, ?_, [], by simp [hq₁h],
        by simp, by simp⟩
      · rw [hw₅.table, hs₄t, hct, htab]; exact .refl _
      · rw [hw₅.support, hs₄s, hcsu, hs₁'.support]
    obtain ⟨hq₂r, hq₂w, hq₂o, hs₆t, hs₆s, pushed, hq₂h, hpu, hcov⟩ := igrp
    have hag' : Install.Agrees (orderLess context.order) (input s.table basis Q new).arity
        (context.order.cmp (input s.table basis Q new).arity) := by
      rw [← htab]; exact hag
    obtain ⟨hgsz, hgread⟩ := (input s.table basis Q new).groups_read
      (orderLess context.order) hv hag' hsize'
    rw [hPF] at hgsz hgread
    have hgl : (List.range' 0 (plan.groups.size / 12)).length =
        (input s.table basis Q new).firsts.length := by
      simp only [List.length_range', hgsz]; omega
    have hpl : (List.range' 0 (plan.products.size / 4)).length =
        (List.filter (input s.table basis Q new).product
          (List.range (input s.table basis Q new).leads.size)).length := by
      simp only [List.length_range', hpsz]; omega
    have hflag : ∀ g < (input s.table basis Q new).firsts.length,
        (¬ ((Packed.read .u32 plan.groups (3 * g + 2)).toNat % 2 == 1) = true ∧
          ¬ ((Packed.read .u32 plan.groups (3 * g + 2)).toNat / 2 % 2 == 1) = true) ↔
        (input s.table basis Q new).groupFlags (orderLess context.order) g = 0 := by
      intro g hg
      rw [(hgread g hg).2.2]
      have := (input s.table basis Q new).groupFlags_le (orderLess context.order) g
      simp only [beq_iff_eq]
      omega
    have hbits := fun p (hp : p < (input s.table basis Q new).leads.size) =>
      (input s.table basis Q new).flag_bits (orderLess context.order) hv hp
    rw [hPF] at hbits
    have hret := (input s.table basis Q new).retire_spec (orderLess context.order) hv
    rw [hPF] at hret
    -- the final active array
    have hfinal : ∀ (ret : Array Nat), (plan.retire < (considered Q new).size →
        ret.toList = ((List.range (considered Q new).size).filter
          fun p => plan.flags[p]! &&& 4 == 0).map fun p => (considered Q new)[p]!) →
        (if plan.retire < (considered Q new).size then ret else considered Q new).toList =
          ((List.range (considered Q new).size).filter
            fun p => !(input s.table basis Q new).divided p).map (fun p => (considered Q new)[p]!) := by
      intro ret hr
      have hc : (List.range (considered Q new).size).filter
          (fun p => plan.flags[p]! &&& 4 == 0) =
          (List.range (considered Q new).size).filter
            (fun p => !(input s.table basis Q new).divided p) := by
        apply List.filter_congr
        intro p hp
        exact (hbits p (by rw [hsz]; exact List.mem_range.1 hp)).2.2
      split
      · rename_i hlt; rw [hr hlt, hc]
      · rename_i hge
        have hnone : ∀ p < (considered Q new).size, (input s.table basis Q new).divided p = false := by
          intro p hp
          cases hd : (input s.table basis Q new).divided p
          · rfl
          · exfalso
            cases hf : (List.range (input s.table basis Q new).leads.size).find?
                (input s.table basis Q new).divided with
            | none =>
              rw [List.find?_eq_none] at hf
              exact absurd hd (by simpa using hf p (List.mem_range.2 (by rw [hsz]; exact hp)))
            | some q =>
              rw [hf] at hret
              have := List.mem_range.1 (List.mem_of_find?_eq_some hf)
              simp only [Option.getD_some] at hret
              rw [hsz] at this
              omega
        rw [List.filter_eq_self.2 (fun p hp => by
          simp [hnone p (List.mem_range.1 hp)])]
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
        exact (getElem!_pos _ _ (by simpa using h1)).symm
    -- the retained loop and the result
    obtain ⟨ret, s₈, hret', hs₈, rfl, rfl⟩ : ∃ (ret : Array Nat) (s₈ : Workspace), (plan.retire < (considered Q new).size →
        ret.toList = ((List.range (considered Q new).size).filter
          fun p => plan.flags[p]! &&& 4 == 0).map fun p => (considered Q new)[p]!) ∧
        WorkOnly s₆ s₈ ∧ s' = s₈ ∧
        Q' = PairQueue.mk q₂.heap q₂.resolved
          ((if plan.retire < (considered Q new).size then ret else considered Q new).push new)
          (new + 1) := by
      split at h
      next hlt =>
        obtain ⟨ret, s₇, hloop, h⟩ := bind_ok.1 h
        obtain ⟨_, s₈, hsp, h⟩ := bind_ok.1 h
        simp only [pure_ok] at h
        obtain ⟨hq, hs⟩ := h
        simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.div_one,
          Nat.sub_zero, Nat.add_sub_cancel] at hloop
        have il := forIn_inv (fun (pref : List Nat) (r : Array Nat) (t : Workspace) => r.toList = (pref.filter
            fun p => plan.flags[p]! &&& 4 == 0).map (fun p => (considered Q new)[p]!) ∧ t = s₆)
          ?_ ⟨by simp, rfl⟩ hloop
        · obtain ⟨hr, rfl⟩ := il
          refine ⟨ret, s₈, fun _ => by rw [hr, List.range_eq_range'], (spend_workOnly hsp).1,
            hs.symm, by rw [← hq]; simp only [hlt, ↓reduceIte]⟩
        · rintro pref x suff - r t res t' ⟨hr, rfl⟩ hb
          split at hb
          · rename_i hc
            simp only [pure_ok] at hb
            obtain ⟨rfl, rfl⟩ := hb
            simp [hr, List.filter_append, hc]
          · rename_i hc
            simp only [pure_ok] at hb
            obtain ⟨rfl, rfl⟩ := hb
            simp [hr, List.filter_append, hc]
      next hge =>
        obtain ⟨_, s₈, hsp, h⟩ := bind_ok.1 h
        simp only [pure_ok] at h
        obtain ⟨hq, hs⟩ := h
        exact ⟨#[], s₈, fun h => absurd h hge, (spend_workOnly hsp).1, hs.symm,
          by rw [← hq]; simp [hge]⟩
    have hrepl : ∀ j < (input s.table basis Q new).firsts.length,
        (input s.table basis Q new).rep (orderLess context.order) j < (considered Q new).size := by
      intro j hj
      rw [← hsz]; exact ((input s.table basis Q new).rep_spec (orderLess context.order) hj).1
    refine ⟨rfl, ?_, ?_, ?_, fun w => hq₂w w, fun o => hq₂o o, ?_, ?_⟩
    · simp only [Array.toList_push]
      rw [hfinal ret hret']
    · intro k
      simp only [hq₂r, hq₁r, hpl]
      constructor
      · rintro (hk | ⟨i, hi, rfl⟩)
        · exact .inl hk
        · refine .inr ⟨_, ?_, (List.mem_filter.1 (List.getElem_mem hi)).2, by rw [hpread i hi]⟩
          have := List.mem_range.1 (List.mem_filter.1 (List.getElem_mem hi)).1
          exact lt_of_lt_of_eq this hsz
      · rintro (hk | ⟨p, hp, hpp, rfl⟩)
        · exact .inl hk
        · have hmem : p ∈ List.filter (input s.table basis Q new).product
              (List.range (input s.table basis Q new).leads.size) :=
            List.mem_filter.2 ⟨List.mem_range.2 (by rw [hsz]; exact hp), hpp⟩
          obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.1 hmem
          exact .inr ⟨i, hi, by rw [hpread i hi, hip]⟩
    · refine ⟨pushed, hq₂h, ?_, ?_⟩
      · intro x hx
        obtain ⟨g, hg, h1, h2, h3, h4, v, v', hv1, hv2, hv3⟩ := hpu x hx
        rw [hgl] at hg
        rw [(hgread g hg).1] at h3 hv2
        refine ⟨g, hg, (hflag g hg).1 ⟨h1, h2⟩, h3, h4, v, v', hv1, ?_, ?_⟩
        · rw [h3]
          have hm : ∀ r < (considered Q new).size,
              ((considered Q new).map (lead basis))[r]! = lead basis (considered Q new)[r]! := by
            intro r hr
            rw [getElem!_pos _ _ (by simpa using hr), Array.getElem_map, getElem!_pos (considered Q new) _ hr]
          rw [hm _ (hrepl g hg)] at hv2
          exact hv2
        · rw [hs₈.table]; exact hv3
      · intro j hj hj0
        obtain ⟨h1, h2⟩ := (hflag j hj).2 hj0
        obtain ⟨x, hx, hl, hr⟩ := hcov j (by rw [hgl]; exact hj) h1 h2
        exact ⟨x, hx, by rw [hl, (hgread j hj).1], hr⟩
    · rw [hs₈.table]; exact hs₆t
    · rw [hs₈.support]; exact hs₆s

end HexGroebnerTheory.Refines.Coverage

/-- info: 'HexGroebnerTheory.Refines.Coverage.install_gm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Coverage.install_gm
