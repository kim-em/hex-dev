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

/-- The gap loop of the installation appends `[frontier, new)` to the active
indices and their leading monomials to the cached leads. -/
theorem gap_ok {f new : Nat} {basis : Array BasisElement} {A L : Array Nat}
    {r : Array Nat × Array Nat} {s s' : Workspace}
    (h : (forIn (m := Computation) [f:new] (A, L) fun i r =>
      pure (ForInStep.yield (r.1.push i, r.2.push (basis[i]!.polynomial.monomial 0)))).run.run s =
      (.ok r, s')) :
    r = (A ++ (List.range' f (new - f)).toArray,
      L ++ ((List.range' f (new - f)).map (lead basis)).toArray) ∧ s' = s := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.div_one,
    Nat.add_sub_cancel] at h
  have := forIn_inv (fun pref (r : Array Nat × Array Nat) t =>
    r = (A ++ pref.toArray, L ++ (pref.map (lead basis)).toArray) ∧ t = s) ?_
    ⟨by simp, rfl⟩ h
  · exact this
  · rintro pref x suff - r t res t' ⟨rfl, rfl⟩ hb
    simp only [pure_ok] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp [lead]

/-- The product phase resolves exactly row `new` of the plan, when it has any
product pair, and changes only statistics. -/
private theorem resolveRow_ok {limits : Limits} {queue q : PairQueue} {new : Nat}
    {plan : Native.Install.Plan} {s s' : Workspace}
    (h : (resolveRow limits queue new plan).run.run s = (.ok q, s')) :
    q.heap = queue.heap ∧ q.active = queue.active ∧ q.leads = queue.leads ∧
      q.frontier = queue.frontier ∧
      (∀ k, k ∈ q.resolved ↔ k ∈ queue.resolved ∨
        (plan.products ≠ 0 ∧ k.2 = new ∧ Native.Install.bit plan.row k.1 = true)) ∧
      s'.table = s.table ∧ s'.support = s.support := by
  unfold resolveRow at h
  split at h
  · rename_i hz
    simp only [pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [beq_iff_eq] at hz
    simp [hz]
  · rename_i hz
    simp only [beq_iff_eq] at hz
    simp only [bind_ok, modify_ok, pure_ok] at h
    obtain ⟨_, t, hsp, _, _, rfl, rfl, rfl⟩ := h
    have hw := (spend_workOnly hsp).1
    refine ⟨rfl, rfl, rfl, rfl, fun k => ?_, hw.table, hw.support⟩
    rw [mem_insertRow_iff]
    simp [hz]

/-- The retained positions and their leading monomials. -/
theorem keep_spec (flags : ByteArray) (A : Array Nat) (f : Nat → Nat) :
    (keep flags A (A.map f)).1.toList =
        ((List.range A.size).filter fun p => flags[p]! &&& 4 == 0).map (fun p => A[p]!) ∧
      (keep flags A (A.map f)).2 = (keep flags A (A.map f)).1.map f := by
  suffices ∀ k ≤ A.size,
      (Nat.fold k (fun p _ (r : Array Nat × Array Nat) =>
        if flags[p]! &&& 4 == 0 then (r.1.push A[p]!, r.2.push (A.map f)[p]!) else r)
        (#[], #[])).1.toList =
        ((List.range k).filter fun p => flags[p]! &&& 4 == 0).map (fun p => A[p]!) ∧
      (Nat.fold k (fun p _ (r : Array Nat × Array Nat) =>
        if flags[p]! &&& 4 == 0 then (r.1.push A[p]!, r.2.push (A.map f)[p]!) else r)
        (#[], #[])).2 =
      (Nat.fold k (fun p _ (r : Array Nat × Array Nat) =>
        if flags[p]! &&& 4 == 0 then (r.1.push A[p]!, r.2.push (A.map f)[p]!) else r)
        (#[], #[])).1.map f from this _ le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Nat.fold_succ]
    have hm : (A.map f)[k]! = f A[k]! := by
      rw [getElem!_pos _ k (by simp; omega), Array.getElem_map, getElem!_pos A k (by omega)]
    split
    · rename_i hc
      simp only [Array.toList_push, h1, List.range_succ, List.filter_append, List.map_append, hc,
        List.filter_cons_of_pos, List.filter_nil, List.map_cons, List.map_nil, h2, hm,
        Array.map_push, and_self]
    · rename_i hc
      refine ⟨?_, h2⟩
      rw [h1, List.range_succ, List.filter_append]
      simp [hc]

/-- The first satisfying position of a range, or its length, lies below the
length exactly when some position satisfies the test. -/
theorem find_getD_lt (n : Nat) (q : Nat → Bool) :
    ((List.range n).find? q).getD n < n ↔ (List.range n).any q = true := by
  cases hf : (List.range n).find? q with
  | none =>
    simp only [Option.getD_none, Nat.lt_irrefl, false_iff, Bool.not_eq_true]
    rw [List.find?_eq_none] at hf
    simpa using hf
  | some x =>
    simp only [Option.getD_some]
    have hx := List.mem_range.1 (List.mem_of_find?_eq_some hf)
    refine ⟨fun _ => List.any_eq_true.2 ⟨x, List.mem_range.2 hx, List.find?_some hf⟩, fun _ => hx⟩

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
  metadata := T.metadata
  leads := (considered Q new).map (lead basis)
  ids := considered Q new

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

* the plan input has valid geometry, and the new frontier is `new + 1`;
* if some considered leading monomial divides the new one, the active indices
  are the considered ones; otherwise they are the considered indices whose
  leading monomial the new one does not divide, then `new`; the cached leads
  are the leading monomials of the active indices;
* the resolved set gains exactly the product pairs `(act[p], new)`;
* the heap gains only pairs `(act[rep j], new)` for LCM groups `j` that are not
  dominated, at least one for each such group, each with its LCM interned by a
  successful `combine`;
* the heap stays well formed and ordered, the table changes only by LCM
  interning, and the support scratch is unchanged. -/
structure Installation (context : Context) (limits : Limits) (basis : Array BasisElement)
    (new : Nat) (Q : PairQueue) (s : Workspace) (Q' : PairQueue) (s' : Workspace) : Prop where
  frontier : Q'.frontier = new + 1
  valid : (input s.table basis Q new).Valid
  active : Q'.active.toList =
    if (List.range (considered Q new).size).any (input s.table basis Q new).divisor then
      (considered Q new).toList
    else ((List.range (considered Q new).size).filter
      fun p => !(input s.table basis Q new).divided p).map (fun p => (considered Q new)[p]!) ++ [new]
  leads : Q'.leads = Q'.active.map (lead basis)
  resolved : ∀ k, k ∈ Q'.resolved ↔ k ∈ Q.resolved ∨
    ∃ p < (considered Q new).size, (input s.table basis Q new).product p = true ∧
      k = ((considered Q new)[p]!, new)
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

/-- Semantics of Gebauer–Möller installation: with Gebauer–Möller enabled,
`new` at or beyond the frontier and the cached leads those of the active
indices, a successful `install` satisfies `Installation`. -/
theorem install_gm {context : Context} {limits : Limits} {Q Q' : PairQueue}
    {basis : Array BasisElement} {new : Nat} {s s' : Workspace}
    (hgm : limits.gebauerMoller = true) (hf : Q.frontier ≤ new)
    (hL : Q.leads = Q.active.map (lead basis))
    (hsize : (considered Q new).size ≤ 2 ^ 32)
    (h : (install context limits Q basis new).run.run s = (.ok Q', s')) :
    Installation context limits basis new Q s Q' s' := by
  unfold install at h
  simp only [hgm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    show ¬ new < Q.frontier by omega] at h
  simp only [bind_ok] at h
  obtain ⟨_, s₁, hs₁, r, s₂, hgap, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, h⟩ := h
  have hr : r = (considered Q new, (considered Q new).map (lead basis)) := by
    obtain ⟨rfl, -⟩ := Run.gap_ok hgap
    have hL0 : (if (Q.leads.size == Q.active.size) = true then Q.leads
        else Q.active.map fun i => basis[i]!.polynomial.monomial 0) = Q.active.map (lead basis) := by
      split
      · exact hL
      · rfl
    simp only [hL0, considered, Array.map_append, List.map_toArray]
  obtain ⟨-, rfl⟩ := Run.gap_ok hgap
  clear hgap
  subst hr
  dsimp only at h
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
    generalize hP : Native.Install.planWith _ _ _ _ _ _ _ _ _ = plan at h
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
      (input s.table basis Q new).valid_of_status (orderLess context.order)
        (by rw [hPF]; exact hstat)
    have hsz : (input s.table basis Q new).leads.size = (considered Q new).size := by
      simp [input]
    have hids : (input s.table basis Q new).ids = considered Q new := rfl
    have hsize' : (input s.table basis Q new).leads.size ≤ 2 ^ 32 := by rw [hsz]; exact hsize
    -- product resolutions
    obtain ⟨q₁, s₄, hprod, h⟩ := bind_ok.1 h
    obtain ⟨hq₁h, -, -, -, hq₁r', hs₄t, hs₄s⟩ := Run.resolveRow_ok hprod
    have hq₁r : ∀ k, k ∈ q₁.resolved ↔ k ∈ Q.resolved ∨
        ∃ p < (considered Q new).size, (input s.table basis Q new).product p = true ∧
          k = ((considered Q new)[p]!, new) := by
      intro k
      rw [hq₁r']
      have hrow := (input s.table basis Q new).row_spec (orderLess context.order) hv k.1
      have hcnt := (input s.table basis Q new).products_spec (orderLess context.order) hv
      rw [hPF] at hrow hcnt
      simp only [hsz, hids] at hrow
      constructor
      · rintro (hk | ⟨-, h2, h3⟩)
        · exact .inl hk
        · obtain ⟨p, hp, hpp, hpk⟩ := hrow.1 h3
          exact .inr ⟨p, hp, hpp, Prod.ext hpk.symm h2⟩
      · rintro (hk | ⟨p, hp, hpp, rfl⟩)
        · exact .inl hk
        · refine .inr ⟨?_, rfl, hrow.2 ⟨p, hp, hpp, rfl⟩⟩
          rw [hcnt]
          intro h0
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
          exact absurd hpp (by simpa using h0 p (List.mem_range.2 (by rw [hsz]; exact hp)))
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
            ¬ ((Packed.read .u32 plan.groups (3 * g + 2)).toNat / 2 % 2 == 1) = true ∧
            x.left = (considered Q new)[(Packed.read .u32 plan.groups (3 * g)).toNat]! ∧
            x.right = new ∧
            ∃ v v', Combines limits s.table v.table ∧
              (Computation.combine limits .lcm
                ((considered Q new).map (lead basis))[(Packed.read .u32 plan.groups (3 * g)).toNat]!
                (lead basis new)).run.run v = (.ok x.lcm, v') ∧ Combines limits v'.table t.table) ∧
          (∀ g < pref.length,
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
      · rename_i hdomg
        simp only [bind_ok, modify_ok, pure_ok] at hb
        obtain ⟨_, _, rfl, rfl, rfl⟩ := hb
        refine ⟨hres, hwf, hord, by simp only; rw [hw₁.table]; exact hcomb,
          by simp only; rw [hw₁.support]; exact hsup, pushed, hheap, ?_, ?_⟩
        · intro y hy
          obtain ⟨g, hg, h2, h3, h4, v, v', hv1, hv2, hv3⟩ := hpu y hy
          exact ⟨g, by omega, h2, h3, h4, v, v', hv1, hv2, by simp only; rw [hw₁.table]; exact hv3⟩
        · intro g hg h2
          by_cases hgl : g < pref.length
          · exact hcov g hgl h2
          · have : g = pref.length := by omega
            subst this; exact absurd hdomg h2
      · rename_i hdomg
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
          · exact ⟨pref.length, by omega, hdomg, hyl, hyr, t₁, t₂,
              by rw [hw₁.table]; exact hcomb, by rw [hylcm]; exact hc, by rw [hw₃.table]; exact .refl _⟩
          · obtain ⟨g, hg, h2, h3, h4, v, v', hv1, hv2, hv3⟩ := hpu z hz
            exact ⟨g, by omega, h2, h3, h4, v, v', hv1, hv2,
              by rw [hw₃.table]; exact hv3.trans hc₂⟩
        · intro g hg h2
          by_cases hgl : g < pref.length
          · obtain ⟨y, hy, hy'⟩ := hcov g hgl h2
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
    have hflag : ∀ g < (input s.table basis Q new).firsts.length,
        ¬ ((Packed.read .u32 plan.groups (3 * g + 2)).toNat / 2 % 2 == 1) = true ↔
        (input s.table basis Q new).groupFlags (orderLess context.order) g = 0 := by
      intro g hg
      rw [(hgread g hg).2.2]
      unfold Install.Input.groupFlags
      split <;> simp
    have hbits := fun p (hp : p < (input s.table basis Q new).leads.size) =>
      (input s.table basis Q new).flag_bits (orderLess context.order) hv hp
    rw [hPF] at hbits
    have hret := (input s.table basis Q new).retire_spec (orderLess context.order) hv
    have hred := (input s.table basis Q new).redundant_spec (orderLess context.order) hv
    rw [hPF, hsz] at hret hred
    have hredIff : plan.redundant < (considered Q new).size ↔
        (List.range (considered Q new).size).any (input s.table basis Q new).divisor = true := by
      rw [hred]; exact Run.find_getD_lt _ _
    have hfilt : (List.range (considered Q new).size).filter
        (fun p => plan.flags[p]! &&& 4 == 0) =
        (List.range (considered Q new).size).filter
          (fun p => !(input s.table basis Q new).divided p) := by
      apply List.filter_congr
      intro p hp
      exact (hbits p (by rw [hsz]; exact List.mem_range.1 hp)).2.2.1
    -- without retirement, the filter keeps every considered index
    have hnone : ¬ plan.retire < (considered Q new).size →
        ((List.range (considered Q new).size).filter
          fun p => !(input s.table basis Q new).divided p).map (fun p => (considered Q new)[p]!) =
        (considered Q new).toList := by
      intro hge
      have hnd : ∀ p < (considered Q new).size, (input s.table basis Q new).divided p = false := by
        intro p hp
        cases hd : (input s.table basis Q new).divided p
        · rfl
        · exfalso
          exact hge ((Run.find_getD_lt _ _).2 (List.any_eq_true.2
            ⟨p, List.mem_range.2 hp, hd⟩) |> fun h => by rw [hret]; exact h)
      rw [List.filter_eq_self.2 (fun p hp => by simp [hnd p (List.mem_range.1 hp)])]
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
      exact getElem!_pos _ _ (by simpa using h1)
    -- the final active array and leads
    obtain ⟨_, s₈, hsp₈, h⟩ := bind_ok.1 h
    have hs₈ := (spend_workOnly hsp₈).1
    generalize hK : (if (!decide (plan.redundant < (considered Q new).size) &&
        decide (plan.retire < (considered Q new).size)) = true then
        keep plan.flags (considered Q new) ((considered Q new).map (lead basis))
      else (considered Q new, (considered Q new).map (lead basis))) = K at h
    obtain ⟨ka, kl⟩ := K
    have hkl : kl = ka.map (lead basis) := by
      split at hK
      · have e := (Run.keep_spec plan.flags (considered Q new) (lead basis)).2
        rw [hK] at e; exact e
      · cases hK; rfl
    have hka : ¬ plan.redundant < (considered Q new).size →
        ka.toList = ((List.range (considered Q new).size).filter
          fun p => !(input s.table basis Q new).divided p).map (fun p => (considered Q new)[p]!) := by
      intro hnr
      split at hK
      · have e := (Run.keep_spec plan.flags (considered Q new) (lead basis)).1
        rw [hK] at e; rw [← hfilt]; exact e
      · rename_i hc
        have hge : ¬ plan.retire < (considered Q new).size := by simpa [hnr] using hc
        cases hK; exact (hnone hge).symm
    have hka' : plan.redundant < (considered Q new).size → ka = considered Q new := by
      intro hr
      split at hK
      · rename_i hc; simp [hr] at hc
      · cases hK; rfl
    have hrepl : ∀ j < (input s.table basis Q new).firsts.length,
        (input s.table basis Q new).rep (orderLess context.order) j < (considered Q new).size := by
      intro j hj
      rw [← hsz]; exact ((input s.table basis Q new).rep_spec (orderLess context.order) hj).1
    have hcommon : ∀ Q'' : PairQueue, Q''.heap = q₂.heap → Q''.resolved = q₂.resolved →
        Q''.frontier = new + 1 →
        Q''.active.toList = (if (List.range (considered Q new).size).any
          (input s.table basis Q new).divisor then (considered Q new).toList
          else ((List.range (considered Q new).size).filter
            fun p => !(input s.table basis Q new).divided p).map
              (fun p => (considered Q new)[p]!) ++ [new]) →
        Q''.leads = Q''.active.map (lead basis) →
        Installation context limits basis new Q s Q'' s₈ := by
      intro Q'' hh hres hfr hact hlds
      refine ⟨hfr, hv, hact, hlds, ?_, ?_, by rw [hh]; exact hq₂w, by rw [hh]; exact hq₂o,
        by rw [hs₈.table]; exact hs₆t, by rw [hs₈.support]; exact hs₆s⟩
      · intro k; rw [hres, hq₂r]; exact hq₁r k
      · refine ⟨pushed, by rw [hh]; exact hq₂h, ?_, ?_⟩
        · intro x hx
          obtain ⟨g, hg, h2, h3, h4, v, v', hv1, hv2, hv3⟩ := hpu x hx
          rw [hgl] at hg
          rw [(hgread g hg).1] at h3 hv2
          refine ⟨g, hg, (hflag g hg).1 h2, h3, h4, v, v', hv1, ?_, ?_⟩
          · rw [h3]
            have hm : ∀ r < (considered Q new).size,
                ((considered Q new).map (lead basis))[r]! = lead basis (considered Q new)[r]! := by
              intro r hr
              rw [getElem!_pos _ _ (by simpa using hr), Array.getElem_map,
                getElem!_pos (considered Q new) _ hr]
            rw [hm _ (hrepl g hg)] at hv2
            exact hv2
          · rw [hs₈.table]; exact hv3
        · intro j hj hj0
          obtain ⟨x, hx, hl, hr⟩ := hcov j (by rw [hgl]; exact hj) ((hflag j hj).2 hj0)
          exact ⟨x, hx, by rw [hl, (hgread j hj).1], hr⟩
    dsimp only at h
    split at h
    · rename_i hr
      simp only [pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      refine hcommon _ rfl rfl rfl ?_ hkl
      simp only [(hredIff.1 hr), ↓reduceIte, hka' hr]
    · rename_i hr
      simp only [pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      have hany : ¬ (List.range (considered Q new).size).any
          (input s.table basis Q new).divisor = true := fun h => hr (hredIff.2 h)
      refine hcommon _ rfl rfl rfl ?_ ?_
      · simp only [Array.toList_push, hany, Bool.false_eq_true, ↓reduceIte, hka hr]
      · simp only [hkl, Array.map_push]; rfl

end HexGroebnerTheory.Refines.Coverage

/-- info: 'HexGroebnerTheory.Refines.Coverage.install_gm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Coverage.install_gm
