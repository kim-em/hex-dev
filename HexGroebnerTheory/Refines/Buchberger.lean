/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.Pairs
import all HexGroebner.Runtime
public import HexGroebnerTheory.Refines.Queue

@[expose] public section

/-! Run semantics of Buchberger pair installation.

`PairQueue.install` takes the Buchberger route when Gebauer–Möller is disabled
or the new index lies below the eligibility frontier. For each `i < new` the
route either finds the two leading monomials coprime (`CoprimeTest`, sound over
a coherent table by `CoprimeTest.sound`) and resolves `key i new`, or interns
the LCM by `combine` and queues `Buchberger.pair`. `install_buchberger` records
the run as a sequence of workspaces with one `Buchberger.Step` per index; the heap
gains exactly the queued pairs and the resolved set exactly the coprime keys.
The `combine` call is kept abstract: each queued LCM is the identifier returned
by a successful `combine` run from a workspace with the step's table. -/

namespace HexGroebnerTheory.Refines.Queue
open Hex.Groebner Hex.Groebner.PairQueue PairHeap

/-- The executable coprimality test of two monomial identifiers: disjoint cached
support masks, or no coordinate below the arity at which both exponents are
nonzero. -/
def CoprimeTest (table : MonomialTable) (a b : Nat) : Prop :=
  table.mask a &&& table.mask b = 0 ∨ ∀ i < table.arity, table.exponent a i = 0 ∨ table.exponent b i = 0

private theorem scan_id (bad : Nat → Bool) (l : List Nat) :
    (forIn (m := Id) l ((none : Option Bool), ()) fun i _ =>
      if bad i = true then pure (ForInStep.done (some false, ()))
      else pure (ForInStep.yield (none, ()))) =
    (if l.any bad then (some false, ()) else (none, ())) := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : bad x <;> (simp [List.forIn_cons, h, ih]; try rfl)

private theorem coprime_iff (table : MonomialTable) (a b : Nat) :
    coprime table a b = true ↔ CoprimeTest table a b := by
  unfold coprime CoprimeTest
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  simp only [scan_id]
  by_cases hm : table.mask a &&& table.mask b = 0
  · simp only [hm, beq_self_eq_true, ↓reduceIte, true_or, iff_true]
    rfl
  · simp only [hm, beq_iff_eq, false_or, ↓reduceIte]
    split
    · rename_i hany
      simp only [List.any_eq_true, List.mem_range'_1, Bool.and_eq_true, bne_iff_ne] at hany
      obtain ⟨i, ⟨-, hi⟩, ha, hb⟩ := hany
      change false = true ↔ _
      simp only [Bool.false_eq_true, false_iff, not_forall, not_or]
      exact ⟨i, by omega, ha, hb⟩
    · rename_i hany
      simp only [List.any_eq_true, List.mem_range'_1, Bool.and_eq_true, bne_iff_ne,
        not_exists, not_and] at hany
      change true = true ↔ _
      simp only [true_iff]
      intro i hi
      by_cases ha : table.exponent a i = 0
      · exact .inl ha
      · exact .inr (Decidable.byContradiction fun hb => hany i ⟨by omega, by omega⟩ ha hb)

private theorem fold_bit {n : Nat} (v : Hex.Mono n) (j : Nat) (l : List (Fin n)) (init : UInt64)
    (h : init.toNat.testBit j = true ∨ ∃ i ∈ l, v[i] ≠ 0 ∧ i.val % 64 = j) (hj : j < 64) :
    (l.foldl (fun mask i => if v[i] ≠ 0 then
      mask ||| ((1 : UInt64) <<< (i.val % 64).toUInt64) else mask) init).toNat.testBit j = true := by
  induction l generalizing init with
  | nil =>
    rcases h with h | ⟨_, h, _⟩
    · exact h
    · simp at h
  | cons x l ih =>
    rw [List.foldl_cons]
    apply ih
    have hor : ∀ m : UInt64, m.toNat.testBit j = true →
        (m ||| ((1 : UInt64) <<< (x.val % 64).toUInt64)).toNat.testBit j = true := by
      intro m hm
      rw [UInt64.toNat_or, Nat.testBit_or, hm, Bool.true_or]
    rcases h with h | ⟨i, hi, hv, rfl⟩
    · left
      split
      · exact hor _ h
      · exact h
    · rcases List.mem_cons.1 hi with rfl | hi
      · left
        simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftLeft]
        have h64 : (i.val % 64).toUInt64.toNat % 64 = i.val % 64 := by
          simp only [Nat.toUInt64, UInt64.toNat_ofNat']
          omega
        rw [h64, UInt64.toNat_one, Nat.one_shiftLeft, Nat.mod_eq_of_lt
          (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))), Nat.testBit_two_pow_self,
          Bool.or_true]
      · exact .inr ⟨i, hi, hv, rfl⟩

/-- A nonzero coordinate sets its bit in the support mask. -/
private theorem maskOf_bit {n : Nat} (v : Hex.Mono n) (i : Fin n) (h : v[i] ≠ 0) :
    (maskOf v).toNat.testBit (i.val % 64) = true :=
  fold_bit v _ _ 0 (.inr ⟨i, List.mem_finRange i, h, rfl⟩) (Nat.mod_lt _ (by decide))

/-- Soundness of the coprimality test over a coherent table: no coordinate has
both exponents nonzero. -/
theorem CoprimeTest.sound {T : MonomialTable} {n a b : Nat} (hT : Coherent T n)
    (ha : a < T.count) (hb : b < T.count) (h : CoprimeTest T a b) :
    ∀ i < n, T.exponent a i = 0 ∨ T.exponent b i = 0 := by
  rcases h with h | h
  · intro i hi
    by_contra hne
    simp only [not_or] at hne
    have hva : (vec T n a)[(⟨i, hi⟩ : Fin n)] ≠ 0 := by
      simp only [vec, Fin.getElem_fin, Hex.Vector.getElem_ofFn']
      intro h0; exact hne.1 (UInt64.toNat_inj.1 (by simpa using h0))
    have hvb : (vec T n b)[(⟨i, hi⟩ : Fin n)] ≠ 0 := by
      simp only [vec, Fin.getElem_fin, Hex.Vector.getElem_ofFn']
      intro h0; exact hne.2 (UInt64.toNat_inj.1 (by simpa using h0))
    have bita := maskOf_bit _ _ hva
    have bitb := maskOf_bit _ _ hvb
    rw [← hT.mask a ha] at bita
    rw [← hT.mask b hb] at bitb
    have := congrArg (fun m : UInt64 => m.toNat.testBit (i % 64)) h
    simp only [UInt64.toNat_and, Nat.testBit_and, bita, bitb, Bool.and_self,
      UInt64.toNat_zero, Nat.zero_testBit] at this
    exact Bool.noConfusion this
  · rw [hT.arity] at h
    exact h

/-- The pair queued by Buchberger installation for `i` against `new`, given the
LCM identifier `lcm` and the table after interning it. -/
def Buchberger.pair (limits : Limits) (basis : Array BasisElement) (new i lcm : Nat)
    (table : MonomialTable) : CriticalPair :=
  { left := i, right := new, lcm := lcm,
    sugar := max (basis[i]!.sugar + table.degree lcm - table.degree (lead basis i))
      (basis[new]!.sugar + table.degree lcm - table.degree (lead basis new)),
    priority := match limits.scheduling with
      | .degree => table.degree lcm
      | .sugar => max (basis[i]!.sugar + table.degree lcm - table.degree (lead basis i))
          (basis[new]!.sugar + table.degree lcm - table.degree (lead basis new)) }

/-- One Buchberger installation step for basis index `i` against `new`, from
workspace `u` to `u'`, queueing `out`. Either the two leading monomials pass the
coprimality test, nothing is queued and the table is unchanged; or they fail it,
the LCM is the identifier returned by `combine` from a workspace with the same
table, and the queued pair is `Buchberger.pair` over the table after `combine`. -/
def Buchberger.Step (limits : Limits) (basis : Array BasisElement) (new i : Nat) (u u' : Workspace) :
    Option CriticalPair → Prop
  | none => CoprimeTest u.table (lead basis i) (lead basis new) ∧ u'.table = u.table
  | some p => ¬ CoprimeTest u.table (lead basis i) (lead basis new) ∧
      ∃ v v' lcm, v.table = u.table ∧
        (Computation.combine limits .lcm (lead basis i) (lead basis new)).run.run v =
          (.ok lcm, v') ∧
        u'.table = v'.table ∧ p = Buchberger.pair limits basis new i lcm v'.table

open PairHeap in
/-- The contract of a successful Buchberger installation of `new` from
`(queue, s)` to `(queue', s')`: a run `st` of workspaces through the steps
`i < new`, each with its `Buchberger.Step` outcome `out i`. The heap gains exactly
the queued pairs and the resolved set gains exactly the keys of coprime steps. -/
structure Buchberger.Installation (limits : Limits) (basis : Array BasisElement) (new : Nat)
    (queue : PairQueue) (s : Workspace) (queue' : PairQueue) (s' : Workspace) : Prop where
  active : queue'.active = queue.active
  leads : queue'.leads = queue.leads
  frontier : queue'.frontier = queue.frontier
  support : s'.support = s.support
  wf : WF queue.heap → WF queue'.heap
  ordered : Ordered queue.heap → Ordered queue'.heap
  run : ∃ (st : Nat → Workspace) (out : Nat → Option CriticalPair),
    st 0 = s ∧ st new = s' ∧
    (∀ i < new, Buchberger.Step limits basis new i (st i) (st (i + 1)) (out i)) ∧
    toMultiset queue'.heap =
      toMultiset queue.heap + (((List.range new).filterMap out : List CriticalPair) :
        Multiset CriticalPair) ∧
    ∀ k, k ∈ queue'.resolved ↔ k ∈ queue.resolved ∨ ∃ i < new, out i = none ∧ k = key i new

private theorem combine_support {limits : Limits} {operation : MonomialTable.Operation}
    {a b lcm : Nat} {v v' : Workspace}
    (h : (Computation.combine limits operation a b).run.run v = (.ok lcm, v')) :
    v'.support = v.support := by
  simp only [Computation.combine, Computation.tableResult] at h
  obtain rfl := congrArg Prod.snd h
  simp only [ExceptT.run, ExceptT.mk, StateT.run]
  split <;> rfl

private theorem range_split {n : Nat} {pref suff : List Nat} {x : Nat}
    (h : List.range' 0 n = pref ++ x :: suff) : x = pref.length ∧ pref.length < n := by
  have hlen := congrArg List.length h
  simp only [List.length_range', List.length_append, List.length_cons] at hlen
  have hx := congrArg (fun l => l[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero] at hx
  rw [List.getElem?_range' (by omega)] at hx
  simp only [Option.some.injEq] at hx
  omega

private theorem installBuchberger_ok {context : Context} {limits : Limits}
    {queue queue' : PairQueue} {basis : Array BasisElement} {new : Nat} {s s' : Workspace}
    (h : (installBuchberger context limits queue basis new).run.run s = (.ok queue', s')) :
    Buchberger.Installation limits basis new queue s queue' s' := by
  unfold installBuchberger at h
  simp only [bind_ok] at h
  obtain ⟨q, t, hloop, hfin⟩ := h
  simp only [pure_ok] at hfin
  obtain ⟨rfl, rfl⟩ := hfin
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at hloop
  have inv := forIn_inv (fun pref (qu : PairQueue) t =>
      qu.active = queue.active ∧ qu.leads = queue.leads ∧ qu.frontier = queue.frontier ∧
      t.support = s.support ∧
      (WF queue.heap → WF qu.heap) ∧ (Ordered queue.heap → Ordered qu.heap) ∧
      ∃ (st : Nat → Workspace) (out : Nat → Option CriticalPair),
        st 0 = s ∧ st pref.length = t ∧
        (∀ i < pref.length, Buchberger.Step limits basis new i (st i) (st (i + 1)) (out i)) ∧
        toMultiset qu.heap =
          toMultiset queue.heap + (((List.range pref.length).filterMap out : List CriticalPair) :
            Multiset CriticalPair) ∧
        ∀ k, k ∈ qu.resolved ↔ k ∈ queue.resolved ∨
          ∃ i < pref.length, out i = none ∧ k = key i new) ?_
    ⟨rfl, rfl, rfl, rfl, id, id, fun _ => s, fun _ => none, rfl, rfl, by simp, by simp, by simp⟩ hloop
  · clear hloop
    obtain ⟨hact, hlds, hfro, hsup, hwf, hord, st, out, h0, hn, hsteps, hheap, hres⟩ := inv
    simp only [List.length_range'] at hn hsteps hheap hres
    exact ⟨hact, hlds, hfro, hsup, hwf, hord, st, out, h0, hn, hsteps, hheap, hres⟩
  · rintro pref x suff hxs qu t res t' ⟨hact, hlds, hfro, hsup, hwf, hord, st, out, h0, hj,
      hsteps, hheap, hres⟩ hbody
    clear hloop
    obtain ⟨rfl, hlt⟩ := range_split hxs
    simp only [bind_ok, get_ok] at hbody
    obtain ⟨_, _, ⟨rfl, rfl⟩, hbody⟩ := hbody
    split at hbody
    · simp only [bind_ok, throw_ok, false_and, exists_false] at hbody
    simp only [bind_ok, set_ok, get_ok] at hbody
    obtain ⟨_, t₁, rfl, _, t₂, hsp, _, _, ⟨rfl, rfl⟩, hbody⟩ := hbody
    have htab₂ : t₂.table = t.table := (spend_workOnly hsp).1.table
    have hsup₂ : t₂.support = s.support := (spend_workOnly hsp).1.support.trans hsup
    have hext : ∀ i < pref.length + 1, ∀ (st' : Nat → Workspace) (out' : Nat → Option CriticalPair),
        (∀ k ≤ pref.length, st' k = st k) → (∀ k < pref.length, out' k = out k) →
        i < pref.length → Buchberger.Step limits basis new i (st' i) (st' (i + 1)) (out' i) := by
      intro i _ st' out' hst hout hi
      rw [hst i (by omega), hst (i + 1) (by omega), hout i hi]
      exact hsteps i hi
    have hfm : ∀ (out' : Nat → Option CriticalPair), (∀ k < pref.length, out' k = out k) →
        (List.range (pref.length + 1)).filterMap out' =
          (List.range pref.length).filterMap out ++ (out' pref.length).toList := by
      intro out' hout
      rw [List.range_succ, List.filterMap_append,
        List.filterMap_congr rfl (fun k hk => hout k (List.mem_range.1 hk))]
      simp only [List.filterMap_cons, List.filterMap_nil]
      cases out' pref.length <;> rfl
    have hnew : ∀ (T : Workspace) (o : Option CriticalPair), ∃ (st' : Nat → Workspace)
        (out' : Nat → Option CriticalPair), (∀ k ≤ pref.length, st' k = st k) ∧
        st' (pref.length + 1) = T ∧ (∀ k < pref.length, out' k = out k) ∧ out' pref.length = o :=
      fun T o => ⟨fun k => if k = pref.length + 1 then T else st k,
        fun k => if k = pref.length then o else out k,
        fun k hk => by simp only [show k ≠ pref.length + 1 by omega, ↓reduceIte], by simp,
        fun k hk => by simp only [show k ≠ pref.length by omega, ↓reduceIte], by simp⟩
    split at hbody
    · rename_i hcop
      rw [coprime_iff] at hcop
      simp only [bind_ok, modify_ok, pure_ok] at hbody
      obtain ⟨q', t₃, hr, _, t₄, h₄, rfl, rfl⟩ := hbody
      obtain ⟨rfl, hw₃, -⟩ := resolve_ok hr
      obtain ⟨st', out', hst, hst₁, hout, hout₁⟩ := hnew t₄ none
      refine ⟨hact, hlds, hfro, by rw [← h₄]; exact hw₃.support.trans hsup₂, hwf, hord, st', out',
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [hst 0 (Nat.zero_le _), h0]
      · simpa using hst₁
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hil : i < pref.length
        · exact hext i hi _ _ hst hout hil
        · have : i = pref.length := by omega
          subst this
          rw [hst _ le_rfl, hst₁, hout₁, hj]
          refine ⟨by rw [htab₂] at hcop; exact hcop, ?_⟩
          rw [← h₄]
          change t₃.table = t.table
          rw [hw₃.table, htab₂]
      · simp only [List.length_append, List.length_singleton]
        rw [hfm _ hout, hout₁]
        simp [hheap]
      · intro k
        simp only [List.length_append, List.length_singleton, mem_insert_iff, hres]
        constructor
        · rintro (rfl | h | ⟨i, hi, hout', rfl⟩)
          · exact .inr ⟨pref.length, by omega, hout₁, rfl⟩
          · exact .inl h
          · exact .inr ⟨i, by omega, by rw [hout i hi]; exact hout', rfl⟩
        · rintro (h | ⟨i, hi, hout', rfl⟩)
          · exact .inr (.inl h)
          · by_cases hil : i = pref.length
            · exact .inl (by rw [hil])
            · rw [hout i (by omega)] at hout'
              exact .inr (.inr ⟨i, by omega, hout', rfl⟩)
    · rename_i hcop
      rw [coprime_iff] at hcop
      simp only [bind_ok, get_ok, pure_ok] at hbody
      obtain ⟨lcm, t₃, hcomb, _, _, ⟨rfl, rfl⟩, q', t₄, hpush, rfl, rfl⟩ := hbody
      obtain ⟨hpm, hpo, hpw⟩ := push_heap hpush
      obtain ⟨rfl, hw₄, -⟩ := push_ok hpush
      obtain ⟨st', out', hst, hst₁, hout, hout₁⟩ :=
        hnew t₄ (some (Buchberger.pair limits basis new pref.length lcm t₃.table))
      refine ⟨hact, hlds, hfro, hw₄.support.trans ((combine_support hcomb).trans hsup₂),
        fun w => hpw (hwf w), fun o => hpo (hord o), st', out', ?_, ?_, ?_, ?_, ?_⟩
      · rw [hst 0 (Nat.zero_le _), h0]
      · simpa using hst₁
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hil : i < pref.length
        · exact hext i hi _ _ hst hout hil
        · have : i = pref.length := by omega
          subst this
          rw [hst _ le_rfl, hst₁, hout₁, hj]
          exact ⟨by rw [htab₂] at hcop; exact hcop, t₂, t₃, lcm, htab₂, hcomb, hw₄.table, rfl⟩
      · simp only [List.length_append, List.length_singleton]
        rw [hfm _ hout, hout₁, hpm, hheap]
        simp only [Option.toList_some, ← Multiset.coe_add, ← Multiset.singleton_add,
          Multiset.coe_singleton]
        change {Buchberger.pair limits basis new pref.length lcm t₃.table} + _ = _
        ac_rfl
      · intro k
        simp only [List.length_append, List.length_singleton, hres]
        constructor
        · rintro (h | ⟨i, hi, hout', rfl⟩)
          · exact .inl h
          · exact .inr ⟨i, by omega, by rw [hout i hi]; exact hout', rfl⟩
        · rintro (h | ⟨i, hi, hout', rfl⟩)
          · exact .inl h
          · by_cases hil : i = pref.length
            · rw [hil, hout₁] at hout'; cases hout'
            · rw [hout i (by omega)] at hout'
              exact .inr ⟨i, by omega, hout', rfl⟩

/-- Semantics of Buchberger installation through `install`: without
Gebauer–Möller, or when `new` lies below the eligibility frontier, a successful
`install` satisfies `Buchberger.Installation`. -/
theorem install_buchberger {context : Context} {limits : Limits} {queue queue' : PairQueue}
    {basis : Array BasisElement} {new : Nat} {s s' : Workspace}
    (hroute : limits.gebauerMoller = false ∨ new < queue.frontier)
    (h : (install context limits queue basis new).run.run s = (.ok queue', s')) :
    Buchberger.Installation limits basis new queue s queue' s' := by
  unfold install at h
  split at h
  · exact installBuchberger_ok h
  · rename_i hgm
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hgm
    have hf : new < queue.frontier := by
      rcases hroute with h' | h'
      · rw [hgm] at h'; cases h'
      · exact h'
    simp only [hf, ↓reduceIte] at h
    exact installBuchberger_ok h

end HexGroebnerTheory.Refines.Queue

/-- info: 'HexGroebnerTheory.Refines.Queue.CoprimeTest.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Queue.CoprimeTest.sound
/-- info: 'HexGroebnerTheory.Refines.Queue.install_buchberger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Queue.install_buchberger
