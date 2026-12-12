/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Index.Find
import all HexGroebner.Reducer
public import Std.Do
meta import Std.Tactic.Do

@[expose] public section

/-! Soundness and completeness of divisor enumeration `ReducerIndex.divisors`
over a divisibility trie: every returned identifier is a nonzero basis element
whose leading monomial divides the query, and every dividing leading monomial
is represented among the returned identifiers. -/

namespace HexGroebnerTheory.Refines.Index
open Hex.Groebner

set_option linter.deprecated.syntax false in
open Std.Do in
/-- The edge scan pushes, in order, the children whose exponent is bounded. -/
theorem push_loop (e : ByteArray) (x : UInt64) (pending : Array Nat) {count : Nat}
    (hc : count ≤ e.size / 8) :
    (Id.run do
      let mut pending := pending
      for i in [:count] do
        if Packed.read .u32 e (2 * i) ≤ x then
          pending := pending.push (Packed.read .u32 e (2 * i + 1)).toNat
      return pending) = pending ++
        ((((edgeList e).take count).filter fun p => decide (p.1 ≤ x.toNat)).map (·.2)).toArray := by
  have h : Triple (m := Id) (do
      let mut pending := pending
      for i in [:count] do
        if Packed.read .u32 e (2 * i) ≤ x then
          pending := pending.push (Packed.read .u32 e (2 * i + 1)).toNat
      return pending) ⌜True⌝ (PostCond.noThrow fun p => ⌜p = pending ++
        ((((edgeList e).take count).filter fun p => decide (p.1 ≤ x.toNat)).map (·.2)).toArray⌝) := by
    mvcgen invariants
    · ⇓ (cursor, p) => ⌜p.toList = pending.toList ++
        ((((edgeList e).take cursor.prefix.length).filter fun p => decide (p.1 ≤ x.toNat)).map (·.2))⌝
    case vc1 =>
      rename_i pref cur suff hl p hle hp
      obtain ⟨rfl, hlt⟩ := range_cursor hl
      simp only [Array.toList_push, hp, List.length_append, List.length_singleton,
        take_edgeList _ (Nat.lt_of_lt_of_le hlt hc), List.filter_append, List.map_append,
        List.append_assoc]
      simp [UInt64.le_iff_toNat_le.mp hle]
    case vc2 =>
      rename_i pref cur suff hl p hle hp
      obtain ⟨rfl, hlt⟩ := range_cursor hl
      simp only [hp, List.length_append, List.length_singleton,
        take_edgeList _ (Nat.lt_of_lt_of_le hlt hc), List.filter_append, List.map_append]
      have := hle
      rw [UInt64.le_iff_toNat_le] at this
      simp
      omega
    case vc3 => simp
    case vc4 =>
      rename_i p hp
      apply Array.toList_inj.mp
      simpa [length_range] using hp
  exact h True.intro

namespace Graph

variable {G : Graph} {T T' : MonomialTable} {n m : Nat} {basis : Array BasisElement}
  {pre : Nat → Nat → Nat} {parent : Nat → Nat}

/-- Enumeration state invariant after `k` visits: frontier and prefix bounds,
correct collected identifiers, a closed visited set whose leaves have all been
collected, and exactly `k` visits until the stack empties. -/
def Collect (G : Graph) (T' : MonomialTable) (n : Nat) (basis : Array BasisElement) (m : Nat)
    (pre : Nat → Nat → Nat) (parent : Nat → Nat) (k : Nat) (pending result : Array Nat) : Prop :=
  ∃ S, Frontier G parent pending.toList S ∧
    Below G pre (fun i => (T'.exponent m i).toNat) (pending.toList ++ S) ∧
    (∀ c ∈ result, Answer T' n basis m (some c)) ∧
    Closed G n (fun i => (T'.exponent m i).toNat) pending.toList S ∧
    (∀ a ∈ S, ∀ c, G.reducer a = some c → c ∈ result) ∧
    (pending.isEmpty ∨ S.length = k)

theorem Collect.init (hs : G.Spec T n basis pre parent) :
    G.Collect T' n basis m pre parent 0 #[0] #[] :=
  ⟨[], Frontier.init hs, by simpa using Below.init hs, by simp, Closed.init, by simp, Or.inr rfl⟩

theorem Collect.reindex {k k' pending result}
    (h : G.Collect T' n basis m pre parent k pending result) (he : pending.isEmpty = true) :
    G.Collect T' n basis m pre parent k' pending result := by
  obtain ⟨S, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨S, h1, h2, h3, h4, h5, Or.inl he⟩

/-- Visiting a leaf collects its reducer. -/
theorem Collect.leaf (hs : G.Spec T n basis pre parent) (hT : Coherent T n) (hext : Extends T T')
    (hL : Leads T basis) {k pending result result'}
    (h : G.Collect T' n basis m pre parent k pending result) (hne : pending.isEmpty = false)
    (hd : n ≤ G.depth pending.back!)
    (hsome : ∀ c, G.reducer pending.back! = some c → result' = result.push c)
    (hnone : G.reducer pending.back! = none → result' = result) :
    G.Collect T' n basis m pre parent (k + 1) pending.pop result' := by
  obtain ⟨S, hf, hb, hr, hc, hcol, hk⟩ := h
  rw [toList_pop_back hne] at hf hb hc
  have hx := hf.lt pending.back! (by simp)
  have hsub : ∀ c ∈ result, c ∈ result' := by
    intro c hc'
    cases hred : G.reducer pending.back! with
    | none => rw [hnone hred]; exact hc'
    | some c' => rw [hsome c' hred]; exact Array.mem_push_of_mem _ hc'
  refine ⟨pending.back! :: S, by simpa using hf.step hs (List.nil_sublist _),
    by simpa using hb.step hs hx (List.nil_sublist _), ?_, hc.leaf hd, ?_, ?_⟩
  · intro c hc'
    cases hred : G.reducer pending.back! with
    | none => rw [hnone hred] at hc'; exact hr c hc'
    | some c' =>
      rw [hsome c' hred] at hc'
      rcases Array.mem_push.mp hc' with hc' | rfl
      · exact hr c hc'
      · exact hs.leaf_le hT hext hL hx hred (fun i hi => hb _ (by simp) i hi)
  · intro a ha c hac
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [hsome c hac]; simp
    · exact hsub c (hcol a ha c hac)
  · rcases hk with hk | hk
    · simp [hne] at hk
    · right; simp [hk]

/-- Visiting an inner node pushes its children bounded by the query. -/
theorem Collect.expand (hs : G.Spec T n basis pre parent) {k pending result}
    (h : G.Collect T' n basis m pre parent k pending result) (hne : pending.isEmpty = false)
    (hd : G.depth pending.back! ≠ n) :
    G.Collect T' n basis m pre parent (k + 1)
      (pending.pop ++ (kids G (fun i => (T'.exponent m i).toNat) pending.back!).toArray) result := by
  obtain ⟨S, hf, hb, hr, hc, hcol, hk⟩ := h
  rw [toList_pop_back hne] at hf hb hc
  have hx := hf.lt pending.back! (by simp)
  refine ⟨pending.back! :: S, by simpa using hf.step hs (kids_sublist _ _ _),
    by simpa using hb.step hs hx (List.Sublist.refl _), hr, by simpa using hc.expand, ?_, ?_⟩
  · intro a ha c hac
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact absurd (hs.reducer _ hx c hac).1 hd
    · exact hcol a ha c hac
  · right
    rcases hk with hk | hk
    · simp [hne] at hk
    · simp [hk]

/-- A completed enumeration is sound and represents every dividing leading
monomial. -/
theorem Collect.answer (hs : G.Spec T n basis pre parent) (hT : Coherent T n)
    (hext : Extends T T') (hL : Leads T basis) {pending result}
    (h : G.Collect T' n basis m pre parent G.size pending result) :
    (∀ c ∈ result, Answer T' n basis m (some c)) ∧
      ∀ r, Nonzero basis r → mono T' n (lead basis r) ≤ mono T' n m →
        ∃ c ∈ result, mono T' n (lead basis c) = mono T' n (lead basis r) := by
  obtain ⟨S, hf, hb, hr, hc, hcol, hk⟩ := h
  refine ⟨hr, ?_⟩
  have hP : pending.toList = [] := by
    rcases hk with hk | hk
    · simpa using hk
    · exact hf.empty hk
  rw [hP] at hf hc
  intro r hr' hle
  obtain ⟨a, ha, hd, hsome, hpre⟩ := hs.complete r hr'
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hsome
  have haS := hs.visited hf hc a ha (fun i hi => by
    rw [hd] at hi
    rw [hpre i hi, ← lead_exponent hT hext hL hr' hi]
    exact (mono_le_iff T' n _ _).mp hle i hi)
  obtain ⟨-, hnz', hpre'⟩ := hs.reducer a ha c hc'
  refine ⟨c, hcol a haS c hc', mono_eq_of _ _ _ _ _ fun i hi => ?_⟩
  rw [lead_exponent hT hext hL hnz' hi, lead_exponent hT hext hL hr' hi, ← hpre i hi,
    ← hpre' i hi]

end Graph

/-- Correct result of divisor enumeration for `m`: sound identifiers, and a
representative of every dividing leading monomial. -/
def Enumerates (T : MonomialTable) (n : Nat) (basis : Array BasisElement) (m : Nat)
    (ks : Array Nat) : Prop :=
  (∀ c ∈ ks, Nonzero basis c ∧ mono T n (lead basis c) ≤ mono T n m) ∧
    ∀ r, Nonzero basis r → mono T n (lead basis r) ≤ mono T n m →
      ∃ c ∈ ks, mono T n (lead basis c) = mono T n (lead basis r)

private theorem collect_answer {index : ReducerIndex} {basis : Array BasisElement}
    {T T' : MonomialTable} {n arity monomial maxWork : Nat}
    {pre : Nat → Nat → Nat} {parent : Nat → Nat}
    (hs : (Graph.ofNodes index.nodes).Spec T n basis pre parent) (hn : arity = n)
    (hT : Coherent T n) (hext : Extends T T') (hL : Leads T basis) :
    ∀ fuel k pending result work, k + fuel = index.nodes.size →
      (Graph.ofNodes index.nodes).Collect T' n basis monomial pre parent k pending result →
      work ≤ (ReducerIndex.collect arity index T' monomial maxWork fuel pending result work).2 ∧
      ∀ ks, (ReducerIndex.collect arity index T' monomial maxWork fuel pending result work).1 =
        .ok ks → Enumerates T' n basis monomial ks := by
  intro fuel
  induction fuel with
  | zero =>
    intro k pending result work hk h
    simp only [ReducerIndex.collect, Nat.add_zero] at hk ⊢
    subst hk
    refine ⟨Nat.le_refl _, fun ks hks => ?_⟩
    cases hks
    exact (h.answer hs hT hext hL)
  | succ fuel ih =>
    intro k pending result work hk h
    simp only [ReducerIndex.collect]
    by_cases he : pending.isEmpty
    · simp only [he, ite_true]
      refine ⟨Nat.le_refl _, fun ks hks => ?_⟩
      cases hks
      exact ((h.reindex (k' := (Graph.ofNodes index.nodes).size) he).answer hs hT hext hL)
    have hne : pending.isEmpty = false := by simpa using he
    simp only [hne, Bool.false_eq_true, ite_false]
    by_cases hw : work + 1 > maxWork
    · simp only [hw, ite_true]
      exact ⟨Nat.le_refl _, fun ks hks => by cases hks⟩
    simp only [hw, ite_false]
    by_cases hd : (index.nodes[pending.back!]!.depth == arity) = true
    · simp only [hd, ite_true]
      have L := h.leaf hs hT hext hL hne (Nat.le_of_eq ((beq_iff_eq.mp hd).trans hn).symm)
        (result' := match index.nodes[pending.back!]!.reducer with
          | some reducer => result.push reducer
          | _ => result)
        (fun c hc => by simp only [Graph.ofNodes] at hc; simp [hc])
        (fun hc => by simp only [Graph.ofNodes] at hc; simp [hc])
      have := ih (k + 1) pending.pop _ (work + 1) (by omega) L
      exact ⟨Nat.le_trans (Nat.le_succ _) this.1, this.2⟩
    · simp only [hd, Bool.false_eq_true, ite_false]
      by_cases hc : work + 1 + index.nodes[pending.back!]!.edges.size / 8 > maxWork
      · simp only [hc, ite_true]
        exact ⟨Nat.le_succ _, fun ks hks => by cases hks⟩
      simp only [hc, ite_false]
      rw [push_loop _ _ _ (Nat.le_refl _), take_edgeList_all]
      have L := h.expand hs hne (fun h' => hd (beq_iff_eq.mpr (h'.trans hn.symm)))
      have := ih (k + 1) _ result (work + 1 + index.nodes[pending.back!]!.edges.size / 8)
        (by omega) L
      exact ⟨Nat.le_trans (by omega) this.1, this.2⟩

private theorem divisors_run (context : Context) (limits : Limits) (index : ReducerIndex)
    (monomial : Nat) (s : Workspace) :
    (ReducerIndex.divisors context limits index monomial).run s =
      ((ReducerIndex.collect context.variables index s.table monomial limits.work
          index.nodes.size #[0] #[] s.statistics.work).1,
        { s with statistics.work := (ReducerIndex.collect context.variables index s.table monomial
          limits.work index.nodes.size #[0] #[] s.statistics.work).2 }) := rfl

/-- Divisor enumeration changes only the work counter, which does not decrease. -/
theorem divisors_charges {context : Context} {limits : Limits} {index : ReducerIndex}
    {monomial : Nat} {s s' : Workspace} {r : Except ComputeError (Array Nat)}
    {basis : Array BasisElement} {T : MonomialTable} {n : Nat} {pre : Nat → Nat → Nat}
    {parent : Nat → Nat}
    (hs : (Graph.ofNodes index.nodes).Spec T n basis pre parent) (hn : context.variables = n)
    (hT : Coherent T n) (hext : Extends T s.table) (hL : Leads T basis)
    (h : (ReducerIndex.divisors context limits index monomial).run s = (r, s')) :
    Charges s s' ∧ s'.statistics.allocatedBytes = s.statistics.allocatedBytes := by
  rw [divisors_run] at h
  cases h
  have := (collect_answer (maxWork := limits.work) (monomial := monomial) hs hn hT hext hL
    index.nodes.size 0 #[0] #[] s.statistics.work (by omega) (Graph.Collect.init hs)).1
  exact ⟨⟨rfl, rfl, this, Nat.le_refl _, rfl⟩, rfl⟩

/-- Every identifier returned by `divisors` is a nonzero basis element whose
leading monomial divides the query, and every nonzero basis element whose
leading monomial divides the query has its leading monomial represented. -/
theorem divisors_answer {context : Context} {limits : Limits} {index : ReducerIndex}
    {monomial : Nat} {s s' : Workspace} {ks : Array Nat}
    {basis : Array BasisElement} {T : MonomialTable} {n : Nat} {pre : Nat → Nat → Nat}
    {parent : Nat → Nat}
    (hs : (Graph.ofNodes index.nodes).Spec T n basis pre parent) (hn : context.variables = n)
    (hT : Coherent T n) (hext : Extends T s.table) (hL : Leads T basis)
    (h : (ReducerIndex.divisors context limits index monomial).run s = (.ok ks, s')) :
    Enumerates s.table n basis monomial ks := by
  rw [divisors_run] at h
  have := (collect_answer (maxWork := limits.work) (monomial := monomial) hs hn hT hext hL
    index.nodes.size 0 #[0] #[] s.statistics.work (by omega) (Graph.Collect.init hs)).2
  exact this ks (congrArg Prod.fst h)

end HexGroebnerTheory.Refines.Index
namespace HexGroebnerTheory.Refines.Index
open Hex.Groebner

/-- When nonzero basis elements have pairwise distinct leading monomials, as
in an F4 basis, enumeration returns every dividing basis position itself. -/
theorem Enumerates.mem {T : MonomialTable} {n : Nat} {basis : Array BasisElement} {m : Nat}
    {ks : Array Nat} (h : Enumerates T n basis m ks)
    (hinj : ∀ a b, Nonzero basis a → Nonzero basis b →
      mono T n (lead basis a) = mono T n (lead basis b) → a = b)
    {r : Nat} (hr : Nonzero basis r) (hle : mono T n (lead basis r) ≤ mono T n m) : r ∈ ks := by
  obtain ⟨c, hc, heq⟩ := h.2 r hr hle
  rwa [← hinj c r (h.1 c hc).1 hr heq]

end HexGroebnerTheory.Refines.Index

/-- info: 'HexGroebnerTheory.Refines.Index.divisors_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Index.divisors_answer

/-- info: 'HexGroebnerTheory.Refines.Index.divisors_charges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Index.divisors_charges
