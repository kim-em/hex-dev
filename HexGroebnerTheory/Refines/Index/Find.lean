/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Index.Trie
public import HexGroebnerTheory.Refines.Index.Bytes
import all HexGroebner.Reducer
public import Std.Do
meta import Std.Tactic.Do

@[expose] public section

/-! Soundness and completeness of the portable trie lookup
`ReducerIndex.findPortable` over a divisibility trie (`Graph.Spec`). -/

namespace HexGroebnerTheory.Refines.Index
open Hex.Groebner

/-- Correct answer of a divisor lookup for `m`: a nonzero basis element whose
leading monomial divides `m`, or `none` when no such element exists. -/
def Answer (T : MonomialTable) (n : Nat) (basis : Array BasisElement) (m : Nat) :
    Option Nat → Prop
  | some r => Nonzero basis r ∧ mono T n (lead basis r) ≤ mono T n m
  | none => ∀ r, Nonzero basis r → ¬ mono T n (lead basis r) ≤ mono T n m

namespace Graph

variable {G : Graph} {T T' : MonomialTable} {n m : Nat} {basis : Array BasisElement}
  {pre : Nat → Nat → Nat} {parent : Nat → Nat}

/-- Lookup state invariant after `k` visits: frontier and prefix bounds, a
correct chosen reducer, and while none is chosen, a closed visited set whose
leaves hold no divisor. Until the stack empties, exactly `k` nodes are visited. -/
def Lookup (G : Graph) (T' : MonomialTable) (n : Nat) (basis : Array BasisElement) (m : Nat)
    (pre : Nat → Nat → Nat) (parent : Nat → Nat) (k : Nat) (pending : Array Nat)
    (result : Option Nat) : Prop :=
  ∃ S, Frontier G parent pending.toList S ∧
    Below G pre (fun i => (T'.exponent m i).toNat) (pending.toList ++ S) ∧
    (∀ r, result = some r → Answer T' n basis m (some r)) ∧
    (result = none → Closed G n (fun i => (T'.exponent m i).toNat) pending.toList S ∧
      ∀ a ∈ S, ∀ r, G.reducer a = some r → ¬ mono T' n (lead basis r) ≤ mono T' n m) ∧
    (pending.isEmpty ∨ S.length = k)

theorem toList_pop_back {pending : Array Nat} (h : pending.isEmpty = false) :
    pending.toList = pending.pop.toList ++ [pending.back!] := by
  rcases pending with ⟨l⟩
  rcases List.eq_nil_or_concat l with rfl | ⟨L, b, rfl⟩
  · simp at h
  · have e : (Array.mk (L.concat b)) = L.toArray.push b := by simp
    rw [e, Array.back!_push]
    simp

/-- Exponents of old leading identifiers survive table extension. -/
theorem lead_exponent (hT : Coherent T n) (hext : Extends T T') (hL : Leads T basis)
    {r : Nat} (hr : Nonzero basis r) {i : Nat} (hi : i < n) :
    T'.exponent (lead basis r) i = T.exponent (lead basis r) i :=
  hext.exponent _ (hL r hr) i (hT.arity ▸ hi)

/-- A leaf bounded by the query holds a divisor. -/
theorem Spec.leaf_le (hs : G.Spec T n basis pre parent) (hT : Coherent T n) (hext : Extends T T')
    (hL : Leads T basis) {x r : Nat} (hx : x < G.size) (hr : G.reducer x = some r)
    (hb : ∀ i < G.depth x, pre x i ≤ (T'.exponent m i).toNat) :
    Nonzero basis r ∧ mono T' n (lead basis r) ≤ mono T' n m := by
  obtain ⟨hd, hnz, hpre⟩ := hs.reducer x hx r hr
  refine ⟨hnz, (mono_le_iff T' n _ _).mpr fun i hi => ?_⟩
  rw [lead_exponent hT hext hL hnz hi, ← hpre i hi]
  exact hb i (hd ▸ hi)

theorem Lookup.init (hs : G.Spec T n basis pre parent) :
    G.Lookup T' n basis m pre parent 0 #[0] none :=
  ⟨[], Frontier.init hs, by simpa using Below.init hs, by simp, fun _ => ⟨Closed.init, by simp⟩,
    Or.inr rfl⟩

/-- Pruning a node once a reducer is chosen. -/
theorem Lookup.skip (hs : G.Spec T n basis pre parent) {k pending result}
    (h : G.Lookup T' n basis m pre parent k pending result) (hne : pending.isEmpty = false)
    (hsome : result.isSome) : G.Lookup T' n basis m pre parent (k + 1) pending.pop result := by
  obtain ⟨S, hf, hb, hr, -, hk⟩ := h
  rw [toList_pop_back hne] at hf hb
  have hx := hf.lt pending.back! (by simp)
  refine ⟨pending.back! :: S, by simpa using hf.step hs (List.nil_sublist _),
    by simpa using hb.step hs hx (List.nil_sublist _), hr, fun h => by simp [h] at hsome, ?_⟩
  rcases hk with hk | hk
  · simp [hne] at hk
  · right; simp [hk]

/-- Visiting a leaf, possibly choosing its reducer. -/
theorem Lookup.leaf (hs : G.Spec T n basis pre parent) (hT : Coherent T n) (hext : Extends T T')
    (hL : Leads T basis) {k pending result result'}
    (h : G.Lookup T' n basis m pre parent k pending result) (hne : pending.isEmpty = false)
    (hd : n ≤ G.depth pending.back!)
    (hchoice : result' = result ∨ ∃ c, result' = some c ∧ G.reducer pending.back! = some c)
    (hreject : result' = none → ∀ r, G.reducer pending.back! = some r →
      ¬ mono T' n (lead basis r) ≤ mono T' n m) :
    G.Lookup T' n basis m pre parent (k + 1) pending.pop result' := by
  obtain ⟨S, hf, hb, hr, hc, hk⟩ := h
  rw [toList_pop_back hne] at hf hb hc
  have hx := hf.lt pending.back! (by simp)
  refine ⟨pending.back! :: S, by simpa using hf.step hs (List.nil_sublist _),
    by simpa using hb.step hs hx (List.nil_sublist _), ?_, ?_, ?_⟩
  · intro r hr'
    rcases hchoice with rfl | ⟨c, rfl, hc'⟩
    · exact hr r hr'
    · cases hr'
      exact hs.leaf_le hT hext hL hx hc' (fun i hi => hb _ (by simp) i hi)
  · intro hnone
    have hnone' : result = none := by
      rcases hchoice with rfl | ⟨c, rfl, -⟩
      · exact hnone
      · cases hnone
    obtain ⟨hc, hrej⟩ := hc hnone'
    refine ⟨hc.leaf hd, ?_⟩
    intro a ha r har
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hreject hnone r har
    · exact hrej a ha r har
  · rcases hk with hk | hk
    · simp [hne] at hk
    · right; simp [hk]

/-- Visiting an inner node and pushing its children bounded by the query. -/
theorem Lookup.expand (hs : G.Spec T n basis pre parent) {k pending result}
    (h : G.Lookup T' n basis m pre parent k pending result) (hne : pending.isEmpty = false)
    (hd : G.depth pending.back! ≠ n) :
    G.Lookup T' n basis m pre parent (k + 1)
      (pending.pop ++ (kids G (fun i => (T'.exponent m i).toNat) pending.back!).toArray) result := by
  obtain ⟨S, hf, hb, hr, hc, hk⟩ := h
  rw [toList_pop_back hne] at hf hb hc
  have hx := hf.lt pending.back! (by simp)
  refine ⟨pending.back! :: S, by simpa using hf.step hs (kids_sublist _ _ _),
    by simpa using hb.step hs hx (List.Sublist.refl _), hr, fun hnone => ?_, ?_⟩
  · obtain ⟨hc, hrej⟩ := hc hnone
    refine ⟨by simpa using hc.expand, ?_⟩
    intro a ha r har
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact absurd (hs.reducer _ hx r har).1 hd
    · exact hrej a ha r har
  · right
    rcases hk with hk | hk
    · simp [hne] at hk
    · simp [hk]

/-- A lookup that has exhausted its stack, or visited every node, is correct. -/
theorem Lookup.answer (hs : G.Spec T n basis pre parent) (hT : Coherent T n)
    (hext : Extends T T') (hL : Leads T basis) {pending result}
    (h : G.Lookup T' n basis m pre parent G.size pending result) :
    Answer T' n basis m result := by
  obtain ⟨S, hf, hb, hr, hc, hk⟩ := h
  cases result with
  | some r => exact hr r rfl
  | none =>
    obtain ⟨hc, hrej⟩ := hc rfl
    have hP : pending.toList = [] := by
      rcases hk with hk | hk
      · simpa using hk
      · exact hf.empty hk
    rw [hP] at hf hc
    intro r hr' hle
    obtain ⟨a, ha, hd, hsome, hpre⟩ := hs.complete r hr'
    obtain ⟨r', hr''⟩ := Option.isSome_iff_exists.mp hsome
    have haS := hs.visited hf hc a ha (fun i hi => by
      rw [hd] at hi
      rw [hpre i hi, ← lead_exponent hT hext hL hr' hi]
      exact (mono_le_iff T' n _ _).mp hle i hi)
    obtain ⟨-, hnz', hpre'⟩ := hs.reducer a ha r' hr''
    apply hrej a haS r' hr''
    have : mono T' n (lead basis r') = mono T' n (lead basis r) := mono_eq_of _ _ _ _ _ fun i hi => by
      rw [lead_exponent hT hext hL hnz' hi, lead_exponent hT hext hL hr' hi, ← hpre i hi,
        ← hpre' i hi]
    exact this ▸ hle

end Graph
theorem range_cursor {count : Nat} {pref suff : List Nat} {cur : Nat}
    (h : [:count].toList = pref ++ cur :: suff) : cur = pref.length ∧ pref.length < count := by
  have length := congrArg List.length h
  simp [Std.Legacy.Range.toList] at length
  have bound : pref.length < count := by omega
  have value := congrArg (fun xs => xs[pref.length]?) h
  simp only [Std.Legacy.Range.toList] at value
  simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at value
  rw [List.getElem?_range' bound, List.getElem?_append_right (Nat.le_refl _)] at value
  simp only [Nat.sub_self, List.getElem?_cons_zero, Nat.one_mul, Nat.zero_add,
    Option.some.injEq] at value
  exact ⟨value.symm, bound⟩

private theorem inv_left {α β : Type} {o : Option α} {c : β} {l : List β} {P : Prop} {Q : α → Prop}
    (h : (o = none ∧ P) ∨ ∃ a, o = some a ∧ c :: l = [] ∧ Q a) : P := by
  rcases h with ⟨-, h⟩ | ⟨_, -, h, -⟩
  · exact h
  · cases h

theorem length_range (count : Nat) : [:count].toList.length = count := by
  simp [Std.Legacy.Range.toList]

theorem take_edgeList (e : ByteArray) {j : Nat} (hj : j < e.size / 8) :
    (edgeList e).take (j + 1) = (edgeList e).take j ++
      [((Packed.read .u32 e (2 * j)).toNat, (Packed.read .u32 e (2 * j + 1)).toNat)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [edgeList] using hj)]
  simp [edgeList]

theorem take_edgeList_all (e : ByteArray) : (edgeList e).take (e.size / 8) = edgeList e :=
  List.take_of_length_le (by simp [edgeList])

/-- A failed degree or support-mask filter rejects a candidate divisor. -/
theorem reject_of_filter {T' : MonomialTable} {n a m : Nat} (hT' : Coherent T' n)
    (ha : a < T'.count) (hm : m < T'.count)
    (h : ¬ (decide (T'.degree a ≤ T'.degree m) && T'.mask a &&& T'.mask m == T'.mask a) = true) :
    ¬ mono T' n a ≤ mono T' n m := by
  intro hle
  apply h
  simp [degree_le hT' ha hm hle, mask_sub hT' ha hm hle]

namespace Graph

variable {G : Graph} {T T' : MonomialTable} {n m : Nat} {basis : Array BasisElement}
  {pre : Nat → Nat → Nat} {parent : Nat → Nat}

theorem Lookup.sound {k pending r} (h : G.Lookup T' n basis m pre parent k pending (some r)) :
    Answer T' n basis m (some r) :=
  h.choose_spec.2.2.1 r rfl

theorem Lookup.reindex {k k' pending result} (h : G.Lookup T' n basis m pre parent k pending result)
    (he : pending.isEmpty = true) : G.Lookup T' n basis m pre parent k' pending result := by
  obtain ⟨S, h1, h2, h3, h4, -⟩ := h
  exact ⟨S, h1, h2, h3, h4, Or.inl he⟩

theorem Lookup.back_lt {k pending result}
    (h : G.Lookup T' n basis m pre parent k pending result) (hne : pending.isEmpty = false) :
    pending.back! < G.size := by
  obtain ⟨S, hf, -⟩ := h
  rw [toList_pop_back hne] at hf
  exact hf.lt _ (by simp)

/-- A leaf reducer is a valid identifier of the extended table. -/
theorem Spec.lead_lt (hs : G.Spec T n basis pre parent) (hext : Extends T T')
    (hL : Leads T basis) {x r : Nat} (hx : x < G.size) (hr : G.reducer x = some r) :
    lead basis r < T'.count :=
  Nat.lt_of_lt_of_le (hL r (hs.reducer x hx r hr).2.1) hext.count

end Graph

set_option linter.unusedSimpArgs false in
set_option linter.deprecated.syntax false in
open Std.Do in
theorem findPortable_triple {context : Context} {index : ReducerIndex} {basis : Array BasisElement}
    {T T' : MonomialTable} {n monomial initialWork maxWork : Nat} {prune : Bool}
    {pre : Nat → Nat → Nat} {parent : Nat → Nat}
    (hs : (Graph.ofNodes index.nodes).Spec T n basis pre parent) (hn : context.variables = n)
    (hT : Coherent T n) (hT' : Coherent T' n) (hext : Extends T T') (hL : Leads T basis)
    (hm : monomial < T'.count) :
    Triple (m := Id)
      (ReducerIndex.findPortable context index basis T' monomial initialWork maxWork prune)
      ⌜True⌝ (PostCond.noThrow fun out => ⌜initialWork ≤ out.2 ∧
        ∀ r, out.1 = .ok r → Answer T' n basis monomial r⌝) := by
  unfold ReducerIndex.findPortable
  dsimp only [Id.run]
  mvcgen
  case inv1 =>
    exact Invariant.withEarlyReturnNewDo
      (fun cursor st => ⌜initialWork ≤ st.1 ∧ (Graph.ofNodes index.nodes).Lookup T' n basis monomial
        pre parent cursor.prefix.length st.2.1 st.2.2.1⌝)
      (fun out _ => ⌜initialWork ≤ out.2 ∧ ∀ r, out.1 = .ok r → Answer T' n basis monomial r⌝)
  case inv2 =>
    rename_i b _ _ _ _ _ _
    exact ⇓ (cursor, p) => ⌜p.toList = b.2.2.1.pop.toList ++
      (((edgeList index.nodes[b.2.2.1.back!]!.edges).take cursor.prefix.length).filter
        fun e => decide (e.1 ≤ (T'.exponent monomial index.nodes[b.2.2.1.back!]!.depth).toNat)).map (·.2)⌝
  case vc1.step.isTrue =>
    rename_i hl b he hinv
    simp only [Invariant.withEarlyReturnNewDo, PostCond.noThrow, SPred.and_nil,
      SPred.or_nil, SPred.exists_nil, SPred.down_pure] at hinv ⊢
    obtain ⟨hw, hI⟩ := inv_left hinv
    exact Or.inl ⟨trivial, hw, hI.reindex he⟩
  case vc2.step.isFalse.isTrue =>
    rename_i hl b hne hwork hinv
    simp only [Invariant.withEarlyReturnNewDo, PostCond.noThrow, SPred.and_nil,
      SPred.or_nil, SPred.exists_nil, SPred.down_pure] at hinv ⊢
    obtain ⟨hw, -⟩ := inv_left hinv
    exact Or.inr ⟨_, rfl, trivial, hw, fun r h => by cases h⟩
  case vc3.step.isFalse.isFalse.isTrue =>
    rename_i hl b hne hwork hprune hinv
    simp only [Invariant.withEarlyReturnNewDo, PostCond.noThrow, SPred.and_nil,
      SPred.or_nil, SPred.exists_nil, SPred.down_pure] at hinv ⊢
    obtain ⟨hw, hI⟩ := inv_left hinv
    have hsome : b.2.2.2.1.isSome := by
      revert hprune; cases b.2.2.2.1 <;> simp
    refine Or.inl ⟨trivial, by omega, ?_⟩
    simpa using hI.skip hs (by simpa using hne) hsome
  case vc4 =>
    rename_i hl b hne hwork hprune hdepth c hc hfilter old hold hbetter hearly hinv
    simp only [Invariant.withEarlyReturnNewDo, PostCond.noThrow, SPred.and_nil,
      SPred.or_nil, SPred.exists_nil, SPred.down_pure] at hinv ⊢
    obtain ⟨hw, hI⟩ := inv_left hinv
    have L := hI.leaf hs hT hext hL (by simpa using hne)
      (Nat.le_of_eq ((beq_iff_eq.mp hdepth).trans hn).symm) (Or.inr ⟨c, rfl, hc⟩) (by simp)
    exact Or.inr ⟨_, rfl, trivial, by omega, fun r h => by cases h; exact L.sound⟩
  case vc5 =>
    rename_i hl b hne hwork hprune hdepth c hc hfilter old hold hbetter hearly hinv
    simp only [Invariant.withEarlyReturnNewDo, PostCond.noThrow, SPred.and_nil,
      SPred.or_nil, SPred.exists_nil, SPred.down_pure] at hinv ⊢
    obtain ⟨hw, hI⟩ := inv_left hinv
    have L := hI.leaf hs hT hext hL (by simpa using hne)
      (Nat.le_of_eq ((beq_iff_eq.mp hdepth).trans hn).symm) (Or.inr ⟨c, rfl, hc⟩) (by simp)
    exact Or.inl ⟨trivial, by omega, by simpa using L⟩
  case vc6 =>
    rename_i hl b hne hwork hprune hdepth c hc hfilter old hold hbetter hearly hinv
    simp only [Invariant.withEarlyReturnNewDo, PostCond.noThrow, SPred.and_nil,
      SPred.or_nil, SPred.exists_nil, SPred.down_pure] at hinv ⊢
    obtain ⟨hw, hI⟩ := inv_left hinv
    have L := hI.leaf hs hT hext hL (by simpa using hne)
      (Nat.le_of_eq ((beq_iff_eq.mp hdepth).trans hn).symm) (Or.inl rfl) (by simp [hold])
    rw [hold] at L ⊢
    exact Or.inr ⟨_, rfl, trivial, by omega, fun r h => by cases h; exact L.sound⟩
  case vc7 =>
    rename_i hl b hne hwork hprune hdepth c hc hfilter old hold hbetter hearly hinv
    simp only [Invariant.withEarlyReturnNewDo, PostCond.noThrow, SPred.and_nil,
      SPred.or_nil, SPred.exists_nil, SPred.down_pure] at hinv ⊢
    obtain ⟨hw, hI⟩ := inv_left hinv
    have L := hI.leaf hs hT hext hL (by simpa using hne)
      (Nat.le_of_eq ((beq_iff_eq.mp hdepth).trans hn).symm) (Or.inl rfl) (by simp [hold])
    exact Or.inl ⟨trivial, by omega, by simpa using L⟩
  case vc8 =>
    rename_i hl b hne hwork hprune hdepth c hc hfilter o ho hold hearly hinv
    simp only [Invariant.withEarlyReturnNewDo, PostCond.noThrow, SPred.and_nil,
      SPred.or_nil, SPred.exists_nil, SPred.down_pure] at hinv ⊢
    obtain ⟨hw, hI⟩ := inv_left hinv
    have L := hI.leaf hs hT hext hL (by simpa using hne)
      (Nat.le_of_eq ((beq_iff_eq.mp hdepth).trans hn).symm) (Or.inr ⟨c, rfl, hc⟩) (by simp)
    exact Or.inr ⟨_, rfl, trivial, by omega, fun r h => by cases h; exact L.sound⟩
  case vc9 =>
    rename_i hl b hne hwork hprune hdepth c hc hfilter o ho hold hearly hinv
    simp only [Invariant.withEarlyReturnNewDo, PostCond.noThrow, SPred.and_nil,
      SPred.or_nil, SPred.exists_nil, SPred.down_pure] at hinv ⊢
    obtain ⟨hw, hI⟩ := inv_left hinv
    have L := hI.leaf hs hT hext hL (by simpa using hne)
      (Nat.le_of_eq ((beq_iff_eq.mp hdepth).trans hn).symm) (Or.inr ⟨c, rfl, hc⟩) (by simp)
    exact Or.inl ⟨trivial, by omega, by simpa using L⟩
  case vc10 =>
    rename_i hl b hne hwork hprune hdepth c hc hfilter hinv
    simp only [Invariant.withEarlyReturnNewDo, PostCond.noThrow, SPred.and_nil,
      SPred.or_nil, SPred.exists_nil, SPred.down_pure] at hinv ⊢
    obtain ⟨hw, hI⟩ := inv_left hinv
    have hx : b.2.2.1.back! < (Graph.ofNodes index.nodes).size :=
      hI.back_lt (by simpa using hne)
    have L := hI.leaf hs hT hext hL (by simpa using hne)
      (Nat.le_of_eq ((beq_iff_eq.mp hdepth).trans hn).symm) (Or.inl rfl) (fun _ r hr => by
        have : r = c := Option.some.inj (hr.symm.trans hc)
        subst this
        exact reject_of_filter hT' (hs.lead_lt hext hL hx hr) hm hfilter)
    exact Or.inl ⟨trivial, by omega, by simpa using L⟩
  case vc11 =>
    rename_i hl b hne hwork hprune hdepth o ho hc hinv
    simp only [Invariant.withEarlyReturnNewDo, PostCond.noThrow, SPred.and_nil,
      SPred.or_nil, SPred.exists_nil, SPred.down_pure] at hinv ⊢
    obtain ⟨hw, hI⟩ := inv_left hinv
    have L := hI.leaf hs hT hext hL (by simpa using hne)
      (Nat.le_of_eq ((beq_iff_eq.mp hdepth).trans hn).symm) (Or.inl rfl) (fun _ r hr => by
        simp only [Graph.ofNodes, hc] at hr
        exact (ho r hr).elim)
    exact Or.inl ⟨trivial, by omega, by simpa using L⟩
  case vc12 =>
    rename_i hl b hne hwork hprune hdepth hcharge hinv
    simp only [Invariant.withEarlyReturnNewDo, PostCond.noThrow, SPred.and_nil,
      SPred.or_nil, SPred.exists_nil, SPred.down_pure] at hinv ⊢
    obtain ⟨hw, -⟩ := inv_left hinv
    exact Or.inr ⟨_, rfl, trivial, by omega, fun r h => by cases h⟩
  case vc13 =>
    rename_i hl b hne hwork hprune hdepth hcharge hinv pref cur suff hl' p hle hp
    simp only [Invariant.withEarlyReturnNewDo, PostCond.noThrow, SPred.and_nil,
      SPred.or_nil, SPred.exists_nil, SPred.down_pure] at hinv hp ⊢
    obtain ⟨hcur, hlt⟩ := range_cursor hl'
    subst hcur
    simp only [Array.toList_push, hp, List.length_append, List.length_singleton,
      take_edgeList _ hlt, List.filter_append, List.map_append, List.append_assoc]
    simp [UInt64.le_iff_toNat_le.mp hle]
  case vc14 =>
    rename_i hl b hne hwork hprune hdepth hcharge hinv pref cur suff hl' p hle hp
    simp only [Invariant.withEarlyReturnNewDo, PostCond.noThrow, SPred.and_nil,
      SPred.or_nil, SPred.exists_nil, SPred.down_pure] at hinv hp ⊢
    obtain ⟨hcur, hlt⟩ := range_cursor hl'
    subst hcur
    simp only [hp, List.length_append, List.length_singleton,
      take_edgeList _ hlt, List.filter_append, List.map_append]
    have := hle
    rw [UInt64.le_iff_toNat_le] at this
    simp
    omega
  case vc15 =>
    simp [PostCond.noThrow]
  case vc16 =>
    rename_i hl b hne hwork hprune hdepth hcharge hinv p hp
    simp only [Invariant.withEarlyReturnNewDo, PostCond.noThrow, SPred.and_nil,
      SPred.or_nil, SPred.exists_nil, SPred.down_pure] at hinv hp ⊢
    obtain ⟨hw, hI⟩ := inv_left hinv
    rw [length_range, take_edgeList_all] at hp
    have L := hI.expand hs (by simpa using hne) (by
      intro h; exact hdepth (beq_iff_eq.mpr (h.trans hn.symm)))
    refine Or.inl ⟨trivial, by omega, ?_⟩
    have hp' : p = b.2.2.1.pop ++ (Graph.kids (Graph.ofNodes index.nodes)
        (fun i => (T'.exponent monomial i).toNat) b.2.2.1.back!).toArray := by
      apply Array.toList_inj.mp
      rw [hp]
      simp [Graph.kids, Graph.ofNodes]
      rfl
    rw [hp']
    simpa using L
  case vc17 =>
    simp only [Invariant.withEarlyReturnNewDo, SPred.and_nil, SPred.or_nil, SPred.exists_nil,
      SPred.down_pure]
    exact Or.inl ⟨trivial, Nat.le_refl _, Graph.Lookup.init hs⟩
  case vc18 =>
    rename_i r a ha hinv
    simp only [Invariant.withEarlyReturnNewDo, PostCond.noThrow, SPred.and_nil,
      SPred.or_nil, SPred.exists_nil, SPred.down_pure] at ha hinv ⊢
    rcases hinv with ⟨h, -⟩ | ⟨a', h, -, hpost⟩
    · rw [h] at ha; cases ha
    · rw [h] at ha; cases ha; exact hpost
  case vc19 =>
    rename_i r hr hinv
    simp only [Invariant.withEarlyReturnNewDo, PostCond.noThrow, SPred.and_nil,
      SPred.or_nil, SPred.exists_nil, SPred.down_pure] at hr hinv ⊢
    rcases hinv with ⟨-, hw, hI⟩ | ⟨a', h, -⟩
    · refine ⟨hw, fun x hx => ?_⟩
      cases hx
      rw [length_range] at hI
      exact hI.answer hs hT hext hL
    · rw [h] at hr; cases hr

end HexGroebnerTheory.Refines.Index
namespace HexGroebnerTheory.Refines.Index
open Hex.Groebner

/-- The portable lookup charges at least its starting work and, on success,
returns a correct answer. -/
theorem findPortable_answer {context : Context} {index : ReducerIndex} {basis : Array BasisElement}
    {T T' : MonomialTable} {n monomial initialWork maxWork : Nat} {prune : Bool}
    {pre : Nat → Nat → Nat} {parent : Nat → Nat}
    (hs : (Graph.ofNodes index.nodes).Spec T n basis pre parent) (hn : context.variables = n)
    (hT : Coherent T n) (hT' : Coherent T' n) (hext : Extends T T') (hL : Leads T basis)
    (hm : monomial < T'.count) :
    initialWork ≤ (ReducerIndex.findPortable context index basis T' monomial initialWork maxWork
        prune).2 ∧
      ∀ r, (ReducerIndex.findPortable context index basis T' monomial initialWork maxWork
        prune).1 = .ok r → Answer T' n basis monomial r :=
  findPortable_triple hs hn hT hT' hext hL hm True.intro

end HexGroebnerTheory.Refines.Index

/-- info: 'HexGroebnerTheory.Refines.Index.findPortable_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Index.findPortable_answer
