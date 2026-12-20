/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Index.Find
import all HexGroebner.Monomial

@[expose] public section

/-! Soundness and completeness of the packed trie lookup body
`Native.Trie.lookupPortable` over a divisibility trie (`Graph.Spec` of
`Graph.ofView`): on every result whose status is neither `2` (exhausted) nor
`3` (declined), the chosen reducer is a nonzero basis element whose leading
monomial divides the query, and `none` means that no such element exists.
Priority pruning only fires once a reducer is chosen, and the visit bound of
the traversal suffices to empty its stack, so `none` is a complete search. -/

namespace HexGroebnerTheory.Refines.Index
open Hex.Groebner

namespace Lookup

/-- A pure stack-pushing `for` loop appends the selected values. -/
theorem forIn_push (L : List Nat) (P : Array Nat) (c : Nat → Prop) [DecidablePred c]
    (f : Nat → Nat) :
    (forIn (m := Id) L P fun i acc =>
      if c i then pure (ForInStep.yield (acc.push (f i))) else pure (ForInStep.yield acc)) =
      pure (P ++ ((L.filter fun i => decide (c i)).map f).toArray) := by
  induction L generalizing P with
  | nil => simp
  | cons i L ih =>
    simp only [List.forIn_cons]
    by_cases h : c i
    · simp only [h, ite_true, pure_bind, ih, List.filter_cons, decide_true, List.map_cons]
      congr 1
      apply Array.toList_inj.mp
      simp
    · simp only [h, ite_false, pure_bind, ih, List.filter_cons, decide_false]
      rfl

/-- The packed edge loop over a range appends the bounded children. -/
theorem forIn_range_push (k : Nat) (P : Array Nat) (c : Nat → Prop) [DecidablePred c]
    (f : Nat → Nat) :
    (forIn (m := Id) [:k] P fun i acc =>
      if c i then pure (ForInStep.yield (acc.push (f i))) else pure (ForInStep.yield acc)) =
      pure (P ++ (((List.range k).filter fun i => decide (c i)).map f).toArray) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_push]
  simp [Std.Legacy.Range.size, List.range_eq_range']

/-- A pure stack-pushing `for` loop that stops at the first unselected value
appends the selected values, when selection is downward closed along `L`. -/
theorem forIn_push_break (L : List Nat) (P : Array Nat) (c : Nat → Prop) [DecidablePred c]
    (f : Nat → Nat) (hc : L.Pairwise fun i j => c j → c i) :
    (forIn (m := Id) L P fun i acc =>
      if c i then pure (ForInStep.yield (acc.push (f i))) else pure (ForInStep.done acc)) =
      pure (P ++ ((L.filter fun i => decide (c i)).map f).toArray) := by
  induction L generalizing P with
  | nil => simp
  | cons i L ih =>
    simp only [List.forIn_cons]
    have hc' := List.pairwise_cons.mp hc
    by_cases h : c i
    · simp only [h, ite_true, pure_bind, ih _ hc'.2, List.filter_cons, decide_true, List.map_cons]
      congr 1
      apply Array.toList_inj.mp
      simp
    · have hn : L.filter (fun j => decide (c j)) = [] :=
        List.filter_eq_nil_iff.mpr fun j hj hcj => h (hc'.1 j hj (by simpa using hcj))
      simp [h, hn]

/-- `forIn_push_break` over a range. -/
theorem forIn_range_push_break (k : Nat) (P : Array Nat) (c : Nat → Prop) [DecidablePred c]
    (f : Nat → Nat) (hc : (List.range k).Pairwise fun i j => c j → c i) :
    (forIn (m := Id) [:k] P fun i acc =>
      if c i then pure (ForInStep.yield (acc.push (f i))) else pure (ForInStep.done acc)) =
      pure (P ++ (((List.range k).filter fun i => decide (c i)).map f).toArray) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_push_break _ _ _ _
    (by simpa [Std.Legacy.Range.size, List.range_eq_range'] using hc)]
  simp [Std.Legacy.Range.size, List.range_eq_range']

/-- Outcome of one loop step: a continued state satisfies `I k`, an exited
state satisfies `D`. -/
def Step {β : Type} (I : Nat → β → Prop) (D : β → Prop) (k : Nat) : ForInStep β → Prop
  | .yield b => I k b
  | .done b => D b

/-- Invariant rule for a pure `for` loop over a list followed by a continuation. -/
theorem forIn_bind {β γ : Type} (P : γ → Prop) (L : List Nat) (init : β)
    (f : Nat → β → Id (ForInStep β)) (g : β → Id γ) (I : Nat → β → Prop) (D : β → Prop)
    (h0 : I 0 init) (hs : ∀ k x b, I k b → Step I D (k + 1) (f x b).run)
    (hg : ∀ b, (I L.length b ∨ D b) → P (g b).run) : P (forIn L init f >>= g).run := by
  have key : ∀ (L : List Nat) k b, I k b →
      I (k + L.length) (forIn (m := Id) L b f).run ∨ D (forIn (m := Id) L b f).run := by
    intro L
    induction L with
    | nil => intro k b h; exact Or.inl (by simpa using h)
    | cons x L ih =>
      intro k b h
      have hstep := hs k x b h
      simp only [List.forIn_cons]
      generalize f x b = r at hstep
      cases r with
      | done b' => exact Or.inr hstep
      | yield b' =>
        have := ih (k + 1) b' hstep
        rw [show k + 1 + L.length = k + (L.length + 1) by omega] at this
        exact this
  have := key L 0 init h0
  rw [Nat.zero_add] at this
  exact hg _ this

theorem post_ite {α : Type} {P : α → Prop} {c : Prop} {_ : Decidable c} {a b : Id α}
    (ha : c → P a.run) (hb : ¬ c → P b.run) : P (if c then a else b).run := by
  by_cases h : c
  · simpa only [h, ite_true] using ha h
  · simpa only [h, ite_false] using hb h

theorem step_ite {β : Type} {I : Nat → β → Prop} {D : β → Prop} {k : Nat} {c : Prop}
    {_ : Decidable c} {a b : Id (ForInStep β)} (ha : c → Step I D k a.run) (hb : ¬ c → Step I D k b.run) :
    Step I D k (if c then a else b).run := by
  by_cases h : c
  · simpa only [h, ite_true] using ha h
  · simpa only [h, ite_false] using hb h

end Lookup

open Lookup

theorem toNat_bytes_toUInt8 (w : Width) : w.bytes.toUInt8.toNat = w.bytes := by
  cases w <;> rfl

/-- Native metadata reads agree with the table's cached degree. -/
theorem trie_degree (T : MonomialTable) (id : Nat) :
    Native.Trie.degree T.metadata id = T.degree id := by
  simp only [Native.Trie.degree, MonomialTable.degree, MonomialTable.metaWord, Bytes.toNat_read64]
  congr 1
  omega

/-- Native metadata reads agree with the table's cached support mask. -/
theorem trie_mask (T : MonomialTable) (id : Nat) :
    Native.Trie.mask T.metadata id = T.mask id := by
  simp only [Native.Trie.mask, MonomialTable.mask, MonomialTable.metaWord, ← Bytes.toNat_read64]
  rw [show (3 * id + 1) * 8 = 24 * id + 8 by omega]
  exact UInt64.ofNat_toNat

/-- Postcondition of a packed lookup: unless it exhausted (status `2`) or
declined (status `3`), its reducer is a correct answer. -/
def LookupPost (T' : MonomialTable) (n : Nat) (basis : Array BasisElement) (m : Nat)
    (out : Native.Trie.Result) : Prop :=
  out.status ≠ 2 → out.status ≠ 3 → Answer T' n basis m out.reducer

/-- A lookup may start from any correct choice. -/
theorem Graph.Lookup.seed {G : Graph} {T T' : MonomialTable} {n m : Nat}
    {basis : Array BasisElement} {pre : Nat → Nat → Nat} {parent : Nat → Nat} {result : Option Nat}
    (hs : G.Spec T n basis pre parent) (h : ∀ r, result = some r → Answer T' n basis m (some r)) :
    G.Lookup T' n basis m pre parent 0 #[0] result := by
  obtain ⟨S, h1, h2, -, h4, h5⟩ := Graph.Lookup.init (T' := T') (m := m) hs
  exact ⟨S, h1, h2, h, fun _ => h4 rfl, h5⟩

/-- The seeded packed lookup body is correct on every result it does not mark
as exhausted or declined, for arbitrary arguments that match the table, when
a nonzero seed is the key of a correct choice. -/
theorem lookupFrom_post {v : Native.Trie.View} {T T' : MonomialTable} {n m : Nat}
    {basis : Array BasisElement} {pre : Nat → Nat → Nat} {parent : Nat → Nat}
    (hs : (Graph.ofView v).Spec T n basis pre parent)
    (hlead : ∀ a < (Graph.ofView v).size, ∀ r, (Graph.ofView v).reducer a = some r →
      Native.Trie.word v.nodes (6 * a + 5) = lead basis r)
    (hsort : ∀ a < (Graph.ofView v).size, ((Graph.ofView v).edges a).Pairwise fun e f => e.1 ≤ f.1)
    (harity : v.arity = n) (hT : Coherent T n) (hT' : Coherent T' n) (hext : Extends T T')
    (hL : Leads T basis) (hm : m < T'.count) {width : UInt8} {count monomial : UInt64}
    {arena metadata : ByteArray} (remaining seed priority since : UInt64)
    (hw : width.toNat = T'.width.bytes)
    (hmo : monomial.toNat = m) (ha : arena = T'.exponents) (hmd : metadata = T'.metadata)
    (hseed : seed ≠ 0 → Answer T' n basis m (some (seed.toNat - 1))) :
    LookupPost T' n basis m
      (Native.Trie.lookupFromPortable v width count monomial arena metadata remaining seed priority
        since) := by
  unfold Native.Trie.lookupFromPortable
  dsimp only
  refine post_ite (P := LookupPost T' n basis m) (fun _ => ?_) (fun hok => ?_)
  · intro _ h3; exact absurd rfl h3
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  apply forIn_bind (LookupPost T' n basis m)
    (I := fun k b => b.1 = none ∧
      (Graph.ofView v).Lookup T' n basis m pre parent k b.2.1 b.2.2.1.reducer)
    (D := fun b => (b.1 = none ∧ ∃ k, b.2.1.isEmpty ∧
        (Graph.ofView v).Lookup T' n basis m pre parent k b.2.1 b.2.2.1.reducer) ∨
      ∃ r, b.1 = some r ∧ LookupPost T' n basis m r)
  · refine ⟨rfl, Graph.Lookup.seed hs fun r hr => ?_⟩
    by_cases h0 : seed = 0
    · simp [h0] at hr
    · simp only [h0, beq_iff_eq, ite_false, Option.some.injEq] at hr
      exact hr ▸ hseed h0
  · rintro k x ⟨o, P, out, best⟩ ⟨ho, hI⟩
    dsimp only at ho hI
    subst ho
    dsimp only
    refine step_ite (fun h1 => ?_) (fun h1 => ?_)
    · exact Or.inl ⟨rfl, k, h1, hI⟩
    have hne : P.isEmpty = false := by simpa using h1
    have hx := hI.back_lt hne
    refine step_ite (fun h2 => ?_) (fun h2 => ?_)
    · exact Or.inr ⟨_, rfl, fun _ h => absurd rfl h⟩
    refine step_ite (fun h3 => ?_) (fun h3 => ?_)
    · exact Or.inr ⟨_, rfl, fun h _ => absurd rfl h⟩
    refine step_ite (fun h4 => ?_) (fun h4 => ?_)
    · have hsome : out.reducer.isSome := by
        simp only [Bool.and_eq_true] at h4; exact h4.1.1
      exact ⟨rfl, hI.skip hs hne hsome⟩
    refine step_ite (fun h4' => ?_) (fun _ => ?_)
    · have hsome : out.reducer.isSome := by
        simp only [Bool.and_eq_true] at h4'; exact h4'.1.1
      exact ⟨rfl, hI.skip hs hne hsome⟩
    refine step_ite (fun h5 => ?_) (fun h5 => ?_)
    · have hd : n ≤ (Graph.ofView v).depth P.back! := by
        have := beq_iff_eq.mp h5
        simp only [Graph.ofView]; omega
      split
      · rename_i h6
        have hkey : Native.Trie.word v.nodes (6 * P.back! + 3) ≠ 0 := by simpa using h6
        have hc : (Graph.ofView v).reducer P.back! =
            some (Native.Trie.word v.nodes (6 * P.back! + 3) - 1) := by
          simp only [Graph.ofView, hkey, ite_false]
        have L := hI.leaf (result' := some (Native.Trie.word v.nodes (6 * P.back! + 3) - 1))
          hs hT hext hL hne hd (Or.inr ⟨_, rfl, hc⟩) (by simp)
        split
        · split
          · split
            · exact Or.inr ⟨_, rfl, fun _ _ => L.sound⟩
            · exact ⟨rfl, L⟩
          · rename_i h8
            have hnn : out.reducer ≠ none := by
              simp only [Bool.or_eq_true, not_or] at h8; simpa using h8.1
            exact ⟨rfl, hI.leaf hs hT hext hL hne hd (Or.inl rfl) (fun h => absurd h hnn)⟩
        · rename_i h7
          refine ⟨rfl, hI.leaf hs hT hext hL hne hd (Or.inl rfl) (fun _ r hr => ?_)⟩
          have : r = Native.Trie.word v.nodes (6 * P.back! + 3) - 1 :=
            Option.some.inj (hr.symm.trans hc)
          subst this
          rw [hmd, hmo, trie_degree, trie_degree, trie_mask, trie_mask, hlead _ hx _ hr] at h7
          exact reject_of_filter hT' (hs.lead_lt hext hL hx hr) hm h7
      · rename_i h6
        refine ⟨rfl, hI.leaf hs hT hext hL hne hd (Or.inl rfl) (fun _ r hr => ?_)⟩
        have hkey : Native.Trie.word v.nodes (6 * P.back! + 3) = 0 := by simpa using h6
        simp [Graph.ofView, hkey] at hr
    · refine step_ite (fun h10 => ?_) (fun h10 => ?_)
      · exact Or.inr ⟨_, rfl, fun _ h => absurd rfl h⟩
      refine step_ite (fun h11 => ?_) (fun h11 => ?_)
      · exact Or.inr ⟨_, rfl, fun h _ => absurd rfl h⟩
      have hq : Native.read arena width.toNat
          ((monomial.toNat * v.arity + Native.Trie.word v.nodes (6 * P.back!)) * width.toNat) =
          (T'.exponent m (Native.Trie.word v.nodes (6 * P.back!))).toNat := by
        rw [MonomialTable.exponent, Bytes.toNat_read, ha, hw, hmo, harity, hT'.arity]
      have hd : (Graph.ofView v).depth P.back! ≠ n := by
        have := mt beq_iff_eq.mpr h5
        simp only [Graph.ofView]; omega
      have E := hI.expand hs hne hd
      rw [forIn_range_push_break]
      rotate_left
      · have := hsort _ hx
        simp only [Graph.ofView, List.pairwise_map] at this
        exact this.imp fun h h' => Nat.le_trans h h'
      simp only [pure_bind]
      refine ⟨rfl, ?_⟩
      convert E using 3
      simp only [Graph.kids, Graph.ofView, List.filter_map, List.map_map, hq]
      rfl
  · rintro ⟨o, P, out, best⟩ h
    have hlen : (List.range' 0 [:v.nodes.size / 24].size).length = (Graph.ofView v).size := by
      simp [Std.Legacy.Range.size, Graph.ofView]
    rcases h with ⟨ho, hI⟩ | ⟨ho, k, he, hI⟩ | ⟨r, ho, hr⟩
    · dsimp only at ho hI
      subst ho
      rw [hlen] at hI
      exact fun _ _ => hI.answer hs hT hext hL
    · dsimp only at ho hI he
      subst ho
      exact fun _ _ => (hI.reindex (k' := (Graph.ofView v).size) he).answer hs hT hext hL
    · dsimp only at ho
      subst ho
      exact hr

/-- The packed lookup body is correct on every result it does not mark as
exhausted or declined, for arbitrary arguments that match the table. -/
theorem lookup_post {v : Native.Trie.View} {T T' : MonomialTable} {n m : Nat}
    {basis : Array BasisElement} {pre : Nat → Nat → Nat} {parent : Nat → Nat}
    (hs : (Graph.ofView v).Spec T n basis pre parent)
    (hlead : ∀ a < (Graph.ofView v).size, ∀ r, (Graph.ofView v).reducer a = some r →
      Native.Trie.word v.nodes (6 * a + 5) = lead basis r)
    (hsort : ∀ a < (Graph.ofView v).size, ((Graph.ofView v).edges a).Pairwise fun e f => e.1 ≤ f.1)
    (harity : v.arity = n) (hT : Coherent T n) (hT' : Coherent T' n) (hext : Extends T T')
    (hL : Leads T basis) (hm : m < T'.count) {width : UInt8} {count monomial : UInt64}
    {arena metadata : ByteArray} (remaining : UInt64) (hw : width.toNat = T'.width.bytes)
    (hmo : monomial.toNat = m) (ha : arena = T'.exponents) (hmd : metadata = T'.metadata) :
    LookupPost T' n basis m
      (Native.Trie.lookupPortable v width count monomial arena metadata remaining) :=
  lookupFrom_post hs hlead hsort harity hT hT' hext hL hm remaining 0 0 0 hw hmo ha hmd (fun h => absurd rfl h)

/-- The native trie lookup, called as `ReducerIndex.find` calls it, returns a
correct answer whenever its status is neither `3` (declined) nor `2`
(exhausted): a chosen reducer is a nonzero basis element whose leading monomial
divides `m`, and `none` means no nonzero basis element's leading monomial
divides `m`. The trie was built over `T`; the lookup reads the extension `T'`. -/
theorem lookup_answer {v : Native.Trie.View} {T T' : MonomialTable} {n m : Nat}
    {basis : Array BasisElement} {pre : Nat → Nat → Nat} {parent : Nat → Nat}
    (hs : (Graph.ofView v).Spec T n basis pre parent)
    (hlead : ∀ a < (Graph.ofView v).size, ∀ r, (Graph.ofView v).reducer a = some r →
      Native.Trie.word v.nodes (6 * a + 5) = lead basis r)
    (hsort : ∀ a < (Graph.ofView v).size, ((Graph.ofView v).edges a).Pairwise fun e f => e.1 ≤ f.1)
    (harity : v.arity = n) (hT : Coherent T n) (hT' : Coherent T' n) (hext : Extends T T')
    (hL : Leads T basis) (hm : m < T'.count) (remaining : UInt64)
    (h3 : ((Native.Trie.lookup v T'.width.bytes.toUInt8 T'.count.toUInt64 m.toUInt64
      T'.exponents T'.metadata remaining).status == 3) = false)
    (h2 : ((Native.Trie.lookup v T'.width.bytes.toUInt8 T'.count.toUInt64 m.toUInt64
      T'.exponents T'.metadata remaining).status == 2) = false) :
    Answer T' n basis m (Native.Trie.lookup v T'.width.bytes.toUInt8 T'.count.toUInt64
      m.toUInt64 T'.exponents T'.metadata remaining).reducer := by
  have hm' : m.toUInt64.toNat = m :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hm (Nat.le_trans hT'.count (by norm_num)))
  exact lookup_post hs hlead hsort harity hT hT' hext hL hm remaining (toNat_bytes_toUInt8 _) hm' rfl rfl
    (fun h => by simp [Native.Trie.lookup, h] at h2) (fun h => by simp [Native.Trie.lookup, h] at h3)

/-- `lookup_answer` for a seeded native lookup whose nonzero seed is the key
of a correct choice. -/
theorem lookupFrom_answer {v : Native.Trie.View} {T T' : MonomialTable} {n m : Nat}
    {basis : Array BasisElement} {pre : Nat → Nat → Nat} {parent : Nat → Nat}
    (hs : (Graph.ofView v).Spec T n basis pre parent)
    (hlead : ∀ a < (Graph.ofView v).size, ∀ r, (Graph.ofView v).reducer a = some r →
      Native.Trie.word v.nodes (6 * a + 5) = lead basis r)
    (hsort : ∀ a < (Graph.ofView v).size, ((Graph.ofView v).edges a).Pairwise fun e f => e.1 ≤ f.1)
    (harity : v.arity = n) (hT : Coherent T n) (hT' : Coherent T' n) (hext : Extends T T')
    (hL : Leads T basis) (hm : m < T'.count) (remaining seed priority since : UInt64)
    (hseed : seed ≠ 0 → Answer T' n basis m (some (seed.toNat - 1)))
    (h3 : ((Native.Trie.lookupFrom v T'.width.bytes.toUInt8 T'.count.toUInt64 m.toUInt64
      T'.exponents T'.metadata remaining seed priority since).status == 3) = false)
    (h2 : ((Native.Trie.lookupFrom v T'.width.bytes.toUInt8 T'.count.toUInt64 m.toUInt64
      T'.exponents T'.metadata remaining seed priority since).status == 2) = false) :
    Answer T' n basis m (Native.Trie.lookupFrom v T'.width.bytes.toUInt8 T'.count.toUInt64
      m.toUInt64 T'.exponents T'.metadata remaining seed priority since).reducer := by
  have hm' : m.toUInt64.toNat = m :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hm (Nat.le_trans hT'.count (by norm_num)))
  exact lookupFrom_post hs hlead hsort harity hT hT' hext hL hm remaining seed priority since
    (toNat_bytes_toUInt8 _) hm' rfl rfl hseed
    (fun h => by simp [Native.Trie.lookupFrom, h] at h2) (fun h => by simp [Native.Trie.lookupFrom, h] at h3)

/--
info: 'HexGroebnerTheory.Refines.Index.lookup_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms lookup_answer

/--
info: 'HexGroebnerTheory.Refines.Index.lookupFrom_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms lookupFrom_answer

end HexGroebnerTheory.Refines.Index
