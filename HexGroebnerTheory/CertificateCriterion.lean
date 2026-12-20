/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Criterion
public import HexGroebnerTheory.CertificateOrder
public import HexGroebnerTheory.CertificateReduction

public section

/-! Soundness of sparse S-pair justifications. Every accepted entry gives a
representation of its S-polynomial strictly below the pair LCM: sparse quotient rows directly, chain
entries by Buchberger's chain criterion, and coprime pairs by the product
criterion. -/

namespace HexGroebnerTheory

/-- A finite list of quotient–divisor products, each zero or strictly below `d`,
is a representation below `d` of its sum. Repeated divisors are allowed. -/
theorem RepBelow.of_list {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ K)} {d : m.syn} {f : MvPolynomial σ K}
    (l : List (MvPolynomial σ K × MvPolynomial σ K)) (hb : ∀ e ∈ l, e.2 ∈ G)
    (identity : f = (l.map fun e => e.1 * e.2).sum)
    (bound : ∀ e ∈ l, e.1 * e.2 = 0 ∨ m.toSyn (m.degree (e.1 * e.2)) < d) :
    RepBelow m G d f := by
  classical
  subst identity
  induction l with
  | nil => exact RepBelow.zero d
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons]
    refine RepBelow.add ?_ (ih (fun e he => hb e (by simp [he])) (fun e he => bound e (by simp [he])))
    rcases bound e (by simp) with h | h
    · rw [h]; exact RepBelow.zero d
    refine ⟨Finsupp.single e.2 e.1, fun x hx => ?_, by simp [Finsupp.linearCombination_single], ?_⟩
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]; exact hb e (by simp)
    · intro g hg
      by_cases hge : e.2 = g
      · subst hge; simpa using h
      · simp [Finsupp.single_apply, hge] at hg

end HexGroebnerTheory

namespace HexGroebnerTheory.Certificate
open Hex.Groebner.Certificate
open scoped HexMvPolyTheory

private theorem lcm_some {a b l : List Nat} (h : lcm a b = some l) :
    a.length = b.length ∧ l = List.zipWith max a b := by
  induction a generalizing b l with
  | nil => cases b <;> simp_all [Hex.Groebner.Certificate.lcm]
  | cons x xs ih =>
    cases b with
    | nil => simp [Hex.Groebner.Certificate.lcm] at h
    | cons y ys =>
      simp only [Hex.Groebner.Certificate.lcm, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      have := ih hr
      simp [this.1, this.2]

/-- Serialized LCMs transport to exponent suprema. -/
theorem lcm_eq {n : Nat} {a b l : List Nat} (ha : a.length = n) (hb : b.length = n)
    (h : lcm a b = some l) :
    l.length = n ∧ HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono n l) =
      HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono n a) ⊔
        HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono n b) := by
  obtain ⟨-, rfl⟩ := lcm_some h
  refine ⟨by simp [ha, hb], ?_⟩
  ext i
  simp only [HexMvPolyTheory.monoEquiv_apply, Finsupp.sup_apply, Hex.MvPoly.Kernel.get_mono]
  have hia : i.val < a.length := by omega
  have hib : i.val < b.length := by omega
  simp [List.getD_eq_getElem?_getD, hia, hib, List.getElem_zipWith]

private theorem coprime_get {a b : List Nat} (h : coprime a b = true) :
    a.length = b.length ∧ ∀ i (ha : i < a.length) (hb : i < b.length), a[i] = 0 ∨ b[i] = 0 := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [coprime]
  | cons x xs ih =>
    cases b with
    | nil => simp [coprime] at h
    | cons y ys =>
      simp only [coprime, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      have := ih h.2
      refine ⟨by simp [this.1], ?_⟩
      intro i ha hb
      cases i with
      | zero => simpa using h.1
      | succ i => simpa using this.2 i (by simpa using ha) (by simpa using hb)

/-- Serialized coprimality is disjointness of exponent supports. -/
theorem coprime_eq {n : Nat} {a b : List Nat} (ha : a.length = n) (hb : b.length = n)
    (h : coprime a b = true) :
    HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono n a) ⊓
      HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono n b) = 0 := by
  obtain ⟨-, hz⟩ := coprime_get h
  ext i
  simp only [HexMvPolyTheory.monoEquiv_apply, Finsupp.inf_apply, Hex.MvPoly.Kernel.get_mono,
    Finsupp.coe_zero, Pi.zero_apply]
  have hia : i.val < a.length := by omega
  have hib : i.val < b.length := by omega
  rcases hz i.val hia hib with h | h <;>
    simp [List.getD_eq_getElem?_getD, hia, hib, h]

variable {C : Hex.Groebner.Coefficients} {K : Type*} [Field K] [DecidableEq K]
  (L : Presentation C K) {n : Nat} (order : Hex.Groebner.TermOrder)
local notation "denote" => L.denote (n := n) (cmp := order.cmp n)
local notation "Canonical" => C.Canonical n
local notation "m" => toMonomialOrder (order.cmp n)
/-- `S(f, g)` is a combination of `G` with every product strictly below the pair LCM. -/
local notation "PairRep " G:max f:max g:max =>
  RepBelow (m) G (lcmSyn (m) f g) (MonomialOrder.sPolynomial (m) f g)

/-- An accepted quotient entry has a product that is zero or strictly below the
bound: the product's degree is at most the sum of the two leading monomials. -/
theorem productBelow_sound {basis : Array Polynomial} (hb : ∀ g ∈ basis, Canonical g)
    {bound : List Nat} (hl : bound.length = n) {k : Nat} {q : Polynomial} (hk : k < basis.size)
    (hq : Canonical q) (h : productBelow order (basis.map (leading order)) bound (k, q) = true) :
    denote q * denote basis[k] = 0 ∨ (m).toSyn ((m).degree (denote q * denote basis[k])) <
      (m).toSyn (HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono n bound)) := by
  have hg := hb _ (Array.getElem_mem hk)
  cases ha : leading order q with
  | none =>
    left
    rw [leading_eq_none.mp ha, L.denote_nil, zero_mul]
  | some a =>
    cases hc : leading order basis[k] with
    | none =>
      simp [productBelow, ha, Array.getElem?_map, Array.getElem?_eq_getElem hk, hc] at h
    | some b =>
      right
      have hc' : compare order (Hex.MvPoly.Kernel.addExp a.1 b.1) bound = .lt := by
        simpa [productBelow, ha, Array.getElem?_map, Array.getElem?_eq_getElem hk, hc] using h
      have la : a.1.length = n := hq.1.1 _ (leading_mem ha)
      have lb : b.1.length = n := hg.1.1 _ (leading_mem hc)
      rw [compare_mono order (Hex.MvPoly.Kernel.length_addExp la lb) hl] at hc'
      have hlt := (compare_lt (order.cmp n) _ _).mp hc'
      rw [Hex.MvPoly.Kernel.mono_addExp la lb, HexMvPolyTheory.monoEquiv_mul,
        ← leading_degree L order hq ha, ← leading_degree L order hg hc] at hlt
      exact lt_of_le_of_lt (MonomialOrder.degree_mul_le) hlt

include L in
private theorem sparseProducts_canonical {basis : Array Polynomial}
    (hb : ∀ g ∈ basis, Canonical g) :
    ∀ {quotients : List (Nat × Polynomial)} {rows : List Polynomial},
      (∀ e ∈ quotients, Canonical e.2) → sparseProducts C basis quotients = some rows →
        ∀ row ∈ rows, Canonical row
  | [], rows, _, h => by
    simp only [sparseProducts, Option.some.injEq] at h
    subst h
    simp
  | (k, q) :: rest, rows, hq, h => by
    simp only [sparseProducts, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨g, hg, tail, ht, rfl⟩ := h
    intro row hrow
    rcases List.mem_cons.mp hrow with rfl | hrow
    · exact L.mulPoly_canonical (hq (k, q) (by simp))
        (hb g (Array.mem_of_getElem? hg))
    · exact sparseProducts_canonical hb (fun e he => hq e (by simp [he])) ht row hrow

private theorem sparseProducts_denote {basis : Array Polynomial}
    (hb : ∀ g ∈ basis, Canonical g) :
    ∀ {quotients : List (Nat × Polynomial)} {rows : List Polynomial},
      (∀ e ∈ quotients, Canonical e.2) → sparseProducts C basis quotients = some rows →
        ∃ l : List (MvPolynomial (Fin n) K × MvPolynomial (Fin n) K),
          (∀ e ∈ l, ∃ k q, (k, q) ∈ quotients ∧ ∃ hk : k < basis.size,
            e = (denote q, denote basis[k])) ∧
          rows.map (fun row => denote row) = l.map fun e => e.1 * e.2
  | [], rows, _, h => by
    simp only [sparseProducts, Option.some.injEq] at h
    subst h
    exact ⟨[], by simp, by simp⟩
  | (k, q) :: rest, rows, hq, h => by
    simp only [sparseProducts, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨g, hg, tail, ht, rfl⟩ := h
    obtain ⟨l, hl, he⟩ := sparseProducts_denote hb (fun e he => hq e (by simp [he])) ht
    obtain ⟨hk, rfl⟩ := Array.getElem?_eq_some_iff.mp hg
    refine ⟨(denote q, denote basis[k]) :: l, ?_, ?_⟩
    · intro e he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨k, q, by simp, hk, rfl⟩
      · obtain ⟨k', q', hm, hk', rfl⟩ := hl e he'
        exact ⟨k', q', List.mem_cons_of_mem _ hm, hk', rfl⟩
    · rw [List.map_cons, he, L.denote_mulPoly (hq (k, q) (by simp)) (hb _ (Array.getElem_mem hk))]
      rfl

/-- An accepted sparse quotient row gives an LCM representation. -/
theorem checkQuotients_sound {basis : Array Polynomial}
    (hb : ∀ g ∈ basis, Canonical g) {quotients : List (Nat × Polynomial)}
    {bound : List Nat} {target : Polynomial} (ht : Canonical target) (hl : bound.length = n)
    {f g : MvPolynomial (Fin n) K} (hs : denote target = (m).sPolynomial f g)
    (hd : HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono n bound) = (m).degree f ⊔ (m).degree g)
    (h : checkQuotients C n order basis (basis.map (leading order)) quotients bound target = true) :
    PairRep (Set.range fun k : Fin basis.size => denote basis[k]) f g := by
  simp only [checkQuotients, Bool.and_eq_true, combination_eq, combinationPortable] at h
  obtain ⟨⟨-, hq⟩, h⟩ := h
  have hq' : ∀ e ∈ quotients, Canonical e.2 ∧
      productBelow order (basis.map (leading order)) bound e = true := fun e he => by
    have := List.all_eq_true.mp hq e he
    simp only [Bool.and_eq_true] at this
    exact ⟨C.isCanonical_iff.mp this.1, this.2⟩
  cases hr : sparseProducts C basis quotients with
  | none => simp [hr] at h
  | some rows =>
    simp only [hr] at h
    have hc := sparseProducts_canonical L hb (fun e he => (hq' e he).1) hr
    obtain ⟨l, hlG, he⟩ := sparseProducts_denote L order hb (fun e he => (hq' e he).1) hr
    have identity := (L.beq_iff (cmp := order.cmp n) (sum_canonical L _ hc) ht).mp h
    rw [sum_denote L order _ hc, hs] at identity
    refine RepBelow.of_list l (fun e hel => ?_) (by rw [← identity, he]) ?_
    · obtain ⟨k, q, -, hk, rfl⟩ := hlG e hel
      exact ⟨⟨k, hk⟩, rfl⟩
    · intro e hel
      obtain ⟨k, q, hm, hk, rfl⟩ := hlG e hel
      rw [lcmSyn, ← hd]
      obtain ⟨cq, hbq⟩ := hq' (k, q) hm
      exact productBelow_sound L order hb hl hk cq hbq

private theorem slot_inj {s i j a b : Nat} (hj : j < s) (hb : b < s)
    (h : a * s + b = i * s + j) : a = i ∧ b = j := by
  have hs : 0 < s := by omega
  have d := congrArg (· / s) h
  have r := congrArg (· % s) h
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hb,
    Nat.add_comm (i * s), Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hj] at d
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb,
    Nat.add_comm (i * s), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj] at r
  omega

variable (basis : Array Polynomial)

variable (n) in
/-- Every recorded pair has an LCM representation. -/
def Justified (table : Nat) : Prop :=
  ∀ i j (hi : i < basis.size) (hj : j < basis.size), table.testBit (i * basis.size + j) = true →
    PairRep (Set.range fun k : Fin basis.size => denote basis[k])
      (denote basis[i]) (denote basis[j])

variable (C n) in
/-- The heads of a canonical, nonzero, monic basis. -/
structure Heads : Prop where
  canonical : ∀ g ∈ basis, Canonical g
  monic : ∀ (i : Nat) (hi : i < basis.size),
    ∃ a, leading order basis[i] = some a ∧ a.2 = 1

variable {L order basis}

private theorem head_degree (hh : Heads C n order basis) {i : Nat} (hi : i < basis.size)
    {a : List Nat × Nat} (ha : leading order basis[i] = some a) :
    a.1.length = n ∧ (m).degree (denote basis[i]) =
      HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono n a.1) :=
  ⟨(hh.canonical _ (Array.getElem_mem hi)).1.1 _ (leading_mem ha),
    leading_degree L order (hh.canonical _ (Array.getElem_mem hi)) ha⟩

private theorem head_monic (hh : Heads C n order basis) {i : Nat} (hi : i < basis.size) :
    (m).Monic (denote basis[i]) := by
  obtain ⟨a, ha, h1⟩ := hh.monic i hi
  rw [MonomialOrder.Monic, leading_coefficient L order (hh.canonical _ (Array.getElem_mem hi)) ha,
    h1, L.decode_one]

private theorem heads_get {i : Nat} {a : Option (List Nat × Nat)}
    (h : (basis.map (leading order))[i]? = some a) :
    ∃ hi : i < basis.size, leading order basis[i] = a := by
  rw [Array.getElem?_map] at h
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hg
  exact ⟨hi, rfl⟩

private theorem mem_range {i : Nat} (hi : i < basis.size) :
    denote basis[i] ∈ Set.range fun k : Fin basis.size => denote basis[k] := ⟨⟨i, hi⟩, rfl⟩

/-- Diagonal, recorded and coprime pairs all have LCM representations. -/
theorem known_sound (hh : Heads C n order basis) {table : Nat} (ht : Justified L n order basis table)
    {i j : Nat} (hi : i < basis.size) (hj : j < basis.size)
    (h : known (basis.map (leading order)) table i j = true) :
    PairRep (Set.range fun k : Fin basis.size => denote basis[k])
      (denote basis[i]) (denote basis[j]) := by
  simp only [known, Bool.or_eq_true, beq_iff_eq, Array.size_map] at h
  rcases h with (rfl | h) | h
  · rw [MonomialOrder.sPolynomial_self]; exact RepBelow.zero _
  · exact ht i j hi hj h
  · obtain ⟨a, ha, -⟩ := hh.monic i hi
    obtain ⟨b, hb, -⟩ := hh.monic j hj
    simp only [Array.getElem?_map, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hj,
      Option.map_some, ha, hb] at h
    obtain ⟨la, da⟩ := head_degree (L := L) hh hi ha
    obtain ⟨lb, db⟩ := head_degree (L := L) hh hj hb
    exact RepBelow.coprime _ (mem_range (L := L) hi) (mem_range (L := L) hj) (by rw [da, db]; exact coprime_eq la lb h)

private theorem record_sound {table : Nat}
    (ht : Justified L n order basis table) {i j : Nat} (hi : i < basis.size) (hj : j < basis.size)
    (hr : PairRep (Set.range fun k : Fin basis.size => denote basis[k])
      (denote basis[i]) (denote basis[j])) :
    Justified L n order basis (record basis.size table i j) := by
  intro a b ha hb h
  simp only [record, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact ht a b ha hb h
  · obtain ⟨rfl, rfl⟩ := slot_inj hj hb h.symm
    exact hr
  · obtain ⟨rfl, rfl⟩ := slot_inj hi hb h.symm
    exact RepBelow.symm hr

/-- An accepted quotient row preserves the justification invariant. -/
theorem checkReduce_sound (hh : Heads C n order basis) {table table' : Nat}
    (ht : Justified L n order basis table) {i j : Nat} {quotients : List (Nat × Polynomial)}
    (h : checkReduce C n order basis (basis.map (leading order)) table i j quotients = some table') :
    Justified L n order basis table' := by
  simp only [checkReduce] at h
  split at h
  · rename_i f g a b hf hg ha hb
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hf
    obtain ⟨hj, rfl⟩ := Array.getElem?_eq_some_iff.mp hg
    obtain ⟨_, ha⟩ := heads_get ha
    obtain ⟨_, hb⟩ := heads_get hb
    split at h
    · simp at h
    · rename_i bound hl
      split at h
      · rename_i hq
        simp only [Option.some.injEq] at h
        subst h
        rw [← ha, ← hb, sPolynomialHeads_eq] at hq
        obtain ⟨la, da⟩ := head_degree (L := L) hh hi ha
        obtain ⟨lb, db⟩ := head_degree (L := L) hh hj hb
        obtain ⟨len, hd⟩ := lcm_eq la lb hl
        have cf := hh.canonical _ (Array.getElem_mem hi)
        have cg := hh.canonical _ (Array.getElem_mem hj)
        apply record_sound ht hi hj
        refine checkQuotients_sound L order hh.canonical (sPolynomial_canonical L order cf cg) len
          (sPolynomial_eq L order cf cg) (by rw [hd, da, db]) hq
      · simp at h
  · simp at h

/-- Each accepted entry preserves the justification invariant. -/
theorem checkPair_sound (hh : Heads C n order basis) {table table' : Nat}
    (ht : Justified L n order basis table) {pair : Pair}
    (h : checkPair C n order basis (basis.map (leading order)) table pair = some table') :
    Justified L n order basis table' := by
  cases pair with
  | reduce i j quotients => exact checkReduce_sound hh ht h
  | divide i j steps =>
    simp only [checkPair] at h
    split at h
    · simp at h
    · exact checkReduce_sound hh ht h
  | chain i j k =>
    simp only [checkPair] at h
    split at h
    · rename_i a b c ha hb hc
      obtain ⟨hi, ha⟩ := heads_get ha
      obtain ⟨hj, hb⟩ := heads_get hb
      obtain ⟨hk, hc⟩ := heads_get hc
      split at h
      · simp at h
      · rename_i bound hl
        split at h
        · rename_i hq
          simp only [Bool.and_eq_true] at hq
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨la, da⟩ := head_degree (L := L) hh hi ha
          obtain ⟨lb, db⟩ := head_degree (L := L) hh hj hb
          obtain ⟨lc, dc⟩ := head_degree (L := L) hh hk hc
          obtain ⟨len, hd⟩ := lcm_eq la lb hl
          apply record_sound ht hi hj
          apply RepBelow.chain _ (head_monic (L := L) hh hk).ne_zero
            (by rw [da, db, dc, ← hd]; exact (divides_mono lc len).mp hq.1.1)
            (known_sound hh ht hi hk hq.1.2) (known_sound hh ht hk hj hq.2)
        · simp at h
    · simp at h

theorem checkPairList_sound (hh : Heads C n order basis) :
    ∀ {table table' : Nat} {pairs : List Pair}, Justified L n order basis table →
      checkPairList C n order basis (basis.map (leading order)) table pairs = some table' →
        Justified L n order basis table'
  | _, _, [], ht, h => by simp only [checkPairList, Option.some.injEq] at h; exact h ▸ ht
  | _, _, _ :: _, ht, h => by
    simp only [checkPairList, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨t, h₁, h₂⟩ := h
    exact checkPairList_sound hh (checkPair_sound hh ht h₁) h₂

variable (L) in
/-- Accepted pair justifications give an LCM representation of every S-pair. -/
theorem checkPairs_sound {pairs : List Pair} (h : checkPairs C n order basis pairs = true)
    (i j : Fin basis.size) :
    PairRep (Set.range fun k : Fin basis.size => denote basis[k])
      (denote basis[i]) (denote basis[j]) := by
  simp only [checkPairs, Bool.and_eq_true] at h
  obtain ⟨⟨hc, hm⟩, h⟩ := h
  have hh : Heads C n order basis := by
    refine ⟨fun g hg => C.isCanonical_iff.mp
      (List.all_eq_true.mp hc g (Array.mem_def.mp hg)), fun i hi => ?_⟩
    have := List.all_eq_true.mp hm (leading order basis[i])
      (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨basis[i], Array.getElem_mem hi, rfl⟩))
    cases ha : leading order basis[i] with
    | none => simp [ha] at this
    | some a => exact ⟨a, rfl, by simpa [ha] using this⟩
  cases hl : checkPairList C n order basis (basis.map (leading order)) 0 pairs with
  | none => simp [hl] at h
  | some table =>
    simp only [hl] at h
    have ht := checkPairList_sound (L := L) hh (table := 0)
      (fun a b _ _ h => by simp at h) hl
    have hi := List.all_eq_true.mp h i (by simp)
    exact known_sound hh ht i.isLt j.isLt (List.all_eq_true.mp hi j (by simp))

end HexGroebnerTheory.Certificate
