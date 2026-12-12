/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Coverage.Install
public import HexGroebnerTheory.Refines.Coverage.Select
public import HexGroebnerTheory.Refines.Solve
public import HexGroebnerTheory.Refines.Multiply.Cache
public import HexGroebnerTheory.Refines.Index
public import HexGroebnerTheory.Refines.Normalize
public import HexGroebnerTheory.Refines.Final
public import HexGroebner.F4
import all HexGroebner.F4

@[expose] public section

/-! The F4 driver invariant.

Write `B` for the basis of a checkpoint, `T` for the arena of the workspace,
`⟦·⟧` for `denotePoly context T` and `F` for the denoted input generators.
`Inv context F s cp` is the invariant at a `.pairs` checkpoint (items 1 to 6 of
§Driver invariant in `PLAN-refines.md`):

* the arena, the support scratch and the reducer cache are valid; every basis
  element is canonical, nonzero and monic, with pairwise distinct leading
  identifiers (`Basis`); every heap pair's LCM identifier denotes the LCM of
  the leading monomials of its endpoints;
* `Ideal.span ⟦B⟧ = Ideal.span F`;
* the S-polynomial of every resolved pair has a standard representation over
  `⟦B⟧` strictly below its LCM (`RepBelow`);
* the queue satisfies the coverage invariant `Coverage.Inv` for the leading
  monomials of `B`, for some ghost level function.

`Ready` is the hypothesis of final interreduction: a valid arena, scratch and
cache, and a canonical nonzero Gröbner basis of `Ideal.span F`. `Inv.ready`
derives it on an empty heap through `Coverage.groebner_of_empty`. `Unit` is the
unit exit: the basis is a single canonical polynomial denoting `1`, and `1`
lies in `Ideal.span F`. `unit_spec` and `one_of_unit` describe the executable
unit detection `F4.unit`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Round
open Hex.Groebner Solve
open scoped Solve

variable (context : Context)

/-- Denotation of basis entry `i`. -/
def den (T : MonomialTable) (B : Array BasisElement) (i : ℕ) : Poly context :=
  denotePoly context T B[i]!.polynomial

/-- Leading monomial of basis entry `i`: the exponent vector of its leading identifier. -/
def lm (T : MonomialTable) (B : Array BasisElement) (i : ℕ) : Fin context.variables →₀ ℕ :=
  mono T context.variables (Index.lead B i)

/-- The basis part of the driver invariant: canonical, nonzero and monic
elements with pairwise distinct leading identifiers. -/
structure Basis (T : MonomialTable) (B : Array BasisElement) : Prop where
  canonical : ∀ g ∈ B, Canonical context T g.polynomial
  nonzero : ∀ g ∈ B, 0 < g.polynomial.size
  monic : ∀ g ∈ B, (order context).leadingCoeff (denotePoly context T g.polynomial) = 1
  distinct : ∀ i < B.size, ∀ j < B.size, Index.lead B i = Index.lead B j → i = j

/-- **The F4 driver invariant** at a `.pairs` checkpoint `cp` over the workspace
`s`, for the denoted input generators `F`. It does not constrain `cp.phase`;
the contracts state the phase separately. -/
structure Inv (F : List (Poly context)) (s : Workspace) (cp : F4.Checkpoint) : Prop where
  table : TableValid s.table context.variables
  support : Support.SupportValid s.support
  cache : Cache.Valid s.table context.variables cp.cache
  basis : Basis context s.table cp.basis
  /-- Every heap pair's LCM identifier denotes the LCM of its endpoints' leading monomials. -/
  lcm : ∀ p ∈ PairHeap.toMultiset cp.queue.heap, p.lcm < s.table.count ∧
    mono s.table context.variables p.lcm = lm context s.table cp.basis p.left ⊔ lm context s.table cp.basis p.right
  /-- Ideal preservation. -/
  ideal : Ideal.span {x | x ∈ denotes context s.table cp.basis} = Ideal.span {f | f ∈ F}
  /-- Every resolved pair has a standard representation strictly below its LCM. -/
  resolved : ∀ k ∈ cp.queue.resolved,
    RepBelow (order context) {x | x ∈ denotes context s.table cp.basis}
      (lcmSyn (order context) (den context s.table cp.basis k.1) (den context s.table cp.basis k.2))
      ((order context).sPolynomial (den context s.table cp.basis k.1) (den context s.table cp.basis k.2))
  /-- Pair-criterion soundness, coverage, eligibility frontier and pair metadata. -/
  queue : ∃ lev, Coverage.Inv (order context) (lm context s.table cp.basis) lev cp.basis.size cp.queue

/-- **Ready for final interreduction**: the hypotheses of `Final.interreduce_spec`. -/
structure Ready (F : List (Poly context)) (s : Workspace) (basis : Array BasisElement)
    (cache : ReducerCache) : Prop where
  table : TableValid s.table context.variables
  support : Support.SupportValid s.support
  cache : Cache.Valid s.table context.variables cache
  elements : ∀ g ∈ basis, Canonical context s.table g.polynomial ∧ 0 < g.polynomial.size
  groebner : IsGroebnerBasis (order context) {x | x ∈ denotes context s.table basis}
    (Ideal.span {f | f ∈ F})

/-- **Unit exit**: over a valid arena and scratch, the basis is one canonical
nonzero polynomial denoting `1`, and `1` lies in the input ideal. -/
def Unit (F : List (Poly context)) (s : Workspace) (basis : Array BasisElement) : Prop :=
  ∃ g, basis = #[g] ∧ TableValid s.table context.variables ∧ Support.SupportValid s.support ∧ Canonical context s.table g.polynomial ∧ 0 < g.polynomial.size ∧
    denotePoly context s.table g.polynomial = 1 ∧ (1 : Poly context) ∈ Ideal.span {f | f ∈ F}

variable {context}

/-! Stability under arena extension. -/

theorem den_extend {T T' : MonomialTable} {B : Array BasisElement}
    (hT : T.arity = context.variables) (hx : Extends T T') (hB : ∀ g ∈ B, Canonical context T g.polynomial)
    {i : ℕ} (hi : i < B.size) : den context T' B i = den context T B i := by
  unfold den
  rw [getElem!_pos B i hi]
  exact denotePoly_extend context hT hx (hB _ (Array.getElem_mem hi)).ids

theorem denotes_extend {T T' : MonomialTable} {B : Array BasisElement}
    (hT : T.arity = context.variables) (hx : Extends T T') (hB : ∀ g ∈ B, Canonical context T g.polynomial) :
    denotes context T' B = denotes context T B := by
  unfold denotes
  refine List.map_congr_left fun g hg => ?_
  exact denotePoly_extend context hT hx (hB g (Array.mem_toList_iff.mp hg)).ids

theorem lead_lt {T : MonomialTable} {B : Array BasisElement} (h : Basis context T B) {i : ℕ}
    (hi : i < B.size) : Index.lead B i < T.count := by
  have hg := Array.getElem_mem hi
  unfold Index.lead
  rw [getElem!_pos B i hi]
  exact (h.canonical _ hg).ids 0 (h.nonzero _ hg)

theorem lm_extend {T T' : MonomialTable} {B : Array BasisElement} (h : Basis context T B)
    (hT : T.arity = context.variables) (hx : Extends T T') {i : ℕ} (hi : i < B.size) :
    lm context T' B i = lm context T B i :=
  Normalize.mono_extend context hT hx (lead_lt h hi)

theorem Basis.extend {T T' : MonomialTable} {B : Array BasisElement} (h : Basis context T B)
    (hT : T.arity = context.variables) (hx : Extends T T') : Basis context T' B where
  canonical g hg := (h.canonical g hg).extend hT hx
  nonzero := h.nonzero
  monic g hg := by rw [denotePoly_extend context hT hx (h.canonical g hg).ids]; exact h.monic g hg
  distinct := h.distinct

/-- The degree of a basis denotation is its leading monomial. -/
theorem Basis.degree {T : MonomialTable} {B : Array BasisElement} (h : Basis context T B)
    (hT : T.arity = context.variables) {i : ℕ} (hi : i < B.size) :
    (order context).degree (den context T B i) = lm context T B i := by
  have hg := Array.getElem_mem hi
  unfold den lm Index.lead
  rw [getElem!_pos B i hi]
  exact (h.canonical _ hg).degree hT (h.nonzero _ hg)

theorem Basis.ne_zero {T : MonomialTable} {B : Array BasisElement} (h : Basis context T B)
    (hT : T.arity = context.variables) {i : ℕ} (hi : i < B.size) : den context T B i ≠ 0 := by
  have hg := Array.getElem_mem hi
  unfold den
  rw [getElem!_pos B i hi]
  intro h0
  have := ((h.canonical _ hg).size_eq_zero hT).mpr h0
  have := h.nonzero _ hg
  omega

/-- Pairwise distinct leading identifiers below the arena size bound the basis size. -/
theorem Basis.size_le {T : MonomialTable} {B : Array BasisElement} (h : Basis context T B) :
    B.size ≤ T.count := by
  have hinj : Set.InjOn (Index.lead B) (Finset.range B.size : Set ℕ) := by
    intro i hi j hj he
    exact h.distinct i (by simpa using hi) j (by simpa using hj) he
  have := Finset.card_le_card_of_injOn (Index.lead B) (t := Finset.range T.count)
    (fun i hi => by simpa using lead_lt h (by simpa using hi)) hinj
  simpa using this

theorem mem_denotes {T : MonomialTable} {B : Array BasisElement} {x : Poly context} :
    x ∈ denotes context T B ↔ ∃ i < B.size, den context T B i = x := by
  unfold denotes den
  simp only [List.mem_map, Array.mem_toList_iff, Array.mem_iff_getElem]
  constructor
  · rintro ⟨g, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, by rw [getElem!_pos B i hi]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨B[i], ⟨i, hi, rfl⟩, by rw [getElem!_pos B i hi]⟩

theorem den_mem {T : MonomialTable} {B : Array BasisElement} {i : ℕ} (hi : i < B.size) :
    den context T B i ∈ denotes context T B :=
  mem_denotes.mpr ⟨i, hi, rfl⟩

/-! The empty-heap exit. -/

variable {F : List (Poly context)}

/-- **Gröbner basis on an empty heap.** The driver invariant with no queued pair
gives the hypotheses of final interreduction. -/
theorem Inv.ready {s : Workspace} {cp : F4.Checkpoint} (h : Inv context F s cp)
    (hempty : PairHeap.toMultiset cp.queue.heap = 0) : Ready context F s cp.basis cp.cache := by
  have hT := h.table.arity
  obtain ⟨lev, hq⟩ := h.queue
  have hrange : Set.range (fun i : Fin cp.basis.size => den context s.table cp.basis i) =
      {x | x ∈ denotes context s.table cp.basis} := by
    ext x
    rw [Set.mem_range, Set.mem_ofPred_eq, mem_denotes]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩
  have hres : ∀ i j : Fin cp.basis.size, i < j → ((i : ℕ), (j : ℕ)) ∈ cp.queue.resolved →
      RepBelow (order context) (Set.range fun i : Fin cp.basis.size => den context s.table cp.basis i)
        (lcmSyn (order context) (den context s.table cp.basis i) (den context s.table cp.basis j))
        ((order context).sPolynomial (den context s.table cp.basis i) (den context s.table cp.basis j)) :=
    fun i j _ hr => by rw [hrange]; exact (h.resolved _ hr :)
  have hG := Coverage.groebner_of_empty hq hempty
    (fun i : Fin cp.basis.size => den context s.table cp.basis i)
    (fun i => h.basis.ne_zero hT i.2) (fun i => h.basis.degree hT i.2) hres
  rw [hrange, h.ideal] at hG
  exact ⟨h.table, h.support, h.cache, fun g hg => ⟨h.basis.canonical g hg, h.basis.nonzero g hg⟩, hG⟩

/-! Unit detection. -/

/-- `F4.unit` charges work only, and a found element is a basis member with a
nonzero polynomial whose leading identifier has cached degree zero. -/
private theorem unit_spec {limits : Limits} {basis : Array BasisElement} {s : Workspace} :
    Holds ((F4.unit limits basis).run s)
      (fun r s' => Frame s s' ∧ ∀ g, r = some g → g ∈ basis ∧ 0 < g.polynomial.size ∧
        s.table.degree (g.polynomial.monomial 0) = 0)
      (fun _ s' => Frame s s') := by
  unfold F4.unit
  refine holds_spend_bind _ _ _ _ (fun s' hf => ?_) (fun s' hf => hf)
  rw [Solve.holds_get_bind]
  refine ⟨hf, fun g hg => ?_⟩
  have hm := Array.mem_of_find?_eq_some hg
  have hp := Array.find?_some hg
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp
  rw [hf.1] at hp
  exact ⟨hm, Nat.pos_of_ne_zero hp.1, hp.2⟩

/-- A canonical monic polynomial whose leading identifier has cached degree zero
over a coherent arena denotes `1`. -/
theorem one_of_unit {T : MonomialTable} {p : Hex.Groebner.Polynomial}
    (hT : Coherent T context.variables) (hc : Canonical context T p) (hp : 0 < p.size)
    (hmonic : (order context).leadingCoeff (denotePoly context T p) = 1)
    (hdeg : T.degree (p.monomial 0) = 0) : denotePoly context T p = 1 := by
  have hd := hc.degree hT.arity hp
  have h0 : mono T context.variables (p.monomial 0) = 0 := by
    rw [hT.degree _ (hc.ids 0 hp)] at hdeg
    ext i
    rw [Coverage.mono_apply, Finsupp.coe_zero, Pi.zero_apply]
    have := (Finset.sum_eq_zero_iff.mp hdeg) i (Finset.mem_univ _)
    rwa [Fin.getElem_fin, Index.getElem_vec T _ _ i.1 i.2] at this
  rw [h0] at hd
  rw [(order context).eq_C_of_degree_eq_zero hd, hmonic, MvPolynomial.C_1]

/-- **The unit exit is a completed basis**: `{1}` is the reduced Gröbner basis
of an ideal containing `1`, so the unit exit satisfies the contract of final
interreduction over its own arena. -/
theorem Unit.interreduced {s : Workspace} {basis : Array BasisElement} (h : Unit context F s basis) :
    Final.Interreduced context s.table s (Ideal.span {f | f ∈ F}) basis := by
  obtain ⟨g, rfl, hT, hS, hc, h0, h1, hI⟩ := h
  have hset : {x | x ∈ denotes context s.table #[g]} = {1} := by
    ext x; simp [denotes, h1]
  have hdeg : (order context).degree (denotePoly context s.table g.polynomial) = 0 := by
    rw [h1]; exact (order context).degree_one
  refine ⟨Extends.refl _, hT, hS, fun x hx => by
      rw [Array.mem_singleton] at hx; subst hx; exact ⟨hc, h0⟩, ?_, ?_, ?_⟩
  · rw [hset]
    refine ⟨Set.singleton_subset_iff.mpr hI, fun f _ hf => ⟨1, rfl, one_ne_zero, ?_⟩⟩
    rw [(order context).degree_one]; exact zero_le
  · rw [hset]
    rintro x rfl
    refine ⟨one_ne_zero, (order context).leadingCoeff_one, fun c hc' y hy _ => ⟨hy, ?_⟩⟩
    rw [MvPolynomial.support_one, Finset.mem_singleton] at hc'
    rw [hc', (order context).degree_one]
  · intro i j hij
    have hi := i.2; have hj := j.2
    simp only [List.size_toArray, List.length_cons, List.length_nil] at hi hj
    exact absurd hij (by omega)

end HexGroebnerTheory.Refines.Round

end

/-- info: 'HexGroebnerTheory.Refines.Round.Inv.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Round.Inv.ready
/-- info: 'HexGroebnerTheory.Refines.Round.Unit.interreduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Round.Unit.interreduced
