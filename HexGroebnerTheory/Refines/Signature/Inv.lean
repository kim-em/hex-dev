/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Driver.Labelled
public import HexGroebnerTheory.Refines.Signature.Order
public import HexGroebnerTheory.Refines.Signature.Install
public import HexGroebnerTheory.Refines.Signature.Principal
import all HexGroebner.Signature.Basic

@[expose] public section

/-! The labelled invariant of signature F4 (`PLAN-refines-signature.md` §2.4,
D0 and D5).

Fix indexed generators `f : Fin r → Poly context` and a labelling
`lab : ℕ → Label` of the labelled basis. Exact labels are ghost data: the state
stores each element's index, multiplier and Schreyer monomial, the invariant
reads the index and Schreyer monomial (`Represents`), and `lab k` carries the
module term and the denoted polynomial of element `k`.

* `Valid` is the bookkeeping of a labelled state: the parallel arrays are
  aligned, the generators are nonzero with stored leading monomials, every
  element is canonical, nonzero and exactly labelled, the packed leading
  and Schreyer rows decode to the labels, the ranks order the ratios, every
  syzygy-set member is the Schreyer monomial of a syzygy signature of its
  index, and every pending class has aligned packed buffers and interned
  signatures of the arena.
* `Cover` is pair coverage: every regular pair `(x, y)`, `x` of larger ratio,
  has a J-pair signature `T` that is a syzygy signature, that is pending
  (`InPending`), or that the labelled basis covers below the LCM of the
  leading monomials (`Covered`).
* `Inv` adds the arena, scratch and cache, the echelon form plain F4 restarts
  from at a handover, the ideal of the generators, and `Gens`: the first `r`
  elements are the generators with signatures `eᵢ`.

`Inv.ready` is D5: with no pending signature, the cover criterion
(`groebner_of_cover`) makes the labelled basis a Gröbner basis of the input
ideal. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Signature HexGroebnerTheory.Signature Solve
open scoped Solve

variable (context : Context)

section Defs

variable {r : ℕ} (T : MonomialTable) (f : Fin r → Poly context)

/-- A pending class holds a copy of the module term `t`: a packed copy with the
index and Schreyer exponents of `t`, or an interned copy representing it. -/
def Copy (e : Hex.Groebner.Signature.Pending) (t : Term (order context) f) : Prop :=
  (∃ k < e.packed, Native.read e.index 4 (4 * k) = t.index.val ∧
      ∀ v : Fin context.variables, vecAt context.variables e.exps k v = t.schreyer v) ∨
    ∃ a ∈ e.sigs, a.schreyer < T.count ∧ Represents T a t

/-- Some pending class holds a copy of `t`. -/
def InPending (pending : Std.TreeMap Nat Hex.Groebner.Signature.Pending)
    (t : Term (order context) f) : Prop :=
  ∃ d, Copy context T f (pending.getD d {}) t

/-- The bookkeeping of a labelled state over the arena `T`, for indexed
generators `f` and labels `lab` of its elements. -/
structure Valid (lab : ℕ → Label (order context) f) (state : State) : Prop where
  aligned : Aligned context state state.basis.size
  leading : state.leading.size = r
  members : state.members.size = r
  genNonzero : ∀ i : Fin r, f i ≠ 0
  genLead : ∀ i : Fin r, state.leading[i.val]! < T.count ∧
    mono T context.variables state.leading[i.val]! = (order context).degree (f i)
  canonical : ∀ k < state.basis.size, Canonical context T state.basis[k]!.polynomial ∧
    0 < state.basis[k]!.polynomial.size
  poly : ∀ k < state.basis.size, (lab k).poly = denotePoly context T state.basis[k]!.polynomial
  exact : ∀ k < state.basis.size, Labelled (order context) f (lab k).sig (lab k).poly
  sig : ∀ k < state.basis.size, state.labels.schreyerAt k < T.count ∧
    Represents T (state.labels.sig k) (lab k).sig
  packed : ∀ k < state.basis.size, ∀ v : Fin context.variables,
    vecAt context.variables state.leads k v = (order context).degree (lab k).poly v ∧
      vecAt context.variables state.sigs k v = (lab k).sig.schreyer v
  rank : RankOk (state.ratio T context.order) state.basis.size state.rank state.classes
  syzygySize : state.syzygies.size = r
  syzygy : ∀ j < r, state.syzygies[j]!.valid context.variables = true ∧
    ∀ e < state.syzygies[j]!.size, ∃ t : Term (order context) f, t.index.val = j ∧
      (∀ v : Fin context.variables, t.schreyer v = state.syzygies[j]!.member context.variables e v) ∧
      Syzygy (order context) f t
  pending : ∀ d, (state.pending.getD d {}).index.size % 4 = 0 ∧
    (state.pending.getD d {}).exps.size =
      4 * context.variables * (state.pending.getD d {}).packed
  interned : ∀ d, ∀ a ∈ (state.pending.getD d {}).sigs, a.schreyer < T.count
  /-- Every pending copy is a copy of a module term. -/
  terms : ∀ d, (∀ k < (state.pending.getD d {}).packed, ∃ t : Term (order context) f,
      Native.read (state.pending.getD d {}).index 4 (4 * k) = t.index.val ∧
      ∀ v : Fin context.variables, vecAt context.variables (state.pending.getD d {}).exps k v =
        t.schreyer v) ∧
    ∀ a ∈ (state.pending.getD d {}).sigs, ∃ t : Term (order context) f, Represents T a t

/-- The first `r` of `n` elements are the indexed generators, with signatures `eᵢ`. -/
def Gens (lab : ℕ → Label (order context) f) (n : ℕ) : Prop :=
  ∀ i : Fin r, i.val < n ∧ (lab i).sig = ⟨i, 0⟩ ∧ (lab i).poly = f i

/-- The labels of the first `n` elements. -/
def labels (lab : ℕ → Label (order context) f) (n : ℕ) : Set (Label (order context) f) :=
  lab '' {k | k < n}

/-- **Pair coverage**: every regular pair of the first `n` elements has a J-pair
signature that is a syzygy signature, pending, or covered below the LCM. -/
def Cover (lab : ℕ → Label (order context) f) (n : ℕ)
    (pending : Std.TreeMap Nat Hex.Groebner.Signature.Pending) : Prop :=
  ∀ a < n, ∀ b < n, Label.RatioLt (order context) f (lab b) (lab a) →
    Syzygy (order context) f (Label.jsig (order context) f (lab a) (lab b)) ∨
      InPending context T f pending (Label.jsig (order context) f (lab a) (lab b)) ∨
      Covered (order context) f (labels context f lab n)
        (Label.jsig (order context) f (lab a) (lab b)) (Label.lcm (order context) f (lab a) (lab b))

end Defs

/-- **The labelled invariant** `SigInv` of a signature checkpoint over the
workspace `s`, for the denoted input generators `F`. -/
structure Inv (F : List (Poly context)) (s : Workspace) (cp : Signature.Checkpoint) : Prop where
  table : TableValid s.table context.variables
  support : Support.SupportValid s.support
  cache : Cache.Valid s.table context.variables cp.cache
  handover : Driver.Handover context F s cp.echelon
  /-- The labelled state, or, for an empty echelon form, the empty labelled
  phase of the zero ideal. -/
  labelled : (∃ (r : ℕ) (f : Fin r → Poly context) (lab : ℕ → Label (order context) f),
    Ideal.span (Set.range f) = Ideal.span {g | g ∈ F} ∧
      Gens context f lab cp.state.basis.size ∧ Valid context s.table f lab cp.state ∧
      Cover context s.table f lab cp.state.basis.size cp.state.pending) ∨
    (cp.state.basis = #[] ∧ cp.state.pending.isEmpty = true ∧ Ideal.span {g | g ∈ F} = ⊥)

variable {context}

section Lemmas

variable {r : ℕ} {T T' : MonomialTable} {f : Fin r → Poly context}
  {lab : ℕ → Label (order context) f} {state : State}

theorem represents_extend (hT : T.arity = context.variables) (hx : Extends T T') {a : Sig}
    {t : Term (order context) f} (ha : a.schreyer < T.count) (h : Represents T a t) :
    Represents T' a t :=
  ⟨h.1, by rw [h.2, Normalize.mono_extend context hT hx ha]⟩

theorem Copy.extend (hT : T.arity = context.variables) (hx : Extends T T')
    {e : Hex.Groebner.Signature.Pending} {t : Term (order context) f} (h : Copy context T f e t) :
    Copy context T' f e t := by
  rcases h with h | ⟨a, ha, hlt, hr⟩
  · exact .inl h
  · exact .inr ⟨a, ha, Nat.lt_of_lt_of_le hlt hx.count, represents_extend hT hx hlt hr⟩

theorem InPending.extend (hT : T.arity = context.variables) (hx : Extends T T')
    {pending : Std.TreeMap Nat Hex.Groebner.Signature.Pending} {t : Term (order context) f}
    (h : InPending context T f pending t) : InPending context T' f pending t := by
  obtain ⟨d, h⟩ := h
  exact ⟨d, h.extend hT hx⟩

theorem labels_mono {n n' : ℕ} (h : n ≤ n') : labels context f lab n ⊆ labels context f lab n' := by
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k, Nat.lt_of_lt_of_le hk h, rfl⟩

/-- `lab` matters only on the first `n` elements. -/
theorem labels_congr {lab' : ℕ → Label (order context) f} {n : ℕ}
    (h : ∀ k < n, lab' k = lab k) : labels context f lab' n = labels context f lab n := by
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, (h k hk).symm⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, h k hk⟩

/-- A stored index read through the packed buffer. -/
theorem read_index {labels : Labels} {k : ℕ} :
    Native.read labels.index 4 (4 * k) = labels.indexAt k := by
  unfold Labels.indexAt
  rw [MatrixBytes.packed_read]
  simp only [Width.bytes, Nat.mul_comm 4 k]

namespace Valid

variable (h : Valid context T f lab state)
include h

theorem coherent_lead (hT : Coherent T context.variables) {k : ℕ} (hk : k < state.basis.size) :
    state.leadingAt k < T.count ∧
      mono T context.variables (state.leadingAt k) = (order context).degree (lab k).poly := by
  obtain ⟨hc, hp⟩ := h.canonical k hk
  refine ⟨hc.ids 0 hp, ?_⟩
  rw [h.poly k hk, hc.degree hT.arity hp]
  rfl

theorem poly_ne_zero (hT : T.arity = context.variables) {k : ℕ} (hk : k < state.basis.size) :
    (lab k).poly ≠ 0 := by
  obtain ⟨hc, hp⟩ := h.canonical k hk
  rw [h.poly k hk]
  intro hz
  have := (hc.size_eq_zero hT).mpr hz
  omega


/-- The packed rows decode to the labels, as `Install` reads them. -/
theorem denotes {n : ℕ} (hn : n < state.basis.size) :
    Denotes n state.leads state.sigs state.labels.index lab where
  lead k hk v := (h.packed k (by omega) v).1
  sig k hk v := (h.packed k (by omega) v).2
  index k hk := by rw [read_index]; exact (h.sig k (by omega)).2.1.symm

/-- The stored ratio comparison is the ratio order of the labels. -/
theorem ratio_eq (hT : Coherent T context.variables) {a b : ℕ} (ha : a < state.basis.size)
    (hb : b < state.basis.size) :
    state.ratio T context.order a b =
      compare (Term.shift ((order context).degree (lab b).poly) (lab a).sig)
        (Term.shift ((order context).degree (lab a).poly) (lab b).sig) := by
  rw [State.ratio_def]
  exact compareRatio_eq hT (h.sig a ha).2 (h.sig b hb).2 (h.coherent_lead hT ha).2
    (h.coherent_lead hT hb).2

/-- Strictly smaller rank is strictly smaller ratio. -/
theorem rank_lt (hT : Coherent T context.variables) {a b : ℕ} (ha : a < state.basis.size)
    (hb : b < state.basis.size) :
    state.rank[a]! < state.rank[b]! ↔ Label.RatioLt (order context) f (lab a) (lab b) := by
  rw [h.rank.lt a ha b hb, h.ratio_eq hT ha hb, compare_lt_iff_lt]
  rfl

/-- The stored ratio comparison is a total preorder on the elements. -/
theorem preorder (hT : Coherent T context.variables) :
    TotalPreorder (state.ratio T context.order) state.basis.size :=
  ratio_preorder hT (fun k : Fin state.basis.size => lab k) fun k =>
    ⟨(h.sig k k.isLt).2, (h.coherent_lead hT k.isLt).2⟩

/-- Equal ranks are equal ratios. -/
theorem rank_eq (hT : Coherent T context.variables) {a b : ℕ} (ha : a < state.basis.size)
    (hb : b < state.basis.size) :
    state.rank[a]! = state.rank[b]! ↔
      Term.shift ((order context).degree (lab b).poly) (lab a).sig =
        Term.shift ((order context).degree (lab a).poly) (lab b).sig := by
  rw [RankOk.eq_iff (h.preorder hT) h.rank ha hb, h.ratio_eq hT ha hb, compare_eq_iff_eq]

/-- A syzygy-set member of index `j` decodes to a syzygy signature, so a set
covering the Schreyer monomial of a term `t` of index `j` makes `t` a syzygy
signature. -/
theorem syzygy_of_covers {t : Term (order context) f}
    (hc : (state.syzygies[t.index.val]!).Covers context.variables fun v =>
      if hv : v < context.variables then t.schreyer ⟨v, hv⟩ else 0) :
    Syzygy (order context) f t := by
  obtain ⟨e, he, hd⟩ := hc
  obtain ⟨u, hu, hus, hsyz⟩ := (h.syzygy t.index.val t.index.isLt).2 e he
  refine hsyz.of_dvd ((Term.dvd_iff_schreyer).mpr ⟨Fin.ext hu, fun v => ?_⟩)
  have := hd v.val v.isLt
  simp only [v.isLt, dite_true] at this
  rw [hus v]
  exact this

/-- Every pending copy has the index of a generator. -/
theorem bounded (d : ℕ) : (∀ k < (state.pending.getD d {}).packed,
      Native.read (state.pending.getD d {}).index 4 (4 * k) < r) ∧
    ∀ a ∈ (state.pending.getD d {}).sigs, a.index < r := by
  refine ⟨fun k hk => ?_, fun a ha => ?_⟩
  · obtain ⟨t, ht, -⟩ := (h.terms d).1 k hk
    rw [ht]; exact t.index.isLt
  · obtain ⟨t, ht⟩ := (h.terms d).2 a ha
    rw [← ht.1]; exact t.index.isLt

/-- `Valid` survives an extension of the arena. -/
theorem extend (hT : TableValid T context.variables) (hT' : TableValid T' context.variables)
    (hx : Extends T T') : Valid context T' f lab state := by
  have hcan : ∀ k < state.basis.size, Canonical context T' state.basis[k]!.polynomial ∧
      0 < state.basis[k]!.polynomial.size :=
    fun k hk => ⟨(h.canonical k hk).1.extend hT.arity hx, (h.canonical k hk).2⟩
  have hpoly : ∀ k < state.basis.size,
      (lab k).poly = denotePoly context T' state.basis[k]!.polynomial := fun k hk => by
    rw [h.poly k hk, denotePoly_extend context hT.arity hx (h.canonical k hk).1.ids]
  have hsig : ∀ k < state.basis.size, state.labels.schreyerAt k < T'.count ∧
      Represents T' (state.labels.sig k) (lab k).sig := fun k hk =>
    ⟨Nat.lt_of_lt_of_le (h.sig k hk).1 hx.count,
      represents_extend hT.arity hx (h.sig k hk).1 (h.sig k hk).2⟩
  have hgen : ∀ i : Fin r, state.leading[i.val]! < T'.count ∧
      mono T' context.variables state.leading[i.val]! = (order context).degree (f i) := fun i => by
    obtain ⟨hl, hm⟩ := h.genLead i
    exact ⟨Nat.lt_of_lt_of_le hl hx.count, by rw [Normalize.mono_extend context hT.arity hx hl, hm]⟩
  have hlead : ∀ k < state.basis.size,
      mono T' context.variables (state.leadingAt k) = (order context).degree (lab k).poly :=
    fun k hk => by rw [hpoly k hk, (hcan k hk).1.degree hT'.arity (hcan k hk).2]; rfl
  refine { h with canonical := hcan, poly := hpoly, sig := hsig, genLead := hgen
                  interned := fun d a ha => Nat.lt_of_lt_of_le (h.interned d a ha) hx.count
                  terms := fun d => ⟨(h.terms d).1, fun a ha => by
                    obtain ⟨t, ht⟩ := (h.terms d).2 a ha
                    exact ⟨t, represents_extend hT.arity hx (h.interned d a ha) ht⟩⟩
                  rank := rankOk_congr (fun a ha b hb => ?_) h.rank }
  rw [State.ratio_def, State.ratio_def,
    compareRatio_eq hT'.coherent (hsig a ha).2 (hsig b hb).2 (hlead a ha) (hlead b hb),
    compareRatio_eq hT.coherent (h.sig a ha).2 (h.sig b hb).2 (h.coherent_lead hT.coherent ha).2
      (h.coherent_lead hT.coherent hb).2]

end Valid

theorem Cover.extend (hT : T.arity = context.variables) (hx : Extends T T') {n : ℕ}
    {pending : Std.TreeMap Nat Hex.Groebner.Signature.Pending} (h : Cover context T f lab n pending) :
    Cover context T' f lab n pending := by
  intro a ha b hb hr
  rcases h a ha b hb hr with h | h | h
  · exact .inl h
  · exact .inr (.inl (h.extend hT hx))
  · exact .inr (.inr h)

end Lemmas

/-! # D5: the completed labelled phase -/

section Ready

variable {r : ℕ} {T : MonomialTable} {f : Fin r → Poly context}
  {lab : ℕ → Label (order context) f} {state : State}

theorem not_inPending_empty {pending : Std.TreeMap Nat Hex.Groebner.Signature.Pending}
    (hp : pending.isEmpty = true) {t : Term (order context) f} : ¬ InPending context T f pending t := by
  rintro ⟨d, h⟩
  have hd : d ∉ pending := fun hm => by
    rw [Std.TreeMap.isEmpty_iff_forall_not_mem] at hp
    exact hp d hm
  rw [Std.TreeMap.getD_eq_fallback hd] at h
  rcases h with ⟨k, hk, -⟩ | ⟨a, ha, -⟩
  · simp [Hex.Groebner.Signature.Pending.packed] at hk
  · simp at ha

/-- The labels of the first `n` elements denote the basis. -/
theorem labels_poly (h : Valid context T f lab state) :
    Label.poly '' labels context f lab state.basis.size =
      {x | x ∈ denotes context T state.basis} := by
  ext x
  simp only [labels, Set.image_image, Set.mem_image, Set.mem_ofPred_eq, Round.mem_denotes, Round.den]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, (h.poly k hk).symm⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, h.poly k hk⟩

/-- **D5.** Under `Valid` and coverage with no pending signature, the labelled
basis is a Gröbner basis of the ideal of the indexed generators. -/
theorem groebner (hT : TableValid T context.variables) (h : Valid context T f lab state)
    (hg : Gens context f lab state.basis.size)
    (hc : Cover context T f lab state.basis.size state.pending) (hp : state.pending.isEmpty = true) :
    IsGroebnerBasis (order context) {x | x ∈ denotes context T state.basis}
      (Ideal.span (Set.range f)) := by
  rw [← labels_poly h]
  refine HexGroebnerTheory.Signature.groebner_of_cover (H := {t | Syzygy (order context) f t}) ?_ ?_ (fun _ h => h) ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact ⟨h.poly_ne_zero hT.arity hk, h.exact k hk⟩
  · intro i
    obtain ⟨hi, hs, -⟩ := hg i
    exact ⟨lab i, ⟨i, hi, rfl⟩, hs⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hr
    rcases hc a ha b hb hr with h | h | h
    · exact .inl ⟨_, h, Term.dvd_refl _⟩
    · exact absurd h (not_inPending_empty hp)
    · exact .inr h

/-- **D5**, as the hypothesis of final interreduction. -/
theorem Inv.ready {F : List (Poly context)} {s : Workspace} {cp : Signature.Checkpoint}
    (h : Inv context F s cp) (hp : cp.state.pending.isEmpty = true) :
    Round.Ready context F s cp.state.basis cp.cache := by
  rcases h.labelled with ⟨r, f, lab, hspan, hg, hv, hc⟩ | ⟨hb, -, hF⟩
  · refine ⟨h.table, h.support, h.cache, fun g hg => ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hg
      have := hv.canonical k hk
      rwa [getElem!_pos cp.state.basis k hk] at this
    · rw [← hspan]
      exact groebner h.table hv hg hc hp
  · refine ⟨h.table, h.support, h.cache, fun g hg => by simp [hb] at hg, ?_⟩
    rw [hF, hb]
    refine ⟨by simp [denotes], fun x hx hx0 => absurd ((Submodule.mem_bot _).mp hx) hx0⟩

end Ready

end HexGroebnerTheory.Refines.Signature
