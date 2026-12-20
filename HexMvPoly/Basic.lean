/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexBasic.ListShim
public import HexMvPoly.Mono
public import HexMvPoly.Terms
public import HexPoly.Charge

@[expose] public section
set_option backward.proofsInPublic true

/-!
The canonical distributed representation of multivariate polynomials,
its constructors, and ordered term-iteration API.
-/

namespace Hex

open scoped Hex

universe u v

/-- A canonical distributed multivariate polynomial: its terms in strictly
increasing `cmp` order, with no zero coefficient. -/
structure MvPoly (n : Nat) (R : Type u) [Zero R]
    (cmp : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] where
  /-- The terms. Consumers should use `termsList`, `foldTerms`, `monomials`,
  and `termCount` so the representation can change. -/
  terms : Array (Mono n × R)
  /-- The monomials strictly increase. -/
  sorted : MvPoly.Terms.Sorted cmp terms.toList
  /-- No stored coefficient is zero. -/
  nonzero : ∀ t ∈ terms.toList, t.2 ≠ 0

namespace MvPoly

variable {n : Nat} {R : Type u} {cmp : Mono n → Mono n → Ordering}
  [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

section Representation

variable [Zero R]

/-- Limbs of a polynomial: the sum over its coefficients, so a product `p * q`
weighs `weigh p * weigh q`, its limb products over all pairs of terms. -/
instance instWeigh [Weigh R] : Weigh (MvPoly n R cmp) :=
  ⟨fun p => p.terms.foldl (fun s t => s + Weigh.weigh t.2) 0⟩

/-- The absent coefficient of a monomial. -/
@[inline] def coeff? (m : Mono n) (p : MvPoly n R cmp) : Option R :=
  Terms.get? cmp m p.terms.toList

/-- Compiled `coeff?`: binary search in the term array. -/
@[inline] def coeff?Impl (m : Mono n) (p : MvPoly n R cmp) : Option R :=
  Terms.find? cmp p.terms m

/-- Compile `coeff?` as a binary search. -/
@[csimp] theorem coeff?_eq_impl : @coeff? = @coeff?Impl := by
  funext n R cmp _ _ _ m p
  exact (Terms.find?_eq p.sorted m).symm

/-- Coefficient of a monomial, returning zero outside the support. -/
@[inline] def coeff (m : Mono n) (p : MvPoly n R cmp) : R :=
  (coeff? m p).getD 0

/-- Ordered term list, in increasing `cmp` order. -/
def termsList (p : MvPoly n R cmp) : List (Mono n × R) :=
  p.terms.toList

/-- The canonical term list determines a polynomial. -/
theorem termsList_inj {p q : MvPoly n R cmp}
    (h : p.termsList = q.termsList) : p = q := by
  cases p with
  | mk pt hp hpz =>
      cases q with
      | mk qt hq hqz =>
          have ht : pt = qt := Array.toList_inj.mp h
          subst ht
          rfl

/-- The term list is strictly increasing. -/
theorem sorted_termsList (p : MvPoly n R cmp) : Terms.Sorted cmp p.termsList :=
  p.sorted

/-- No coefficient in the term list is zero. -/
theorem ne_zero_of_mem_termsList (p : MvPoly n R cmp) {t : Mono n × R}
    (h : t ∈ p.termsList) : t.2 ≠ 0 :=
  p.nonzero t h

/-- Compatibility spelling for consumers that iterate over all terms. -/
def toList (p : MvPoly n R cmp) : List (Mono n × R) :=
  termsList p

/-- Fold over terms in increasing `cmp` order. -/
@[inline] def foldTerms (f : α → Mono n → R → α) (init : α)
    (p : MvPoly n R cmp) : α :=
  p.terms.foldl (fun acc t => f acc t.1 t.2) init

/-- `foldTerms` folds over `termsList` in order. -/
theorem foldTerms_eq_foldl_termsList (f : α → Mono n → R → α) (init : α)
    (p : MvPoly n R cmp) :
    p.foldTerms f init = p.termsList.foldl (fun acc t => f acc t.1 t.2) init := by
  unfold foldTerms termsList
  rw [Array.foldl_toList]

/-- A term occurs in `termsList` exactly when lookup returns its
coefficient. -/
theorem mem_termsList_iff {p : MvPoly n R cmp} {m : Mono n} {c : R} :
    (m, c) ∈ p.termsList ↔ p.coeff? m = some c :=
  (Terms.get?_eq_some_iff p.sorted).symm

/-- Monomials in the support, in increasing `cmp` order. -/
def monomials (p : MvPoly n R cmp) : List (Mono n) :=
  (termsList p).map Prod.fst

/-- Monomials in the support, in increasing `cmp` order. -/
def support (p : MvPoly n R cmp) : List (Mono n) :=
  monomials p

/-- The canonical support enumeration contains no duplicate monomials. -/
theorem monomials_nodup (p : MvPoly n R cmp) : p.monomials.Nodup :=
  Terms.nodup_map_fst p.sorted

/-- A monomial occurs in the ordered monomial list exactly when coefficient
lookup succeeds. -/
theorem mem_monomials_iff_isSome (m : Mono n) (p : MvPoly n R cmp) :
    m ∈ p.monomials ↔ (p.coeff? m).isSome := by
  unfold monomials
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨k, c⟩, hmem, rfl⟩
    rw [mem_termsList_iff.mp hmem]
    rfl
  · intro h
    cases hc : p.coeff? m with
    | none => rw [hc] at h; cases h
    | some c => exact ⟨(m, c), mem_termsList_iff.mpr hc, rfl⟩

/-- A monomial occurs in the ordered monomial list exactly when its
coefficient is nonzero. -/
@[simp] theorem mem_monomials_iff (m : Mono n) (p : MvPoly n R cmp) :
    m ∈ p.monomials ↔ coeff m p ≠ 0 := by
  rw [mem_monomials_iff_isSome]
  unfold coeff
  cases hcoeff : coeff? m p with
  | none => simp
  | some c =>
      have hc : c ≠ 0 := p.nonzero _ (mem_termsList_iff.mpr hcoeff)
      simp [hc]

/-- Membership in the support is equivalent to having a nonzero
coefficient. -/
@[simp] theorem mem_support_iff (m : Mono n) (p : MvPoly n R cmp) :
    m ∈ p.support ↔ coeff m p ≠ 0 := by
  unfold support
  exact mem_monomials_iff m p

/-- A monomial outside the canonical support has coefficient zero. -/
theorem coeff_eq_zero_of_not_mem (m : Mono n) (p : MvPoly n R cmp)
    (h : m ∉ p.monomials) :
    coeff m p = 0 := by
  unfold coeff
  cases hcoeff : coeff? m p with
  | none => rfl
  | some c =>
      exfalso
      exact h ((mem_monomials_iff_isSome m p).mpr (by simp [hcoeff]))

/-- A stored term carries exactly the coefficient returned by lookup. -/
theorem coeff_eq_of_mem_terms (p : MvPoly n R cmp) {m : Mono n} {c : R}
    (h : (m, c) ∈ p.termsList) :
    coeff m p = c := by
  unfold coeff
  rw [mem_termsList_iff.mp h]
  rfl

/-- Number of nonzero terms. -/
@[inline] def termCount (p : MvPoly n R cmp) : Nat :=
  p.terms.size

/-- Greatest term in `cmp` order: the last entry. -/
@[inline] def maxTerm? (p : MvPoly n R cmp) : Option (Mono n × R) :=
  p.terms.back?

/-- A maximum term is exactly a stored coefficient whose monomial bounds
every supported monomial in `cmp` order. -/
theorem maxTerm?_eq_some_iff (p : MvPoly n R cmp)
    (m : Mono n) (c : R) :
    p.maxTerm? = some (m, c) ↔
      p.coeff? m = some c ∧
        ∀ k ∈ p.monomials, (cmp k m).isLE := by
  have hback : p.maxTerm? = p.termsList.getLast? := by
    unfold maxTerm? termsList
    rcases p.terms with ⟨l⟩
    simp [Array.back?_eq_getElem?, List.getLast?_eq_getElem?]
  rw [hback, ← mem_termsList_iff]
  have hs := p.sorted_termsList
  unfold monomials
  generalize p.termsList = l at hs
  constructor
  · intro h
    have hmem : (m, c) ∈ l := List.mem_of_getLast? h
    refine ⟨hmem, ?_⟩
    intro k hk
    rcases List.mem_map.mp hk with ⟨t, ht, rfl⟩
    obtain ⟨front, hfront⟩ := List.getLast?_eq_some_iff.mp h
    subst hfront
    rcases List.mem_append.mp ht with ht | ht
    · have := (List.pairwise_append.mp hs).2.2 t ht (m, c) List.mem_cons_self
      rw [this]
      rfl
    · rw [List.mem_singleton.mp ht]
      exact Std.ReflCmp.isLE_rfl
  · rintro ⟨hmem, hbound⟩
    obtain ⟨front, back, rfl⟩ := List.append_of_mem hmem
    cases back with
    | nil => simp
    | cons b bs =>
        exfalso
        have hlt : cmp m b.1 = .lt :=
          (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 b
            List.mem_cons_self
        have hle := hbound b.1 (List.mem_map.mpr ⟨b, by simp, rfl⟩)
        rw [Std.OrientedCmp.gt_of_lt hlt] at hle
        cases hle

/-- The zero polynomial. -/
def zero : MvPoly n R cmp where
  terms := #[]
  sorted := List.Pairwise.nil
  nonzero := by simp

instance : Zero (MvPoly n R cmp) where
  zero := zero

instance : Inhabited (MvPoly n R cmp) :=
  ⟨0⟩

/-- The stored representation contains no explicit zero coefficient. -/
theorem coeff?_ne_zero (p : MvPoly n R cmp) (m : Mono n) :
    coeff? m p ≠ some 0 := fun h =>
  p.nonzero _ (mem_termsList_iff.mpr h) rfl

/-- Lookup is determined by the coefficient. -/
theorem coeff?_eq (p : MvPoly n R cmp) (m : Mono n) [DecidableEq R] :
    coeff? m p = if coeff m p = 0 then none else some (coeff m p) := by
  unfold coeff
  cases h : coeff? m p with
  | none => simp
  | some c =>
      have hc : c ≠ 0 := fun hz => coeff?_ne_zero p m (hz ▸ h)
      simp [hc]

/-- Coefficients determine a canonical multivariate polynomial. -/
@[ext] theorem ext {p q : MvPoly n R cmp}
    (h : ∀ m, coeff m p = coeff m q) : p = q := by
  classical
  apply termsList_inj
  apply Terms.ext p.sorted q.sorted
  intro m
  have hp := coeff?_eq p m
  have hq := coeff?_eq q m
  unfold coeff? at hp hq
  rw [hp, hq, h m]

/-- Boolean equality compares ordered term lists. -/
instance [DecidableEq R] : BEq (MvPoly n R cmp) where
  beq p q := decide (p.termsList = q.termsList)

instance [DecidableEq R] : LawfulBEq (MvPoly n R cmp) where
  eq_of_beq := by
    intro p q h
    change decide (p.termsList = q.termsList) = true at h
    exact termsList_inj (of_decide_eq_true h)
  rfl := by
    intro p
    change decide (p.termsList = p.termsList) = true
    simp

instance [DecidableEq R] : DecidableEq (MvPoly n R cmp) := fun p q =>
  match decEq p.termsList q.termsList with
  | isTrue hl => isTrue (termsList_inj hl)
  | isFalse hl => isFalse fun hpq => hl (congrArg termsList hpq)

/-- A single term, dropping it when its coefficient is zero. -/
def monomial [BEq R] [LawfulBEq R] (m : Mono n) (c : R) : MvPoly n R cmp :=
  letI : DecidableEq R := instDecidableEqOfLawfulBEq
  if hc : c = 0 then
    0
  else
    { terms := #[(m, c)]
      sorted := by simp
      nonzero := by simpa using hc }

/-- A constant polynomial. -/
def C [BEq R] [LawfulBEq R] (c : R) : MvPoly n R cmp :=
  monomial Mono.zero c

/-- The variable `xᵢ`. -/
def X [One R] [BEq R] [LawfulBEq R] (i : Fin n) : MvPoly n R cmp :=
  monomial (Mono.unit i) 1

/-- Add `c` to the coefficient at `m`, deleting the term if the new
coefficient is zero. -/
def addMonomial [Add R] [BEq R] [LawfulBEq R]
    (p : MvPoly n R cmp) (m : Mono n) (c : R) : MvPoly n R cmp :=
  letI : DecidableEq R := instDecidableEqOfLawfulBEq
  { terms := (Terms.insert cmp m c p.terms.toList).toArray
    sorted := by
      rw [List.toList_toArray]
      exact Terms.sorted_insert p.sorted m c
    nonzero := by
      rw [List.toList_toArray]
      exact Terms.nonzero_insert p.nonzero m c }

/-- Compiled `addMonomial`: one binary search and one in-place splice, and a
single comparison when `m` exceeds every monomial. -/
def addMonomialImpl [Add R] [BEq R] [LawfulBEq R]
    (p : MvPoly n R cmp) (m : Mono n) (c : R) : MvPoly n R cmp :=
  letI : DecidableEq R := instDecidableEqOfLawfulBEq
  { terms := Terms.insertArray cmp p.terms m c
    sorted := by
      rw [Terms.insertArray_eq p.sorted, List.toList_toArray]
      exact Terms.sorted_insert p.sorted m c
    nonzero := by
      rw [Terms.insertArray_eq p.sorted, List.toList_toArray]
      exact Terms.nonzero_insert p.nonzero m c }

/-- Compile `addMonomial` as an in-place splice. -/
@[csimp] theorem addMonomial_eq_impl : @addMonomial = @addMonomialImpl := by
  funext n R cmp _ _ _ _ _ _ p m c
  letI : DecidableEq R := instDecidableEqOfLawfulBEq
  unfold addMonomial addMonomialImpl
  simp only [Terms.insertArray_eq p.sorted]

/-- The term list after adding a monomial. -/
theorem termsList_addMonomial [Add R] [BEq R] [LawfulBEq R]
    (p : MvPoly n R cmp) (m : Mono n) (c : R) :
    (p.addMonomial m c).termsList =
      letI : DecidableEq R := instDecidableEqOfLawfulBEq
      Terms.insert cmp m c p.termsList := by
  unfold addMonomial termsList
  rw [List.toList_toArray]

/-- Map the coefficients, keeping the monomials, hence their order, and
dropping zero results. -/
def mapNZ {S : Type v} [Zero S] [BEq S] [LawfulBEq S] (g : Mono n → R → S)
    (p : MvPoly n R cmp) : MvPoly n S cmp :=
  letI : DecidableEq S := instDecidableEqOfLawfulBEq
  { terms := p.terms.filterMap fun t =>
      if g t.1 t.2 = 0 then none else some (t.1, g t.1 t.2)
    sorted := by
      rw [Array.toList_filterMap]
      exact Terms.sorted_mapNZ p.sorted g
    nonzero := by
      rw [Array.toList_filterMap]
      exact Terms.nonzero_mapNZ _ g }

/-- Lookup after a coefficient map. -/
theorem coeff?_mapNZ {S : Type v} [Zero S] [BEq S] [LawfulBEq S]
    (g : Mono n → R → S) (p : MvPoly n R cmp) (m : Mono n) :
    coeff? m (mapNZ g p) =
      letI : DecidableEq S := instDecidableEqOfLawfulBEq
      (coeff? m p).bind fun c => if g m c = 0 then none else some (g m c) := by
  letI : DecidableEq S := instDecidableEqOfLawfulBEq
  unfold coeff? mapNZ
  simp only [Array.toList_filterMap]
  exact Terms.get?_mapNZ p.sorted g m

/-- The polynomial with the given terms, which have distinct monomials and
nonzero coefficients: one sort, no combining. -/
def ofDistinct (l : List (Mono n × R)) (hd : (l.map Prod.fst).Nodup)
    (hz : ∀ t ∈ l, t.2 ≠ 0) : MvPoly n R cmp where
  terms := (l.mergeSort (Terms.le cmp)).toArray
  sorted := by
    rw [List.toList_toArray]
    exact Terms.sorted_mergeSort hd
  nonzero := by
    rw [List.toList_toArray]
    exact fun t ht => hz t (List.mem_mergeSort.mp ht)

/-- Compiled `ofDistinct`: the sort is skipped when the terms already
increase, as the cells of a dense product do under `Mono.lex`. -/
def ofDistinctImpl (l : List (Mono n × R)) (hd : (l.map Prod.fst).Nodup)
    (hz : ∀ t ∈ l, t.2 ≠ 0) : MvPoly n R cmp :=
  if hc : Terms.chainLE cmp l then
    { terms := l.toArray
      sorted := by
        rw [List.toList_toArray]
        exact Terms.sorted_of_weaklySorted (Terms.weaklySorted_of_chainLE hc) hd
      nonzero := by
        rw [List.toList_toArray]
        exact hz }
  else ofDistinct l hd hz

/-- Compile `ofDistinct` with the sortedness check. -/
@[csimp] theorem ofDistinct_eq_impl : @ofDistinct = @ofDistinctImpl := by
  funext n R cmp _ _ _ l hd hz
  unfold ofDistinctImpl
  split
  · rename_i hc
    apply termsList_inj
    unfold ofDistinct termsList
    exact List.mergeSort_of_pairwise (le := Terms.le cmp) (Terms.weaklySorted_of_chainLE hc)
  · rfl

theorem mem_termsList_ofDistinct {l : List (Mono n × R)} {hd hz} {t : Mono n × R} :
    t ∈ (ofDistinct l hd hz : MvPoly n R cmp).termsList ↔ t ∈ l := by
  unfold ofDistinct termsList
  rw [List.toList_toArray, List.mem_mergeSort]

end Representation

/-- Build a polynomial by summing duplicate monomials and dropping all
zero coefficients. Only additive structure is needed by the constructor. -/
def ofTerms [Zero R] [Add R] [BEq R] [LawfulBEq R]
    (ts : List (Mono n × R)) : MvPoly n R cmp :=
  ts.foldl (fun p t => addMonomial p t.1 t.2) 0

/-- Compiled `ofTerms`: one stable sort and one combining pass. The sort is
skipped when the terms already increase weakly, as the images of an
order-preserving map do. -/
def ofTermsImpl [Zero R] [Add R] [BEq R] [LawfulBEq R]
    (ts : List (Mono n × R)) : MvPoly n R cmp :=
  letI : DecidableEq R := instDecidableEqOfLawfulBEq
  { terms := Terms.combineArr cmp
      (if Terms.chainLE cmp ts then ts else ts.mergeSort (Terms.le cmp))
    sorted := by
      rw [Terms.toList_combineArr]
      split
      · exact Terms.sorted_combine (Terms.weaklySorted_of_chainLE ‹_›)
      · exact Terms.sorted_combine (Terms.weaklySorted_mergeSort ts)
    nonzero := by
      rw [Terms.toList_combineArr]
      split
      · exact Terms.nonzero_combine (Terms.weaklySorted_of_chainLE ‹_›)
      · exact Terms.nonzero_combine (Terms.weaklySorted_mergeSort ts) }

/-- The term list of `ofTerms` is the insertion fold over the terms. -/
theorem termsList_ofTerms [Zero R] [Add R] [BEq R] [LawfulBEq R]
    (ts : List (Mono n × R)) :
    (ofTerms ts : MvPoly n R cmp).termsList =
      letI : DecidableEq R := instDecidableEqOfLawfulBEq
      Terms.ofList cmp ts := by
  letI : DecidableEq R := instDecidableEqOfLawfulBEq
  unfold ofTerms Terms.ofList
  suffices ∀ p : MvPoly n R cmp,
      (ts.foldl (fun p t => addMonomial p t.1 t.2) p).termsList =
        ts.foldl (fun acc t => Terms.insert cmp t.1 t.2 acc) p.termsList from
    this 0
  induction ts with
  | nil => intro p; rfl
  | cons t ts ih =>
      intro p
      rw [List.foldl_cons, ih, termsList_addMonomial]
      rfl

theorem ofTerms_eq_impl' [Zero R] [Add R] [BEq R] [LawfulBEq R]
    (ts : List (Mono n × R)) :
    (ofTerms ts : MvPoly n R cmp) = ofTermsImpl ts := by
  letI : DecidableEq R := instDecidableEqOfLawfulBEq
  apply termsList_inj
  rw [termsList_ofTerms]
  unfold ofTermsImpl termsList
  rw [Terms.toList_combineArr, ← Terms.sortCombine_eq_ofList]
  split
  · exact Terms.sortCombine_of_chainLE ‹_›
  · rfl

/-- Compile `ofTerms` as one combining pass, after a sort only when the terms
are out of order. -/
@[csimp] theorem ofTerms_eq_impl : @ofTerms = @ofTermsImpl := by
  funext n R cmp _ _ _ _ _ _ ts
  exact ofTerms_eq_impl' ts

/-- Every coefficient of the zero polynomial is zero. -/
@[simp] theorem coeff_zero [Zero R] (m : Mono n) :
    coeff m (0 : MvPoly n R cmp) = 0 := rfl

/-- A monomial polynomial has its supplied coefficient at the selected
monomial and zero elsewhere. -/
theorem coeff_monomial [Zero R] [BEq R] [LawfulBEq R] [DecidableEq R]
    (m m' : Mono n) (c : R) :
    coeff m (monomial m' c : MvPoly n R cmp) =
      if m = m' then c else 0 := by
  by_cases hc : c = 0
  · rw [monomial, dite_eq_left hc]
    simp [hc]
  · rw [monomial, dite_eq_right hc]
    unfold coeff coeff?
    simp only [Terms.get?]
    by_cases hm : m = m'
    · simp [hm]
    · simp [hm]

/-- A constant polynomial is supported at the zero monomial. -/
theorem coeff_C [Zero R] [BEq R] [LawfulBEq R] [DecidableEq R]
    (m : Mono n) (c : R) :
    coeff m (C c : MvPoly n R cmp) =
      if m = Mono.zero then c else 0 := by
  simp [C, coeff_monomial]

/-- The constant polynomial with zero coefficient is the zero polynomial. -/
@[simp] theorem C_zero [Zero R] [BEq R] [LawfulBEq R] [DecidableEq R] :
    C (0 : R) = (0 : MvPoly n R cmp) := by
  apply ext
  intro m
  rw [coeff_C, coeff_zero]
  split <;> rfl

/-- A nonzero monomial polynomial has exactly its defining stored term. -/
theorem termsList_monomial [Zero R] [BEq R] [LawfulBEq R] [DecidableEq R]
    (m : Mono n) (c : R) :
    (monomial m c : MvPoly n R cmp).termsList =
      if c = 0 then [] else [(m, c)] := by
  by_cases hc : c = 0
  · rw [ite_eq_left hc, monomial, dite_eq_left hc]
    rfl
  · rw [ite_eq_right hc, monomial, dite_eq_right hc]
    rfl

/-- A nonzero constant polynomial has one stored term at the zero monomial. -/
theorem termsList_C [Zero R] [BEq R] [LawfulBEq R] [DecidableEq R] (c : R) :
    (C c : MvPoly n R cmp).termsList =
      if c = 0 then [] else [(Mono.zero, c)] := by
  exact termsList_monomial Mono.zero c

/-- A variable polynomial is supported at its unit monomial. -/
theorem coeff_X [Zero R] [One R] [BEq R] [LawfulBEq R] [DecidableEq R]
    (m : Mono n) (i : Fin n) :
    coeff m (X i : MvPoly n R cmp) =
      if m = Mono.unit i then 1 else 0 := by
  simp [X, coeff_monomial]

/-- Adding a monomial changes only the selected coefficient. -/
theorem coeff_addMonomial [Zero R] [Add R] [BEq R] [LawfulBEq R]
    [DecidableEq R]
    (p : MvPoly n R cmp) (m k : Mono n) (c : R) :
    coeff k (addMonomial p m c) =
      if k = m then coeff k p + c else coeff k p := by
  unfold coeff coeff?
  change (Terms.get? cmp k (addMonomial p m c).termsList).getD 0 = _
  rw [termsList_addMonomial]
  unfold termsList
  letI : DecidableEq R := instDecidableEqOfLawfulBEq
  rw [Terms.getD_get?_insert p.sorted]
  by_cases hkm : k = m
  · subst k
    simp only [ite_true]
  · simp only [hkm, ite_false]

/-- `ofTerms` sums the coefficients of duplicate monomials. -/
theorem coeff_ofTerms [Lean.Grind.Semiring R] [BEq R] [LawfulBEq R]
    [DecidableEq R]
    (m : Mono n) (ts : List (Mono n × R)) :
    coeff m (ofTerms ts : MvPoly n R cmp) =
      (ts.filter (fun t => t.1 = m)).foldl (fun acc t => acc + t.2) 0 := by
  have aux : ∀ (us : List (Mono n × R)) (init : MvPoly n R cmp),
      coeff m (us.foldl (fun p t => addMonomial p t.1 t.2) init) =
        (us.filter (fun t => t.1 = m)).foldl
          (fun acc t => acc + t.2) (coeff m init) := by
    intro us
    induction us with
    | nil =>
      intro init
      rfl
    | cons t us ih =>
      intro init
      rw [List.foldl_cons, ih]
      by_cases ht : t.1 = m
      · simp [ht, coeff_addMonomial]
      · have hmt : m ≠ t.1 := fun h => ht h.symm
        simp [ht, hmt, coeff_addMonomial]
  simpa [ofTerms] using aux ts (0 : MvPoly n R cmp)

/-- Filtering the canonical term list at one monomial recovers its
coefficient. -/
theorem coeff_terms [Lean.Grind.Semiring R] [BEq R] [LawfulBEq R]
    [DecidableEq R]
    (m : Mono n) (p : MvPoly n R cmp) :
    (p.termsList.filter (fun t => t.1 = m)).foldl
        (fun acc t => acc + t.2) 0 =
      coeff m p := by
  have hnodup : p.termsList.Nodup := Terms.nodup_of_sorted p.sorted
  cases hcoeff : p.coeff? m with
  | none =>
    have hfilter : p.termsList.filter (fun t => t.1 = m) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro t ht
      rcases List.mem_filter.mp ht with ⟨ht, htm⟩
      have htcoeff := mem_termsList_iff.mp ht
      have htm' := of_decide_eq_true htm
      subst m
      simp_all
    simp [hfilter, coeff, hcoeff]
  | some c =>
    have hfilter : p.termsList.filter (fun t => t.1 = m) = [(m, c)] := by
      apply List.Perm.eq_singleton
      rw [List.perm_ext_iff_of_nodup (hnodup.filter _) (by simp)]
      intro t
      constructor
      · intro ht
        rcases List.mem_filter.mp ht with ⟨ht, htm⟩
        have htcoeff := mem_termsList_iff.mp ht
        have htm' := of_decide_eq_true htm
        subst m
        simp_all
      · intro ht
        simp only [List.mem_singleton] at ht
        subst t
        exact List.mem_filter.mpr
          ⟨mem_termsList_iff.mpr hcoeff, by simp⟩
    rw [hfilter]
    simp only [List.foldl_cons, List.foldl_nil]
    unfold coeff
    rw [hcoeff]
    change 0 + c = c
    exact Lean.Grind.AddCommMonoid.zero_add c

end MvPoly

end Hex
