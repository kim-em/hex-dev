/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvPoly.Basic

@[expose] public section
set_option backward.proofsInPublic true

/-!
Dense-array multiplication of multivariate polynomials, the compiled form of
`MvPoly.mul` when the exponent box of the product is small.

Each monomial of the product lies in the box whose side in variable `i` is
`maxᵢ p + maxᵢ q + 1`. Indexing that box in mixed radix turns monomial
multiplication into addition of indices, so the product accumulates into one
coefficient array, as in FLINT's dense and array multiplication, without a
monomial comparison per term product. The nonzero cells are then inserted into
the term map once each.

Every cell receives its products in the order the reference multiplication
adds them, starting from `0`, so `mulDense_eq` holds for any coefficient
operations, with no ring laws.
-/

namespace Hex.MvPoly

universe u

namespace DenseMul

/-- Mixed-radix index of an exponent list in the box with side lengths `ds`,
first variable least significant. -/
def encode : List Nat → List Nat → Nat
  | d :: ds, e :: es => e + d * encode ds es
  | _, _ => 0

/-- Exponent list of a mixed-radix index in the box with side lengths `ds`. -/
def decode : List Nat → Nat → List Nat
  | [], _ => []
  | d :: ds, x => x % d :: decode ds (x / d)

/-- Number of cells of the box with side lengths `ds`. -/
def size : List Nat → Nat
  | [] => 1
  | d :: ds => d * size ds

/-- The exponent list `es` lies in the box with side lengths `ds`. -/
def Fits : List Nat → List Nat → Prop
  | e :: es, d :: ds => e < d ∧ Fits es ds
  | [], [] => True
  | _, _ => False

theorem length_decode : ∀ (ds : List Nat) (x : Nat), (decode ds x).length = ds.length
  | [], _ => rfl
  | _ :: ds, x => by simp [decode, length_decode ds]

theorem decode_encode : ∀ {ds es : List Nat}, Fits es ds → decode ds (encode ds es) = es
  | d :: ds, e :: es, ⟨h, hf⟩ => by
      have hd : 0 < d := by omega
      simp only [encode, decode]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ hd,
        Nat.div_eq_of_lt h, Nat.zero_add, decode_encode hf]
  | [], [], _ => rfl

theorem encode_lt : ∀ {ds es : List Nat}, Fits es ds → encode ds es < size ds
  | d :: ds, e :: es, ⟨h, hf⟩ => by
      have hr := encode_lt hf
      have hle : d * (encode ds es + 1) ≤ d * size ds := Nat.mul_le_mul_left d hr
      simp only [encode, size]
      rw [Nat.mul_succ] at hle
      omega
  | [], [], _ => by simp [encode, size]

theorem encode_add : ∀ (ds a b : List Nat), a.length = b.length →
    encode ds (List.zipWith (· + ·) a b) = encode ds a + encode ds b
  | d :: ds, x :: a, y :: b, h => by
      simp only [List.zipWith_cons_cons, encode]
      rw [encode_add ds a b (by simpa using h), Nat.mul_add]
      omega
  | [], _, _, _ => by cases ‹List Nat› <;> cases ‹List Nat› <;> rfl
  | _ :: _, [], b, h => by cases b <;> simp_all [encode]
  | _ :: _, _ :: _, [], h => by simp at h

theorem fits_iff : ∀ {ds es : List Nat},
    Fits es ds ↔ es.length = ds.length ∧
      ∀ (i : Nat) (h₁ : i < es.length) (h₂ : i < ds.length), es[i] < ds[i]
  | d :: ds, e :: es => by
      rw [Fits, fits_iff]
      constructor
      · rintro ⟨h, hl, hi⟩
        refine ⟨by simp [hl], ?_⟩
        intro i h₁ h₂
        cases i with
        | zero => simpa using h
        | succ i => simpa using hi i (by simpa using h₁) (by simpa using h₂)
      · rintro ⟨hl, hi⟩
        refine ⟨hi 0 (by simp) (by simp), by simpa using hl, ?_⟩
        intro i h₁ h₂
        exact hi (i + 1) (by simpa using h₁) (by simpa using h₂)
  | [], [] => by simp [Fits]
  | [], _ :: _ => by simp [Fits]
  | _ :: _, [] => by simp [Fits]

/-- Accumulating `(index, value)` pairs into an array adds, at each index, the
values with that index in order. -/
theorem getElem?_foldl_modify {R : Type u} [Add R] (L : List (Nat × R))
    (arr : Array R) (x : Nat) :
    (L.foldl (fun acc t => acc.modify t.1 (· + t.2)) arr)[x]? =
      arr[x]?.map fun v => (L.filter (·.1 == x)).foldl (fun s t => s + t.2) v := by
  induction L generalizing arr with
  | nil => cases h : arr[x]? <;> simp [h]
  | cons t L ih =>
      rw [List.foldl_cons, ih, Array.getElem?_modify]
      by_cases hx : t.1 = x
      · simp only [hx, ite_true, List.filter_cons, beq_self_eq_true, Option.map_map]
        cases arr[x]? <;> rfl
      · have hx' : (t.1 == x) = false := by simpa using hx
        simp [hx, hx']

variable {n : Nat} {R : Type u} {cmp : Mono n → Mono n → Ordering}
  [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

section Build

variable [Zero R] [BEq R] [LawfulBEq R]

/-- Insert a nonzero coefficient, replacing any existing one. -/
def insertNZ (p : MvPoly n R cmp) (m : Mono n) (c : R) (hc : c ≠ 0) :
    MvPoly n R cmp :=
  { termsInternal := p.termsInternal.insert m c
    nonzeroInternal := by
      intro k
      rw [Std.ExtTreeMap.getElem?_insert]
      split
      · simpa using hc
      · exact p.nonzeroInternal k }

omit [BEq R] [LawfulBEq R] in
theorem getElem?_insertNZ (p : MvPoly n R cmp) (m : Mono n) (c : R) (hc : c ≠ 0)
    (k : Mono n) :
    (insertNZ p m c hc).termsInternal[k]? = if m = k then some c else p.termsInternal[k]? := by
  unfold insertNZ
  simp only [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]

/-- Insert the nonzero cells of an accumulator, cell `x` at monomial `dec x`. -/
def buildStep (dec : Nat → Mono n) (st : Nat × MvPoly n R cmp) (c : R) :
    Nat × MvPoly n R cmp :=
  (st.1 + 1, if hc : (c == 0) = true then st.2 else insertNZ st.2 (dec st.1) c (by simpa using hc))

/-- The value of a cell, as seen at monomial `k`, when `k` is the monomial of
its index and the value is nonzero. -/
def cellAt (dec : Nat → Mono n) (enc : Mono n → Nat) (L : List R) (j : Nat) (k : Mono n) :
    Option R :=
  if j ≤ enc k ∧ dec (enc k) = k then (L[enc k - j]?).filter (fun c => !(c == 0)) else none

theorem getElem?_foldl_buildStep (dec : Nat → Mono n) (enc : Mono n → Nat) (k : Mono n) :
    ∀ (L : List R) (j : Nat) (t : MvPoly n R cmp),
      (∀ (i : Nat) (c : R), L[i]? = some c → c ≠ 0 → enc (dec (j + i)) = j + i) →
      (L.foldl (buildStep dec) (j, t)).2.termsInternal[k]? =
        (cellAt dec enc L j k).or t.termsInternal[k]?
  | [], j, t, _ => by simp [cellAt]
  | c :: L, j, t, hcell => by
      rw [List.foldl_cons]
      have hstep : buildStep dec (j, t) c =
          (j + 1, if hc : (c == 0) = true then t else insertNZ t (dec j) c (by simpa using hc)) :=
        rfl
      rw [hstep, getElem?_foldl_buildStep dec enc k L (j + 1) _ (by
        intro i c' hi hc'
        have := hcell (i + 1) c' (by simpa using hi) hc'
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)]
      have h0 := hcell 0 c rfl
      simp only [Nat.add_zero] at h0
      by_cases hj : enc k = j
      · subst hj
        have hnone : cellAt dec enc L (enc k + 1) k = none := by
          unfold cellAt
          rw [ite_eq_right (fun h => by omega)]
        rw [hnone, Option.none_or]
        by_cases hd : dec (enc k) = k
        · have hsel : cellAt dec enc (c :: L) (enc k) k =
              (some c).filter (fun c => !(c == 0)) := by simp [cellAt, hd]
          rw [hsel]
          by_cases hc : (c == 0) = true
          · simp [hc, Option.filter_some]
          · rw [dite_eq_right hc, getElem?_insertNZ, ite_eq_left hd]
            simp [hc, Option.filter_some]
        · have hsel : cellAt dec enc (c :: L) (enc k) k = none := by simp [cellAt, hd]
          rw [hsel, Option.none_or]
          split
          · rfl
          · rw [getElem?_insertNZ, ite_eq_right hd]
      · have hsel : cellAt dec enc (c :: L) j k = cellAt dec enc L (j + 1) k := by
          unfold cellAt
          by_cases hlt : j < enc k
          · have hle : j + 1 ≤ enc k := hlt
            have hidx : enc k - j = (enc k - (j + 1)) + 1 := by omega
            simp only [Nat.le_of_lt hlt, hle, true_and, hidx, List.getElem?_cons_succ]
          · have h1 : ¬ (j ≤ enc k ∧ dec (enc k) = k) := fun h => hlt (by omega)
            have h2 : ¬ (j + 1 ≤ enc k ∧ dec (enc k) = k) := fun h => hlt (by omega)
            rw [ite_eq_right h1, ite_eq_right h2]
        rw [hsel]
        congr 1
        split
        · rfl
        · rename_i hc
          rw [getElem?_insertNZ]
          have hdk : dec j ≠ k := by
            intro hd
            apply hj
            rw [← hd]
            exact h0 (by simpa using hc)
          rw [ite_eq_right hdk]

end Build

section Mul

variable [Zero R] [Add R] [Mul R] [BEq R] [LawfulBEq R]

/-- Exponentwise maximum over the support of `p`. -/
def maxExps (p : MvPoly n R cmp) : Mono n :=
  p.foldTerms (fun acc m _ => Vector.zipWith max acc m) Mono.zero

omit [Zero R] [Add R] [Mul R] [BEq R] [LawfulBEq R] in
theorem le_foldl_zipWith_max (L : List (Mono n × R)) (a : Mono n) (i : Fin n) :
    a[i] ≤ (L.foldl (fun acc t => Vector.zipWith max acc t.1) a)[i] ∧
      ∀ t ∈ L, t.1[i] ≤ (L.foldl (fun acc t => Vector.zipWith max acc t.1) a)[i] := by
  induction L generalizing a with
  | nil => simp
  | cons t L ih =>
      obtain ⟨h₁, h₂⟩ := ih (Vector.zipWith max a t.1)
      simp only [Fin.getElem_fin, Vector.getElem_zipWith] at h₁ h₂ ⊢
      refine ⟨by simp only [List.foldl_cons]; omega, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · simp only [List.foldl_cons]; omega
      · exact h₂ u hu

omit [Add R] [Mul R] [BEq R] [LawfulBEq R] in
theorem le_maxExps (p : MvPoly n R cmp) {m : Mono n} {c : R} (h : (m, c) ∈ p.termsList)
    (i : Fin n) : m[i] ≤ (maxExps p)[i] := by
  unfold maxExps foldTerms
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  exact (le_foldl_zipWith_max p.termsList Mono.zero i).2 (m, c) h

/-- Side lengths of the exponent box containing every monomial of `p * q`. -/
def box (p q : MvPoly n R cmp) : Vector Nat n :=
  Vector.zipWith (fun x y => x + y + 1) (maxExps p) (maxExps q)

/-- The monomial at a cell of the box. -/
def decodeMono (ds : Vector Nat n) (x : Nat) : Mono n :=
  ⟨(decode ds.toList x).toArray, by simp [length_decode]⟩

/-- Encoded terms of `p`. -/
def encodeTerms (ds : Vector Nat n) (p : MvPoly n R cmp) : Array (Nat × R) :=
  p.foldTerms (fun acc m c => acc.push (encode ds.toList m.toList, c)) #[]

/-- Accumulate every product of encoded terms into its cell. -/
def accumulate (B : Nat) (pe qe : Array (Nat × R)) : Array R :=
  pe.foldl (fun acc a => qe.foldl (fun acc b => acc.modify (a.1 + b.1) (· + a.2 * b.2)) acc)
    (Array.replicate B 0)

/-- Product of `p` and `q` through a dense coefficient array over the box `ds`.
It equals `mul p q` when every product monomial lies in the box, which holds
for `ds = box p q` (`mulDense_eq`). -/
def mulDense (ds : Vector Nat n) (p q : MvPoly n R cmp) : MvPoly n R cmp :=
  let acc := accumulate (size ds.toList) (encodeTerms ds p) (encodeTerms ds q)
  (acc.foldl (buildStep (decodeMono ds)) (0, 0)).2

/-! # Correctness -/

/-- The term products in the order the reference multiplication adds them. -/
def products (p q : MvPoly n R cmp) : List (Mono n × R) :=
  p.termsList.flatMap fun a => q.termsList.map fun b => (Mono.mul a.1 b.1, a.2 * b.2)

/-- The reference value of a coefficient: the products at `k` added in order,
starting from `0`. -/
def sumAt (L : List (Mono n × R)) (k : Mono n) : R :=
  (L.filter (fun t => t.1 == k)).foldl (fun s t => s + t.2) 0

omit [Mul R] in
/-- Accumulating with `addMonomial` leaves exactly the nonzero left-to-right
sums, for any coefficient operations. -/
theorem getElem?_foldl_addMonomial (L : List (Mono n × R)) (init : MvPoly n R cmp)
    (k : Mono n) :
    (L.foldl (fun p t => addMonomial p t.1 t.2) init).termsInternal[k]? =
      (some ((L.filter (fun t => t.1 == k)).foldl (fun s t => s + t.2) (init.coeff k))).filter
        (fun c => !(c == 0)) := by
  induction L generalizing init with
  | nil =>
      simp only [List.foldl_nil, List.filter_nil]
      unfold coeff coeff?
      cases h : init.termsInternal[k]? with
      | none => simp [Option.filter_some]
      | some c =>
          have hc : c ≠ 0 := fun hz => init.nonzeroInternal k (by rw [h, hz])
          simp [hc, Option.filter_some]
  | cons t L ih =>
      rw [List.foldl_cons, ih]
      congr 2
      by_cases hk : t.1 = k
      · have hcoeff : (addMonomial init t.1 t.2).coeff k = init.coeff k + t.2 := by
          unfold addMonomial coeff coeff?
          simp only [Std.ExtTreeMap.getElem?_alter, Std.LawfulEqCmp.compare_eq_iff_eq, hk,
            ite_true]
          split <;> simp_all [coeff, coeff?]
        rw [hcoeff]
        simp [hk]
      · have hcoeff : (addMonomial init t.1 t.2).coeff k = init.coeff k := by
          unfold addMonomial coeff coeff?
          simp only [Std.ExtTreeMap.getElem?_alter, Std.LawfulEqCmp.compare_eq_iff_eq, hk,
            ite_false]
        have hk' : (t.1 == k) = false := by simpa using hk
        simp [hk', hcoeff]

/-- The reference sum of products at each monomial, as the term map
`(products p q).foldl addMonomial 0` stores it. -/
theorem getElem?_foldl_products (p q : MvPoly n R cmp) (k : Mono n) :
    ((products p q).foldl (fun p t => addMonomial p t.1 t.2)
      (0 : MvPoly n R cmp)).termsInternal[k]? =
      (some (sumAt (products p q) k)).filter (fun c => !(c == 0)) := by
  rw [getElem?_foldl_addMonomial]
  rfl

theorem toList_foldl_push {α β : Type _} (g : α → β) (L : List α) (arr : Array β) :
    (L.foldl (fun (acc : Array β) (t : α) => acc.push (g t)) arr).toList =
      arr.toList ++ L.map g := by
  induction L generalizing arr with
  | nil => simp
  | cons t L ih => simp

omit [Add R] [Mul R] [BEq R] [LawfulBEq R] in
theorem toList_encodeTerms (ds : Vector Nat n) (p : MvPoly n R cmp) :
    (encodeTerms ds p).toList =
      p.termsList.map fun t => (encode ds.toList t.1.toList, t.2) := by
  unfold encodeTerms foldTerms termsList
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  exact toList_foldl_push (fun t : Mono n × R => (encode ds.toList t.1.toList, t.2)) _ #[]

omit [BEq R] [LawfulBEq R] in
theorem accumulate_eq (ds : Vector Nat n) (p q : MvPoly n R cmp) :
    accumulate (size ds.toList) (encodeTerms ds p) (encodeTerms ds q) =
      ((products p q).map fun t => (encode ds.toList t.1.toList, t.2)).foldl
        (fun acc t => acc.modify t.1 (· + t.2)) (Array.replicate (size ds.toList) 0) := by
  unfold accumulate products
  rw [← Array.foldl_toList, toList_encodeTerms, List.map_flatMap, List.foldl_flatMap,
    List.foldl_map]
  congr 1
  funext acc a
  rw [← Array.foldl_toList, toList_encodeTerms, List.map_map, List.foldl_map, List.foldl_map]
  congr 1
  funext acc b
  simp only [Function.comp_apply]
  rw [Mono.toList_mul, encode_add _ _ _ (by simp)]

omit [BEq R] [LawfulBEq R] in
theorem size_accumulate (B : Nat) (pe qe : Array (Nat × R)) :
    (accumulate B pe qe).size = B := by
  unfold accumulate
  rw [← Array.foldl_toList]
  suffices h : ∀ (L : List (Nat × R)) (arr : Array R),
      (L.foldl (fun acc a => qe.foldl
        (fun acc b => acc.modify (a.1 + b.1) (· + a.2 * b.2)) acc) arr).size = arr.size by
    rw [h]; simp
  intro L
  induction L with
  | nil => intro arr; rfl
  | cons a L ih =>
      intro arr
      rw [List.foldl_cons, ih, ← Array.foldl_toList]
      generalize qe.toList = M
      induction M generalizing arr with
      | nil => rfl
      | cons b M ihM => rw [List.foldl_cons, ihM, Array.size_modify]

omit [Add R] [BEq R] [LawfulBEq R] in
theorem fits_of_mem_products (p q : MvPoly n R cmp) {t : Mono n × R}
    (ht : t ∈ products p q) : Fits t.1.toList (box p q).toList := by
  unfold products at ht
  simp only [List.mem_flatMap, List.mem_map] at ht
  obtain ⟨a, ha, b, hb, rfl⟩ := ht
  rw [fits_iff]
  refine ⟨by simp, ?_⟩
  intro i h₁ h₂
  have hi : i < n := by simpa using h₂
  have hpa := le_maxExps p (m := a.1) (c := a.2) ha ⟨i, hi⟩
  have hqb := le_maxExps q (m := b.1) (c := b.2) hb ⟨i, hi⟩
  have hbox : (box p q).toList[i] = (maxExps p)[i] + (maxExps q)[i] + 1 := by
    simp [box]
  have hmul : (Mono.mul a.1 b.1).toList[i] = a.1[i] + b.1[i] := by
    have := Mono.getElem_mul a.1 b.1 ⟨i, hi⟩
    simpa using this
  rw [hbox, hmul]
  simp only [Fin.getElem_fin] at hpa hqb
  omega

theorem decodeMono_encode {ds : Vector Nat n} {m : Mono n} (h : Fits m.toList ds.toList) :
    decodeMono ds (encode ds.toList m.toList) = m := by
  apply Vector.toList_inj.mp
  simp [decodeMono, decode_encode h]

/-- The dense product over the box of `p` and `q` stores the reference sum of
products at each monomial. -/
theorem mulDense_eq (p q : MvPoly n R cmp) :
    mulDense (box p q) p q =
      (products p q).foldl (fun p t => addMonomial p t.1 t.2) (0 : MvPoly n R cmp) := by
  let ds := box p q
  let enc : Mono n → Nat := fun m => encode ds.toList m.toList
  let L := products p q
  have hfits : ∀ t ∈ L, Fits t.1.toList ds.toList := fun t ht => fits_of_mem_products p q ht
  let acc := accumulate (size ds.toList) (encodeTerms ds p) (encodeTerms ds q)
  -- a cell's value is the reference sum over the products encoded there
  have hcell : ∀ x, x < size ds.toList →
      acc[x]? = some ((L.filter fun t => enc t.1 == x).foldl (fun s t => s + t.2) 0) := by
    intro x hx
    simp only [acc]
    rw [accumulate_eq, getElem?_foldl_modify, Array.getElem?_replicate, ite_eq_left hx,
      Option.map_some, List.filter_map, List.foldl_map]
    rfl
  have hsize : acc.size = size ds.toList := size_accumulate _ _ _
  -- a nonzero cell holds a product monomial, so decoding then encoding is the identity
  have hnz : ∀ (i : Nat) (c : R), acc.toList[i]? = some c →
      c ≠ 0 → enc (decodeMono ds (0 + i)) = 0 + i := by
    intro i c hi hc
    rw [Nat.zero_add]
    rw [Array.getElem?_toList] at hi
    have hx : i < size ds.toList := by
      rw [← hsize]
      exact (Array.getElem?_eq_some_iff.mp hi).1
    rw [hcell i hx] at hi
    cases hfilt : L.filter (fun t => enc t.1 == i) with
    | nil =>
        rw [hfilt] at hi
        simp only [List.foldl_nil, Option.some.injEq] at hi
        exact absurd hi.symm hc
    | cons t _ =>
        have ht : t ∈ L.filter (fun t => enc t.1 == i) := by rw [hfilt]; simp
        rw [List.mem_filter] at ht
        have hti : enc t.1 = i := by simpa using ht.2
        rw [← hti]
        show enc (decodeMono ds (encode ds.toList t.1.toList)) = _
        rw [decodeMono_encode (hfits t ht.1)]
  -- product monomials have distinct cells
  have hfilter : ∀ k, Fits k.toList ds.toList →
      L.filter (fun t => enc t.1 == enc k) = L.filter (fun t => t.1 == k) := by
    intro k hk
    apply List.filter_congr
    intro t ht
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro he
      have := congrArg (decodeMono ds) he
      simp only [enc] at this
      rwa [decodeMono_encode (hfits t ht), decodeMono_encode hk] at this
    · intro he; rw [he]
  apply MvPoly.termsList_inj
  apply congrArg Std.ExtTreeMap.toList
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  show ((acc.foldl (buildStep (decodeMono ds)) (0, 0)).2).termsInternal[k]? = _
  rw [← Array.foldl_toList, getElem?_foldl_buildStep (decodeMono ds) enc k _ 0 0 hnz,
    getElem?_foldl_products]
  change (cellAt (decodeMono ds) enc acc.toList 0 k).or none = _
  rw [Option.or_none]
  unfold cellAt
  simp only [Nat.zero_le, true_and, Nat.sub_zero, Array.getElem?_toList]
  by_cases hk : Fits k.toList ds.toList
  · rw [ite_eq_left (decodeMono_encode hk), hcell _ (encode_lt hk), hfilter k hk]
    rfl
  · -- `k` is not a product monomial, so its reference sum is empty
    have hempty : L.filter (fun t => t.1 == k) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro t ht hte
      apply hk
      have : t.1 = k := by simpa using hte
      rw [← this]
      exact hfits t ht
    have hsum : sumAt (products p q) k = 0 := by
      show (L.filter (fun t => t.1 == k)).foldl _ 0 = 0
      rw [hempty]; rfl
    rw [hsum]
    split
    · rename_i hdk
      cases hcellk : acc[enc k]? with
      | none => simp [Option.filter_some]
      | some c =>
          by_cases hc : c = 0
          · simp [hc, Option.filter_some]
          · exfalso
            apply hk
            have := hnz (enc k) c (by rw [Array.getElem?_toList]; exact hcellk) hc
            rw [Nat.zero_add, hdk] at this
            rw [← hdk]
            have hx : enc k < size ds.toList := by
              rw [← hsize]; exact (Array.getElem?_eq_some_iff.mp hcellk).1
            rw [hcell _ hx] at hcellk
            cases hfilt : L.filter (fun t => enc t.1 == enc k) with
            | nil =>
                rw [hfilt] at hcellk
                simp only [List.foldl_nil, Option.some.injEq] at hcellk
                exact absurd hcellk.symm hc
            | cons t _ =>
                have ht : t ∈ L.filter (fun t => enc t.1 == enc k) := by rw [hfilt]; simp
                rw [List.mem_filter] at ht
                have hte : enc t.1 = enc k := by simpa using ht.2
                have := congrArg (decodeMono ds) hte
                simp only [enc] at this
                rw [decodeMono_encode (hfits t ht.1), hdk] at this
                rw [hdk, ← this]
                exact hfits t ht.1
    · simp [Option.filter_some]

end Mul

end DenseMul

end Hex.MvPoly
