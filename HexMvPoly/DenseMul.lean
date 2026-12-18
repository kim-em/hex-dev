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
monomial comparison per term product. The index has the first variable most
significant, so under `Mono.lex` the nonzero cells are already in increasing
order and become the term array without a sort (`ofDistinct_eq_impl`); under
another order they are sorted once.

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

theorem encode_decode : ∀ {ds : List Nat} {x : Nat}, x < size ds →
    encode ds (decode ds x) = x
  | [], x, h => by simp [size] at h; simp [encode]; omega
  | d :: ds, x, h => by
      have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp [size] at h)
      have hx : x / d < size ds := by
        rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm]
        exact h
      simp only [decode, encode, encode_decode hx]
      exact Nat.mod_add_div x d

theorem fits_decode : ∀ {ds : List Nat} {x : Nat}, x < size ds → Fits (decode ds x) ds
  | [], _, _ => by simp [decode, Fits]
  | d :: ds, x, h => by
      have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp [size] at h)
      have hx : x / d < size ds := by
        rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm]
        exact h
      exact ⟨Nat.mod_lt x hd, fits_decode hx⟩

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

/-- The nonzero cells of an accumulator, cell `x` at monomial `dec x`. -/
def cells (dec : Nat → Mono n) (acc : List R) : List (Mono n × R) :=
  acc.zipIdx.filterMap fun a => if a.1 == 0 then none else some (dec a.2, a.1)

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem mem_cells {dec : Nat → Mono n} {acc : List R} {t : Mono n × R} :
    t ∈ cells dec acc ↔ ∃ x, acc[x]? = some t.2 ∧ t.2 ≠ 0 ∧ dec x = t.1 := by
  unfold cells
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨c, x⟩, hmem, h⟩
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    split at h
    · cases h
    · rename_i hc
      cases h
      exact ⟨x, hmem, by simpa using hc, rfl⟩
  · rintro ⟨x, hx, hc, hdx⟩
    refine ⟨(t.2, x), List.mem_zipIdx_iff_getElem?.mpr hx, ?_⟩
    have hc' : (t.2 == 0) = false := by simpa using hc
    simp only [hc', Bool.false_eq_true, ite_false, hdx]

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem nonzero_cells (dec : Nat → Mono n) (acc : List R) :
    ∀ t ∈ cells dec acc, t.2 ≠ 0 := fun _ ht => by
  obtain ⟨_, _, h, _⟩ := mem_cells.mp ht
  exact h

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] [LawfulBEq R] in
/-- Cells have distinct monomials when `dec` is injective on the cell
indices. -/
theorem nodup_cells {dec : Nat → Mono n} {acc : List R}
    (hinj : ∀ x y, x < acc.length → y < acc.length → dec x = dec y → x = y) :
    ((cells dec acc).map Prod.fst).Nodup := by
  unfold cells
  rw [List.Nodup, List.pairwise_map, List.pairwise_filterMap]
  have hpw : acc.zipIdx.Pairwise (fun a b => a.2 ≠ b.2) := by
    have := List.nodup_range' (s := 0) (n := acc.length)
    rw [← List.zipIdx_map_snd 0 acc, List.Nodup, List.pairwise_map] at this
    exact this
  refine (List.Pairwise.and_mem.mp hpw).imp ?_
  rintro a b ⟨ha, hb, hab⟩ a' ha' b' hb'
  split at ha' <;> split at hb'
  · cases ha'
  · cases ha'
  · cases hb'
  · cases ha'
    cases hb'
    intro he
    have hax := List.mem_zipIdx_iff_getElem?.mp ha
    have hbx := List.mem_zipIdx_iff_getElem?.mp hb
    exact hab (hinj _ _ (List.getElem?_eq_some_iff.mp hax).1
      (List.getElem?_eq_some_iff.mp hbx).1 he)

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
  unfold maxExps
  rw [foldTerms_eq_foldl_termsList]
  exact (le_foldl_zipWith_max p.termsList Mono.zero i).2 (m, c) h

/-- Side lengths of the exponent box containing every monomial of `p * q`. -/
def box (p q : MvPoly n R cmp) : Vector Nat n :=
  Vector.zipWith (fun x y => x + y + 1) (maxExps p) (maxExps q)

/-- The exponents of a monomial, last variable first, so that the
mixed-radix index has the first variable most significant and increasing
indices are increasing in `Mono.lex`. -/
def digits (m : Mono n) : List Nat := m.toList.reverse

/-- The box side lengths, last variable first, matching `digits`. -/
def radices (ds : Vector Nat n) : List Nat := ds.toList.reverse

theorem digits_inj {a b : Mono n} (h : digits a = digits b) : a = b :=
  Vector.toList_inj.mp (List.reverse_inj.mp h)

theorem digits_mul (a b : Mono n) :
    digits (Mono.mul a b) = List.zipWith (· + ·) (digits a) (digits b) := by
  unfold digits
  rw [Mono.toList_mul, List.reverse_zipWith (by simp)]

theorem fits_digits {m : Mono n} {ds : Vector Nat n} :
    Fits (digits m) (radices ds) ↔ Fits m.toList ds.toList := by
  unfold digits radices
  rw [fits_iff, fits_iff]
  simp only [List.length_reverse, Vector.length_toList, List.getElem_reverse, true_and]
  constructor
  · intro h i h₁ h₂
    have := h (n - 1 - i) (by omega) (by omega)
    have hi : n - 1 - (n - 1 - i) = i := by omega
    simpa only [hi] using this
  · intro h i h₁ h₂
    exact h _ (by omega) (by omega)

/-- The monomial at a cell of the box. -/
def decodeMono (ds : Vector Nat n) : Nat → Mono n :=
  let rs := radices ds
  fun x => ⟨(decode rs x).reverse.toArray, by simp [rs, length_decode, radices]⟩

theorem digits_decodeMono (ds : Vector Nat n) (x : Nat) :
    digits (decodeMono ds x) = decode (radices ds) x := by
  simp [digits, decodeMono]

/-- Encoded terms of `p`. -/
def encodeTerms (ds : Vector Nat n) (p : MvPoly n R cmp) : Array (Nat × R) :=
  let rs := radices ds
  p.foldTerms (fun acc m c => acc.push (encode rs (digits m), c)) #[]

/-- Accumulate every product of encoded terms into its cell. -/
def accumulate (B : Nat) (pe qe : Array (Nat × R)) : Array R :=
  pe.foldl (fun acc a => qe.foldl (fun acc b => acc.modify (a.1 + b.1) (· + a.2 * b.2)) acc)
    (Array.replicate B 0)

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

theorem decodeMono_inj {ds : Vector Nat n} {x y : Nat} (hx : x < size (radices ds))
    (hy : y < size (radices ds)) (h : decodeMono ds x = decodeMono ds y) : x = y := by
  have := congrArg (fun m : Mono n => encode (radices ds) (digits m)) h
  simp only [digits_decodeMono] at this
  rwa [encode_decode hx, encode_decode hy] at this

/-- Product of `p` and `q` through a dense coefficient array over the box `ds`.
It equals `mul p q` when every product monomial lies in the box, which holds
for `ds = box p q` (`mulDense_eq`). -/
def mulDense (ds : Vector Nat n) (p q : MvPoly n R cmp) : MvPoly n R cmp :=
  let acc := accumulate (size (radices ds)) (encodeTerms ds p) (encodeTerms ds q)
  ofDistinct (cells (decodeMono ds) acc.toList)
    (nodup_cells fun x y hx hy h => by
      rw [Array.length_toList, size_accumulate] at hx hy
      exact decodeMono_inj hx hy h)
    (nonzero_cells _ _)

omit [Zero R] [BEq R] [LawfulBEq R] in
theorem size_row (a : Nat × R) (qe : Array (Nat × R)) (acc : Array R) :
    (qe.foldl (fun acc b => acc.modify (a.1 + b.1) (· + a.2 * b.2)) acc).size = acc.size := by
  rw [← Array.foldl_toList]
  generalize qe.toList = M
  induction M generalizing acc with
  | nil => rfl
  | cons b M ih => rw [List.foldl_cons, ih, Array.size_modify]

section Ticked

universe v

variable {m : Type u → Type v} [Monad m]

/-- `accumulate` in a monad, running `tick` before each row: the products of one
term of `p` with every term of `q`. -/
def accumulateM (tick : m PUnit) (B : Nat) (pe qe : Array (Nat × R)) :
    m {acc : Array R // acc.size = B} :=
  pe.foldlM (fun acc a => do
      tick
      pure ⟨qe.foldl (fun acc b => acc.modify (a.1 + b.1) (· + a.2 * b.2)) acc.1,
        (size_row a qe acc.1).trans acc.2⟩)
    ⟨Array.replicate B 0, Array.size_replicate⟩

omit [BEq R] [LawfulBEq R] in
theorem accumulateM_id (B : Nat) (pe qe : Array (Nat × R)) :
    (Id.run (accumulateM (pure PUnit.unit) B pe qe)).1 = accumulate B pe qe := by
  unfold accumulateM accumulate
  rw [← Array.foldlM_toList, ← Array.foldl_toList]
  suffices h : ∀ (L : List (Nat × R)) (init : {acc : Array R // acc.size = B}),
      (Id.run (L.foldlM (fun acc a => do
        pure PUnit.unit
        pure ⟨qe.foldl (fun acc b => acc.modify (a.1 + b.1) (· + a.2 * b.2)) acc.1,
          (size_row a qe acc.1).trans acc.2⟩) init)).1 =
        L.foldl (fun acc a => qe.foldl (fun acc b => acc.modify (a.1 + b.1) (· + a.2 * b.2)) acc)
          init.1 from h _ _
  intro L
  induction L with
  | nil => intro init; rfl
  | cons a L ih => intro init; exact ih _

/-- `mulDense` in a monad, running `tick` before each row of the dense accumulation
(`accumulateM`). Encoding the terms and reading the cells do not tick. -/
def mulDenseM (tick : m PUnit) (ds : Vector Nat n) (p q : MvPoly n R cmp) :
    m (MvPoly n R cmp) := do
  let acc ← accumulateM tick (size (radices ds)) (encodeTerms ds p) (encodeTerms ds q)
  pure (ofDistinct (cells (decodeMono ds) acc.1.toList)
    (nodup_cells fun x y hx hy h => by
      rw [Array.length_toList, acc.2] at hx hy
      exact decodeMono_inj hx hy h)
    (nonzero_cells _ _))

theorem mulDenseM_id (ds : Vector Nat n) (p q : MvPoly n R cmp) :
    Id.run (mulDenseM (pure PUnit.unit) ds p q) = mulDense ds p q := by
  unfold mulDenseM mulDense
  have h := accumulateM_id (size (radices ds)) (encodeTerms ds p) (encodeTerms ds q)
  simp only [Id.run_bind]
  revert h
  generalize Id.run (accumulateM (pure PUnit.unit) (size (radices ds)) (encodeTerms ds p)
    (encodeTerms ds q)) = X
  obtain ⟨a, ha⟩ := X
  intro h
  simp only at h
  subst h
  rfl

end Ticked

/-! # Correctness -/

/-- The term products in the order the reference multiplication adds them. -/
def products (p q : MvPoly n R cmp) : List (Mono n × R) :=
  p.termsList.flatMap fun a => q.termsList.map fun b => (Mono.mul a.1 b.1, a.2 * b.2)

/-- The reference value of a coefficient: the products at `k` added in order,
starting from `0`. -/
def sumAt (L : List (Mono n × R)) (k : Mono n) : R :=
  (L.filter (fun t => t.1 == k)).foldl (fun s t => s + t.2) 0

theorem toList_foldl_push {α β : Type _} (g : α → β) (L : List α) (arr : Array β) :
    (L.foldl (fun (acc : Array β) (t : α) => acc.push (g t)) arr).toList =
      arr.toList ++ L.map g := by
  induction L generalizing arr with
  | nil => simp
  | cons t L ih => simp

omit [Add R] [Mul R] [BEq R] [LawfulBEq R] in
theorem toList_encodeTerms (ds : Vector Nat n) (p : MvPoly n R cmp) :
    (encodeTerms ds p).toList =
      p.termsList.map fun t => (encode (radices ds) (digits t.1), t.2) := by
  unfold encodeTerms
  rw [foldTerms_eq_foldl_termsList]
  exact toList_foldl_push (fun t : Mono n × R => (encode (radices ds) (digits t.1), t.2)) _ #[]

omit [BEq R] [LawfulBEq R] in
theorem accumulate_eq (ds : Vector Nat n) (p q : MvPoly n R cmp) :
    accumulate (size (radices ds)) (encodeTerms ds p) (encodeTerms ds q) =
      ((products p q).map fun t => (encode (radices ds) (digits t.1), t.2)).foldl
        (fun acc t => acc.modify t.1 (· + t.2)) (Array.replicate (size (radices ds)) 0) := by
  unfold accumulate products
  rw [← Array.foldl_toList, toList_encodeTerms, List.map_flatMap, List.foldl_flatMap,
    List.foldl_map]
  congr 1
  funext acc a
  rw [← Array.foldl_toList, toList_encodeTerms, List.map_map, List.foldl_map, List.foldl_map]
  congr 1
  funext acc b
  simp only [Function.comp_apply]
  rw [digits_mul, encode_add _ _ _ (by simp [digits])]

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

theorem decodeMono_encode {ds : Vector Nat n} {m : Mono n} (h : Fits (digits m) (radices ds)) :
    decodeMono ds (encode (radices ds) (digits m)) = m :=
  digits_inj (by rw [digits_decodeMono, decode_encode h])

/-- The dense product over the box of `p` and `q` stores the reference sum of
products at each monomial. -/
theorem mulDense_eq (p q : MvPoly n R cmp) :
    mulDense (box p q) p q =
      (products p q).foldl (fun p t => addMonomial p t.1 t.2) (0 : MvPoly n R cmp) := by
  let ds := box p q
  let enc : Mono n → Nat := fun m => encode (radices ds) (digits m)
  let L := products p q
  have hfits : ∀ t ∈ L, Fits (digits t.1) (radices ds) :=
    fun t ht => fits_digits.mpr (fits_of_mem_products p q ht)
  let acc := accumulate (size (radices ds)) (encodeTerms ds p) (encodeTerms ds q)
  -- a cell's value is the reference sum over the products encoded there
  have hcell : ∀ x, x < size (radices ds) →
      acc[x]? = some ((L.filter fun t => enc t.1 == x).foldl (fun s t => s + t.2) 0) := by
    intro x hx
    simp only [acc]
    rw [accumulate_eq, getElem?_foldl_modify, Array.getElem?_replicate, ite_eq_left hx,
      Option.map_some, List.filter_map, List.foldl_map]
    rfl
  have hsize : acc.size = size (radices ds) := size_accumulate _ _ _
  -- product monomials have distinct cells
  have hfilter : ∀ k, Fits (digits k) (radices ds) →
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
  letI : DecidableEq R := instDecidableEqOfLawfulBEq
  apply MvPoly.termsList_inj
  change _ = (ofTerms L : MvPoly n R cmp).termsList
  rw [termsList_ofTerms]
  apply Terms.ext (mulDense ds p q).sorted (Terms.sorted_ofList L)
  intro k
  rw [Terms.get?_ofList]
  have hmem : ∀ c, (k, c) ∈ (mulDense ds p q).terms.toList ↔
      ∃ x, acc.toList[x]? = some c ∧ c ≠ 0 ∧ decodeMono ds x = k := by
    intro c
    show (k, c) ∈ (mulDense ds p q).termsList ↔ _
    unfold mulDense
    rw [mem_termsList_ofDistinct, mem_cells]
  have hsum : Terms.sumAt k L = (L.filter fun t => t.1 == k).foldl (fun s t => s + t.2) 0 := by
    unfold Terms.sumAt
    congr 1
    apply List.filter_congr
    intro t _
    by_cases h : t.1 = k <;> simp [h]
  by_cases hk : Fits (digits k) (radices ds)
  · have hx := encode_lt hk
    have hacc : acc.toList[enc k]? = some (Terms.sumAt k L) := by
      rw [Array.getElem?_toList, hcell _ hx, hfilter k hk, hsum]
    by_cases hs0 : Terms.sumAt k L = 0
    · rw [ite_eq_left hs0]
      apply (Terms.get?_eq_none_iff (mulDense ds p q).sorted).mpr
      intro c hc
      obtain ⟨y, hy, hc0, hdy⟩ := (hmem c).mp hc
      have hylt : y < size (radices ds) := by
        rw [← hsize, ← Array.length_toList]
        exact (List.getElem?_eq_some_iff.mp hy).1
      have hye : y = enc k := by
        rw [← hdy]
        show y = encode (radices ds) (digits (decodeMono ds y))
        rw [digits_decodeMono, encode_decode hylt]
      rw [hye, hacc, hs0] at hy
      exact hc0 (Option.some.inj hy).symm
    · rw [ite_eq_right hs0]
      apply (Terms.get?_eq_some_iff (mulDense ds p q).sorted).mpr
      exact (hmem _).mpr ⟨enc k, hacc, hs0, decodeMono_encode hk⟩
  · have hempty : L.filter (fun t => t.1 = k) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro t ht hte
      apply hk
      have : t.1 = k := by simpa using hte
      rw [← this]
      exact hfits t ht
    have hs0 : Terms.sumAt k L = 0 := by
      unfold Terms.sumAt
      rw [hempty]
      rfl
    rw [ite_eq_left hs0]
    apply (Terms.get?_eq_none_iff (mulDense ds p q).sorted).mpr
    intro c hc
    obtain ⟨y, hy, _, hdy⟩ := (hmem c).mp hc
    have hylt : y < size (radices ds) := by
      rw [← hsize, ← Array.length_toList]
      exact (List.getElem?_eq_some_iff.mp hy).1
    apply hk
    rw [← hdy, digits_decodeMono]
    exact fits_decode hylt

end Mul

end DenseMul

end Hex.MvPoly
