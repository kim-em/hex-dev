/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Order
public import HexCoveringsTheory.ResCerts

/-!
# Coefficient lists read off kernel lists

McCallum's and Lazard's checks read a member's coefficients in its main variable off its kernel
list (`Hex.CAD.Cert.split`) instead of building its dense view. This file identifies the two.

* `kpoly_bucket`, `denote_bucket`: the coefficient of `x_k ^ d` read off a kernel list of arity
  `k + 1` (`Hex.CAD.Cert.bucket`) denotes the dense view's coefficient, whatever the order of the
  terms. Both sides evaluate to the coefficient of the fibre (`fibre_rmember`).
* `canonical_bucket`: the terms with a given last exponent of a canonical list stay in strictly
  decreasing lexicographic order once the last exponent is dropped.
* `eq_coeffLists`: lists of canonical kernel lists with a nonempty last entry are the coefficient
  lists of the polynomial they denote.
* `split_eq`, `splitIn_eq`, `members_eq`, `deriv_eq`, `mcArgs_eq`: the checker's lists are the
  coefficient lists of the dense views, of the views read in another variable, and of the
  derivative.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula HexCoveringsTheory

namespace HexCoveringsTheory

variable {k : ℕ}

/-! ## The derivative -/

/-- The checker's natural-number casts are the theory's. -/
theorem instNatCast_eq :
    (MvPoly.instNatCast : NatCast (RealFormula.Poly k)) = HexMvPolyTheory.instNatCastMvPoly := by
  have h (n : ℕ) : (MvPoly.instNatCast : NatCast (RealFormula.Poly k)).natCast n =
      HexMvPolyTheory.instNatCastMvPoly.natCast n := by
    rcases n with _ | _ | n
    · exact MvPoly.C_zero.symm
    · rfl
    · rfl
  cases h' : (MvPoly.instNatCast : NatCast (RealFormula.Poly k))
  rw [h'] at h
  cases h'' : (HexMvPolyTheory.instNatCastMvPoly : NatCast (RealFormula.Poly k))
  rw [h''] at h
  exact congrArg NatCast.mk (funext h)

/-- The derivative as the checker computes it. -/
abbrev derivK (v : DensePoly (RealFormula.Poly k)) : DensePoly (RealFormula.Poly k) :=
  @DensePoly.derivative _ _ _ MvPoly.instNatCast _ v

theorem derivK_eq (v : DensePoly (RealFormula.Poly k)) : derivK v = v.derivative := by
  unfold derivK
  rw [instNatCast_eq]

/-! ## Lists that denote a dense polynomial -/

/-- A list of canonical kernel lists, empty or with a nonempty last entry. -/
def Normal (k : ℕ) (L : List KPoly) : Prop :=
  (∀ x ∈ L, MvPoly.Kernel.Canonical k x) ∧ (L = [] ∨ (L.getLastD []).isEmpty = false)

theorem size_Fp' {L : List KPoly} (hL : Normal k L) :
    (Chain.Fp L : DensePoly (RealFormula.Poly k)).size = L.length := by
  rcases hL.2 with rfl | htop
  · have := DensePoly.size_ofList_le (Chain.dl [] : List (RealFormula.Poly k))
    simp only [Chain.dl, List.map_nil, List.length_nil, Nat.le_zero] at this
    exact this
  · exact Chain.size_Fp hL.1 htop

theorem coeff_Fp (L : List KPoly) (j : ℕ) :
    (Chain.Fp L : DensePoly (RealFormula.Poly k)).coeff j = MvPoly.Kernel.denote (L.getD j []) := by
  rw [Chain.Fp, DensePoly.coeff_ofList, Chain.dl]
  exact Chain.getD_map' _ L j []

theorem normal_coeffLists (v : DensePoly (RealFormula.Poly k)) : Normal k (Chain.coeffLists v) := by
  refine ⟨fun _ => Chain.canonical_coeffLists, ?_⟩
  by_cases hv : 0 < v.size
  · exact Or.inr (Chain.top_coeffLists hv)
  · left
    have := Chain.length_coeffLists v
    exact List.eq_nil_of_length_eq_zero (by omega)

/-- **Normal lists are coefficient lists.** -/
theorem eq_coeffLists {L : List KPoly} {v : DensePoly (RealFormula.Poly k)} (hL : Normal k L)
    (hc : ∀ j, (MvPoly.Kernel.denote (L.getD j []) : RealFormula.Poly k) = v.coeff j) :
    L = Chain.coeffLists v := by
  have hv : (Chain.Fp L : DensePoly (RealFormula.Poly k)) = v :=
    DensePoly.ext_coeff fun j => by rw [coeff_Fp, hc]
  have hlen : L.length = (Chain.coeffLists v).length := by
    rw [Chain.length_coeffLists, ← hv, size_Fp' hL]
  apply List.ext_getElem hlen
  intro i h1 h2
  have hM := (normal_coeffLists v).1 _ (List.getElem_mem h2)
  apply MvPoly.Kernel.denote_injective (n := k) (cmp := Mono.lex) (hL.1 _ (List.getElem_mem h1)) hM
  have e1 := hc i
  have e2 : (MvPoly.Kernel.denote ((Chain.coeffLists v).getD i []) : RealFormula.Poly k) =
      v.coeff i := by
    rw [← coeff_Fp, Chain.Fp_coeffLists]
  rw [List.getD_eq_getElem _ _ h1] at e1
  rw [List.getD_eq_getElem _ _ h2] at e2
  rw [e1, e2]

/-! ## Buckets -/

theorem le_foldl_max (f : KPoly) :
    ∀ d, d ≤ f.foldl (fun d t => max d (t.1.getD k 0)) d ∧
      ∀ t ∈ f, t.1.getD k 0 ≤ f.foldl (fun d t => max d (t.1.getD k 0)) d := by
  induction f with
  | nil => intro d; simp
  | cons u f ih =>
    intro d
    obtain ⟨h1, h2⟩ := ih (max d (u.1.getD k 0))
    refine ⟨le_trans (le_max_left _ _) h1, fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact le_trans (le_max_right _ _) h1
    · exact h2 t ht

theorem le_degIn {f : KPoly} {t : List ℕ × ℤ} (ht : t ∈ f) :
    t.1.getD k 0 ≤ Hex.CAD.Cert.degIn k f :=
  (le_foldl_max f 0).2 t ht

theorem bucket_cons (d : ℕ) (t : List ℕ × ℤ) (f : KPoly) :
    Hex.CAD.Cert.bucket k d (t :: f) =
      if t.1.getD k 0 = d then (t.1.take k, t.2) :: Hex.CAD.Cert.bucket k d f
      else Hex.CAD.Cert.bucket k d f := by
  simp only [Hex.CAD.Cert.bucket, List.filterMap_cons]
  split <;> simp_all

theorem getD_foldr (f : KPoly) {n : ℕ} (hf : ∀ t ∈ f, t.1.getD k 0 < n) (d : ℕ) :
    (f.foldr (fun t acc => acc.modify (t.1.getD k 0) ((t.1.take k, t.2) :: ·))
      (List.replicate n [])).getD d [] = Hex.CAD.Cert.bucket k d f ∧
    (f.foldr (fun t acc => acc.modify (t.1.getD k 0) ((t.1.take k, t.2) :: ·))
      (List.replicate n [])).length = n := by
  induction f generalizing d with
  | nil =>
    refine ⟨?_, by simp⟩
    simp only [List.foldr_nil, Hex.CAD.Cert.bucket, List.filterMap_nil]
    rw [List.getD_eq_getElem?_getD]
    by_cases hd : d < n <;> simp [hd]
  | cons u f ih =>
    have ih' := ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))
    have hu := hf u (List.mem_cons_self ..)
    simp only [List.foldr_cons]
    refine ⟨?_, by rw [List.length_modify, (ih' d).2]⟩
    rw [bucket_cons, ← (ih' d).1]
    have hlen := (ih' d).2
    generalize List.foldr _ _ f = L at hlen ⊢
    generalize u.1.getD k 0 = i at hu ⊢
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_modify]
    by_cases he : i = d
    · subst he
      rw [List.getElem?_eq_getElem (by omega)]
      simp
    · simp only [he, ite_false]
      cases (L[d]?) <;> rfl

theorem getD_buckets (f : KPoly) (d : ℕ) :
    (Hex.CAD.Cert.buckets k f).getD d [] = Hex.CAD.Cert.bucket k d f :=
  (getD_foldr f (fun _ ht => Nat.lt_succ_of_le (le_degIn ht)) d).1

theorem mem_buckets {f : KPoly} {x : KPoly} (hx : x ∈ Hex.CAD.Cert.buckets k f) :
    ∃ d, x = Hex.CAD.Cert.bucket k d f := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨i, by rw [← getD_buckets, List.getD_eq_getElem _ _ hi]⟩

theorem mem_bucket {f : KPoly} {d : ℕ} {t : List ℕ × ℤ} (ht : t ∈ Hex.CAD.Cert.bucket k d f) :
    ∃ u ∈ f, u.1.getD k 0 = d ∧ t = (u.1.take k, u.2) := by
  simp only [Hex.CAD.Cert.bucket, List.mem_filterMap] at ht
  obtain ⟨u, hu, h⟩ := ht
  split at h
  · rename_i he
    exact ⟨u, hu, by simpa using he, (Option.some.inj h).symm⟩
  · contradiction

theorem length_bucket {f : KPoly} (hf : ∀ u ∈ f, k ≤ u.1.length) {d : ℕ} :
    ∀ t ∈ Hex.CAD.Cert.bucket k d f, t.1.length = k := by
  intro t ht
  obtain ⟨u, hu, -, rfl⟩ := mem_bucket ht
  simp [hf u hu]

/-! ### Drop trailing empty lists -/

theorem trim_cons (x : KPoly) (xs : List KPoly) :
    Hex.CAD.Cert.trim (x :: xs) = match Hex.CAD.Cert.trim xs with
      | [] => if x.isEmpty then [] else [x]
      | ys => x :: ys := Hex.CAD.Cert.trim_cons x xs

theorem getD_trim (L : List KPoly) (d : ℕ) :
    (Hex.CAD.Cert.trim L).getD d [] = L.getD d [] := by
  induction L generalizing d with
  | nil => rfl
  | cons x xs ih =>
    rw [trim_cons]
    split
    · next h =>
      have hxs : ∀ d, xs.getD d [] = [] := fun d => by rw [← ih, h]; simp
      split
      · next hx =>
        rw [List.isEmpty_iff.1 hx]
        cases d <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, hxs]
      · cases d <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, hxs]
    · cases d <;> simp only [List.getD_cons_zero, List.getD_cons_succ, ih]

theorem mem_trim {L : List KPoly} {x : KPoly} (hx : x ∈ Hex.CAD.Cert.trim L) : x ∈ L := by
  induction L with
  | nil => simp [Hex.CAD.Cert.trim] at hx
  | cons y ys ih =>
    rw [trim_cons] at hx
    split at hx
    · split at hx
      · simp at hx
      · simp only [List.mem_singleton] at hx
        exact hx ▸ List.mem_cons_self ..
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hx)

theorem top_trim (L : List KPoly) :
    Hex.CAD.Cert.trim L = [] ∨ ((Hex.CAD.Cert.trim L).getLastD []).isEmpty = false := by
  induction L with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rw [trim_cons]
    split
    · split
      · exact Or.inl rfl
      · next hx => exact Or.inr (by simpa using hx)
    · next hne =>
      right
      rcases ih with h' | h'
      · exact absurd h' hne
      · generalize Hex.CAD.Cert.trim xs = l at h' hne ⊢
        cases l with
        | nil => exact absurd rfl hne
        | cons y ys =>
          simp only [List.getLastD_cons] at h' ⊢
          exact h'

theorem normal_trim {L : List KPoly} (hL : ∀ x ∈ L, MvPoly.Kernel.Canonical k x) :
    Normal k (Hex.CAD.Cert.trim L) :=
  ⟨fun _ hx => hL _ (mem_trim hx), top_trim L⟩

/-! ### Reading a member -/

theorem evalMono_truncate (y : List ℝ) :
    ∀ e : List ℕ, MvPoly.Kernel.evalMono y (e.take y.length) = MvPoly.Kernel.evalMono y e := by
  induction y with
  | nil => intro e; cases e <;> rfl
  | cons x y ih =>
    intro e
    cases e with
    | nil => rfl
    | cons a e =>
      simp only [List.length_cons, List.take_succ_cons, MvPoly.Kernel.evalMono]
      rw [ih e]

theorem coeff_fibre (f : KPoly) (y : List ℝ) (d : ℕ) :
    (fibre f y).coeff d = Kernel.evalPoly y (Hex.CAD.Cert.bucket y.length d f) := by
  induction f with
  | nil => simp [Hex.CAD.Cert.bucket, Kernel.evalPoly]
  | cons u f ih =>
    simp only [fibre, List.map_cons, List.sum_cons, coeff_add] at ih ⊢
    rw [ih, bucket_cons, coeff_C_mul_X_pow]
    split
    · next he => rw [ite_eq_left he.symm, Kernel.evalPoly, evalMono_truncate]
    · next he => rw [ite_eq_right (Ne.symm he), zero_add]

/-- **The coefficient read off a kernel list** of arity `k + 1` is the dense view's, as a real
polynomial. -/
theorem kpoly_bucket {f : KPoly} (hf : ∀ u ∈ f, u.1.length = k + 1) (d : ℕ) :
    kpoly k (Hex.CAD.Cert.bucket k d f) = toReal k ((view k f).coeff d) := by
  apply MvPolynomial.funext
  intro x
  have e := coeff_fibre f (List.ofFn x) d
  rw [List.length_ofFn] at e
  rw [eval_kpoly (fun t ht => (length_bucket (fun u hu => by simp [hf u hu]) t ht).le), ← e,
    ← fibre_rmember hf, Polynomial.coeff_map, coeff_rmember]

theorem kpoly_normalize {q : KPoly} (hq : ∀ t ∈ q, t.1.length = k) :
    kpoly k (MvPoly.Kernel.normalize q) = kpoly k q := by
  rw [kpoly, kpoly, pad_of_arity (MvPoly.Kernel.normalize_canonical hq).1, pad_of_arity hq,
    MvPoly.Kernel.denote_normalize]

theorem denote_bucket {f : KPoly} (hf : ∀ u ∈ f, u.1.length = k + 1) (d : ℕ) :
    (MvPoly.Kernel.denote (Hex.CAD.Cert.bucket k d f) : RealFormula.Poly k) =
      (view k f).coeff d := by
  apply toReal_injective
  rw [← kpoly_bucket hf, kpoly, pad_of_arity (length_bucket fun u hu => by simp [hf u hu])]

theorem lt_of_append_lt {a b : List ℕ} {x : ℕ} (h : a.length = b.length)
    (hlt : a ++ [x] < b ++ [x]) :
    a < b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact absurd hlt (List.lt_irrefl _)
    | cons => simp at h
  | cons y a ih =>
    cases b with
    | nil => simp at h
    | cons z b =>
      simp only [List.cons_append, List.cons_lt_cons_iff] at hlt ⊢
      rcases hlt with hlt | ⟨rfl, hlt⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨rfl, ih (by simpa using h) hlt⟩

/-- The terms of a canonical list with a given last exponent stay in strictly decreasing order
once the last exponent is dropped. -/
theorem canonical_bucket {f : KPoly} (hf : MvPoly.Kernel.Canonical (k + 1) f) (d : ℕ) :
    MvPoly.Kernel.Canonical k (Hex.CAD.Cert.bucket k d f) := by
  have hb : ∀ g : KPoly, Hex.CAD.Cert.bucket k d g =
      (g.filter fun u => u.1.getD k 0 = d).map fun u => (u.1.take k, u.2) := by
    intro g
    induction g with
    | nil => rfl
    | cons u g ih =>
      rw [bucket_cons]
      by_cases he : u.1.getD k 0 = d
      · rw [ite_eq_left he, ih, List.filter_cons_of_pos (by simpa using he), List.map_cons]
      · rw [ite_eq_right he, ih, List.filter_cons_of_neg (by simpa using he)]
  refine ⟨length_bucket fun u hu => by simp [hf.1 u hu], ?_, fun t ht => ?_⟩
  · rw [hb, List.pairwise_map]
    refine (hf.2.1.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb' hab => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb'
    have hsplit (u : List ℕ × ℤ) (hu : u ∈ f) :
        u.1 = u.1.take k ++ [u.1.getD k 0] := by
      have hl := hf.1 u hu
      rw [List.getD_eq_getElem _ _ (by omega), List.take_append_getElem (by omega),
        List.take_of_length_le (by omega)]
    have := hab
    rw [hsplit a ha.1, hsplit b hb'.1, ha.2, hb'.2] at this
    exact lt_of_append_lt (by simp [hf.1 a ha.1, hf.1 b hb'.1]) this
  · obtain ⟨u, hu, -, rfl⟩ := mem_bucket ht
    exact hf.2.2 u hu

/-- **The split of a canonical member** is the coefficient lists of its dense view. -/
theorem split_eq {f : KPoly} (hf : MvPoly.Kernel.Canonical (k + 1) f) :
    Hex.CAD.Cert.split k f = Chain.coeffLists (view k f) := by
  rw [show Hex.CAD.Cert.split k f = Hex.CAD.Cert.trim (Hex.CAD.Cert.buckets k f) from rfl]
  apply eq_coeffLists (normal_trim fun x hx => ?_)
  · intro j
    rw [getD_trim, getD_buckets, denote_bucket hf.1]
  · obtain ⟨d, rfl⟩ := mem_buckets hx
    exact canonical_bucket hf d

/-- **The coefficient lists of a family** are those of the dense views. -/
theorem members_eq (fam : List KPoly) :
    Hex.CAD.Cert.members k fam = fam.map fun f => Chain.coeffLists (view k f) := by
  refine List.map_congr_left fun f _ => ?_
  split
  · next h => exact split_eq (MvPoly.Kernel.isCanonical_iff.1 h)
  · rfl

/-! ### Reading a coefficient in another variable -/

theorem length_swapK {n : ℕ} {q : KPoly} (hq : ∀ u ∈ q, u.1.length = n) (i j : ℕ) :
    ∀ u ∈ Hex.CAD.Cert.swapK i j q, u.1.length = n := by
  intro u hu
  simp only [Hex.CAD.Cert.swapK, List.mem_map] at hu
  obtain ⟨⟨e, c⟩, he, rfl⟩ := hu
  simp [hq _ he]

/-- **A coefficient read in `x_j`** has the coefficient lists of its dense view in `x_j`. -/
theorem splitIn_eq {k' : ℕ} {q : KPoly} (hq : ∀ u ∈ q, u.1.length = k' + 1) (j : ℕ) :
    Hex.CAD.Cert.splitIn (k' + 1) j q =
      Chain.coeffLists (view k' (Hex.CAD.Cert.swapK j k' q)) := by
  have hs := length_swapK hq j k'
  simp only [Hex.CAD.Cert.splitIn, Nat.add_sub_cancel]
  apply eq_coeffLists (normal_trim fun x hx => ?_)
  · intro d
    rw [getD_trim]
    have e := Chain.getD_map' (MvPoly.Kernel.normalize (κ := ℤ))
      (Hex.CAD.Cert.buckets k' (Hex.CAD.Cert.swapK j k' q)) d []
    rw [show MvPoly.Kernel.normalize (κ := ℤ) [] = [] from rfl] at e
    rw [e, MvPoly.Kernel.denote_normalize, getD_buckets, denote_bucket hs]
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, rfl⟩ := mem_buckets hb
    exact MvPoly.Kernel.normalize_canonical (length_bucket fun u hu => by simp [hs u hu])

/-! ### The derivative's coefficient lists -/

theorem smul_ne_nil {a : ℤ} (ha : a ≠ 0) {x : KPoly} (hx : MvPoly.Kernel.Canonical k x)
    (hne : x.isEmpty = false) : (MvPoly.Kernel.smul a x).isEmpty = false := by
  cases x with
  | nil => simp at hne
  | cons t ts =>
    have ht := hx.2.2 t (List.mem_cons_self ..)
    simp only [MvPoly.Kernel.smul, MvPoly.Kernel.mapCoeffs]
    rw [ite_eq_right (mul_ne_zero ha ht)]
    rfl

theorem natCast_eq_C (n : ℕ) :
    (@Nat.cast (RealFormula.Poly k) MvPoly.instNatCast n) = MvPoly.C (n : ℤ) := by
  rcases n with _ | _ | n
  · exact MvPoly.C_zero.symm
  · rfl
  · rfl

theorem length_deriv (c : List KPoly) : (Hex.CAD.Cert.deriv c).length = c.length - 1 := by
  simp [Hex.CAD.Cert.deriv]

theorem getD_deriv (l : List KPoly) (i : ℕ) :
    (Hex.CAD.Cert.deriv l).getD i [] =
      MvPoly.Kernel.smul ((i + 1 : ℕ) : ℤ) (l.getD (i + 1) []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  simp only [Hex.CAD.Cert.deriv, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_tail,
    Nat.zero_add]
  cases l[i + 1]? <;> rfl

/-- **The derivative's coefficient lists**: `c₀` dropped and `(i + 1) · c_{i+1}` at index `i`. -/
theorem deriv_eq (v : DensePoly (RealFormula.Poly k)) :
    Hex.CAD.Cert.deriv (Chain.coeffLists v) = Chain.coeffLists (derivK v) := by
  have hn := normal_coeffLists v
  apply eq_coeffLists
  · refine ⟨fun x hx => ?_, ?_⟩
    · simp only [Hex.CAD.Cert.deriv, List.mem_map] at hx
      obtain ⟨⟨y, i⟩, hy, rfl⟩ := hx
      exact MvPoly.Kernel.smul_canonical _
        (hn.1 _ (List.mem_of_mem_tail (List.fst_mem_of_mem_zipIdx hy)))
    · by_cases hs : (Chain.coeffLists v).length ≤ 1
      · left
        exact List.eq_nil_of_length_eq_zero (by rw [length_deriv]; omega)
      · right
        have hl := length_deriv (Chain.coeffLists v)
        have hne : Hex.CAD.Cert.deriv (Chain.coeffLists v) ≠ [] := by
          intro h; rw [h] at hl; simp at hl; omega
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
          List.getLast_eq_getElem, ← List.getD_eq_getElem _ [], getD_deriv, hl]
        rcases hn.2 with h | htop
        · rw [h] at hs; simp at hs
        · have hm := List.getLast_mem (l := Chain.coeffLists v)
            (by intro h; rw [h] at hs; simp at hs)
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast
            (by intro h; rw [h] at hs; simp at hs), Option.getD_some] at htop
          rw [List.getLast_eq_getElem] at hm htop
          rw [show (Chain.coeffLists v).length - 1 - 1 + 1 = (Chain.coeffLists v).length - 1
            by omega, List.getD_eq_getElem _ _ (by omega)]
          exact smul_ne_nil (by omega) (hn.1 _ hm) htop
  · intro i
    have hd := @DensePoly.coeff_derivative (RealFormula.Poly k) _ _ MvPoly.instNatCast _ v i
      (by rw [natCast_eq_C]; exact MvPoly.mul_zero _)
    rw [getD_deriv, MvPoly.Kernel.denote_smul, ← coeff_Fp, Chain.Fp_coeffLists, hd, natCast_eq_C]

/-! ### McCallum's resultant arguments -/

/-- The resultant arguments of McCallum's projection of the dense views `vs`: `(f, f′)` for
each member of degree at least two, and each pair `(f, g)` in list order. -/
def denseArgs (vs : List (DensePoly (RealFormula.Poly k))) :
    List (DensePoly (RealFormula.Poly k) × DensePoly (RealFormula.Poly k)) :=
  vs.filterMap (fun v => if 2 ≤ v.natDegree then some (v, derivK v) else none) ++
    Hex.CAD.Cert.pairs vs

theorem pairs_map {α β : Type} (g : α → β) (vs : List α) :
    Hex.CAD.Cert.pairs (vs.map g) = (Hex.CAD.Cert.pairs vs).map fun p => (g p.1, g p.2) := by
  simp only [Hex.CAD.Cert.pairs, List.zipIdx_map, List.flatMap_map, List.map_flatMap,
    ← List.map_drop, List.map_map]
  rfl

/-- **McCallum's resultant arguments** on coefficient lists are those of the dense views. -/
theorem mcArgs_eq (vs : List (DensePoly (RealFormula.Poly k))) :
    Hex.CAD.Cert.mcArgs (vs.map Chain.coeffLists) =
      (denseArgs vs).map fun p => (Chain.coeffLists p.1, Chain.coeffLists p.2) := by
  rw [Hex.CAD.Cert.mcArgs, denseArgs, List.map_append, pairs_map, List.filterMap_map,
    List.map_filterMap]
  congr 1
  refine List.filterMap_congr rfl fun v _ => ?_
  have : (3 ≤ (Chain.coeffLists v).length) = (2 ≤ v.natDegree) := by
    rw [Chain.length_coeffLists, DensePoly.natDegree_eq_size_sub_one]
    apply propext; omega
  simp only [Function.comp_apply, this]
  split <;> simp [deriv_eq]

end HexCoveringsTheory
