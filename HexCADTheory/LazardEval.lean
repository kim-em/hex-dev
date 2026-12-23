/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCAD.Cert
public import HexCoveringsTheory.McCallum
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor
public import TauCeti.RingTheory.MvPolynomial.Lazard.Lift

/-!
# Replayed Lazard evaluations

Under Lazard's operator a cover replaces a member `f` that is nullified over the parent sample by
the divided derivative `g` of orders `e.exps` in the base coordinates (`Hex.CAD.Cert.lazardOf`),
together with sign-zero witnesses for the coefficients of the lower-order derivatives. This file
shows that `g`'s fibre is `f`'s Lazard evaluation wherever `f`'s Lazard exponents are those at the
sample.

* `lazardPoly k f`: a level member in Tau Ceti's Lazard form, a polynomial in the base
  coordinates over `ℝ[X]`; its ordinary evaluation is the fibre (`eval_lazardPoly`).
* `kpoly_divDerivK`: the checker's `divDerivK j u` is the Hasse derivative of order `u` in
  `x_j`, so the derivative `lazardSteps` replays is the Hasse derivative of orders `e.exps`
  (`lazardSteps_spec`).
* `eval_coeff_taylor_lazardPoly`: the Taylor coefficients of `lazardPoly k f` over a base point
  are the Hasse derivatives of `f` in the base coordinates.
* `LiteralSample.checkSign_sound_le`: sign witnesses for the obligations, polynomials in fewer
  coordinates than the sample.
* `eval_hasseDeriv_eq_zero`: a polynomial vanishing on a coordinate subspace has its Hasse
  derivatives in the other coordinates vanishing there, so the obligations make every Taylor
  coefficient lexicographically below `e.exps` vanish at the sample.
* `lazardOf_sound`: `f` has a Lazard exponent at the sample, and wherever `f` has that exponent
  its Lazard evaluation is `g`'s fibre. The proof identifies the exponent with the multi-index of
  `e.exps` (`lazardExponent_eq_iff`) and reads the fibre off `coeff_taylor_lazardExponent`.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula HexCoveringsTheory

namespace HexCADTheory

variable {k : ℕ}

/-! ## Signs of polynomials in fewer variables -/

/-- For at most `n` degree entries, `powerTables` reads only the first `n` sample coordinates. -/
private theorem powerTables_take {n : ℕ} :
    ∀ (cs : List (ZPoly × Nat)) (Es : List Nat), Es.length ≤ n →
      LiteralSample.powerTables cs Es = LiteralSample.powerTables (cs.take n) Es
  | [], _, _ => by simp
  | _ :: _, [], _ => by cases n <;> simp [LiteralSample.powerTables]
  | c :: cs, E :: Es, h => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    simp only [List.take_succ_cons, LiteralSample.powerTables]
    rw [powerTables_take cs Es (by simp at h; omega)]

/-- A term list in `n` variables has at most `n` degree entries. -/
private theorem length_degrees_le {n : ℕ} {f : KPoly} (hf : ∀ t ∈ f, t.1.length = n) :
    (LiteralSample.degrees f).length ≤ n := by
  match f, hf with
  | [], _ => simp [LiteralSample.degrees]
  | t :: l, hf =>
    have ht := hf t (List.mem_cons_self ..)
    have h0 : LiteralSample.maxExps [] t.1 = t.1 := by cases t.1 <;> rfl
    have := foldl_maxExps_spec l (fun u hu ↦ hf u (List.mem_cons_of_mem _ hu)) ht
    simp only [LiteralSample.degrees, List.foldl_cons, h0]
    exact this.1.le

/-- **Signs in fewer variables.** A checked sign witness for a polynomial in the first `n`
coordinates of a sample gives its sign at the sample point. -/
theorem LiteralSample.checkSign_sound_le {s : LiteralSample} {I : DyadicInterval}
    (hI : s.interval? = some I) {θ : ℝ} (hθ : rootsOf s I = {θ}) (hcs : ∀ c ∈ s.coords, 0 < c.2)
    {n : ℕ} (hn : n ≤ s.coords.length) {f : KPoly} (hf : ∀ t ∈ f, t.1.length = n)
    {w : SignWitness} (h : s.checkSign f w = true) :
    w.sign = sgn (Kernel.evalPoly (samplePoint s.coords θ) f) := by
  set s' : LiteralSample := { s with coords := s.coords.take n }
  have hsub : LiteralSample.clearedSubst s.coords f = LiteralSample.clearedSubst s'.coords f := by
    have key : LiteralSample.powerTables s.coords (LiteralSample.degrees f) =
        LiteralSample.powerTables s'.coords (LiteralSample.degrees f) :=
      powerTables_take _ _ (length_degrees_le hf)
    simp only [LiteralSample.clearedSubst, key]
  have h' : s'.checkSign f w = true := by
    unfold LiteralSample.checkSign at h ⊢
    rw [← hsub]
    exact h
  have hs := LiteralSample.checkSign_sound (s := s') hI hθ
    (fun c hc ↦ hcs c (List.mem_of_mem_take hc))
    (fun t ht ↦ by simp [s', hf t ht, hn]) h'
  rw [hs]
  simp only [s', samplePoint, List.map_take]
  rw [evalPoly_take _ fun t ht ↦ (hf t ht).le]

/-- A checked sign witness of sign zero for a polynomial in the first `n` coordinates of the
sample shows that it vanishes at the sample point. -/
theorem evalPoly_eq_zero_of_check {s : LiteralSample} {I : DyadicInterval}
    (hI : s.interval? = some I) {θ : ℝ} (hθ : rootsOf s I = {θ}) (hcs : ∀ c ∈ s.coords, 0 < c.2)
    {n : ℕ} (hn : n ≤ s.coords.length) {f : KPoly} (hf : ∀ t ∈ f, t.1.length = n)
    {w : SignWitness} (h : s.checkSign f w = true) (h0 : w.sign = 0) :
    Kernel.evalPoly (samplePoint s.coords θ) f = 0 := by
  have := LiteralSample.checkSign_sound_le hI hθ hcs hn hf h
  rw [h0, sgn] at this
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [sign_neg hlt] at this
  · simp [sign_pos hgt] at this

/-! ## Coefficients in the later coordinates -/

/-- A monomial value splits into its values on the first `m` coordinates and on the rest. -/
theorem evalMono_take_drop (m : ℕ) :
    ∀ (ρ : List ℝ) (e : List ℕ), MvPoly.Kernel.evalMono ρ e =
      MvPoly.Kernel.evalMono (ρ.take m) (e.take m) * MvPoly.Kernel.evalMono (ρ.drop m) (e.drop m) := by
  induction m with
  | zero => intro ρ e; simp [MvPoly.Kernel.evalMono]
  | succ m ih =>
    intro ρ e
    cases ρ with
    | nil => simp [MvPoly.Kernel.evalMono]
    | cons x ρ =>
      cases e with
      | nil => simp [MvPoly.Kernel.evalMono]
      | cons a e =>
        simp only [List.take_succ_cons, List.drop_succ_cons, MvPoly.Kernel.evalMono]
        rw [ih ρ e, mul_assoc]

/-- The coefficient of `x^τ` in the coordinates after the first `m`: the terms whose exponent after
the first `m` coordinates is `τ`, keeping their first `m` exponents. It is `[]` when no term
has that exponent. -/
abbrev coeffAt (m : ℕ) (τ : List ℕ) (h : KPoly) : KPoly :=
  h.filterMap fun (e, c) => if e.drop m == τ then some (e.take m, c) else none

/-- A term list's value splits into the part of exponent `τ` in the coordinates after the first
`m`, as its coefficient `coeffAt m τ h` times `x^τ`, and the remaining terms. -/
theorem evalPoly_split (m : ℕ) (ρ : List ℝ) (τ : List ℕ) :
    ∀ h : KPoly, Kernel.evalPoly ρ h =
      Kernel.evalPoly (ρ.take m) (coeffAt m τ h) * MvPoly.Kernel.evalMono (ρ.drop m) τ +
        Kernel.evalPoly ρ (h.filter fun t ↦ !(t.1.drop m == τ))
  | [] => by simp [Kernel.evalPoly]
  | (e, c) :: h => by
    have ih := evalPoly_split m ρ τ h
    by_cases he : e.drop m = τ
    · simp only [coeffAt, List.filterMap_cons, he, beq_self_eq_true, ite_true, List.filter_cons,
        Bool.not_true, Bool.false_eq_true, ite_false, Kernel.evalPoly]
      rw [ih, evalMono_take_drop m ρ e, he]
      ring
    · have hb : (e.drop m == τ) = false := by simpa using he
      simp only [coeffAt, List.filterMap_cons, hb, Bool.false_eq_true, ite_false, List.filter_cons,
        Bool.not_false, ite_true, Kernel.evalPoly]
      rw [ih]
      ring

/-- Removing the terms of another exponent `τ₀` after the first `m` coordinates does not change the
coefficient of `x^τ`. -/
private theorem coeffAt_filter (m : ℕ) {τ τ₀ : List ℕ} (hne : τ ≠ τ₀) :
    ∀ h : KPoly, coeffAt m τ (h.filter fun t ↦ !(t.1.drop m == τ₀)) = coeffAt m τ h
  | [] => rfl
  | (e, c) :: h => by
    by_cases he : e.drop m = τ₀
    · have he' : e.drop m ≠ τ := he ▸ hne.symm
      rw [List.filter_cons_of_neg (by simp [he]), coeffAt_filter m hne h]
      simp [coeffAt, he']
    · have hb : (e.drop m == τ₀) = false := by simpa using he
      simp only [List.filter_cons, hb, Bool.not_false, ite_true, coeffAt, List.filterMap_cons]
      rw [← coeffAt, ← coeffAt, coeffAt_filter m hne h]

/-- A term list whose coefficients in the coordinates after the first `m` all vanish at the
first `m` coordinates of `ρ` vanishes at `ρ`. -/
theorem evalPoly_eq_zero_of_coeffAt (m : ℕ) (ρ : List ℝ) :
    ∀ (n : ℕ) (h : KPoly), h.length ≤ n →
      (∀ τ ∈ h.map (·.1.drop m), Kernel.evalPoly (ρ.take m) (coeffAt m τ h) = 0) →
      Kernel.evalPoly ρ h = 0
  | _, [], _, _ => rfl
  | 0, _ :: _, hl, _ => by simp at hl
  | n + 1, (e, c) :: h, hl, hz => by
    set τ₀ := e.drop m
    rw [evalPoly_split m ρ τ₀, hz τ₀ (by simp [τ₀]), zero_mul, zero_add]
    have hlen : ((e, c) :: h).filter (fun t ↦ !(t.1.drop m == τ₀)) =
        h.filter fun t ↦ !(t.1.drop m == τ₀) := by
      simp [τ₀]
    rw [hlen]
    refine evalPoly_eq_zero_of_coeffAt m ρ n _ ((List.length_filter_le _ _).trans
      (by simpa using hl)) fun τ hτ ↦ ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hτ
    have hne : t.1.drop m ≠ τ₀ := by
      have := (List.mem_filter.1 ht).2
      simpa using this
    have e1 := coeffAt_filter m hne ((e, c) :: h)
    rw [hlen] at e1
    rw [e1]
    exact hz _ (List.mem_map.2 ⟨t, List.mem_cons_of_mem _ (List.mem_filter.1 ht).1, rfl⟩)

/-! ## Hasse derivatives of term lists -/

/-- An exponent list as a multi-index in `n` variables: missing entries are `0` and entries past the
first `n` are ignored. -/
noncomputable def expOf (n : ℕ) (e : List ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ e.getD i 0

/-- The multi-index of an exponent list reads its entries, with `0` past its end. -/
@[simp] theorem expOf_apply (n : ℕ) (e : List ℕ) (i : Fin n) : expOf n e i = e.getD i 0 := rfl

/-- A term list is the sum of its monomials. -/
theorem kpoly_eq_sum {n : ℕ} {f : KPoly} (hf : ∀ t ∈ f, t.1.length = n) :
    kpoly n f = (f.map fun t ↦ MvPolynomial.monomial (expOf n t.1) (t.2 : ℝ)).sum := by
  apply MvPolynomial.funext
  intro z
  rw [eval_kpoly (fun t ht ↦ (hf t ht).le)]
  induction f with
  | nil => simp [Kernel.evalPoly]
  | cons t f ih =>
    obtain ⟨e, c⟩ := t
    rw [List.map_cons, List.sum_cons, map_add, Kernel.evalPoly,
      ih fun t ht ↦ hf t (List.mem_cons_of_mem _ ht),
      evalMono_ofFn z (hf _ (List.mem_cons_self ..)), MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    simp

/-- If every term of `g` has `n` exponents, so does every term of `divDerivK j u g`. -/
theorem length_divDerivK {n : ℕ} {g : KPoly} (hg : ∀ t ∈ g, t.1.length = n) (j u : ℕ) :
    ∀ t ∈ Hex.CAD.Cert.divDerivK j u g, t.1.length = n := by
  intro t ht
  simp only [Hex.CAD.Cert.divDerivK, List.mem_filterMap] at ht
  obtain ⟨⟨e, c⟩, he, ht⟩ := ht
  split at ht
  · contradiction
  · obtain rfl := Option.some.inj ht
    simpa using hg _ he

/-- The executable binomial coefficient `Hex.Nat.choose` is `Nat.choose`. -/
private theorem choose_eq : ∀ n k : ℕ, Hex.Nat.choose n k = Nat.choose n k
  | n, 0 => by rw [Hex.Nat.choose_zero_right, Nat.choose_zero_right]
  | 0, k + 1 => rfl
  | n + 1, k + 1 => by
    rw [Hex.Nat.choose, Nat.choose_succ_succ, choose_eq n k, choose_eq n (k + 1)]

/-- `divDerivK j u` is the Hasse derivative of order `u` in `x_j`. -/
theorem kpoly_divDerivK {n : ℕ} {g : KPoly} (hg : ∀ t ∈ g, t.1.length = n) (j : Fin n)
    (u : ℕ) :
    kpoly n (Hex.CAD.Cert.divDerivK j u g) =
      MvPolynomial.hasseDeriv (Finsupp.single j u) (kpoly n g) := by
  rw [kpoly_eq_sum (length_divDerivK hg j u), kpoly_eq_sum hg, map_list_sum, List.map_map]
  induction g with
  | nil => rfl
  | cons t g ih =>
    obtain ⟨e, c⟩ := t
    have he := hg _ (List.mem_cons_self ..)
    have ih := ih (fun t ht ↦ hg t (List.mem_cons_of_mem _ ht))
    by_cases hlt : e.getD j 0 < u
    · have : Hex.CAD.Cert.divDerivK j u ((e, c) :: g) = Hex.CAD.Cert.divDerivK j u g := by
        simp only [Hex.CAD.Cert.divDerivK, List.filterMap_cons, hlt, ite_true]
      rw [this, ih, List.map_cons, List.sum_cons, Function.comp_apply,
        MvPolynomial.hasseDeriv_monomial, Finsupp.prod_single_index (by simp), expOf_apply,
        Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, MvPolynomial.monomial_zero,
        zero_add]
    · have : Hex.CAD.Cert.divDerivK j u ((e, c) :: g) =
          (e.set j (e.getD j 0 - u), c * ((Hex.Nat.binom (e.getD j 0) u : ℕ) : ℤ)) ::
            Hex.CAD.Cert.divDerivK j u g := by
        simp only [Hex.CAD.Cert.divDerivK, List.filterMap_cons, hlt, ite_false]
      rw [this, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
        Function.comp_apply, MvPolynomial.hasseDeriv_monomial,
        Finsupp.prod_single_index (by simp), expOf_apply]
      have hj : (j : ℕ) < e.length := by simp only at he; omega
      have h1 : expOf n (e.set j (e.getD j 0 - u)) = expOf n e - Finsupp.single j u := by
        ext i
        simp only [expOf_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
        by_cases hij : j = i
        · subst hij
          simp [List.getD_eq_getElem?_getD, hj]
        · have : (j : ℕ) ≠ i := fun h ↦ hij (Fin.ext h)
          simp [List.getD_eq_getElem?_getD, this, Ne.symm hij]
      have h2 : (((c * ((Hex.Nat.binom (e.getD j 0) u : ℕ) : ℤ) : ℤ) : ℝ)) =
          ((Nat.choose (e.getD j 0) u : ℕ) : ℝ) * (c : ℝ) := by
        push_cast [Hex.Nat.binom_eq_choose, choose_eq]
        ring
      congr 1
      exact congr_arg₂ (fun m x ↦ MvPolynomial.monomial m x) h1 h2

/-- Hasse derivatives in disjoint variables compose to the derivative of the summed order. -/
theorem hasseDeriv_hasseDeriv {σ : Type*} {a b : σ →₀ ℕ} (h : ∀ i, a i ≠ 0 → b i = 0)
    (p : MvPolynomial σ ℝ) :
    MvPolynomial.hasseDeriv a (MvPolynomial.hasseDeriv b p) =
      MvPolynomial.hasseDeriv (a + b) p := by
  have e := LinearMap.congr_fun (MvPolynomial.hasseDeriv_comp (R := ℝ) a b) p
  rw [LinearMap.comp_apply] at e
  rw [e, LinearMap.smul_apply]
  have h1 : (a.prod fun j k ↦ (k + b j).choose k) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    show (a i + b i).choose (a i) = 1
    rw [h i (Finsupp.mem_support_iff.1 hi), add_zero, Nat.choose_self]
  rw [h1, one_smul]

/-- Appending an exponent `v` adds the single multi-index `v` at the coordinate `L.length`. -/
theorem expOf_append {n : ℕ} (L : List ℕ) (v : ℕ) (hL : L.length < n) :
    expOf n (L ++ [v]) = Finsupp.single ⟨L.length, hL⟩ v + expOf n L := by
  ext i
  simp only [expOf_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  rcases lt_trichotomy (i : ℕ) L.length with h | h | h
  · have hne : (⟨L.length, hL⟩ : Fin n) ≠ i := fun e ↦ by rw [← e] at h; simp at h
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h, h, hne.symm]
  · have he : (⟨L.length, hL⟩ : Fin n) = i := Fin.ext h.symm
    simp [List.getD_eq_getElem?_getD, he, h]
  · have hne : (⟨L.length, hL⟩ : Fin n) ≠ i := fun e ↦ by rw [← e] at h; simp at h
    have h1 : L.length + 1 ≤ i := h
    simp [List.getD_eq_getElem?_getD, hne.symm, List.getElem?_eq_none (show (L ++ [v]).length ≤ i by
      simp; omega), List.getElem?_eq_none h.le]

/-- One more exponent `v` in `lazardSteps`: the derivative becomes `divDerivK L.length v` of the
previous one, and the obligations gain the coefficients after coordinate `L.length` of
`divDerivK L.length u` of the previous derivative, for each `u < v`. -/
theorem lazardSteps_append (f : KPoly) (L : List ℕ) (v : ℕ) :
    Hex.CAD.Cert.lazardSteps f (L ++ [v]) =
      (Hex.CAD.Cert.divDerivK L.length v (Hex.CAD.Cert.lazardSteps f L).1,
        (Hex.CAD.Cert.lazardSteps f L).2 ++ (List.range v).flatMap fun u ↦
          Hex.CAD.Cert.coeffsAfter L.length
            (Hex.CAD.Cert.divDerivK L.length u (Hex.CAD.Cert.lazardSteps f L).1)) := by
  simp [Hex.CAD.Cert.lazardSteps, List.zipIdx_append]

/-- **The replayed derivatives.** The derivative `lazardSteps f L` returns is the Hasse derivative
of orders `L`, and, for each `j < L.length` and `u < L[j]`, its obligations contain the
coefficients that `coeffsAfter j` lists, in the coordinates after `x_j`, of the Hasse derivative
of orders `L[0], …, L[j-1]` in `x_0, …, x_{j-1}` and `u` in `x_j`. -/
theorem lazardSteps_spec {n : ℕ} {f : KPoly} (hf : ∀ t ∈ f, t.1.length = n) :
    ∀ (L : List ℕ) (hL : L.length ≤ n),
      (∀ t ∈ (Hex.CAD.Cert.lazardSteps f L).1, t.1.length = n) ∧
      kpoly n (Hex.CAD.Cert.lazardSteps f L).1 = MvPolynomial.hasseDeriv (expOf n L) (kpoly n f) ∧
      ∀ j (hj : j < L.length), ∀ u < L[j], ∃ r : KPoly, (∀ t ∈ r, t.1.length = n) ∧
        kpoly n r = MvPolynomial.hasseDeriv (Finsupp.single ⟨j, by omega⟩ u + expOf n (L.take j))
          (kpoly n f) ∧
        ∀ q ∈ Hex.CAD.Cert.coeffsAfter j r, q ∈ (Hex.CAD.Cert.lazardSteps f L).2 := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨hf, ?_, fun j hj ↦ by simp at hj⟩
    have : expOf n [] = 0 := by ext i; simp
    simp [Hex.CAD.Cert.lazardSteps, this, MvPolynomial.hasseDeriv_zero]
  | append_singleton L v ih =>
    intro hlen
    have hL : L.length < n := by simp at hlen; omega
    obtain ⟨ha, hk, hobl⟩ := ih (by omega)
    rw [lazardSteps_append]
    set g := (Hex.CAD.Cert.lazardSteps f L).1
    have hdisj (u : ℕ) : ∀ i, (Finsupp.single (⟨L.length, hL⟩ : Fin n) u) i ≠ 0 →
        expOf n L i = 0 := by
      intro i hi
      have hi' : (⟨L.length, hL⟩ : Fin n) = i := by
        by_contra hne
        simp [hne] at hi
      subst hi'
      simp [List.getD_eq_getElem?_getD]
    have hstep (u : ℕ) : kpoly n (Hex.CAD.Cert.divDerivK L.length u g) =
        MvPolynomial.hasseDeriv (Finsupp.single (⟨L.length, hL⟩ : Fin n) u + expOf n L)
          (kpoly n f) := by
      rw [kpoly_divDerivK ha (⟨L.length, hL⟩ : Fin n) u, hk, hasseDeriv_hasseDeriv (hdisj u)]
    refine ⟨length_divDerivK ha _ _, by rw [hstep, expOf_append L v hL], fun j hj u hu ↦ ?_⟩
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j L.length with hjL | hjL
    · rw [List.getElem_append_left hjL] at hu
      obtain ⟨r, hr, hkr, hq⟩ := hobl j hjL u hu
      refine ⟨r, hr, ?_, fun q hq' ↦ List.mem_append_left _ (hq q hq')⟩
      rw [hkr, List.take_append_of_le_length hjL.le]
    · obtain rfl : j = L.length := by omega
      rw [List.getElem_append_right (le_refl _)] at hu
      simp only [Nat.sub_self, List.getElem_singleton] at hu
      refine ⟨_, length_divDerivK ha _ _, ?_, fun q hq ↦ List.mem_append_right _
        (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, hq⟩)⟩
      rw [hstep, List.take_left' rfl]

/-! ## Vanishing on a coordinate subspace -/

/-- Setting the coordinates `i ≤ j` to zero keeps every coefficient whose exponent avoids them. -/
private theorem coeff_aeval_ite_zero {N j : ℕ} (T : MvPolynomial (Fin N) ℝ) {B : Fin N →₀ ℕ}
    (hB : ∀ i : Fin N, (i : ℕ) ≤ j → B i = 0) :
    (MvPolynomial.aeval (fun i : Fin N ↦ if (i : ℕ) ≤ j then 0 else MvPolynomial.X i) T).coeff B =
      T.coeff B := by
  classical
  induction T using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.aeval_monomial, MvPolynomial.coeff_monomial]
    by_cases hm : ∃ i ∈ m.support, (i : ℕ) ≤ j
    · obtain ⟨i, hi, hij⟩ := hm
      have hne : m ≠ B := by rintro rfl; exact Finsupp.mem_support_iff.1 hi (hB i hij)
      have h0 : (m.prod fun i k ↦ (if (i : ℕ) ≤ j then (0 : MvPolynomial (Fin N) ℝ)
          else MvPolynomial.X i) ^ k) = 0 :=
        Finset.prod_eq_zero hi (by simp [hij, Finsupp.mem_support_iff.1 hi])
      rw [h0, mul_zero]
      simp [hne.symm]
    · push Not at hm
      have : (m.prod fun i k ↦ (if (i : ℕ) ≤ j then (0 : MvPolynomial (Fin N) ℝ)
          else MvPolynomial.X i) ^ k) = m.prod fun i k ↦ MvPolynomial.X i ^ k :=
        Finset.prod_congr rfl fun i hi ↦ by simp [not_le.2 (hm i hi)]
      rw [this, MvPolynomial.algebraMap_eq, ← MvPolynomial.monomial_eq,
        MvPolynomial.coeff_monomial]
  | add p q hp hq => simp [hp, hq]

/-- **Derivatives along a coordinate subspace.** A polynomial vanishing on the affine subspace where
the coordinates `i ≤ j` take given values has every Hasse derivative in the other coordinates
vanishing there. -/
theorem eval_hasseDeriv_eq_zero {N j : ℕ} {r : MvPolynomial (Fin N) ℝ} {a : Fin N → ℝ}
    (hr : ∀ z : Fin N → ℝ, (∀ i : Fin N, (i : ℕ) ≤ j → z i = a i) → MvPolynomial.eval z r = 0)
    {B : Fin N →₀ ℕ} (hB : ∀ i : Fin N, (i : ℕ) ≤ j → B i = 0) {z : Fin N → ℝ}
    (hz : ∀ i : Fin N, (i : ℕ) ≤ j → z i = a i) :
    MvPolynomial.eval z (MvPolynomial.hasseDeriv B r) = 0 := by
  rw [← MvPolynomial.coeff_taylor, ← coeff_aeval_ite_zero _ hB]
  have hK : MvPolynomial.aeval
      (fun i : Fin N ↦ if (i : ℕ) ≤ j then (0 : MvPolynomial (Fin N) ℝ) else MvPolynomial.X i)
      (MvPolynomial.taylor z r) = 0 := by
    apply MvPolynomial.funext
    intro y
    have hev : ∀ T : MvPolynomial (Fin N) ℝ, MvPolynomial.eval y (MvPolynomial.aeval
        (fun i : Fin N ↦ if (i : ℕ) ≤ j then (0 : MvPolynomial (Fin N) ℝ) else MvPolynomial.X i)
        T) = MvPolynomial.eval (fun i : Fin N ↦ if (i : ℕ) ≤ j then 0 else y i) T := by
      intro T
      induction T using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => by_cases hi : (i : ℕ) ≤ j <;> simp [hp, hi]
    rw [map_zero, hev, MvPolynomial.eval_taylor]
    refine hr _ fun i hi ↦ ?_
    simp [hi, hz i hi]
  rw [hK]
  rfl

/-! ## Lazard evaluations of term lists -/

/-- A level member in Tau Ceti's Lazard form: a polynomial in the base coordinates over `ℝ[X]`,
the main variable `X`. -/
noncomputable def lazardPoly (k : ℕ) (f : KPoly) : MvPolynomial (Fin k) ℝ[X] :=
  MvPolynomial.optionEquivRight ℝ (Fin k) (MvPolynomial.rename finSuccEquivLast (kpoly (k + 1) f))

/-- The ordinary fibre of a level member in Lazard form. -/
theorem eval_lazardPoly {f : KPoly} (hf : ∀ u ∈ f, u.1.length = k + 1) (x : Fin k → ℝ) :
    MvPolynomial.eval (Polynomial.C ∘ x) (lazardPoly k f) = fibre f (List.ofFn x) := by
  rw [lazardPoly, MvPolynomial.eval_optionEquivRight]
  apply Polynomial.funext
  intro t
  rw [MvPolynomial.polynomial_eval_map_optionEquivLeft_rename_finSuccEquivLast,
    eval_kpoly fun u hu ↦ (hf u hu).le, ofFn_snoc,
    eval_fibre fun u hu ↦ by simp [hf u hu]]

/-- The Taylor coefficients of a level member in Lazard form over a base point, read at `t`, are
the values at the point `(x, t)` of its Hasse derivatives in the base coordinates. -/
theorem eval_coeff_taylor_lazardPoly (f : KPoly) (x : Fin k → ℝ) (w : Fin k →₀ ℕ) (t : ℝ) :
    ((MvPolynomial.taylor (Polynomial.C ∘ x) (lazardPoly k f)).coeff w).eval t =
      MvPolynomial.eval (Fin.snoc x t) (MvPolynomial.hasseDeriv (w.snoc 0) (kpoly (k + 1) f)) := by
  rw [← MvPolynomial.coeff_taylor, MvPolynomial.coeff_taylor_snoc, Polynomial.taylor_coeff_zero,
    lazardPoly]

/-! ## Soundness of replayed Lazard evaluations -/

/-- If every term of `r` has `n` exponents and `m ≤ n`, every term of `coeffAt m τ r` has exactly
`m` exponents. -/
private theorem length_of_mem_coeffAt {m : ℕ} {τ : List ℕ} {r : KPoly} {n : ℕ} (hm : m ≤ n)
    (hr : ∀ t ∈ r, t.1.length = n) : ∀ t ∈ coeffAt m τ r, t.1.length = m := by
  intro t ht
  simp only [coeffAt, List.mem_filterMap] at ht
  obtain ⟨⟨e, c⟩, he, ht⟩ := ht
  split at ht
  · obtain rfl := Option.some.inj ht
    simp [hr _ he, hm]
  · contradiction

/-- The coefficient of an exponent that occurs in `r` after coordinate `j` is one of
`coeffsAfter j r`. -/
theorem coeffAt_mem_coeffsAfter {j : ℕ} {r : KPoly} {τ : List ℕ}
    (hτ : τ ∈ r.map (·.1.drop (j + 1))) : coeffAt (j + 1) τ r ∈ Hex.CAD.Cert.coeffsAfter j r :=
  List.mem_map.2 ⟨τ, List.mem_eraseDups.2 hτ, rfl⟩

/-- What a replayed Lazard evaluation provides: `g` is the Hasse derivative of `f` of orders
`e.exps`, with at most `k` orders; for every `j` and smaller order `u`, the coefficients of the
listed lower-order derivative vanish at the sample once `x_0, …, x_j` are specialized to it; and
`g` passes `nonzeroAt` at the sample. -/
theorem lazardOf_spec {P : LiteralSample} {I : DyadicInterval} {θ : ℝ}
    (hI : P.interval? = some I) (hθ : rootsOf P I = {θ}) (hcs : ∀ c ∈ P.coords, 0 < c.2)
    (hPlen : P.coords.length = k) {f g : KPoly} {e : Hex.CAD.Cert.Fibre}
    (hf : ∀ u ∈ f, u.1.length = k + 1) (h : Hex.CAD.Cert.lazardOf P k f e = some g) :
    (∀ u ∈ g, u.1.length = k + 1) ∧
      kpoly (k + 1) g = MvPolynomial.hasseDeriv (expOf (k + 1) e.exps) (kpoly (k + 1) f) ∧
      e.exps.length ≤ k ∧
      (∀ j (hj : j < k), ∀ u < e.exps.getD j 0, ∃ r : KPoly, (∀ t ∈ r, t.1.length = k + 1) ∧
        kpoly (k + 1) r = MvPolynomial.hasseDeriv
          (Finsupp.single (⟨j, by omega⟩ : Fin (k + 1)) u + expOf (k + 1) (e.exps.take j))
          (kpoly (k + 1) f) ∧
        ∀ q ∈ Hex.CAD.Cert.coeffsAfter j r,
          Kernel.evalPoly (samplePoint P.coords θ) q = 0) ∧
      Hex.CAD.Cert.nonzeroAt P k g e = true := by
  unfold Hex.CAD.Cert.lazardOf at h
  split at h
  · rename_i hemp
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      have he : e.exps = [] := List.isEmpty_iff.1 hemp
      have h0 : expOf (k + 1) [] = 0 := by ext i; simp
      simp only [Bool.and_eq_true] at hc
      refine ⟨hf, by rw [he, h0, MvPolynomial.hasseDeriv_zero]; rfl, by simp [he],
        fun j hj u hu ↦ by simp [he] at hu, hc.2⟩
    · contradiction
  · split at h
    · contradiction
    rename_i hc
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hc
    have hlen : e.exps.length = k := hc.1
    obtain ⟨hsa, hsk, hso⟩ := lazardSteps_spec hf e.exps (by omega)
    rcases hst : Hex.CAD.Cert.lazardSteps f e.exps with ⟨g', obls⟩
    rw [hst] at h hsa hsk hso
    simp only at h hsa hsk hso
    split at h
    · rename_i hok
      obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
      obtain ⟨⟨hzl, hzs⟩, hnz⟩ := hok
      refine ⟨hsa, hsk, hlen.le, fun j hj u hu ↦ ?_, hnz⟩
      have hj' : j < e.exps.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some] at hu
      obtain ⟨r, hr, hkr, hq⟩ := hso j hj' u hu
      refine ⟨r, hr, hkr, fun q hq' ↦ ?_⟩
      obtain ⟨i, hi, hqi⟩ := List.getElem_of_mem (hq q hq')
      have hmem : (q, e.zeros[i]'(by omega)) ∈ obls.zip e.zeros := by
        rw [← hqi]
        exact List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
      have hw := hzs _ hmem
      obtain ⟨τ, -, hτ⟩ := List.mem_map.1 hq'
      refine evalPoly_eq_zero_of_check hI hθ hcs (n := j + 1) (by omega) ?_ hw.1 hw.2
      rw [← hτ]
      exact length_of_mem_coeffAt (by omega) hr
    · contradiction

/-- **Replayed Lazard evaluations.** If `lazardOf` accepts `g` for the level member `f` at a sample,
then `f` has a Lazard exponent at the sample, and at every base point where `f` has that
exponent its Lazard evaluation is the fibre of `g`. -/
theorem lazardOf_sound {P : LiteralSample} {I : DyadicInterval} {θ : ℝ}
    (hI : P.interval? = some I) (hθ : rootsOf P I = {θ}) (hcs : ∀ c ∈ P.coords, 0 < c.2)
    (hPlen : P.coords.length = k) {f g : KPoly} {e : Hex.CAD.Cert.Fibre}
    (hf : ∀ u ∈ f, u.1.length = k + 1) (h : Hex.CAD.Cert.lazardOf P k f e = some g) :
    (∀ u ∈ g, u.1.length = k + 1) ∧
      ∃ E, (lazardPoly k f).lazardExponent (Polynomial.C ∘ bx k (samplePoint P.coords θ)) = E ∧
        ∀ x : Fin k → ℝ, (lazardPoly k f).lazardExponent (Polynomial.C ∘ x) = E →
          (lazardPoly k f).lazardEval (Polynomial.C ∘ x) = fibre g (List.ofFn x) := by
  obtain ⟨hga, hkg, hlen, hobl, hnz⟩ := lazardOf_spec hI hθ hcs hPlen hf h
  set y := samplePoint P.coords θ
  have hy : y.length = k := by simp [y, samplePoint, hPlen]
  set E : Fin k →₀ ℕ := expOf k e.exps
  have hD : E.snoc 0 = expOf (k + 1) e.exps := by
    ext i
    cases i using Fin.lastCases with
    | last =>
      rw [Finsupp.snoc_last, expOf_apply, Fin.val_last, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hlen, Option.getD_none]
    | cast i => rw [Finsupp.snoc_castSucc, expOf_apply, expOf_apply, Fin.val_castSucc]
  have hT (x : Fin k → ℝ) :
      (MvPolynomial.taylor (Polynomial.C ∘ x) (lazardPoly k f)).coeff E = fibre g (List.ofFn x) := by
    apply Polynomial.funext
    intro t
    rw [eval_coeff_taylor_lazardPoly, hD, ← hkg, eval_kpoly fun u hu ↦ (hga u hu).le, ofFn_snoc,
      eval_fibre fun u hu ↦ by simp [hga u hu]]
  -- The fibre of `g` at the sample has a nonzero coefficient.
  have hne0 : fibre g (List.ofFn (bx k y)) ≠ 0 := by
    simp only [Hex.CAD.Cert.nonzeroAt, Bool.and_eq_true, bne_iff_ne] at hnz
    obtain ⟨hsign, hw0⟩ := hnz
    set q := MvPoly.Kernel.normalize (Hex.CAD.Cert.bucket k e.deg g)
    have hb : ∀ t ∈ Hex.CAD.Cert.bucket k e.deg g, t.1.length = k :=
      length_bucket fun u hu ↦ by simp [hga u hu]
    have hq : ∀ t ∈ q, t.1.length = P.coords.length := fun t ht ↦
      ((MvPoly.Kernel.normalize_canonical hb).1 t ht).trans hPlen.symm
    have hsgn := LiteralSample.checkSign_sound hI hθ hcs hq hsign
    have hql : ∀ t ∈ q, t.1.length ≤ k := fun t ht ↦ (hq t ht).trans_le hPlen.le
    intro h0
    rw [← fibre_rmember hga] at h0
    have hc := congrArg (·.coeff e.deg) h0
    simp only [coeff_map, coeff_zero, coeff_rmember, ← kpoly_bucket hga] at hc
    rw [← kpoly_normalize hb, show MvPoly.Kernel.normalize (Hex.CAD.Cert.bucket k e.deg g) = q
      from rfl, eval_kpoly hql, ofFn_bx hy.ge, List.take_of_length_le hy.le] at hc
    apply hw0
    rw [hsgn]
    change (SignType.sign (Kernel.evalPoly y q) : ℤ) = 0
    rw [hc]
    simp
  -- Every Taylor coefficient below `E` vanishes at the sample.
  have hzero (w : Fin k →₀ ℕ) (hw : toLex w < toLex E) :
      (MvPolynomial.taylor (Polynomial.C ∘ bx k y) (lazardPoly k f)).coeff w = 0 := by
    obtain ⟨j, hlt, hj⟩ := Finsupp.Lex.lt_iff.1 hw
    simp only [ofLex_toLex] at hlt hj
    apply Polynomial.funext
    intro t
    rw [eval_coeff_taylor_lazardPoly, Polynomial.eval_zero]
    have hjE : w j < e.exps.getD j 0 := hj
    obtain ⟨r, hr, hkr, hq⟩ := hobl j j.isLt (w j) hjE
    set B : Fin (k + 1) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun i ↦ if (j : ℕ) < i then (w.snoc 0) i else 0
    have hBapp (i : Fin (k + 1)) : B i = if (j : ℕ) < i then (w.snoc 0) i else 0 := rfl
    have htake (i : ℕ) : (e.exps.take j).getD i 0 = if i < j then e.exps.getD i 0 else 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
      split <;> simp
    have hW : w.snoc 0 = B + (Finsupp.single (⟨j, by omega⟩ : Fin (k + 1)) (w j) +
        expOf (k + 1) (e.exps.take j)) := by
      ext i
      simp only [Finsupp.coe_add, Pi.add_apply, hBapp, expOf_apply, htake, Finsupp.single_apply,
        Fin.ext_iff]
      cases i using Fin.lastCases with
      | last =>
        have : (j : ℕ) < k := j.isLt
        simp [this, (Nat.ne_of_lt this).symm, not_lt.2 this.le]
      | cast i =>
        rw [Finsupp.snoc_castSucc, Fin.val_castSucc]
        rcases lt_trichotomy (i : ℕ) j with h1 | h1 | h1
        · have := hlt i h1
          simp only [E, expOf_apply, List.getD_eq_getElem?_getD] at this
          simp [h1, not_lt.2 h1.le, Nat.ne_of_lt h1, this]
        · have : i = j := Fin.ext h1
          subst this
          simp
        · simp [h1, (Nat.ne_of_lt h1).symm, not_lt.2 h1.le]
    rw [hW, ← hasseDeriv_hasseDeriv, ← hkr]
    · refine eval_hasseDeriv_eq_zero (j := j) (a := fun i ↦ y.getD i 0) (fun z hz ↦ ?_)
        (fun i hi ↦ by rw [hBapp, ite_eq_right_iff.2 fun h ↦ absurd h (not_lt.2 hi)]) (fun i hi ↦ ?_)
      · rw [eval_kpoly fun u hu ↦ (hr u hu).le]
        refine evalPoly_eq_zero_of_coeffAt (j + 1) _ r.length r le_rfl fun τ hτ ↦ ?_
        have hle := length_of_mem_coeffAt (m := j + 1) (n := k + 1) (τ := τ) (by omega) hr
        have hzy : (List.ofFn z).take (j + 1) = y.take (j + 1) := by
          apply List.ext_getElem (by simp only [List.length_take, List.length_ofFn, hy]; omega)
          intro i h1 h2
          simp only [List.length_take, List.length_ofFn] at h1
          simp only [List.getElem_take, List.getElem_ofFn]
          rw [hz ⟨i, by omega⟩ (by simp; omega)]
          simp [List.getD_eq_getElem?_getD, show i < y.length by omega]
        rw [hzy, evalPoly_take _ fun u hu ↦ (hle u hu).le]
        exact hq _ (coeffAt_mem_coeffsAfter hτ)
      · have hik : (i : ℕ) < k := by omega
        simp [Fin.snoc, hik, bx]
    · intro i hi
      rw [hBapp] at hi
      split at hi
      · rename_i hji
        simp only [Finsupp.coe_add, Pi.add_apply, expOf_apply, htake, Finsupp.single_apply,
          Fin.ext_iff]
        simp [(Nat.ne_of_lt hji).symm, not_lt.2 hji.le]
      · exact absurd rfl hi
  have hp : lazardPoly k f ≠ 0 := fun h0 ↦ hne0 (by rw [← hT, h0, map_zero]; rfl)
  refine ⟨hga, E, (MvPolynomial.lazardExponent_eq_iff hp).2 ⟨by rw [hT]; exact hne0, hzero⟩,
    fun x hx ↦ ?_⟩
  rw [← MvPolynomial.coeff_taylor_lazardExponent, hx, hT]

end HexCADTheory
