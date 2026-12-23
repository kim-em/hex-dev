/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Model
public import HexCoverings.Refute

/-!
# Conflicts of a refutation certificate

The formula-level pieces of the refutation checker (`Hex.Coverings.Cert`):

* `evalPoly_append_of_levelLE`: a polynomial of level at most `v` is evaluated on the first `v`
  coordinates of a point;
* `checkSign_sound'`: a sign witness at a sample with fewer coordinates than the polynomial's
  arity gives the sign at the sample point;
* `Prod.check_sound`: a checked product identity `c · q = d · ∏ fᵢ^{eᵢ}` holds at every real
  point, with factors drawn from the subfamilies of the path;
* `kleene_sound`: Kleene evaluation from correct partial signs is correct;
* `checkConflict_sound`: a checked conflict falsifies the formula on every set on which every
  factor drawn from the path's subfamilies has its sign at the sample point;
* `projection_eq`, `mem_projection`, `arity_of_mem_projection` and `exists_prod_of_check`: the
  stored projection contains every nonzero member of the Collins projection of the family's
  views, and each carries a checked product.
-/

@[expose] public section

open Hex Hex.Coverings Hex.RealFormula HexRealRootsTheory Polynomial

namespace HexCoveringsTheory

/-! ## Arity of kernel arithmetic -/

section Arity

variable (P : List Nat → Prop)

/-- Every exponent of a term list satisfies `P`. -/
abbrev Exps (p : KPoly) : Prop := ∀ t ∈ p, P t.1

variable {P}

private theorem exps_insert {t : MvPoly.Kernel.Term Int} {p : KPoly} (ht : P t.1) (hp : Exps P p) :
    Exps P (MvPoly.Kernel.insert t p) := by
  intro u hu
  rcases MvPoly.Kernel.exp_mem_insert hu with he | ⟨w, hw, he⟩
  · rw [he]; exact ht
  · rw [he]; exact hp w hw

private theorem exps_insertSum {p q : KPoly} (hp : Exps P p) (hq : Exps P q) :
    Exps P (MvPoly.Kernel.insertSum p q) := by
  induction p with
  | nil => exact hq
  | cons t ts ih =>
    exact exps_insert (hp t (List.mem_cons_self ..))
      (ih fun u hu ↦ hp u (List.mem_cons_of_mem _ hu))

private theorem exps_merge (fuel : Nat) {p q : KPoly} (hp : Exps P p) (hq : Exps P q) :
    Exps P (MvPoly.Kernel.merge fuel p q) := by
  induction fuel generalizing p q with
  | zero =>
    cases p <;> cases q
    · exact hq
    · exact hq
    · exact hp
    · exact exps_insertSum hp hq
  | succ fuel ih =>
    cases p with
    | nil => exact hq
    | cons t ts =>
      cases q with
      | nil => exact hp
      | cons u us =>
        have hts : Exps P ts := fun v hv ↦ hp v (List.mem_cons_of_mem _ hv)
        have hus : Exps P us := fun v hv ↦ hq v (List.mem_cons_of_mem _ hv)
        simp only [MvPoly.Kernel.merge]
        split
        · exact List.forall_mem_cons.2 ⟨hp t (List.mem_cons_self ..), ih hts hq⟩
        · exact List.forall_mem_cons.2 ⟨hq u (List.mem_cons_self ..), ih hp hus⟩
        · split
          · exact ih hts hus
          · exact List.forall_mem_cons.2 ⟨hp t (List.mem_cons_self ..), ih hts hus⟩

private theorem exps_add {p q : KPoly} (hp : Exps P p) (hq : Exps P q) :
    Exps P (MvPoly.Kernel.add p q) :=
  exps_merge _ hp hq

private theorem exps_sumRows {ps : List KPoly} (h : ∀ p ∈ ps, Exps P p) :
    Exps P (MvPoly.Kernel.sumRows ps) := by
  induction ps with
  | nil => simp [MvPoly.Kernel.sumRows]
  | cons p ps ih =>
    exact exps_add (h p (List.mem_cons_self ..)) (ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq))

private theorem exps_mergeRound : ∀ {ps : List KPoly}, (∀ p ∈ ps, Exps P p) →
    ∀ p ∈ MvPoly.Kernel.mergeRound ps, Exps P p
  | [], _ => by simp [MvPoly.Kernel.mergeRound]
  | [p], h => by simpa [MvPoly.Kernel.mergeRound] using h
  | p :: q :: ps, h => by
    simp only [MvPoly.Kernel.mergeRound, List.mem_cons]
    rintro r (rfl | hr)
    · exact exps_add (h p (by simp)) (h q (by simp))
    · exact exps_mergeRound (fun s hs ↦ h s (by simp [hs])) r hr

private theorem exps_mergeRows (fuel : Nat) {ps : List KPoly} (h : ∀ p ∈ ps, Exps P p) :
    Exps P (MvPoly.Kernel.mergeRows fuel ps) := by
  induction fuel generalizing ps with
  | zero =>
    match ps, h with
    | [], _ => simp [MvPoly.Kernel.mergeRows]
    | [p], h => simpa [MvPoly.Kernel.mergeRows] using h
    | _ :: _ :: _, h => exact exps_sumRows h
  | succ fuel ih =>
    match ps, h with
    | [], _ => simp [MvPoly.Kernel.mergeRows]
    | [p], h => simpa [MvPoly.Kernel.mergeRows] using h
    | _ :: _ :: _, h => exact ih (exps_mergeRound h)

private theorem exps_mapCoeffs (f : Int → Int) {p : KPoly} (hp : Exps P p) :
    Exps P (MvPoly.Kernel.mapCoeffs f p) := by
  intro u hu
  obtain ⟨w, hw, he⟩ := MvPoly.Kernel.exp_mem_mapCoeffs f hu
  rw [he]; exact hp w hw

end Arity

/-- All exponent lists have length `n`. -/
abbrev Arity (n : Nat) (p : KPoly) : Prop := Exps (fun e ↦ e.length = n) p

private theorem arity_mul {n : Nat} {p q : KPoly} (hp : Arity n p) (hq : Arity n q) :
    Arity n (MvPoly.Kernel.mul p q) := by
  apply exps_mergeRows
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  clear hr
  induction q with
  | nil => simp
  | cons u us ih =>
    rw [MvPoly.Kernel.mulTerm_cons]
    exact exps_insert (MvPoly.Kernel.length_addExp (hp t ht) (hq u (List.mem_cons_self ..)))
      (ih fun w hw ↦ hq w (List.mem_cons_of_mem _ hw))

private theorem arity_smul {n : Nat} (a : Int) {p : KPoly} (hp : Arity n p) :
    Arity n (MvPoly.Kernel.smul a p) :=
  exps_mapCoeffs _ hp

private theorem arity_one (n : Nat) : Arity n (MvPoly.Kernel.one n) :=
  (MvPoly.Kernel.one_canonical n).1

/-! ## Evaluation of kernel arithmetic -/

private theorem poly_eval_mul {n : Nat} (p q : Poly n) (x : Fin n → ℝ) :
    Poly.eval (p * q) x = Poly.eval p x * Poly.eval q x := by
  simp only [Poly.eval, ← HexMvPolyTheory.eval₂_toMvPolynomial, HexMvPolyTheory.toMvPolynomial_mul,
    MvPolynomial.eval₂_mul]

private theorem poly_eval_C {n : Nat} (a : Int) (x : Fin n → ℝ) :
    Poly.eval (MvPoly.C a : Poly n) x = a := by
  simp only [Poly.eval, ← HexMvPolyTheory.eval₂_toMvPolynomial, HexMvPolyTheory.toMvPolynomial_C,
    MvPolynomial.eval₂_C]
  rfl

private theorem poly_eval_one {n : Nat} (x : Fin n → ℝ) : Poly.eval (1 : Poly n) x = 1 := by
  simp only [Poly.eval, ← HexMvPolyTheory.eval₂_toMvPolynomial,
    HexMvPolyTheory.toMvPolynomial_one, MvPolynomial.eval₂_one]

private theorem evalPoly_mul {n : Nat} {ρ : List ℝ} (hρ : ρ.length = n) {p q : KPoly}
    (hp : Arity n p) (hq : Arity n q) :
    Kernel.evalPoly ρ (MvPoly.Kernel.mul p q) = Kernel.evalPoly ρ p * Kernel.evalPoly ρ q := by
  rw [Kernel.evalPoly_denote _ ρ hρ (arity_mul hp hq), Kernel.evalPoly_denote _ ρ hρ hp,
    Kernel.evalPoly_denote _ ρ hρ hq, MvPoly.Kernel.denote_mul _ _ hp hq, poly_eval_mul]

private theorem evalPoly_smul {n : Nat} {ρ : List ℝ} (hρ : ρ.length = n) (a : Int) {p : KPoly}
    (hp : Arity n p) :
    Kernel.evalPoly ρ (MvPoly.Kernel.smul a p) = a * Kernel.evalPoly ρ p := by
  rw [Kernel.evalPoly_denote _ ρ hρ (arity_smul a hp), Kernel.evalPoly_denote _ ρ hρ hp,
    MvPoly.Kernel.denote_smul, poly_eval_mul, poly_eval_C]

private theorem evalPoly_one {n : Nat} {ρ : List ℝ} (hρ : ρ.length = n) :
    Kernel.evalPoly ρ (MvPoly.Kernel.one n) = 1 := by
  rw [Kernel.evalPoly_denote _ ρ hρ (arity_one n), MvPoly.Kernel.denote_one, poly_eval_one]

/-! ## Prefix evaluation, padding and powers -/

private theorem evalMono_eq_one {z : List ℝ} {e : List Nat} (h : ∀ x ∈ e, x = 0) :
    MvPoly.Kernel.evalMono z e = 1 := by
  induction z generalizing e with
  | nil => cases e <;> rfl
  | cons a z ih =>
    cases e with
    | nil => rfl
    | cons x e =>
      rw [MvPoly.Kernel.evalMono, h x (List.mem_cons_self ..),
        ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy), kernel_pow_eq, pow_zero, one_mul]

/-- A monomial whose exponents beyond `y.length` vanish has the same value on `y ++ z` as on
`y`. -/
private theorem evalMono_append_point {y z : List ℝ} {e : List Nat}
    (h : ∀ x ∈ e.drop y.length, x = 0) :
    MvPoly.Kernel.evalMono (y ++ z) e = MvPoly.Kernel.evalMono y e := by
  induction y generalizing e with
  | nil =>
    rw [List.nil_append, evalMono_eq_one (by simpa using h)]
    cases e <;> rfl
  | cons a y ih =>
    cases e with
    | nil => rfl
    | cons x e =>
      simp only [List.cons_append, MvPoly.Kernel.evalMono]
      rw [ih (by simpa using h)]

/-- Appending zero exponents to a monomial does not change its value. -/
private theorem evalMono_append_exp {ρ : List ℝ} {e z : List Nat} (h : ∀ x ∈ z, x = 0) :
    MvPoly.Kernel.evalMono ρ (e ++ z) = MvPoly.Kernel.evalMono ρ e := by
  induction e generalizing ρ with
  | nil => rw [List.nil_append, evalMono_eq_one h]; cases ρ <;> rfl
  | cons x e ih =>
    cases ρ with
    | nil => rfl
    | cons a ρ => simp only [List.cons_append, MvPoly.Kernel.evalMono, ih]

/-- A polynomial of level at most `y.length` only reads the coordinates `y`. -/
theorem evalPoly_append_of_levelLE {y z : List ℝ} {f : KPoly}
    (h : Cert.levelLE y.length f = true) :
    Kernel.evalPoly (y ++ z) f = Kernel.evalPoly y f := by
  simp only [Cert.levelLE, List.all_eq_true, beq_iff_eq] at h
  induction f with
  | nil => rfl
  | cons t ts ih =>
    simp only [Kernel.evalPoly]
    rw [evalMono_append_point (h t (List.mem_cons_self ..)),
      ih fun u hu ↦ h u (List.mem_cons_of_mem _ hu)]

/-- If every exponent of `f` beyond position `v` is zero, the value of `f` at a point with at least
`v` coordinates is its value at the first `v` coordinates. -/
private theorem evalPoly_take_of_levelLE {ρ : List ℝ} {v : Nat} (hv : v ≤ ρ.length) {f : KPoly}
    (h : Cert.levelLE v f = true) :
    Kernel.evalPoly ρ f = Kernel.evalPoly (ρ.take v) f := by
  conv_lhs => rw [← List.take_append_drop v ρ]
  exact evalPoly_append_of_levelLE (by rwa [List.length_take, min_eq_left hv])

private theorem arity_pad {v : Nat} {f : KPoly} (hf : ∀ t ∈ f, t.1.length ≤ v) :
    Arity v (Cert.pad v f) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  simp only [List.length_append, List.length_replicate]
  have := hf u hu
  omega

/-- Padding each exponent list with zeros to at least `v` entries (`Cert.pad`) does not change the
value of the polynomial at any point. -/
theorem evalPoly_pad (ρ : List ℝ) (v : Nat) (f : KPoly) :
    Kernel.evalPoly ρ (Cert.pad v f) = Kernel.evalPoly ρ f := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    simp only [Cert.pad, List.map_cons, Kernel.evalPoly] at ih ⊢
    rw [evalMono_append_exp (fun x hx ↦ (List.eq_of_mem_replicate hx)), ih]

/-- Invariant of the repeated squaring in `Cert.powK`: for `f` of arity `v` and
`e < 2 ^ (fuel + 1)`, the result has arity `v` and its value at every point `ρ` of length `v` is
`f(ρ) ^ e`. -/
private theorem powK_go_spec {v : Nat} {ρ : List ℝ} (hρ : ρ.length = v) {f : KPoly}
    (hf : Arity v f) :
    ∀ fuel e, e < 2 ^ (fuel + 1) → Arity v (Cert.powK.go v f fuel e) ∧
      Kernel.evalPoly ρ (Cert.powK.go v f fuel e) = Kernel.evalPoly ρ f ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    simp only [Cert.powK.go]
    split
    · rename_i h0
      rw [beq_iff_eq] at h0
      subst h0
      exact ⟨arity_one v, by rw [evalPoly_one hρ, pow_zero]⟩
    · rename_i h0
      rw [beq_iff_eq] at h0
      have : e = 1 := by omega
      subst this
      exact ⟨hf, (pow_one _).symm⟩
  | succ fuel ih =>
    intro e he
    simp only [Cert.powK.go]
    split
    · rename_i h0
      rw [beq_iff_eq] at h0
      subst h0
      exact ⟨arity_one v, by rw [evalPoly_one hρ, pow_zero]⟩
    · obtain ⟨h1, h2⟩ := ih (e / 2) (by rw [pow_succ] at he; omega)
      have hsq := arity_mul h1 h1
      have hsqv : Kernel.evalPoly ρ (MvPoly.Kernel.mul (Cert.powK.go v f fuel (e / 2))
          (Cert.powK.go v f fuel (e / 2))) = Kernel.evalPoly ρ f ^ (2 * (e / 2)) := by
        rw [evalPoly_mul hρ h1 h1, h2, ← pow_add, two_mul]
      split
      · rename_i hodd
        rw [beq_iff_eq] at hodd
        refine ⟨arity_mul hsq hf, ?_⟩
        rw [evalPoly_mul hρ hsq hf, hsqv, ← pow_succ]
        congr 1
        omega
      · rename_i heven
        rw [beq_iff_eq] at heven
        refine ⟨hsq, ?_⟩
        rw [hsqv]
        congr 1
        omega

/-- For `f` of arity `v`, `Cert.powK v f e` has arity `v` and its value at every point `ρ` of length
`v` is `f(ρ) ^ e`. -/
private theorem powK_spec {v : Nat} {ρ : List ℝ} (hρ : ρ.length = v) {f : KPoly} (hf : Arity v f)
    (e : Nat) : Arity v (Cert.powK v f e) ∧
      Kernel.evalPoly ρ (Cert.powK v f e) = Kernel.evalPoly ρ f ^ e :=
  powK_go_spec hρ hf _ e (by rw [pow_succ]; have := Nat.lt_log2_self (n := e); omega)

/-! ## Product identities -/

/-- A factor `(f, e)` is member `k` of the subfamily of the level-`j` cell of the path. -/
def IsFactor (path : Cert.Path) (x : KPoly × Nat) : Prop :=
  ∃ j l k, 1 ≤ j ∧ path[j - 1]? = some l ∧ k ∈ l.members ∧ l.family[k]? = some x.1

/-- Multiplying factors of arity `v` into an accumulator of arity `v` gives a polynomial of arity
`v` whose value at every point of length `v` is the value of the accumulator times the product of
the values of the factors. -/
private theorem evalPoly_foldl_mul {v : Nat} {ρ : List ℝ} (hρ : ρ.length = v) :
    ∀ (fs : List KPoly) (acc : KPoly), (∀ f ∈ fs, Arity v f) → Arity v acc →
      Arity v (fs.foldl MvPoly.Kernel.mul acc) ∧
      Kernel.evalPoly ρ (fs.foldl MvPoly.Kernel.mul acc) =
        Kernel.evalPoly ρ acc * (fs.map (Kernel.evalPoly ρ)).prod
  | [], acc, _, hacc => ⟨hacc, by simp⟩
  | f :: fs, acc, hfs, hacc => by
    have hf := hfs f (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := evalPoly_foldl_mul hρ fs (MvPoly.Kernel.mul acc f)
      (fun g hg ↦ hfs g (List.mem_cons_of_mem _ hg)) (arity_mul hacc hf)
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, evalPoly_mul hρ hacc hf, List.map_cons, List.prod_cons, mul_assoc]

/-- **Product identities.** A checked `c · q = d · ∏ fᵢ^{eᵢ}` holds at every real point, with
factors drawn from the subfamilies of the path. -/
theorem Prod.check_sound {path : Cert.Path} {v : Nat} {q : KPoly} {pr : Cert.Prod}
    (h : pr.check path v q = true) (hpath : ∀ l ∈ path, ∀ f ∈ l.family, ∀ t ∈ f, t.1.length ≤ v)
    (hq : Arity v q) :
    pr.c ≠ 0 ∧ pr.d ≠ 0 ∧ ∃ fs : List (KPoly × Nat), (∀ x ∈ fs, IsFactor path x) ∧
      ∀ ρ : List ℝ, ρ.length = v → (pr.c : ℝ) * Kernel.evalPoly ρ q =
        pr.d * (fs.map fun x ↦ Kernel.evalPoly ρ x.1 ^ x.2).prod := by
  simp only [Cert.Prod.check, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hc, hd⟩, h⟩ := h
  refine ⟨hc, hd, ?_⟩
  split at h
  · rename_i fs hfs
    generalize pr.factors = fac at hfs
    have key : ∃ gs : List (KPoly × Nat), (∀ x ∈ gs, IsFactor path x ∧
        ∀ t ∈ x.1, t.1.length ≤ v) ∧ fs = gs.map fun x ↦ Cert.powK v (Cert.pad v x.1) x.2 := by
      clear h
      induction fac generalizing fs with
      | nil =>
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hfs
        exact ⟨[], by simp, hfs.symm⟩
      | cons a fac ih =>
        obtain ⟨j, k, e⟩ := a
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at hfs
        obtain ⟨g, hg, gs, hgs, rfl⟩ := hfs
        obtain ⟨gs', hgs', rfl⟩ := ih gs hgs
        split at hg
        · simp at hg
        · rename_i hj
          rw [beq_iff_eq] at hj
          simp only [Option.bind_eq_some_iff] at hg
          obtain ⟨l, hl, hg⟩ := hg
          split at hg
          · simp at hg
          · rename_i hk
            simp only [Bool.not_eq_true', Bool.not_eq_false, List.contains_iff_mem] at hk
            obtain ⟨f, hf, hg⟩ := Option.bind_eq_some_iff.1 hg
            simp only [Option.some.injEq] at hg
            subst hg
            refine ⟨(f, e) :: gs', ?_, rfl⟩
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · refine ⟨⟨j, l, k, by omega, hl, hk, hf⟩, ?_⟩
              exact hpath l (List.mem_of_getElem? hl) f (List.mem_of_getElem? hf)
            · exact hgs' x hx
    obtain ⟨gs, hgs, rfl⟩ := key
    refine ⟨gs, fun x hx ↦ (hgs x hx).1, fun ρ hρ ↦ ?_⟩
    have harity : ∀ x ∈ gs, Arity v (Cert.pad v x.1) := fun x hx ↦ arity_pad (hgs x hx).2
    have hpow : ∀ f ∈ gs.map (fun x ↦ Cert.powK v (Cert.pad v x.1) x.2), Arity v f := by
      intro f hf
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf
      exact (powK_spec hρ (harity x hx) x.2).1
    rw [← MvPoly.Kernel.beq_eq_impl, MvPoly.Kernel.beq_eq_true_iff] at h
    have hv := congrArg (Kernel.evalPoly ρ) h
    obtain ⟨h1, h2⟩ := evalPoly_foldl_mul hρ _ _ hpow (arity_one v)
    rw [evalPoly_smul hρ _ hq, evalPoly_smul hρ _ h1, h2, evalPoly_one hρ, one_mul,
      List.map_map] at hv
    rw [hv]
    congr 2
    refine List.map_congr_left fun x hx ↦ ?_
    simp only [Function.comp_apply]
    rw [(powK_spec hρ (harity x hx) x.2).2, evalPoly_pad]
  · simp at h

/-! ## Signs at samples with fewer coordinates -/

/-- For a sample with positive denominators and at most `n` coordinates, and a polynomial of arity
`n` whose exponents beyond the sample's coordinates vanish, the cleared substitution evaluates at
`θ` to the clearing denominator times the value of the polynomial at the sample point. -/
private theorem eval_clearedSubst' (θ : ℝ) {cs : List (ZPoly × Nat)} (hcs : ∀ c ∈ cs, 0 < c.2)
    {n : Nat} (hn : cs.length ≤ n) {f : KPoly} (hf : ∀ t ∈ f, t.1.length = n)
    (hlev : Cert.levelLE cs.length f = true) :
    (toPolyℝ (LiteralSample.clearedSubst cs f)).eval θ =
      clearing cs (LiteralSample.degrees f) * Kernel.evalPoly (samplePoint cs θ) f := by
  simp only [Cert.levelLE, List.all_eq_true, beq_iff_eq] at hlev
  have hdeg := le_degrees hf
  suffices ∀ (l : KPoly), (∀ t ∈ l, t ∈ f) → ∀ acc : ZPoly,
      (toPolyℝ (l.foldl (fun acc t ↦ acc + LiteralSample.constZ t.2 *
        LiteralSample.termValue (LiteralSample.powerTables cs (LiteralSample.degrees f)) t.1)
        acc)).eval θ =
      (toPolyℝ acc).eval θ + clearing cs (LiteralSample.degrees f) *
        Kernel.evalPoly (samplePoint cs θ) l by
    simpa [LiteralSample.clearedSubst] using this f (fun _ h ↦ h) 0
  intro l hl
  induction l with
  | nil => simp [Kernel.evalPoly]
  | cons t l ih =>
    intro acc
    have ht := hl t (List.mem_cons_self ..)
    rw [List.foldl_cons, ih (fun u hu ↦ hl u (List.mem_cons_of_mem _ hu)), toPolyℝ_add,
      toPolyℝ_mul, eval_add, eval_mul, toPolyℝ_constZ, eval_C,
      eval_termValue θ hcs (hdeg t ht) (by rw [hf t ht]; exact hn) (hlev t ht)]
    obtain ⟨m, c⟩ := t
    simp only [Kernel.evalPoly]
    ring

/-- A checked sign witness gives the sign at the sample point of a polynomial whose exponents
beyond the sample's coordinates vanish. -/
theorem checkSign_sound' {s : LiteralSample} {I : DyadicInterval}
    (hI : s.interval? = some I) {θ : ℝ} (hθ : rootsOf s I = {θ}) (hcs : ∀ c ∈ s.coords, 0 < c.2)
    {n : Nat} (hn : s.coords.length ≤ n) {f : KPoly} (hf : ∀ t ∈ f, t.1.length = n)
    (hlev : Cert.levelLE s.coords.length f = true) {w : SignWitness}
    (h : s.checkSign f w = true) :
    w.sign = sgn (Kernel.evalPoly (samplePoint s.coords θ) f) := by
  simp only [LiteralSample.checkSign, Bool.and_eq_true, decide_eq_true_eq,
    DensePoly.beqCoeffs_iff_eq] at h
  obtain ⟨⟨hc, heq⟩, hrest⟩ := h
  have hroot : (toPolyℝ s.m).eval θ = 0 := by
    have hmem : θ ∈ rootsOf s I := by rw [hθ]; exact Finset.mem_singleton_self θ
    exact (Polynomial.mem_roots'.1 (Tarski.mem_rootsIn _ _ _ _ |>.1 hmem).1).2
  have hval := congrArg (fun p ↦ (toPolyℝ p).eval θ) heq
  simp only [toPolyℝ_scale, toPolyℝ_add, toPolyℝ_mul, eval_mul, eval_add, eval_C, hroot,
    zero_mul, zero_add, eval_clearedSubst' θ hcs hn hf hlev] at hval
  set v := Kernel.evalPoly (samplePoint s.coords θ) f
  have hpos : (0 : ℝ) < (w.scale : ℝ) * clearing s.coords (LiteralSample.degrees f) :=
    mul_pos (by exact_mod_cast hc) (clearing_pos hcs _)
  have hsgn : sgn ((toPolyℝ w.remainder).eval θ) = sgn v := by
    rw [← hval, ← mul_assoc, sgn, sgn, sign_mul, sign_pos hpos, one_mul]
  rw [← hsgn]
  exact LiteralSample.remainderOK_sound hI hθ hrest

/-! ## Kleene evaluation -/

/-- A supplied optional sign is correct for an atom at `ρ`. -/
def SignOK {n : Nat} (ρ : Fin n → ℝ) (o : Option Int) (f : KPoly) : Prop :=
  ∀ s, o = some s → s = sgn (Kernel.evalPoly (List.ofFn ρ) f)

/-- Kleene evaluation of `φ` from optional signs that are correct at `ρ` for the atoms of `φ`, in
order, consumes exactly those signs, and any truth value it returns is the truth value of `φ` at
`ρ`. A missing sign can only make the result unknown, never wrong. -/
theorem kleene_spec {n : Nat} (ρ : Fin n → ℝ) (φ : Kernel.Body) (os rest : List (Option Int))
    (hos : List.Forall₂ (SignOK ρ) os (Kernel.atomPolys φ)) :
    (Cert.kleene φ (os ++ rest)).2 = rest ∧
      ∀ b, (Cert.kleene φ (os ++ rest)).1 = some b → (φ.toProp ρ ↔ b = true) := by
  induction φ generalizing os rest with
  | atom p c =>
    simp only [Kernel.atomPolys_atom] at hos
    obtain ⟨o, rfl⟩ : ∃ o, os = [o] := by
      cases hos with
      | cons h t => cases t; exact ⟨_, rfl⟩
    have ho : SignOK ρ o p := by cases hos; assumption
    refine ⟨rfl, fun b hb ↦ ?_⟩
    simp only [List.cons_append, List.nil_append, Cert.kleene, Option.map_eq_some_iff] at hb
    obtain ⟨s, hs, rfl⟩ := hb
    rw [ho s hs, Cmp.holds_sgn]
    rfl
  | tt => rw [Kernel.atomPolys_tt] at hos; cases hos; exact ⟨rfl, by simp [Cert.kleene, Kernel.Body.toProp]⟩
  | ff => rw [Kernel.atomPolys_ff] at hos; cases hos; exact ⟨rfl, by simp [Cert.kleene, Kernel.Body.toProp]⟩
  | not p ih =>
    rw [Kernel.atomPolys_not] at hos
    obtain ⟨h1, h2⟩ := ih os rest hos
    refine ⟨h1, fun b hb ↦ ?_⟩
    simp only [Cert.kleene, Option.map_eq_some_iff] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    simp only [Kernel.Body.toProp, h2 a ha]
    cases a <;> simp
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    simp only [Kernel.atomPolys_and, Kernel.atomPolys_or, Kernel.atomPolys_iff] at hos
    have hp := List.forall₂_take_append _ _ _ hos
    have hq := List.forall₂_drop_append _ _ _ hos
    have hsplit : os ++ rest = os.take (Kernel.atomPolys p).length ++
        (os.drop (Kernel.atomPolys p).length ++ rest) := by
      rw [← List.append_assoc, List.take_append_drop]
    obtain ⟨hp1, hp2⟩ := ihp _ (os.drop (Kernel.atomPolys p).length ++ rest) hp
    obtain ⟨hq1, hq2⟩ := ihq _ rest hq
    rw [hsplit]
    simp only [Cert.kleene, hp1, hq1]
    refine ⟨trivial, fun b hb ↦ ?_⟩
    generalize (Cert.kleene p _).1 = A at hp2 hb
    generalize (Cert.kleene q _).1 = B at hq2 hb
    simp only [Kernel.Body.toProp]
    rcases A with _ | _ | _ <;> rcases B with _ | _ | _ <;>
      simp only [Option.some.injEq, reduceCtorEq] at hb <;> subst hb <;>
      simp_all

/-! ## Conflicts -/

/-- If every factor `fᵢ` has the same sign at each point of `T` as at `ρ₀`, then so does the product
`∏ fᵢ ^ eᵢ`. -/
theorem sgn_prod_eq {n : Nat} {T : Set (Fin n → ℝ)} {ρ₀ : Fin n → ℝ} {fs : List (KPoly × Nat)}
    (h : ∀ x ∈ fs, ∀ ρ ∈ T, sgn (Kernel.evalPoly (List.ofFn ρ) x.1) =
      sgn (Kernel.evalPoly (List.ofFn ρ₀) x.1)) {ρ : Fin n → ℝ} (hρ : ρ ∈ T) :
    sgn (fs.map fun x ↦ Kernel.evalPoly (List.ofFn ρ) x.1 ^ x.2).prod =
      sgn (fs.map fun x ↦ Kernel.evalPoly (List.ofFn ρ₀) x.1 ^ x.2).prod := by
  induction fs with
  | nil => rfl
  | cons x fs ih =>
    simp only [List.map_cons, List.prod_cons, sgn, sign_mul, sign_pow, SignType.coe_mul,
      SignType.coe_pow] at ih ⊢
    have hx := h x (List.mem_cons_self ..) ρ hρ
    simp only [sgn] at hx
    rw [hx, ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]

/-- **Conflicts.** A checked conflict falsifies the formula on every set containing the sample
point `ρ₀` on which the subfamilies of the path have the signs they have at `ρ₀`. -/
theorem checkConflict_sound {n : Nat} {φ : Kernel.Body} (hφ : φ.Valid n) {path : Cert.Path}
    {v : Nat} {s : LiteralSample} {atoms : List (Option Cert.Known)} {I : DyadicInterval}
    (hI : s.interval? = some I) {θ : ℝ} (hθ : rootsOf s I = {θ}) (hcs : ∀ c ∈ s.coords, 0 < c.2)
    (hv : s.coords.length = v) (hvn : v ≤ n)
    (hpath : ∀ l ∈ path, ∀ f ∈ l.family, ∀ t ∈ f, t.1.length ≤ n)
    {T : Set (Fin n → ℝ)} {ρ₀ : Fin n → ℝ}
    (hpt : (List.ofFn ρ₀).take v = samplePoint s.coords θ)
    (hinv : ∀ x, IsFactor path x → ∀ ρ ∈ T,
      sgn (Kernel.evalPoly (List.ofFn ρ) x.1) = sgn (Kernel.evalPoly (List.ofFn ρ₀) x.1))
    (h : Cert.checkConflict n φ path v s atoms = true) :
    ∀ ρ ∈ T, ¬ φ.toProp ρ := by
  intro ρ hρ
  simp only [Cert.checkConflict, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hlen, hall⟩, hk⟩ := h
  have hvalid := atomPolys_valid hφ
  have hos : List.Forall₂ (SignOK ρ) (atoms.map (·.map (·.sign.sign))) (Kernel.atomPolys φ) := by
    clear hk
    generalize Kernel.atomPolys φ = polys at hlen hall hvalid
    induction polys generalizing atoms with
    | nil => cases atoms <;> simp_all
    | cons f polys ih =>
      cases atoms with
      | nil => simp at hlen
      | cons a atoms =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
        simp only [List.map_cons]
        refine .cons ?_ (ih (by simpa using hlen) hall.2
          fun g hg ↦ hvalid g (List.mem_cons_of_mem _ hg))
        have hf := hvalid f (List.mem_cons_self ..)
        intro z hz
        cases a with
        | none => simp at hz
        | some w =>
          simp only [Option.map_some, Option.some.injEq] at hz
          subst hz
          have hw := hall.1
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hw
          obtain ⟨⟨hlev, hsign⟩, hprod⟩ := hw
          have hlen0 : v ≤ (List.ofFn ρ₀).length := by simp [hvn]
          rw [← hv] at hlev
          rw [checkSign_sound' hI hθ hcs (hv ▸ hvn) hf hlev hsign, ← hpt,
            ← evalPoly_take_of_levelLE hlen0 (hv ▸ hlev)]
          rcases hprod with hz | hprod
          · rw [List.isEmpty_iff] at hz
            subst hz
            rfl
          · obtain ⟨hc, -, fs, hfs, hid⟩ := Prod.check_sound hprod hpath hf
            have e₁ := hid _ (List.length_ofFn (f := ρ))
            have e₀ := hid _ (List.length_ofFn (f := ρ₀))
            have hP := sgn_prod_eq (fun x hx ↦ hinv x (hfs x hx)) hρ (fs := fs)
            have hs₁ := congrArg sgn e₁
            have hs₀ := congrArg sgn e₀
            simp only [sgn, sign_mul, SignType.coe_mul] at hs₁ hs₀ hP
            have hcz : (SignType.sign (w.factors.c : ℝ) : Int) ≠ 0 := by
              have hc' : (w.factors.c : ℝ) ≠ 0 := by exact_mod_cast hc
              rcases hc'.lt_or_gt with h | h
              · rw [sign_neg h]; decide
              · rw [sign_pos h]; decide
            simp only [sgn]
            exact mul_left_cancel₀ hcz (hs₀.trans (hP ▸ hs₁.symm))
  have := (kleene_spec ρ φ _ [] hos).2 false (by simpa using hk)
  simpa using this

/-! ## The stored projection -/

/-- Hex's executable numerals on `Poly k` agree with the `NatCast` instance of the
`MvPolynomial` correspondence. -/
private theorem natCast_eq {k : Nat} :
    (MvPoly.instNatCast : NatCast (RealFormula.Poly k)) = HexMvPolyTheory.instNatCastMvPoly := by
  have h (m : Nat) : (MvPoly.instNatCast : NatCast (RealFormula.Poly k)).natCast m =
      HexMvPolyTheory.instNatCastMvPoly.natCast m := by
    apply HexMvPolyTheory.toMvPolynomial_injective
    rcases m with _ | _ | m
    · show HexMvPolyTheory.toMvPolynomial 0 = HexMvPolyTheory.toMvPolynomial (MvPoly.C _)
      simp
    · show HexMvPolyTheory.toMvPolynomial 1 = HexMvPolyTheory.toMvPolynomial (MvPoly.C _)
      simp
    · rfl
  cases h' : (MvPoly.instNatCast : NatCast (RealFormula.Poly k))
  cases h'' : (HexMvPolyTheory.instNatCastMvPoly : NatCast (RealFormula.Poly k))
  congr
  funext m
  have := h m
  rw [h', h''] at this
  exact this

/-- The dense views of a family in coordinate `0` after moving the main variable to the front,
as in `Hex.Coverings.Cert.projection`. -/
abbrev views (k : Nat) (fam : List KPoly) : List (DensePoly (RealFormula.Poly k)) :=
  fam.map fun f ↦ MvPoly.toUnivariate 0 Mono.lex
    (MvPoly.rename Mono.lex (Cert.toFront k) (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1)))

/-- The stored projection `Cert.projection k fam` moves the main (last) variable of each member to
coordinate `0`, views the member as a univariate polynomial in it, takes the Collins projection with
the `Poly.detSquare` determinant, and converts to kernel term lists with zero members and duplicates
removed. -/
theorem projection_eq (k : Nat) (fam : List KPoly) :
    Cert.projection k fam =
      (((DensePoly.collinsProjectionWith Poly.detSquare (views k fam)).map
        MvPoly.Kernel.toList).filter fun q ↦ !q.isEmpty).eraseDups := by
  unfold Cert.projection
  simp only
  congr 4
  exact natCast_eq

/-- Every nonzero member of the Collins projection of the views is stored. -/
theorem mem_projection {k : Nat} {fam : List KPoly} {q : RealFormula.Poly k}
    (hq : q ∈ DensePoly.collinsProjectionWith Poly.detSquare (views k fam)) :
    q = 0 ∨ MvPoly.Kernel.toList q ∈ Cert.projection k fam := by
  by_cases h : (MvPoly.Kernel.toList q).isEmpty
  · left
    rw [List.isEmpty_iff] at h
    rw [← MvPoly.Kernel.denote_toList (cmp := Mono.lex) q, h]
    rfl
  · right
    rw [projection_eq, List.mem_eraseDups, List.mem_filter]
    exact ⟨List.mem_map_of_mem hq, by simpa using h⟩

/-- Every stored projection member has arity `k`. -/
theorem arity_of_mem_projection {k : Nat} {fam : List KPoly} {q : KPoly}
    (hq : q ∈ Cert.projection k fam) : Arity k q := by
  rw [projection_eq, List.mem_eraseDups, List.mem_filter, List.mem_map] at hq
  obtain ⟨⟨p, -, rfl⟩, -⟩ := hq
  exact (MvPoly.Kernel.toList_canonical (cmp := Mono.lex) p).1

/-- The projection conjunct of `checkCover` supplies a checked product for every stored
member. -/
theorem exists_prod_of_check {path : Cert.Path} {k : Nat} {qs : List KPoly}
    {proj : List Cert.Prod}
    (h : (qs.length == proj.length &&
      (qs.zip proj).all fun ((q, pr) : KPoly × Cert.Prod) ↦ pr.check path k q) = true) :
    ∀ q ∈ qs, ∃ pr : Cert.Prod, pr.check path k q = true := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  have hz : i < (qs.zip proj).length := by simp [List.length_zip, ← hlen, hi]
  refine ⟨proj[i]'(hlen ▸ hi), ?_⟩
  simpa [List.getElem_zip] using hall _ (List.getElem_mem hz)

/-! Trust-surface check. -/

/--
info: 'HexCoveringsTheory.checkConflict_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkConflict_sound

/--
info: 'HexCoveringsTheory.mem_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mem_projection

end HexCoveringsTheory
