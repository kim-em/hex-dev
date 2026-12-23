/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoverings.Model
public import HexCoveringsTheory.Enclose
public import HexRealRootsTheory.TarskiReal
public import HexRealRootsTheory.ChainCorrespond
public import HexRealFormulaTheory.Evaluation

/-!
# Soundness of literal samples and model certificates

A checked literal sample (`Hex.Coverings.LiteralSample.check`) has exactly one root `θ` of its
defining polynomial in its interval, and denotes the real point `samplePoint s θ` with
coordinates `aᵢ(θ) / dᵢ`. A checked sign witness (`LiteralSample.checkSign`) gives the sign of
an integer polynomial at that point. A checked model certificate (`Hex.Coverings.checkModel`)
therefore exhibits a real point satisfying its kernel formula:

* `checkModel_sound`: `checkModel n φ cert = true → ∃ ρ : Fin n → ℝ, φ.toProp ρ`;
* `checkModel_sound_qf`: the same for a shared formula `φ : QF n` through `φ.kernelBody`.
-/

@[expose] public section

open Hex Hex.Coverings Hex.RealFormula HexRealRootsTheory Polynomial

namespace HexCoveringsTheory

/-- The sign of a real number, as an integer. -/
noncomputable abbrev sgn (x : ℝ) : Int := (SignType.sign x : Int)

/-- A comparison with zero holds of `x` exactly when the executable comparison holds of the sign of
`x`. -/
theorem Cmp.holds_sgn (c : Cmp) (x : ℝ) : c.holds (sgn x) = true ↔ c.toProp x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have hs : sgn x = -1 := by simp [sgn, sign_neg h]
    cases c <;> simp [Cmp.holds, Cmp.toProp, hs, h, h.ne, h.le, not_le.2 h, not_lt.2 h.le]
  · cases c <;> simp [Cmp.holds, Cmp.toProp, sgn]
  · have hs : sgn x = 1 := by simp [sgn, sign_pos h]
    cases c <;> simp [Cmp.holds, Cmp.toProp, hs, h, h.ne', h.le, not_le.2 h, not_lt.2 h.le]

/-! ## The real point of a sample -/

/-- The coordinates `aᵢ(θ) / dᵢ`. -/
noncomputable def samplePoint (cs : List (ZPoly × Nat)) (θ : ℝ) : List ℝ :=
  cs.map fun c ↦ (toPolyℝ c.1).eval θ / c.2

/-- The common denominator `∏ dᵢ ^ Eᵢ` of the cleared substitution. -/
noncomputable def clearing : List (ZPoly × Nat) → List Nat → ℝ
  | c :: cs, E :: Es => (c.2 : ℝ) ^ E * clearing cs Es
  | _, _ => 1

/-- The clearing denominator `∏ dᵢ ^ Eᵢ` is positive when every sample denominator `dᵢ` is
positive. -/
theorem clearing_pos {cs : List (ZPoly × Nat)} (hcs : ∀ c ∈ cs, 0 < c.2) (Es : List Nat) :
    0 < clearing cs Es := by
  induction cs generalizing Es with
  | nil => cases Es <;> simp [clearing]
  | cons c cs ih =>
    cases Es with
    | nil => simp [clearing]
    | cons E Es =>
      simp only [clearing]
      have := hcs c (List.mem_cons_self ..)
      exact mul_pos (pow_pos (by exact_mod_cast this) _)
        (ih (fun d hd ↦ hcs d (List.mem_cons_of_mem _ hd)) Es)

/-- The constant integer polynomial `c` maps to the real constant polynomial `c`. -/
theorem toPolyℝ_constZ (c : Int) : toPolyℝ (LiteralSample.constZ c) = C (c : ℝ) := by
  show (HexPolyTheory.toPolynomial (DensePoly.C c)).map (Int.castRingHom ℝ) = _
  rw [HexPolyTheory.toPolynomial_C, Polynomial.map_C]
  rfl

/-- `MvPoly.Kernel.pow x e`, computed by repeated multiplication, is the natural power `x ^ e`. -/
theorem kernel_pow_eq (x : ℝ) (e : Nat) : MvPoly.Kernel.pow x e = x ^ e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [MvPoly.Kernel.pow, ih, pow_succ]

/-- Entry `i ≤ n` of `clearedPowers.go a d n x` is `x · a^i · d^{n-i}`. -/
private theorem eval_clearedPowers_go (θ : ℝ) (a : ZPoly) (d : Nat) :
    ∀ (n : Nat) (x : ZPoly) (i : Nat), i ≤ n →
      (toPolyℝ ((LiteralSample.clearedPowers.go a d n x).getD i 0)).eval θ =
        (toPolyℝ x).eval θ * (toPolyℝ a).eval θ ^ i * (d : ℝ) ^ (n - i)
  | 0, x, i, hi => by
    obtain rfl : i = 0 := by omega
    simp [LiteralSample.clearedPowers.go]
  | n + 1, x, 0, _ => by
    simp [LiteralSample.clearedPowers.go, toPolyℝ_mul, toPolyℝ_constZ]
    ring
  | n + 1, x, i + 1, hi => by
    simp only [LiteralSample.clearedPowers.go, List.getD_cons_succ]
    rw [eval_clearedPowers_go θ a d n (x * a) i (by omega), toPolyℝ_mul, eval_mul,
      show n + 1 - (i + 1) = n - i by omega, pow_succ]
    ring

/-- The cleared value of one monomial whose exponents beyond the coordinates vanish. -/
theorem eval_termValue (θ : ℝ) {cs : List (ZPoly × Nat)} (hcs : ∀ c ∈ cs, 0 < c.2)
    {Es e : List Nat} (hE : List.Forall₂ (· ≤ ·) e Es) (hlen : cs.length ≤ e.length)
    (hz : ∀ x ∈ e.drop cs.length, x = 0) :
    (toPolyℝ (LiteralSample.termValue (LiteralSample.powerTables cs Es) e)).eval θ =
      clearing cs Es * MvPoly.Kernel.evalMono (samplePoint cs θ) e := by
  induction cs generalizing e Es with
  | nil =>
    have hall : (e.all fun x ↦ x == 0) = true := by
      simpa only [List.all_eq_true, beq_iff_eq, List.length_nil, List.drop_zero] using hz
    cases Es <;> simp [LiteralSample.powerTables, LiteralSample.termValue, hall, clearing,
      samplePoint, toPolyℝ_constZ] <;> cases e <;> rfl
  | cons c cs ih =>
    cases hE with
    | nil => simp at hlen
    | @cons ei E e Es hle hE =>
      obtain ⟨a, d⟩ := c
      have hd : (0 : ℝ) < d := by exact_mod_cast hcs (a, d) (List.mem_cons_self ..)
      simp only [LiteralSample.powerTables, LiteralSample.termValue, LiteralSample.clearedPowers_eq,
        List.headD_cons, List.tail_cons, toPolyℝ_mul, eval_mul,
        eval_clearedPowers_go θ a d E _ ei hle, toPolyℝ_constZ, eval_C, clearing, samplePoint,
        List.map_cons, MvPoly.Kernel.evalMono, kernel_pow_eq]
      rw [ih (fun c hc ↦ hcs c (List.mem_cons_of_mem _ hc)) hE (by simpa using hlen)
        (by simpa using hz)]
      simp only [samplePoint]
      have hpow : (d : ℝ) ^ E = (d : ℝ) ^ ei * (d : ℝ) ^ (E - ei) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      push_cast
      rw [hpow, div_pow]
      field_simp

/-! ## Degrees and the cleared substitution -/

private theorem forall₂_le_trans {x a b : List Nat} (h₁ : List.Forall₂ (· ≤ ·) x a)
    (h₂ : List.Forall₂ (· ≤ ·) a b) : List.Forall₂ (· ≤ ·) x b := by
  induction h₁ generalizing b with
  | nil => cases h₂; exact .nil
  | cons h _ ih =>
    cases h₂ with
    | cons h' t' => exact .cons (le_trans h h') (ih t')

private theorem forall₂_le_refl (a : List Nat) : List.Forall₂ (· ≤ ·) a a := by
  induction a with
  | nil => exact .nil
  | cons x a ih => exact .cons le_rfl ih

/-- For exponent lists of equal length, `maxExps a b` has that length and dominates `a` and `b`
entrywise. -/
private theorem maxExps_spec : ∀ {a b : List Nat}, a.length = b.length →
    (LiteralSample.maxExps a b).length = a.length ∧
      List.Forall₂ (· ≤ ·) a (LiteralSample.maxExps a b) ∧
      List.Forall₂ (· ≤ ·) b (LiteralSample.maxExps a b)
  | [], [], _ => by simp [LiteralSample.maxExps]
  | x :: a, y :: b, h => by
    obtain ⟨h1, h2, h3⟩ := maxExps_spec (a := a) (b := b) (by simpa using h)
    simp only [LiteralSample.maxExps, List.length_cons, h1]
    exact ⟨trivial, .cons (le_max_left _ _) h2, .cons (le_max_right _ _) h3⟩

/-- Folding `maxExps` over the exponent lists of a polynomial of arity `n`, from an accumulator of
length `n`, gives a list of length `n` that dominates the accumulator and every exponent list
entrywise. -/
theorem foldl_maxExps_spec {n : Nat} (l : KPoly) (hl : ∀ t ∈ l, t.1.length = n)
    {acc : List Nat} (hacc : acc.length = n) :
    (l.foldl (fun d t ↦ LiteralSample.maxExps d t.1) acc).length = n ∧
      List.Forall₂ (· ≤ ·) acc (l.foldl (fun d t ↦ LiteralSample.maxExps d t.1) acc) ∧
      ∀ t ∈ l, List.Forall₂ (· ≤ ·) t.1 (l.foldl (fun d t ↦ LiteralSample.maxExps d t.1) acc) := by
  induction l generalizing acc with
  | nil => exact ⟨hacc, forall₂_le_refl _, by simp⟩
  | cons t l ih =>
    have ht := hl t (List.mem_cons_self ..)
    obtain ⟨m1, m2, m3⟩ := maxExps_spec (a := acc) (b := t.1) (by rw [hacc, ht])
    obtain ⟨i1, i2, i3⟩ := ih (fun u hu ↦ hl u (List.mem_cons_of_mem _ hu)) (m1.trans hacc)
    simp only [List.foldl_cons]
    refine ⟨i1, forall₂_le_trans m2 i2, ?_⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact forall₂_le_trans m3 i2
    · exact i3 u hu

/-- Every exponent vector of a polynomial of arity `n` lies below its degree vector. -/
theorem le_degrees {n : Nat} {f : KPoly} (hf : ∀ t ∈ f, t.1.length = n) :
    ∀ t ∈ f, List.Forall₂ (· ≤ ·) t.1 (LiteralSample.degrees f) := by
  match f, hf with
  | [], _ => simp
  | t :: l, hf =>
    have ht := hf t (List.mem_cons_self ..)
    have h0 : LiteralSample.maxExps [] t.1 = t.1 := by cases t.1 <;> rfl
    have := foldl_maxExps_spec l (fun u hu ↦ hf u (List.mem_cons_of_mem _ hu)) ht
    simp only [LiteralSample.degrees, List.foldl_cons, h0]
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact this.2.1
    · exact this.2.2 u hu

/-- For positive sample denominators and exponent lists of the sample's length bounded entrywise by
`Es`, adding the cleared terms of `l` to `acc` gives an accumulator whose specialization at `θ` is
the specialization of `acc` plus the clearing denominator `∏ dᵢ ^ Eᵢ` times the value of `l` at the
sample point. -/
private theorem eval_foldl_termValue (θ : ℝ) {cs : List (ZPoly × Nat)} (hcs : ∀ c ∈ cs, 0 < c.2)
    {Es : List Nat} (l : KPoly)
    (hl : ∀ t ∈ l, List.Forall₂ (· ≤ ·) t.1 Es ∧ t.1.length = cs.length) (acc : ZPoly) :
    (toPolyℝ (l.foldl (fun acc t ↦ acc + LiteralSample.constZ t.2 *
        LiteralSample.termValue (LiteralSample.powerTables cs Es) t.1) acc)).eval θ =
      (toPolyℝ acc).eval θ + clearing cs Es * Kernel.evalPoly (samplePoint cs θ) l := by
  induction l generalizing acc with
  | nil => simp [Kernel.evalPoly]
  | cons t l ih =>
    obtain ⟨h1, h2⟩ := hl t (List.mem_cons_self ..)
    rw [List.foldl_cons, ih (fun u hu ↦ hl u (List.mem_cons_of_mem _ hu)), toPolyℝ_add,
      toPolyℝ_mul, eval_add, eval_mul, toPolyℝ_constZ, eval_C,
      eval_termValue θ hcs h1 h2.ge (by rw [← h2]; simp)]
    obtain ⟨m, c⟩ := t
    simp only [Kernel.evalPoly]
    ring

/-- The cleared substitution evaluates at `θ` to the clearing denominator times the value of the
polynomial at the sample point. -/
theorem eval_clearedSubst (θ : ℝ) {cs : List (ZPoly × Nat)} (hcs : ∀ c ∈ cs, 0 < c.2)
    {f : KPoly} (hf : ∀ t ∈ f, t.1.length = cs.length) :
    (toPolyℝ (LiteralSample.clearedSubst cs f)).eval θ =
      clearing cs (LiteralSample.degrees f) * Kernel.evalPoly (samplePoint cs θ) f := by
  have h := eval_foldl_termValue θ hcs (Es := LiteralSample.degrees f) f
    (fun t ht ↦ ⟨le_degrees hf t ht, hf t ht⟩) 0
  simpa [LiteralSample.clearedSubst] using h

/-! ## Samples and sign witnesses -/

/-- The roots of the defining polynomial of a sample in an interval. -/
noncomputable abbrev rootsOf (s : LiteralSample) (I : DyadicInterval) : Finset ℝ :=
  Tarski.rootsIn (toPolyℝ s.m) (.finite (HexRealRootsTheory.Dyadic.toReal I.lower))
    (.finite (HexRealRootsTheory.Dyadic.toReal I.upper))

/-- A checked sample has positive denominators and exactly one root of `m` in its interval. -/
theorem LiteralSample.check_sound {s : LiteralSample} (h : s.check = true) :
    (∀ c ∈ s.coords, 0 < c.2) ∧ ∃ I, s.interval? = some I ∧ ∃ θ, rootsOf s I = {θ} := by
  simp only [LiteralSample.check, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨-, hcs⟩, hI⟩ := h
  refine ⟨hcs, ?_⟩
  cases hint : s.interval? with
  | none => rw [hint] at hI; simp at hI
  | some I =>
    rw [hint] at hI
    refine ⟨I, rfl, ?_⟩
    have := IntTarskiCertificate.check_sound _ _ I 1 _ hI
    rw [toPolyℝ_constZ, Int.cast_one, map_one, Tarski.rootSum_one] at this
    exact Finset.card_eq_one.1 (by exact_mod_cast this.symm)

/-- A checked remainder sign is the sign of the remainder at the sample's root. -/
theorem LiteralSample.remainderOK_sound {s : LiteralSample} {I : DyadicInterval}
    (hI : s.interval? = some I) {θ : ℝ} (hθ : rootsOf s I = {θ}) {r : ZPoly} {sign : Int}
    {cert : IntTarskiCertificate} (h : s.remainderOK r sign cert = true) :
    sign = sgn ((toPolyℝ r).eval θ) := by
  unfold LiteralSample.remainderOK at h
  split at h
  · rename_i hz
    have hz' : r = 0 := (DensePoly.size_eq_zero_iff _).1 ((DensePoly.isZero_eq_true_iff _).1 hz)
    rw [hz', toPolyℝ_zero, eval_zero]
    simpa [sgn] using h
  split at h
  · rename_i _ h1
    have hc : r = LiteralSample.constZ (r.coeff 0) := by
      apply DensePoly.ext_coeff
      intro i
      rw [LiteralSample.constZ, DensePoly.coeff_C]
      split
      · subst_vars; rfl
      · exact DensePoly.coeff_eq_zero_of_size_le _ (by simp at h1; omega)
    rw [hc, toPolyℝ_constZ, eval_C, beq_iff_eq.1 h]
    rcases lt_trichotomy (r.coeff 0) 0 with hn | hz | hp
    · have : ((r.coeff 0 : ℤ) : ℝ) < 0 := by exact_mod_cast hn
      simp [sgn, sign_neg this, Int.sign_eq_neg_one_of_neg hn]
    · simp [sgn, hz]
    · have : (0 : ℝ) < ((r.coeff 0 : ℤ) : ℝ) := by exact_mod_cast hp
      simp [sgn, sign_pos this, Int.sign_eq_one_of_pos hp]
  · rw [hI, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
      obtain ⟨hs, he⟩ := h
      obtain ⟨ξ, h1, h2, hm, h0, hsg⟩ :=
        Hex.Coverings.Enclose.sign_spec (m := s.m) (r := r) (I := I) (by rw [he]; exact hs)
      have hξ : ξ ∈ rootsOf s I := by
        rw [Tarski.mem_rootsIn_iff _ hm]
        exact ⟨h0, (Tarski.inInterval_finite _ _ _).2 ⟨h1, h2⟩⟩
      rw [hθ, Finset.mem_singleton] at hξ
      subst hξ
      rw [← he]
      exact hsg.symm
    · have := IntTarskiCertificate.check_sound _ _ I _ _ h
      rw [this, Tarski.rootSum_singleton _ _ _ _ θ hθ]

/-- A checked sign witness gives the sign of the polynomial at the sample point. -/
theorem LiteralSample.checkSign_sound {s : LiteralSample} {I : DyadicInterval}
    (hI : s.interval? = some I) {θ : ℝ} (hθ : rootsOf s I = {θ}) (hcs : ∀ c ∈ s.coords, 0 < c.2)
    {f : KPoly} (hf : ∀ t ∈ f, t.1.length = s.coords.length) {w : SignWitness}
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
    zero_mul, zero_add, eval_clearedSubst θ hcs hf] at hval
  set v := Kernel.evalPoly (samplePoint s.coords θ) f
  have hpos : (0 : ℝ) < (w.scale : ℝ) * clearing s.coords (LiteralSample.degrees f) :=
    mul_pos (by exact_mod_cast hc) (clearing_pos hcs _)
  have hsgn : sgn ((toPolyℝ w.remainder).eval θ) = sgn v := by
    rw [← hval, ← mul_assoc, sgn, sgn, sign_mul, sign_pos hpos, one_mul]
  rw [← hsgn]
  exact LiteralSample.remainderOK_sound hI hθ hrest

/-! ## Formulas evaluated from signs -/

/-- Every atom polynomial of a formula valid in arity `n` has exponent lists of length `n`. -/
theorem atomPolys_valid {n : Nat} {φ : Kernel.Body} (h : φ.Valid n) :
    ∀ f ∈ Kernel.atomPolys φ, ∀ t ∈ f, t.1.length = n := by
  induction φ with
  | atom p c => simpa [Kernel.Body.Valid] using h
  | tt | ff => simp
  | not p ih => simpa only [Kernel.atomPolys_not] using ih h
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    intro f hf
    have hf : f ∈ Kernel.atomPolys p ++ Kernel.atomPolys q := by
      simpa only [Kernel.atomPolys_and, Kernel.atomPolys_or, Kernel.atomPolys_iff] using hf
    rcases List.mem_append.1 hf with hf | hf
    exacts [ihp h.1 f hf, ihq h.2 f hf]

/-- Evaluating `φ` from the signs of its atoms at `ρ`, followed by `rest`, consumes exactly those
signs and returns the truth value of `φ` at `ρ`. -/
private theorem evalSigns_spec {n : Nat} (ρ : Fin n → ℝ) (φ : Kernel.Body) (rest : List Int) :
    (Kernel.evalSigns φ ((Kernel.atomPolys φ).map
        (fun f ↦ sgn (Kernel.evalPoly (List.ofFn ρ) f)) ++ rest)).2 = rest ∧
      ((Kernel.evalSigns φ ((Kernel.atomPolys φ).map
        (fun f ↦ sgn (Kernel.evalPoly (List.ofFn ρ) f)) ++ rest)).1 = true ↔ φ.toProp ρ) := by
  induction φ generalizing rest with
  | atom p c =>
    simp only [Kernel.atomPolys_atom, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, Kernel.evalSigns, Kernel.Body.toProp, true_and]
    exact Cmp.holds_sgn c _
  | tt => simp [Kernel.evalSigns, Kernel.Body.toProp]
  | ff => simp [Kernel.evalSigns, Kernel.Body.toProp]
  | not p ih =>
    obtain ⟨h1, h2⟩ := ih rest
    simp only [Kernel.atomPolys_not, Kernel.evalSigns, Kernel.Body.toProp] at h1 h2 ⊢
    exact ⟨h1, by rw [Bool.not_eq_true', ← Bool.not_eq_true, h2]⟩
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    obtain ⟨hp1, hp2⟩ := ihp ((Kernel.atomPolys q).map
      (fun f ↦ sgn (Kernel.evalPoly (List.ofFn ρ) f)) ++ rest)
    obtain ⟨hq1, hq2⟩ := ihq rest
    simp only [Kernel.atomPolys_and, Kernel.atomPolys_or, Kernel.atomPolys_iff, List.map_append,
      List.append_assoc, Kernel.evalSigns, Kernel.Body.toProp] at hp1 hp2 hq1 hq2 ⊢
    rw [hp1]
    first
    | exact ⟨hq1, by rw [Bool.and_eq_true, hp2, hq2]⟩
    | exact ⟨hq1, by rw [Bool.or_eq_true, hp2, hq2]⟩
    | exact ⟨hq1, by
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
          hp2, hq2]
        tauto⟩

/-- For atoms whose exponent lists have the sample's length and an equally long list of passing sign
witnesses, the witnessed signs are the signs of the atoms at the sample point, in order. -/
private theorem signs_eq {s : LiteralSample} {I : DyadicInterval} (hI : s.interval? = some I)
    {θ : ℝ}
    (hθ : rootsOf s I = {θ}) (hcs : ∀ c ∈ s.coords, 0 < c.2) :
    ∀ (atoms : List KPoly) (ws : List SignWitness),
      (∀ f ∈ atoms, ∀ t ∈ f, t.1.length = s.coords.length) → atoms.length = ws.length →
      (atoms.zip ws).all (fun (f, w) ↦ s.checkSign f w) = true →
      ws.map (·.sign) = atoms.map fun f ↦ sgn (Kernel.evalPoly (samplePoint s.coords θ) f)
  | [], [], _, _, _ => rfl
  | f :: atoms, w :: ws, hv, hlen, hall => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    simp only [List.map_cons]
    rw [LiteralSample.checkSign_sound hI hθ hcs (hv f (List.mem_cons_self ..)) hall.1,
      signs_eq hI hθ hcs atoms ws (fun g hg ↦ hv g (List.mem_cons_of_mem _ hg))
        (by simpa using hlen) hall.2]
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen

/-! ## Model certificates -/

/-- **Model soundness.** An accepted model certificate exhibits a real point satisfying the
kernel formula. -/
theorem checkModel_sound {n : Nat} {φ : Kernel.Body} {cert : ModelCert}
    (h : checkModel n φ cert = true) : ∃ ρ : Fin n → ℝ, φ.toProp ρ := by
  simp only [checkModel, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hvalid, hlen⟩, hcheck⟩, hatoms⟩, hall⟩, heval⟩ := h
  obtain ⟨hcs, I, hI, θ, hθ⟩ := LiteralSample.check_sound hcheck
  set xs := samplePoint cert.sample.coords θ
  have hxs : xs.length = n := by simp [xs, samplePoint, hlen]
  let ρ : Fin n → ℝ := fun i ↦ xs[i.val]'(hxs ▸ i.isLt)
  have hρ : List.ofFn ρ = xs := by
    apply List.ext_getElem (by simp [hxs])
    intro i h1 h2
    simp [ρ]
  refine ⟨ρ, ?_⟩
  have hsigns := signs_eq hI hθ hcs (Kernel.atomPolys φ) cert.signs
    (fun f hf t ht ↦ (atomPolys_valid hvalid f hf t ht).trans hlen.symm) hatoms hall
  have := (evalSigns_spec ρ φ []).2
  rw [List.append_nil, hρ, ← hsigns] at this
  exact this.1 heval

/-- **Model soundness for shared formulas.** If `checkModel` accepts `cert` for the kernel
encoding `φ.kernelBody` of the quantifier-free formula `φ` in `n` real variables, then some
point `ρ : Fin n → ℝ` satisfies `φ`. -/
theorem checkModel_sound_qf {n : Nat} {φ : QF n} {cert : ModelCert}
    (h : checkModel n φ.kernelBody cert = true) : ∃ ρ : Fin n → ℝ, φ.toProp ρ := by
  obtain ⟨ρ, hρ⟩ := checkModel_sound h
  exact ⟨ρ, (QF.kernel_correct φ ρ).1 hρ⟩

end HexCoveringsTheory
