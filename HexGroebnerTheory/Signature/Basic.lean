/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Groebner

public section

/-! Module terms, the Schreyer order and signatures.

Fix generators `f : Fin r → MvPolynomial σ K`. A module element is a vector
`u : Fin r → MvPolynomial σ K` with image `⟦u⟧ = Σ uᵢ fᵢ`, and a module term
`t·eᵢ` is a `Term`. The Schreyer order compares `t·eᵢ` by
`(t + lm fᵢ, i)` lexicographically, as `Hex.Groebner.Signature.compareSig`
does. It is a well-founded linear order, and multiplying by a monomial is
strictly monotone. The signature of `u` is its Schreyer-maximal term, `⊥` for
`u = 0`, and it bounds the leading monomial of the image. -/

namespace HexGroebnerTheory.Signature
open MvPolynomial

variable {σ : Type*} {K : Type*} [Field K] (m : MonomialOrder σ) {r : ℕ}
  (f : Fin r → MvPolynomial σ K)

/-- The module term `mono·e_index`, ordered by the Schreyer order of `f`. -/
@[ext] structure Term (m : MonomialOrder σ) (f : Fin r → MvPolynomial σ K) where
  /-- The basis vector index `i` of `t·eᵢ`. -/
  index : Fin r
  /-- The monomial `t` of `t·eᵢ`. -/
  mono : σ →₀ ℕ

namespace Term
variable {m f}

noncomputable instance : DecidableEq (Term m f) := Classical.decEq _

/-- The Schreyer monomial `t + lm fᵢ` of `t·eᵢ`, the form the executable stores. -/
@[expose] noncomputable def schreyer (s : Term m f) : σ →₀ ℕ := s.mono + m.degree (f s.index)

/-- The Schreyer key `(t + lm fᵢ, i)` of `t·eᵢ`. -/
noncomputable def key (s : Term m f) : m.syn ×ₗ Fin r :=
  toLex (m.toSyn (s.mono + m.degree (f s.index)), s.index)

theorem key_injective : Function.Injective (key (m := m) (f := f)) := by
  rintro ⟨i, t⟩ ⟨j, u⟩ h
  simp only [key, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨h, rfl⟩ := h
  simpa using m.toSyn.injective h

/-- The Schreyer order. -/
noncomputable instance : LinearOrder (Term m f) := LinearOrder.lift' key key_injective

theorem lt_iff_key {s s' : Term m f} : s < s' ↔ key s < key s' := Iff.rfl

theorem le_iff_key {s s' : Term m f} : s ≤ s' ↔ key s ≤ key s' := Iff.rfl

theorem lt_iff {s s' : Term m f} : s < s' ↔
    m.toSyn (s.mono + m.degree (f s.index)) < m.toSyn (s'.mono + m.degree (f s'.index)) ∨
      (m.toSyn (s.mono + m.degree (f s.index)) = m.toSyn (s'.mono + m.degree (f s'.index)) ∧
        s.index < s'.index) := by
  rw [lt_iff_key, key, key, Prod.Lex.toLex_lt_toLex]

/-- The Schreyer monomial is monotone in the Schreyer order. -/
theorem schreyer_le {s s' : Term m f} (h : s ≤ s') :
    m.toSyn (schreyer s) ≤ m.toSyn (schreyer s') := by
  unfold schreyer
  rcases h.lt_or_eq with h | rfl
  · rcases lt_iff.mp h with h | h
    · exact h.le
    · exact h.1.le
  · exact le_rfl

instance : WellFoundedLT (Term m f) := by
  have := m.wellFoundedLT_syn
  exact Subrelation.wf (fun h => lt_iff_key.mp h) (InvImage.wf (key (m := m) (f := f)) wellFounded_lt)

/-- The term `a·t·eᵢ`. -/
@[expose] noncomputable def shift (a : σ →₀ ℕ) (s : Term m f) : Term m f := ⟨s.index, a + s.mono⟩

@[simp] theorem shift_index (a : σ →₀ ℕ) (s : Term m f) : (shift a s).index = s.index := rfl

@[simp] theorem shift_mono (a : σ →₀ ℕ) (s : Term m f) : (shift a s).mono = a + s.mono := rfl

@[simp] theorem shift_zero (s : Term m f) : shift 0 s = s := by ext <;> simp

theorem shift_add (a b : σ →₀ ℕ) (s : Term m f) : shift (a + b) s = shift a (shift b s) := by
  ext <;> simp [add_assoc]

theorem key_shift (a : σ →₀ ℕ) (s : Term m f) :
    key (shift a s) = toLex (m.toSyn a + m.toSyn (s.mono + m.degree (f s.index)), s.index) := by
  simp [key, add_assoc]

/-- Multiplying by a monomial is strictly monotone in the Schreyer order. -/
@[simp] theorem shift_lt_shift {a : σ →₀ ℕ} {s s' : Term m f} : shift a s < shift a s' ↔ s < s' := by
  rw [lt_iff_key, lt_iff_key, key_shift, key_shift, key, key, Prod.Lex.toLex_lt_toLex,
    Prod.Lex.toLex_lt_toLex, add_lt_add_iff_left, add_right_inj]

@[simp] theorem shift_le_shift {a : σ →₀ ℕ} {s s' : Term m f} : shift a s ≤ shift a s' ↔ s ≤ s' := by
  simp only [← not_lt, shift_lt_shift]

/-- Two monomial multiples of one term compare as the monomials. -/
theorem shift_lt_shift_left {a b : σ →₀ ℕ} {s : Term m f} :
    shift a s < shift b s ↔ m.toSyn a < m.toSyn b := by
  rw [lt_iff_key, key_shift, key_shift, Prod.Lex.toLex_lt_toLex, add_lt_add_iff_right]
  simp

theorem shift_left_injective (s : Term m f) : Function.Injective fun a : σ →₀ ℕ => shift a s := by
  intro a b h
  simpa using congrArg Term.mono h

theorem shift_injective (a : σ →₀ ℕ) : Function.Injective (shift (m := m) (f := f) a) := by
  intro s s' h
  exact le_antisymm (shift_le_shift.mp h.le) (shift_le_shift.mp h.ge)

/-- `s ∣ s'`: same index and divisible monomial. -/
instance : Dvd (Term m f) := ⟨fun s s' => s.index = s'.index ∧ s.mono ≤ s'.mono⟩

theorem dvd_iff {s s' : Term m f} : s ∣ s' ↔ s.index = s'.index ∧ s.mono ≤ s'.mono := Iff.rfl

theorem dvd_refl (s : Term m f) : s ∣ s := ⟨rfl, le_rfl⟩

theorem dvd_trans {s s' s'' : Term m f} (h : s ∣ s') (h' : s' ∣ s'') : s ∣ s'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem dvd_shift (a : σ →₀ ℕ) (s : Term m f) : s ∣ shift a s := ⟨rfl, le_add_self⟩

/-- A divisor times the quotient monomial is the dividend. -/
theorem shift_sub {s s' : Term m f} (h : s ∣ s') : shift (s'.mono - s.mono) s = s' := by
  exact Term.ext h.1 (by simp [tsub_add_cancel_of_le h.2])

@[simp] theorem schreyer_shift (a : σ →₀ ℕ) (s : Term m f) :
    schreyer (shift a s) = a + schreyer s := by
  simp [schreyer, add_assoc]

/-- Divisibility in Schreyer form, the comparison the executable makes. -/
theorem dvd_iff_schreyer {s s' : Term m f} :
    s ∣ s' ↔ s.index = s'.index ∧ schreyer s ≤ schreyer s' := by
  rw [dvd_iff]
  constructor
  · rintro ⟨h, hle⟩
    exact ⟨h, by rw [schreyer, schreyer, h]; exact add_le_add_left hle _⟩
  · rintro ⟨h, hle⟩
    rw [schreyer, schreyer, h] at hle
    exact ⟨h, le_of_add_le_add_right hle⟩

theorem shift_dvd_shift (a : σ →₀ ℕ) {s s' : Term m f} (h : s ∣ s') : shift a s ∣ shift a s' :=
  ⟨h.1, add_le_add_right h.2 a⟩

end Term

open Term

variable {m f}

/-- The image `⟦u⟧ = Σ uᵢ fᵢ` of a module element. -/
@[expose] noncomputable def eval (f : Fin r → MvPolynomial σ K) (u : Fin r → MvPolynomial σ K) :
    MvPolynomial σ K := ∑ i, u i * f i

/-- The coefficient of the term `t·eᵢ` in `u`. -/
@[expose] def coeff (u : Fin r → MvPolynomial σ K) (s : Term m f) : K := (u s.index).coeff s.mono

/-- The multiple `c·X^a·u`. -/
@[expose] noncomputable def mul (a : σ →₀ ℕ) (c : K) (u : Fin r → MvPolynomial σ K) :
    Fin r → MvPolynomial σ K := fun i => monomial a c * u i

theorem eval_sub (u v : Fin r → MvPolynomial σ K) : eval f (u - v) = eval f u - eval f v := by
  simp [eval, sub_mul, Finset.sum_sub_distrib]

theorem eval_add (u v : Fin r → MvPolynomial σ K) : eval f (u + v) = eval f u + eval f v := by
  simp [eval, add_mul, Finset.sum_add_distrib]

theorem eval_mul (a : σ →₀ ℕ) (c : K) (u : Fin r → MvPolynomial σ K) :
    eval f (mul a c u) = monomial a c * eval f u := by
  simp [eval, mul, Finset.mul_sum, mul_assoc]

theorem eval_mem (u : Fin r → MvPolynomial σ K) : eval f u ∈ Ideal.span (Set.range f) :=
  Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- Every member of the ideal is an image. -/
theorem exists_eval {p : MvPolynomial σ K} (hp : p ∈ Ideal.span (Set.range f)) :
    ∃ u, eval f u = p := by
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hp
  exact ⟨u, by simpa [eval] using hu⟩

theorem coeff_sub (u v : Fin r → MvPolynomial σ K) (s : Term m f) :
    coeff (u - v) s = coeff u s - coeff v s := by
  simp [coeff]

theorem coeff_add (u v : Fin r → MvPolynomial σ K) (s : Term m f) :
    coeff (u + v) s = coeff u s + coeff v s := by
  simp [coeff]

theorem coeff_smul (c : K) (u : Fin r → MvPolynomial σ K) (s : Term m f) :
    coeff (c • u) s = c * coeff u s := by
  simp [coeff]

theorem coeff_mul (a : σ →₀ ℕ) (c : K) (u : Fin r → MvPolynomial σ K) (s : Term m f) :
    coeff (mul a c u) s = if a ≤ s.mono then c * coeff u (⟨s.index, s.mono - a⟩ : Term m f) else 0 := by
  simp [coeff, mul, coeff_monomial_mul']

theorem coeff_mul_shift (a : σ →₀ ℕ) (c : K) (u : Fin r → MvPolynomial σ K) (s : Term m f) :
    coeff (mul a c u) (shift a s) = c * coeff u s := by
  simp [coeff_mul]

theorem eq_zero_iff (u : Fin r → MvPolynomial σ K) : u = 0 ↔ ∀ s : Term m f, coeff u s = 0 := by
  constructor
  · rintro rfl s
    simp [coeff]
  · intro h
    funext i
    ext t
    simpa [coeff] using h ⟨i, t⟩

variable (m f) in
/-- The terms of `u` with nonzero coefficient. -/
noncomputable def support (u : Fin r → MvPolynomial σ K) : Finset (Term m f) :=
  Finset.univ.biUnion fun i => (u i).support.image fun t => ⟨i, t⟩

theorem mem_support {u : Fin r → MvPolynomial σ K} {s : Term m f} :
    s ∈ support m f u ↔ coeff u s ≠ 0 := by
  simp only [support, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    mem_support_iff, coeff]
  constructor
  · rintro ⟨i, t, ht, rfl⟩
    exact ht
  · intro h
    exact ⟨s.index, s.mono, h, rfl⟩

variable (m f) in
/-- The signature of `u`: its Schreyer-maximal term, `⊥` for `u = 0`. -/
noncomputable def sig (u : Fin r → MvPolynomial σ K) : WithBot (Term m f) :=
  (support m f u).max

theorem sig_le_iff {u : Fin r → MvPolynomial σ K} {T : WithBot (Term m f)} :
    sig m f u ≤ T ↔ ∀ s : Term m f, coeff u s ≠ 0 → ↑s ≤ T := by
  simp [sig, Finset.max_le_iff, mem_support]

theorem le_sig {u : Fin r → MvPolynomial σ K} {s : Term m f} (h : coeff u s ≠ 0) :
    ↑s ≤ sig m f u :=
  Finset.le_max (mem_support.mpr h)

theorem coeff_sig {u : Fin r → MvPolynomial σ K} {T : Term m f} (h : sig m f u = ↑T) :
    coeff u T ≠ 0 :=
  mem_support.mp (Finset.mem_of_max h)

theorem sig_eq_iff {u : Fin r → MvPolynomial σ K} {T : Term m f} :
    sig m f u = ↑T ↔ coeff u T ≠ 0 ∧ ∀ s : Term m f, coeff u s ≠ 0 → s ≤ T := by
  constructor
  · intro h
    refine ⟨coeff_sig h, fun s hs => ?_⟩
    exact WithBot.coe_le_coe.mp (h ▸ le_sig hs)
  · rintro ⟨h, hle⟩
    exact le_antisymm (sig_le_iff.mpr fun s hs => WithBot.coe_le_coe.mpr (hle s hs)) (le_sig h)

theorem sig_lt_iff {u : Fin r → MvPolynomial σ K} {T : Term m f} :
    sig m f u < ↑T ↔ ∀ s : Term m f, coeff u s ≠ 0 → s < T := by
  constructor
  · intro h s hs
    exact WithBot.coe_lt_coe.mp ((le_sig hs).trans_lt h)
  · intro h
    rcases (sig_le_iff.mpr fun s hs => WithBot.coe_le_coe.mpr (h s hs).le).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (h T (coeff_sig heq)) (lt_irrefl T)

theorem sig_eq_bot {u : Fin r → MvPolynomial σ K} : sig m f u = ⊥ ↔ u = 0 := by
  rw [sig, Finset.max_eq_bot, eq_zero_iff (m := m) (f := f), Finset.eq_empty_iff_forall_notMem]
  simp [mem_support]

@[simp] theorem sig_zero : sig m f (0 : Fin r → MvPolynomial σ K) = ⊥ := sig_eq_bot.mpr rfl

theorem exists_sig {u : Fin r → MvPolynomial σ K} (hu : u ≠ 0) : ∃ T : Term m f, sig m f u = ↑T := by
  rcases h : sig m f u with _ | T
  · exact absurd (sig_eq_bot.mp h) hu
  · exact ⟨T, rfl⟩

/-- `sig (c·X^a·u) = a·sig u` for `c ≠ 0`. -/
theorem sig_mul (a : σ →₀ ℕ) {c : K} (hc : c ≠ 0) (u : Fin r → MvPolynomial σ K) :
    sig m f (mul a c u) = (sig m f u).map (shift a) := by
  by_cases hu : u = 0
  · subst hu
    rw [show Signature.mul a c (0 : Fin r → MvPolynomial σ K) = 0 by funext i; simp [mul]]
    simp
  · obtain ⟨T, h⟩ := exists_sig (m := m) (f := f) hu
    rw [h, WithBot.map_coe]
    obtain ⟨hT, hle⟩ := sig_eq_iff.mp h
    refine sig_eq_iff.mpr ⟨by simpa [coeff_mul_shift] using And.intro hc hT, fun s hs => ?_⟩
    rw [coeff_mul] at hs
    split_ifs at hs with ha
    · have hs' := hle _ (right_ne_zero_of_mul hs)
      have : s = shift a ⟨s.index, s.mono - a⟩ := by
        ext
        · rfl
        · simp [add_tsub_cancel_of_le ha]
      rw [this]
      exact shift_le_shift.mpr hs'
    · exact absurd rfl hs

theorem sig_add_le (u v : Fin r → MvPolynomial σ K) :
    sig m f (u + v) ≤ max (sig m f u) (sig m f v) := by
  refine sig_le_iff.mpr fun s hs => ?_
  rw [coeff_add] at hs
  by_cases hu : coeff u s = 0
  · rw [hu, zero_add] at hs
    exact (le_sig hs).trans (le_max_right _ _)
  · exact (le_sig hu).trans (le_max_left _ _)

theorem sig_neg (u : Fin r → MvPolynomial σ K) : sig m f (-u) = sig m f u := by
  simp [sig, support]

theorem sig_sub_le (u v : Fin r → MvPolynomial σ K) :
    sig m f (u - v) ≤ max (sig m f u) (sig m f v) := by
  rw [sub_eq_add_neg, ← sig_neg (m := m) (f := f) v]
  exact sig_add_le u (-v)

/-- Cancelling the top coefficient strictly lowers the signature. -/
theorem sig_sub_lt {u v : Fin r → MvPolynomial σ K} {T : Term m f} (hu : sig m f u = ↑T)
    (hv : sig m f v = ↑T) (hc : coeff u T = coeff v T) : sig m f (u - v) < ↑T := by
  refine sig_lt_iff.mpr fun s hs => ?_
  have hle : ↑s ≤ (T : WithBot (Term m f)) :=
    (le_sig hs).trans ((sig_sub_le u v).trans (by rw [hu, hv, max_self]))
  rcases (WithBot.coe_le_coe.mp hle).lt_or_eq with h | rfl
  · exact h
  · exact absurd (by rw [coeff_sub, hc, sub_self]) hs

/-- Adding an element of smaller signature keeps the signature. -/
theorem sig_add_of_lt {u v : Fin r → MvPolynomial σ K} (h : sig m f v < sig m f u) :
    sig m f (u + v) = sig m f u := by
  obtain ⟨T, hT⟩ := exists_sig (m := m) (f := f) (u := u) (by
    rintro rfl
    simp at h)
  rw [hT] at h ⊢
  refine sig_eq_iff.mpr ⟨?_, fun s hs => ?_⟩
  · have hv : coeff v T = 0 := by
      by_contra hv
      exact absurd ((le_sig hv).trans_lt h) (lt_irrefl _)
    rw [coeff_add, hv, add_zero]
    exact coeff_sig hT
  · have := (le_sig hs).trans ((sig_add_le u v).trans (by rw [hT, max_eq_left h.le]))
    exact WithBot.coe_le_coe.mp this

theorem coeff_sum {ι : Type*} (S : Finset ι) (g : ι → Fin r → MvPolynomial σ K) (s : Term m f) :
    coeff (∑ d ∈ S, g d) s = ∑ d ∈ S, coeff (g d) s := by
  simp [coeff, Finset.sum_apply]

theorem sig_sum_lt {ι : Type*} {S : Finset ι} {g : ι → Fin r → MvPolynomial σ K} {T : Term m f}
    (h : ∀ d ∈ S, sig m f (g d) < ↑T) : sig m f (∑ d ∈ S, g d) < ↑T := by
  refine sig_lt_iff.mpr fun s hs => ?_
  rw [coeff_sum] at hs
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  exact sig_lt_iff.mp (h d hd) s hne

theorem eval_smul (p : MvPolynomial σ K) (u : Fin r → MvPolynomial σ K) :
    eval f (p • u) = p * eval f u := by
  simp [eval, Finset.mul_sum, mul_assoc]

/-- `sig (p·u) = lm(p)·sig u` for `p ≠ 0`. -/
theorem sig_smul {p : MvPolynomial σ K} (hp : p ≠ 0) (u : Fin r → MvPolynomial σ K) :
    sig m f (p • u) = (sig m f u).map (shift (m.degree p)) := by
  classical
  by_cases hu : u = 0
  · subst hu
    simp
  obtain ⟨T, hT⟩ := exists_sig (m := m) (f := f) hu
  have hsplit : p • u = Signature.mul (m.degree p) (m.leadingCoeff p) u +
      ∑ d ∈ p.support.erase (m.degree p), Signature.mul d (p.coeff d) u := by
    have hd : m.degree p ∈ p.support := m.degree_mem_support hp
    conv_lhs => rw [p.as_sum, ← Finset.add_sum_erase _ _ hd]
    funext i
    simp [mul, Finset.sum_apply, add_mul, Finset.sum_mul, MonomialOrder.leadingCoeff]
  have hlc : m.leadingCoeff p ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hp
  rw [hsplit, sig_add_of_lt, sig_mul _ hlc, hT]
  rw [sig_mul _ hlc, hT, WithBot.map_coe]
  refine sig_sum_lt fun d hd => ?_
  obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hd
  rw [sig_mul _ (mem_support_iff.mp hd), hT, WithBot.map_coe, WithBot.coe_lt_coe,
    shift_lt_shift_left]
  exact lt_of_le_of_ne (m.le_degree hd) (fun h => hne (m.toSyn.injective h))

/-- The signature bounds the leading monomial of the image: if `sig u = t·eᵢ`
then `lm ⟦u⟧ ≤ t + lm fᵢ`. -/
theorem degree_le_sig {u : Fin r → MvPolynomial σ K} {T : Term m f} (h : sig m f u = ↑T) :
    m.toSyn (m.degree (eval f u)) ≤ m.toSyn (T.mono + m.degree (f T.index)) := by
  refine (MonomialOrder.degree_sum_le (m := m)).trans (Finset.sup_le fun i _ => ?_)
  by_cases hi : u i = 0
  · simp [hi]
  · refine m.toSyn_degree_mul_le.trans ?_
    have hc : coeff u (⟨i, m.degree (u i)⟩ : Term m f) ≠ 0 := by
      simpa [coeff] using m.coeff_degree_ne_zero_iff.mpr hi
    have := Term.schreyer_le (WithBot.coe_le_coe.mp (h ▸ le_sig hc))
    simpa [schreyer, map_add] using this

end HexGroebnerTheory.Signature
