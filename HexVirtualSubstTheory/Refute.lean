/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Refute
public import HexVirtualSubstTheory.Certificate

@[expose] public section

/-!
Soundness of refutation certificates: an accepted refutation leaves no point
satisfying every conjunct, so `Kernel.checkRefute` proves `∀ρ, ¬∃x, φ` and
`Kernel.proveForall` proves the universal closure of a matrix.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula

theorem holds_nnf (l : List ℝ) (φ : Formula) (pos : Bool) :
    holds l (nnf pos φ) ↔ if pos then holds l φ else ¬ holds l φ := by
  induction φ generalizing pos with
  | atom p c => cases pos <;> simp [nnf, holds, Cmp.complement_correct]
  | tt | ff => cases pos <;> simp [nnf, holds]
  | not p ih => cases pos <;> simp [nnf, holds, ih]
  | and p q ihp ihq =>
    cases pos <;> simp [nnf, holds, ihp, ihq]
    tauto
  | or p q ihp ihq => cases pos <;> simp [nnf, holds, ihp, ihq]

theorem holds_expand (l : List ℝ) (cs : List Formula) :
    (∀ c ∈ expand cs, holds l c) ↔ ∀ c ∈ cs, holds l c := by
  simp only [expand, List.mem_flatMap]
  constructor
  · intro h c hc
    exact (holds_conjuncts l c).mpr fun d hd => h d ⟨c, hc, hd⟩
  · rintro h d ⟨c, hc, hd⟩
    exact (holds_conjuncts l c).mp (h c hc) d hd

theorem holds_conj (l : List ℝ) (cs : List Formula) :
    holds l (conj cs) ↔ ∀ c ∈ cs, holds l c := by
  induction cs with
  | nil => simp [conj, holds]
  | cons c cs ih => simp [conj, holds, ih]

theorem ev_squareSum (l : List ℝ) (ss : List ListPoly) : 0 ≤ ev l (squareSum ss) := by
  induction ss with
  | nil => simp [squareSum]
  | cons s ss ih =>
    simp only [squareSum, List.foldr_cons] at ih ⊢
    rw [ev_add, ev_mul]
    nlinarith [mul_self_nonneg (ev l s)]

theorem inequality_spec {c : Formula} {p : ListPoly} {strict : Bool}
    (h : inequality c = some (p, strict)) {l : List ℝ} (hc : holds l c) :
    0 ≤ ev l p ∧ (strict = true → 0 < ev l p) := by
  unfold inequality at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp only [holds, Cmp.toProp] at hc
  · exact ⟨hc, by simp⟩
  · exact ⟨hc.le, fun _ => hc⟩
  · rw [ev_neg]; exact ⟨by linarith, by simp⟩
  · rw [ev_neg]; exact ⟨by linarith, fun _ => by linarith⟩

theorem inequalitySum_spec {cs : List Formula} {l : List ℝ} (hcs : ∀ c ∈ cs, holds l c) :
    ∀ {ineqs : List (Nat × Nat)} {s : ListPoly} {st : Bool},
      inequalitySum cs ineqs = some (s, st) → 0 ≤ ev l s ∧ (st = true → 0 < ev l s)
  | [], s, st, h => by
    simp only [inequalitySum, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | (i, k) :: rest, s, st, h => by
    simp only [inequalitySum] at h
    split at h
    · rename_i p strict s' st' hp hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨c, hc, hcp⟩ := Option.bind_eq_some_iff.mp hp
      have hmem := List.mem_of_getElem? hc
      obtain ⟨h0, h1⟩ := inequality_spec hcp (hcs c hmem)
      obtain ⟨r0, r1⟩ := inequalitySum_spec hcs hr
      rw [ev_add, ev_smul]
      have hk : (0 : ℝ) ≤ (k : Int) := by exact_mod_cast Nat.zero_le k
      refine ⟨by positivity, fun hst => ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hst
      rcases hst with hst | ⟨hs, hk'⟩
      · have := r1 hst; nlinarith
      · have hk'' : (0 : ℝ) < (k : Int) := by exact_mod_cast hk'
        have := h1 hs; nlinarith
    · cases h

theorem equalitySum_spec {cs : List Formula} {l : List ℝ} (hcs : ∀ c ∈ cs, holds l c) :
    ∀ {eqs : List (Nat × ListPoly)} {e : ListPoly}, equalitySum cs eqs = some e → ev l e = 0
  | [], e, h => by simp only [equalitySum, Option.some.injEq] at h; subst h; simp
  | (j, μ) :: rest, e, h => by
    simp only [equalitySum] at h
    split at h
    · rename_i e' s hp hr
      cases h
      obtain ⟨c, hc, hce⟩ := Option.bind_eq_some_iff.mp hp
      have hmem := List.mem_of_getElem? hc
      have he : ev l e' = 0 := by
        have hc' := hcs c hmem
        cases c with
        | atom p cmp =>
          cases cmp <;> simp only [equality, Option.some.injEq, reduceCtorEq] at hce
          subst hce
          simpa [holds, Cmp.toProp] using hc'
        | _ => simp [equality] at hce
      rw [ev_add, ev_mul, he, equalitySum_spec hcs hr]; ring
    · cases h

theorem Leaf.check_sound {cs : List Formula} {r : Leaf} (h : r.check cs = true) (l : List ℝ) :
    ¬ ∀ c ∈ cs, holds l c := by
  intro hcs
  cases r with
  | absurd i =>
    simp only [Leaf.check] at h
    split at h
    · rename_i hi
      exact hcs _ (List.mem_of_getElem? hi)
    · cases h
  | constant i =>
    simp only [Leaf.check] at h
    split at h
    · rename_i p c hi
      split at h
      · rename_i v hv
        have hp := hcs _ (List.mem_of_getElem? hi)
        simp only [holds, ← ev_normalize l p, ev_constVal hv, ← evalCmp_correct] at hp
        simp [hp] at h
      · cases h
    · cases h
  | clash i j =>
    simp only [Leaf.check] at h
    split at h
    · rename_i p c q d hi hj
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      have hp := hcs _ (List.mem_of_getElem? hi)
      have hq := hcs _ (List.mem_of_getElem? hj)
      simp only [holds] at hp hq
      have hpq : ev l q = ev l p := by rw [← ev_normalize l q, ← h.1, ev_normalize]
      rw [hpq] at hq
      have := h.2 (realSign (ev l p)) (realSign_mem _)
      have hs := sameSign_realSign (ev l p)
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at this
      rcases this with h' | h'
      · exact _root_.absurd ((evalCmp_correct c _).mpr ((hs.cmp c).mpr hp)) (by simp [h'])
      · exact _root_.absurd ((evalCmp_correct d _).mpr ((hs.cmp d).mpr hq)) (by simp [h'])
    · cases h
  | combine ineqs eqs squares =>
    simp only [Leaf.check] at h
    split at h
    · rename_i s strict e hi he
      split at h
      · rename_i v hv
        have hval := ev_constVal hv l
        rw [ev_normalize, ev_add, ev_add] at hval
        obtain ⟨i0, i1⟩ := inequalitySum_spec hcs hi
        have e0 := equalitySum_spec hcs he
        have s0 := ev_squareSum l squares
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h | ⟨hs, h⟩
        · have : (v : ℝ) < 0 := by exact_mod_cast h
          linarith
        · have : (v : ℝ) ≤ 0 := by exact_mod_cast h
          have := i1 hs
          linarith
      · cases h
    · cases h

theorem exists_append (ρ' : Fin (n + 1) → ℝ) : ∃ ρ x, ρ' = append ρ x := by
  refine ⟨fun i => ρ' i.castSucc, ρ' (Fin.last n), funext fun i => ?_⟩
  unfold append
  split
  · rfl
  · rename_i h
    congr
    exact Fin.ext (by have := i.isLt; simp; omega)

namespace Kernel

/-- `refute_sound`: an accepted refutation leaves no point satisfying every
conjunct. -/
theorem refute_sound {budget : Budget} :
    ∀ {n : Nat} {cs : List Formula} {r : Refutation}, refute budget n cs r = true →
      ∀ ρ : Fin n → ℝ, ¬ ∀ c ∈ cs, holds (List.ofFn ρ) c
  | _, cs, .leaf rule, h, ρ => Leaf.check_sound h _
  | n, cs, .branch i left right, h, ρ => by
    simp only [refute] at h
    split at h
    · rename_i p q hi
      simp only [Bool.and_eq_true] at h
      intro hcs
      have hor := hcs _ (List.mem_of_getElem? hi)
      have hset : ∀ a, holds (List.ofFn ρ) a → ∀ c ∈ cs.set i a, holds (List.ofFn ρ) c :=
        fun a ha c hc => (List.mem_or_eq_of_mem_set hc).elim (hcs c) (· ▸ ha)
      rcases hor with hp | hq
      · exact refute_sound h.1 ρ ((holds_expand _ _).mpr (hset p hp))
      · exact refute_sound h.2 ρ ((holds_expand _ _).mpr (hset q hq))
    · cases h
  | 0, cs, .elim rest, h, ρ => by simp [refute] at h
  | n + 1, cs, .elim rest, h, ρ' => by
    simp only [refute] at h
    split at h
    · rename_i χ hχ
      intro hcs
      obtain ⟨ρ, x, rfl⟩ := exists_append ρ'
      have hc : RealFormula.Kernel.Body.toProp (conj cs) (append ρ x) := by
        rw [toProp_iff_holds, holds_conj]; exact hcs
      have hx := (elim_sound hχ ρ).mpr ⟨x, hc⟩
      rw [toProp_iff_holds] at hx
      refine refute_sound h ρ ((holds_expand _ _).mpr fun c hc' => ?_)
      simp only [List.mem_singleton] at hc'
      subst hc'
      rw [holds_nnf]; simp only [↓reduceIte]
      exact hx
    · cases h

/-- `checkRefute_sound`: an accepted refutation of `∃ x, φ`. -/
theorem checkRefute_sound {n : Nat} {φ : Formula} {r : Refutation} {budget : Budget}
    (h : checkRefute n φ r budget = true) (ρ : Fin n → ℝ) :
    ¬ ∃ x, RealFormula.Kernel.Body.toProp φ (append ρ x) := by
  simp only [checkRefute, Bool.and_eq_true] at h
  replace h := h.2
  rintro ⟨x, hx⟩
  refine refute_sound h (append ρ x) ((holds_expand _ _).mpr fun c hc => ?_)
  simp only [List.mem_singleton] at hc
  subst hc
  rw [holds_nnf]; simp only [↓reduceIte]
  exact (toProp_iff_holds φ _).mp hx

/-- An accepted refutation of the negation proves the matrix everywhere. -/
theorem proveForall_sound {n : Nat} {φ : Formula} {r : Refutation} {budget : Budget}
    (h : proveForall n φ r budget = true) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp φ ρ := by
  simp only [proveForall, Bool.and_eq_true] at h
  replace h := h.2
  by_contra hφ
  refine refute_sound h ρ ((holds_expand _ _).mpr fun c hc => ?_)
  simp only [List.mem_singleton] at hc
  subst hc
  rw [holds_nnf]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact fun h => hφ ((toProp_iff_holds φ ρ).mpr h)

theorem prenexToProp_forall {N : Nat} {φ : Formula}
    (H : ∀ ρ : Fin N → ℝ, RealFormula.Kernel.Body.toProp φ ρ) :
    ∀ (qs : List Quantifier) (n : Nat), (∀ q ∈ qs, q = .forallReal) → n + qs.length = N →
      ∀ ρ : Fin n → ℝ, prenexToProp n qs φ ρ
  | [], n, _, hN, ρ => by subst hN; exact H ρ
  | q :: qs, n, hq, hN, ρ => by
    rw [hq q (.head _)]
    exact fun x => prenexToProp_forall H qs (n + 1) (fun q hq' => hq q (.tail _ hq'))
      (by simp at hN; omega) _

theorem refuteSentence_sound {qs : List Quantifier} {φ : Formula} {r : Refutation}
    {budget : Budget} (h : refuteSentence qs φ r budget = true) (ρ : Fin 0 → ℝ) :
    prenexToProp 0 qs φ ρ := by
  simp only [refuteSentence, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact prenexToProp_forall (proveForall_sound h.2) qs 0 h.1 (by simp) ρ

end Kernel

/-- A refutation of the negated matrix proves a universal sentence. -/
theorem refuteSentence_correct {p : Sentence} {r : Refutation} {budget : Budget}
    (h : Kernel.refuteSentence (kernelParts p).1 (kernelParts p).2 r budget = true)
    (ρ : Fin 0 → ℝ) : p.toProp ρ :=
  (kernelParts_correct p ρ).mpr (Kernel.refuteSentence_sound h ρ)

end Hex.VirtualSubst
