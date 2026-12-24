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

/-- `nnf true φ` is equivalent to `φ`, and `nnf false φ` to its negation. -/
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
  | iff p q ihp ihq =>
    cases pos <;> simp [nnf, holds, ihp, ihq]
    tauto

/-- Flattening conjunctions with `expand` preserves the truth of the conjunct list: every
member of `expand cs` holds exactly when every member of `cs` holds. -/
theorem holds_expand (l : List ℝ) (cs : List Formula) :
    (∀ c ∈ expand cs, holds l c) ↔ ∀ c ∈ cs, holds l c := by
  simp only [expand, List.mem_flatMap]
  constructor
  · intro h c hc
    exact (holds_conjuncts l c).mpr fun d hd => h d ⟨c, hc, hd⟩
  · rintro h d ⟨c, hc, hd⟩
    exact (holds_conjuncts l c).mp (h c hc) d hd

/-- The conjunction `conj cs` holds exactly when every member of `cs` holds. -/
theorem holds_conj (l : List ℝ) (cs : List Formula) :
    holds l (conj cs) ↔ ∀ c ∈ cs, holds l c := by
  induction cs with
  | nil => simp [conj, holds]
  | cons c cs ih => simp [conj, holds, ih]

/-- A sum of squares `squareSum ss` is nonnegative at every point. -/
theorem ev_squareSum (l : List ℝ) (ss : List ListPoly) : 0 ≤ ev l (squareSum ss) := by
  rw [squareSum, ev_mergeRows, List.map_map]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
  simp only [Function.comp_apply, ev_mul]
  exact mul_self_nonneg _

/-- If the conjunct `c` reads as the inequality premise `p ≥ 0` or `p > 0`
(`inequality c = some (p, strict)`) and `c` holds, then `p` is nonnegative, and
positive when `strict`. -/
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

/-- At a point satisfying every conjunct, the rows `λᵢ*pᵢ` of the inequality part of a
combination sum to a nonnegative value, which is positive when the returned strictness
flag is set. -/
theorem inequalityRows_spec {cs : List Formula} {l : List ℝ} (hcs : ∀ c ∈ cs, holds l c) :
    ∀ {ineqs : List (Nat × Nat)} {rs : List ListPoly} {st : Bool},
      inequalityRows cs ineqs = some (rs, st) →
        0 ≤ (rs.map (ev l)).sum ∧ (st = true → 0 < (rs.map (ev l)).sum)
  | [], rs, st, h => by
    simp only [inequalityRows, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | (i, k) :: rest, rs, st, h => by
    simp only [inequalityRows] at h
    split at h
    · rename_i p strict s' st' hp hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨c, hc, hcp⟩ := Option.bind_eq_some_iff.mp hp
      have hmem := List.mem_of_getElem? hc
      obtain ⟨h0, h1⟩ := inequality_spec hcp (hcs c hmem)
      obtain ⟨r0, r1⟩ := inequalityRows_spec hcs hr
      rw [List.map_cons, List.sum_cons, ev_smul]
      have hk : (0 : ℝ) ≤ (k : Int) := by exact_mod_cast Nat.zero_le k
      refine ⟨by positivity, fun hst => ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hst
      rcases hst with hst | ⟨hs, hk'⟩
      · have := r1 hst; nlinarith
      · have hk'' : (0 : ℝ) < (k : Int) := by exact_mod_cast hk'
        have := h1 hs; nlinarith
    · cases h

/-- At a point satisfying every conjunct, the inequality part `inequalitySum` of a
combination is nonnegative, and positive when its strictness flag is set. -/
theorem inequalitySum_spec {cs : List Formula} {l : List ℝ} (hcs : ∀ c ∈ cs, holds l c) :
    ∀ {ineqs : List (Nat × Nat)} {s : ListPoly} {st : Bool},
      inequalitySum cs ineqs = some (s, st) → 0 ≤ ev l s ∧ (st = true → 0 < ev l s) := by
  intro ineqs s st h
  obtain ⟨⟨rs, st'⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [ev_mergeRows]
  exact inequalityRows_spec hcs hr

/-- At a point satisfying every conjunct, the rows `μⱼ*eⱼ` of the equality part of a
combination sum to zero. -/
theorem equalityRows_spec {cs : List Formula} {l : List ℝ} (hcs : ∀ c ∈ cs, holds l c) :
    ∀ {eqs : List (Nat × ListPoly)} {rs : List ListPoly},
      equalityRows cs eqs = some rs → (rs.map (ev l)).sum = 0
  | [], rs, h => by simp only [equalityRows, Option.some.injEq] at h; subst h; simp
  | (j, μ) :: rest, rs, h => by
    simp only [equalityRows] at h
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
      rw [List.map_cons, List.sum_cons, ev_mul, he, equalityRows_spec hcs hr]; ring
    · cases h

/-- At a point satisfying every conjunct, the equality part `equalitySum` of a
combination vanishes. -/
theorem equalitySum_spec {cs : List Formula} {l : List ℝ} (hcs : ∀ c ∈ cs, holds l c) :
    ∀ {eqs : List (Nat × ListPoly)} {e : ListPoly}, equalitySum cs eqs = some e → ev l e = 0 := by
  intro eqs e h
  obtain ⟨rs, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [ev_mergeRows]
  exact equalityRows_spec hcs hr

/-- If the conjunct `c` reads as a product factor `p` (`factor c = some (p, strict)`) and
`c` holds, then `p` is nonnegative, and positive when `strict`. -/
theorem factor_spec {c : Formula} {p : ListPoly} {strict : Bool}
    (h : factor c = some (p, strict)) {l : List ℝ} (hc : holds l c) :
    0 ≤ ev l p ∧ (strict = true → 0 < ev l p) := by
  unfold factor at h
  split at h
  · rename_i q
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [holds, Cmp.toProp] at hc
    rw [ev_mul]
    exact ⟨mul_self_nonneg _, fun _ => mul_self_pos.mpr hc⟩
  · exact inequality_spec h hc

/-- Evaluation of `prodList ps` is the product of the evaluations of `ps`. -/
theorem ev_prodList (l : List ℝ) : ∀ ps : List ListPoly, ev l (prodList ps) = (ps.map (ev l)).prod
  | [] => by cases l <;> simp [prodList, MvPoly.Kernel.evalMono]
  | [p] => by simp [prodList]
  | p :: q :: ps => by
    rw [show prodList (p :: q :: ps) = ListPoly.mul p (prodList (q :: ps)) from rfl, ev_mul,
      ev_prodList l (q :: ps)]
    simp

/-- At a point satisfying every conjunct, the factors returned by `factorList` are
nonnegative, and all positive when the returned strictness flag is set. -/
theorem factorList_spec {cs : List Formula} {l : List ℝ} (hcs : ∀ c ∈ cs, holds l c) :
    ∀ {is : List Nat} {ps : List ListPoly} {st : Bool}, factorList cs is = some (ps, st) →
      (∀ p ∈ ps, 0 ≤ ev l p) ∧ (st = true → ∀ p ∈ ps, 0 < ev l p)
  | [], ps, st, h => by
    simp only [factorList, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | i :: rest, ps, st, h => by
    simp only [factorList] at h
    split at h
    · rename_i p s ps' st' hp hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨c, hc, hcp⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨h0, h1⟩ := factor_spec hcp (hcs c (List.mem_of_getElem? hc))
      obtain ⟨r0, r1⟩ := factorList_spec hcs hr
      refine ⟨fun q hq => ?_, fun hst q hq => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact h0
        · exact r0 q hq
      · simp only [Bool.and_eq_true] at hst
        rcases List.mem_cons.mp hq with rfl | hq
        · exact h1 hst.1
        · exact r1 hst.2 q hq
    · cases h

/-- At a point satisfying every conjunct, the value of a Positivstellensatz product is
nonnegative, and positive when its strictness flag is set. -/
theorem Product.value_spec {cs : List Formula} {l : List ℝ} (hcs : ∀ c ∈ cs, holds l c)
    {t : Product} {p : ListPoly} {st : Bool} (h : t.value cs = some (p, st)) :
    0 ≤ ev l p ∧ (st = true → 0 < ev l p) := by
  simp only [Product.value] at h
  split at h
  · rename_i ps st' hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨f0, f1⟩ := factorList_spec hcs hf
    rw [ev_smul, ev_prodList, List.map_append, List.prod_append]
    have hsq : 0 ≤ ((t.squares.map fun s => ListPoly.mul s s).map (ev l)).prod := by
      apply List.prod_nonneg
      intro x hx
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
      obtain ⟨s, _, rfl⟩ := hx
      rw [ev_mul]; exact mul_self_nonneg _
    have hf0 : 0 ≤ (ps.map (ev l)).prod := List.prod_nonneg fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact f0 q hq
    have hw : (0 : ℝ) ≤ ((t.weight : Int) : ℝ) := by exact_mod_cast Nat.zero_le _
    refine ⟨by positivity, fun hst => ?_⟩
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hst
    obtain ⟨⟨hs, he⟩, hpos⟩ := hst
    have hw' : (0 : ℝ) < ((t.weight : Int) : ℝ) := by exact_mod_cast hpos
    have hp : 0 < (ps.map (ev l)).prod := List.prod_pos fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact f1 hs q hq
    simp only [he, List.map_nil, List.prod_nil, mul_one]
    positivity
  · cases h

/-- At a point satisfying every conjunct, each product value returned by `productValues`
is nonnegative, and positive when its strictness flag is set. -/
theorem productValues_spec {cs : List Formula} {l : List ℝ} (hcs : ∀ c ∈ cs, holds l c) :
    ∀ {terms : List Product} {vs : List (ListPoly × Bool)}, productValues cs terms = some vs →
      ∀ v ∈ vs, 0 ≤ ev l v.1 ∧ (v.2 = true → 0 < ev l v.1)
  | [], vs, h => by simp only [productValues, Option.some.injEq] at h; subst h; simp
  | t :: ts, vs, h => by
    simp only [productValues] at h
    split at h
    · rename_i v vs' hv hr
      simp only [Option.some.injEq] at h
      subst h
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Product.value_spec hcs hv
      · exact productValues_spec hcs hr w hw
    · cases h

/-- At a point satisfying every conjunct, the sum `productSum` of the product values is
nonnegative, and positive when some summand is strict. -/
theorem productSum_spec {cs : List Formula} {l : List ℝ} (hcs : ∀ c ∈ cs, holds l c)
    {terms : List Product} {s : ListPoly} {st : Bool} (h : productSum cs terms = some (s, st)) :
    0 ≤ ev l s ∧ (st = true → 0 < ev l s) := by
  simp only [productSum] at h
  split at h
  · rename_i vs hvs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hv := productValues_spec hcs hvs
    rw [ev_mergeRows, List.map_map]
    have h0 : ∀ x ∈ vs.map (ev l ∘ Prod.fst), 0 ≤ x := fun x hx => by
      obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hx; exact (hv v hv').1
    refine ⟨List.sum_nonneg h0, fun hst => ?_⟩
    obtain ⟨v, hv', hv2⟩ := List.any_eq_true.mp hst
    exact lt_of_lt_of_le ((hv v hv').2 hv2)
      (List.single_le_sum h0 _ (List.mem_map.mpr ⟨v, hv', rfl⟩))
  · cases h

/-- An accepted leaf rule leaves no point satisfying every conjunct. -/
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
    · rename_i c hi
      have hp := hcs _ (List.mem_of_getElem? hi)
      cases c with
      | atom p c =>
        simp only [failsConstant] at h
        split at h
        · rename_i v hv
          simp only [holds, ← ev_normalize l p, ev_constVal hv, ← evalCmp_correct] at hp
          simp [hp] at h
        · cases h
      | _ => simp [failsConstant] at h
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
  | psatz terms eqs =>
    simp only [Leaf.check] at h
    split at h
    · rename_i s strict e hi he
      split at h
      · rename_i v hv
        have hval := ev_constVal hv l
        rw [ev_normalize, ev_add] at hval
        obtain ⟨i0, i1⟩ := productSum_spec hcs hi
        have e0 := equalitySum_spec hcs he
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h | ⟨hs, h⟩
        · have : (v : ℝ) < 0 := by exact_mod_cast h
          linarith
        · have : (v : ℝ) ≤ 0 := by exact_mod_cast h
          have := i1 hs
          linarith
      · cases h
    · cases h

/-- Every valuation of `n + 1` variables extends a valuation of the first `n` by a value
of the last. -/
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
    · rename_i p q hi
      simp only [Bool.and_eq_true] at h
      intro hcs
      have hiff := hcs _ (List.mem_of_getElem? hi)
      have hset : ∀ a, holds (List.ofFn ρ) a → ∀ c ∈ cs.set i a, holds (List.ofFn ρ) c :=
        fun a ha c hc => (List.mem_or_eq_of_mem_set hc).elim (hcs c) (· ▸ ha)
      simp only [holds] at hiff
      by_cases hp : holds (List.ofFn ρ) p
      · exact refute_sound h.2 ρ ((holds_expand _ _).mpr (hset _ ⟨hiff.mp hp, hp⟩))
      · refine refute_sound h.1 ρ ((holds_expand _ _).mpr (hset _ ?_))
        simp only [holds, holds_nnf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hp, fun hq => hp (hiff.mpr hq)⟩
    · rename_i p hi
      simp only [Bool.and_eq_true] at h
      intro hcs
      have hne := hcs _ (List.mem_of_getElem? hi)
      have hset : ∀ a, holds (List.ofFn ρ) a → ∀ c ∈ cs.set i a, holds (List.ofFn ρ) c :=
        fun a ha c hc => (List.mem_or_eq_of_mem_set hc).elim (hcs c) (· ▸ ha)
      simp only [holds, Cmp.toProp] at hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact refute_sound h.1 ρ (hset _ (by simpa [holds, Cmp.toProp] using hlt))
      · exact refute_sound h.2 ρ (hset _ (by simpa [holds, Cmp.toProp] using hgt))
    · rename_i p hi
      simp only [Bool.and_eq_true] at h
      intro hcs
      have hge := hcs _ (List.mem_of_getElem? hi)
      have hset : ∀ a, holds (List.ofFn ρ) a → ∀ c ∈ cs.set i a, holds (List.ofFn ρ) c :=
        fun a ha c hc => (List.mem_or_eq_of_mem_set hc).elim (hcs c) (· ▸ ha)
      simp only [holds, Cmp.toProp] at hge
      rcases lt_or_eq_of_le hge with hlt | heq
      · exact refute_sound h.1 ρ (hset _ (by simpa [holds, Cmp.toProp] using hlt))
      · exact refute_sound h.2 ρ (hset _ (by simpa [holds, Cmp.toProp] using heq.symm))
    · rename_i p hi
      simp only [Bool.and_eq_true] at h
      intro hcs
      have hle := hcs _ (List.mem_of_getElem? hi)
      have hset : ∀ a, holds (List.ofFn ρ) a → ∀ c ∈ cs.set i a, holds (List.ofFn ρ) c :=
        fun a ha c hc => (List.mem_or_eq_of_mem_set hc).elim (hcs c) (· ▸ ha)
      simp only [holds, Cmp.toProp] at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact refute_sound h.1 ρ (hset _ (by simpa [holds, Cmp.toProp] using hlt))
      · exact refute_sound h.2 ρ (hset _ (by simpa [holds, Cmp.toProp] using heq))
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
  | 0, cs, .swap _ _, h, ρ => by simp [refute] at h
  | n + 1, cs, .swap j rest, h, ρ => by
    simp only [refute, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hj, hv⟩, h⟩ := h
    intro hcs
    obtain ⟨L, hL, hlen⟩ : ∃ L, L = swapList 0 j n (List.ofFn ρ) ∧ L.length = n + 1 :=
      ⟨_, rfl, by simp [length_swapList]⟩
    have hof : List.ofFn (fun i : Fin (n + 1) => L[i.1]'(by rw [hlen]; exact i.isLt)) = L :=
      List.ext_getElem (by rw [List.length_ofFn, hlen]) (fun i _ _ => by rw [List.getElem_ofFn])
    refine refute_sound h (fun i : Fin (n + 1) => L[i.1]'(by rw [hlen]; exact i.isLt)) ?_
    rw [hof]
    intro d hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    rw [holds_swapTo (by rw [hlen]; exact hj) (by rw [hlen]; omega) (by rw [hlen]; exact hv c hc),
      hL, swapList_swapList (by simpa using hj) (by simp)]
    exact hcs c hc

/-- An accepted refutation shows that `∃ x, φ` fails at every valuation of the `n` free
coordinates. -/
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

/-- If the matrix `φ` holds at every valuation of `N` variables, then for every purely
universal prefix `qs` and every `n` with `n + qs.length = N`, the prenex formula with prefix
`qs` and matrix `φ` holds at every valuation of the `n` free variables. -/
theorem prenexToProp_forall {N : Nat} {φ : Formula}
    (H : ∀ ρ : Fin N → ℝ, RealFormula.Kernel.Body.toProp φ ρ) :
    ∀ (qs : List Quantifier) (n : Nat), (∀ q ∈ qs, q = .forallReal) → n + qs.length = N →
      ∀ ρ : Fin n → ℝ, prenexToProp n qs φ ρ
  | [], n, _, hN, ρ => by subst hN; exact H ρ
  | q :: qs, n, hq, hN, ρ => by
    rw [hq q (.head _)]
    exact fun x => prenexToProp_forall H qs (n + 1) (fun q hq' => hq q (.tail _ hq'))
      (by simp at hN; omega) _

/-- If `refuteSentence` accepts a refutation of the negated matrix `φ`, then the prenex
sentence with the universal prefix `qs` and matrix `φ` holds. -/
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
