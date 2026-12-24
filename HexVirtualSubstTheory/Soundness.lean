/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory.Correct
public import HexVirtualSubstTheory.Gauss
public import HexVirtualSubstTheory.Order
public import HexVirtualSubstTheory.Restricted
public import HexVirtualSubstTheory.Simplify
public import HexRealFormulaTheory.Normalization

@[expose] public section

/-!
Equivalence theorems for the budgeted eliminators: the list-form kernel
entry points, their prefix composition, closed decision, and the public `QF`
and `Prenex` wrappers.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula

/-- The list of values of `append ρ x` is the list of values of `ρ` followed by `x`. -/
theorem ofFn_append (ρ : Fin n → ℝ) (x : ℝ) :
    List.ofFn (append ρ x) = List.ofFn ρ ++ [x] := by
  rw [List.ofFn_succ_last]
  congr 1
  · apply List.ofFn_inj.mpr
    funext i; simp [append]
  · simp [append]

/-- When `Formula.offending? n 2 φ` finds no atom, every atom of `φ` has degree at most two in
coordinate `n`. -/
theorem bounded_of_offending {n : Nat} {φ : Formula} (h : Formula.offending? n 2 φ = none) :
    Bounded n φ := by
  intro p hp
  unfold Formula.offending? at h
  have h' := Option.map_eq_none_iff.mp h
  have := List.find?_eq_none.mp h' p hp
  simpa using this

namespace Kernel

/-- Normalizing the atom polynomials preserves truth at every point. -/
theorem holds_normalizeAtoms (l : List ℝ) (φ : Formula) :
    holds l (Formula.normalizeAtoms φ) ↔ holds l φ := by
  induction φ with
  | atom p c => simp only [Formula.normalizeAtoms, holds, ev_normalize]
  | tt | ff => rfl
  | not p ih => simp only [Formula.normalizeAtoms, holds, ih]
  | and p q ihp ihq => simp only [Formula.normalizeAtoms, holds, ihp, ihq]
  | or p q ihp ihq => simp only [Formula.normalizeAtoms, holds, ihp, ihq]
  | iff p q ihp ihq => simp only [Formula.normalizeAtoms, holds, ihp, ihq]

/-- A successful budgeted substitution `substituteWithin` returns `substitute n t φ`. -/
theorem substituteWithin_eq {n : Nat} {t : Point} {cap : Nat} :
    ∀ {φ : Formula} {terms : Nat} {ψ : Formula} {terms' : Nat},
      Kernel.substituteWithin n t cap φ terms = some (ψ, terms') → ψ = substitute n t φ
  | .atom p c, terms, ψ, terms', h => by
    simp only [Kernel.substituteWithin] at h
    split at h
    · cases h
    · cases h; rfl
  | .tt, _, _, _, h => by cases h; rfl
  | .ff, _, _, _, h => by cases h; rfl
  | .not p, terms, ψ, terms', h => by
    simp only [Kernel.substituteWithin] at h
    split at h
    · rename_i f k hp
      cases h
      rw [substituteWithin_eq hp]; rfl
    · cases h
  | .and p q, terms, ψ, terms', h => by
    simp only [Kernel.substituteWithin] at h
    split at h
    · rename_i f k hp
      split at h
      · rename_i g k' hq
        cases h
        rw [substituteWithin_eq hp, substituteWithin_eq hq]; rfl
      · cases h
    · cases h
  | .or p q, terms, ψ, terms', h | .iff p q, terms, ψ, terms', h => by
    simp only [Kernel.substituteWithin] at h
    split at h
    · rename_i f k hp
      split at h
      · rename_i g k' hq
        cases h
        rw [substituteWithin_eq hp, substituteWithin_eq hq]; rfl
      · cases h
    · cases h

/-- A successful `disjuncts` returns the disjuncts `guard ∧ φ[t/x]` for the test points `pts`, in
order. -/
theorem disjuncts_eq {n : Nat} {φ : Formula} {budget : Budget} :
    ∀ {pts : List TestPoint} {nodes terms : Nat} {ds : List Formula},
      Kernel.disjuncts n φ budget pts nodes terms = .success ds →
        ds = pts.map fun t => mkAnd t.guard (substitute n t.point φ)
  | [], _, _, _, h => by cases h; rfl
  | t :: ts, nodes, terms, ds, h => by
    unfold Kernel.disjuncts at h
    split at h
    · cases h
    rename_i s k hs
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · rename_i ds' h'
      cases h
      rw [disjuncts_eq h', List.map_cons, substituteWithin_eq hs]
    · cases h

/-- If `elimCore n` succeeds, its input has arity `n + 1`, and its output is either a Gauss
elimination of the normalized input or, when the normalized input is bounded in coordinate `n`,
the disjunction of its guarded substitutions over `elimSet`. -/
theorem elimCore_eq {n : Nat} {φ ψ : Formula} {budget : Budget} {neg : Bool}
    (h : Kernel.elimCore n φ budget neg = .success ψ) :
    φ.Valid (n + 1) ∧
      ((∃ fits, Gauss.eliminate? n budget.maxTerms fits (Formula.normalizeAtoms φ) = some ψ) ∨
        (Bounded n (Formula.normalizeAtoms φ) ∧
          ψ = eliminateAt n (Kernel.elimSet n (Formula.normalizeAtoms φ)) (Formula.normalizeAtoms φ))) := by
  unfold Kernel.elimCore at h
  split at h
  · cases h
  · rename_i hv
    refine ⟨not_not.mp hv, ?_⟩
    dsimp only at h
    split at h
    · rename_i ψ' hpiv
      cases h
      split at hpiv
      · exact .inl ⟨_, hpiv⟩
      · cases hpiv
    · split at h
      · cases h
      · rename_i hoff
        split at h
        · cases h
        · split at h
          · rename_i ds hds
            cases h
            exact .inr ⟨bounded_of_offending hoff, by rw [disjuncts_eq hds]; rfl⟩
          · cases h

/-- A successful `checkSize` returns its argument unchanged. -/
theorem checkSize_eq {budget : Budget} {ψ χ : Formula}
    (h : Kernel.checkSize budget ψ = .success χ) : χ = ψ := by
  unfold Kernel.checkSize at h
  split_ifs at h
  cases h; rfl

/-- A successful `elimCore` output holds at `ρ` exactly when the input holds at `ρ` extended by some
real `x`: it eliminates `∃ x`. -/
theorem elimCore_sound {n : Nat} {φ ψ : Formula} {budget : Budget} {neg : Bool}
    (h : Kernel.elimCore n φ budget neg = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ ∃ x, RealFormula.Kernel.Body.toProp φ (append ρ x) := by
  have hl : (List.ofFn ρ).length = n := List.length_ofFn
  simp only [toProp_iff_holds, ofFn_append, ← holds_normalizeAtoms _ φ]
  obtain ⟨-, ⟨fits, hp⟩ | ⟨hb, rfl⟩⟩ := elimCore_eq h
  · have hp' : Gauss.eliminate? (List.ofFn ρ).length budget.maxTerms fits
        (Formula.normalizeAtoms φ) = some ψ := by rw [hl]; exact hp
    exact (Gauss.eliminate?_correct _ hp').symm
  · have := elimSet_correct (List.ofFn ρ) _ (by rw [hl]; exact hb)
    simp only [List.length_ofFn] at this
    exact this.symm

/-- A successful list-form elimination of the last coordinate is equivalent to `∃ x, φ` at
every valuation of the remaining `n` coordinates. -/
theorem elim_sound {n : Nat} {φ ψ : Formula} {budget : Budget}
    (h : Kernel.elim n φ budget = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ ∃ x, RealFormula.Kernel.Body.toProp φ (append ρ x) := by
  unfold Kernel.elim at h
  split at h
  · rename_i ψ' h'
    rw [checkSize_eq h, toProp_iff_holds, holds_simplify, ← toProp_iff_holds]
    exact elimCore_sound h' ρ
  · cases h

/-- A successful `elimForall` output holds at `ρ` exactly when the input holds at `ρ` extended by
every real `x`. -/
theorem elimForall_sound {n : Nat} {φ ψ : Formula} {budget : Budget}
    (h : Kernel.elimForall n φ budget = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ ∀ x, RealFormula.Kernel.Body.toProp φ (append ρ x) := by
  unfold Kernel.elimForall at h
  split at h
  · rename_i ψ' h'
    rw [checkSize_eq h]
    rw [toProp_iff_holds, holds_simplify, holds_mkNot, ← toProp_iff_holds, elimCore_sound h' ρ]
    simp [RealFormula.Kernel.Body.toProp]
  · cases h

/-- Interpretation of a list-form prefix over a matrix of arity `n + qs.length`. -/
def prenexToProp : (n : Nat) → List Quantifier → Formula → (Fin n → ℝ) → Prop
  | _, [], φ, ρ => RealFormula.Kernel.Body.toProp φ ρ
  | n, .existsReal :: qs, φ, ρ => ∃ x, prenexToProp (n + 1) qs φ (append ρ x)
  | n, .forallReal :: qs, φ, ρ => ∀ x, prenexToProp (n + 1) qs φ (append ρ x)

/-- A successful single-quantifier elimination `Kernel.elimQuant q` is equivalent to the input under
the prefix `[q]`. -/
theorem elimQuant_correct {q : Quantifier} {n : Nat} {φ ψ : Formula} {budget : Budget}
    (h : Kernel.elimQuant q n φ budget = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ prenexToProp n [q] φ ρ := by
  cases q
  · exact elim_sound h ρ
  · exact elimForall_sound h ρ

/-- If `φ` under the prefix `qs` and `φ'` under the prefix `qs'` are equivalent at every valuation
of `n + 1` coordinates, they stay equivalent after prepending `q` to both prefixes. -/
theorem prenexToProp_cons (q : Quantifier) (n : Nat) (qs : List Quantifier) (φ φ' : Formula)
    (ρ : Fin n → ℝ)
    (h : ∀ ρ' : Fin (n + 1) → ℝ, prenexToProp (n + 1) qs φ ρ' ↔ prenexToProp (n + 1) qs' φ' ρ') :
    prenexToProp n (q :: qs) φ ρ ↔ prenexToProp n (q :: qs') φ' ρ := by
  cases q
  · exact exists_congr fun x => h _
  · exact forall_congr' fun x => h _

/-- Formulas equivalent under the prefixes `B` and `B'` at every valuation of arity `n + A.length`
stay equivalent under `A ++ B` and `A ++ B'`. -/
theorem prenexToProp_append {B B' : List Quantifier} {φ φ' : Formula} :
    ∀ (A : List Quantifier) (n : Nat) (ρ : Fin n → ℝ),
      (∀ m, m = n + A.length → ∀ ρ' : Fin m → ℝ,
        prenexToProp m B φ ρ' ↔ prenexToProp m B' φ' ρ') →
      (prenexToProp n (A ++ B) φ ρ ↔ prenexToProp n (A ++ B') φ' ρ)
  | [], n, ρ, h => h n (by simp) ρ
  | q :: A, n, ρ, h =>
    prenexToProp_cons q n (A ++ B) φ φ' ρ fun ρ' =>
      prenexToProp_append A (n + 1) ρ' fun m hm => h m (by simp at hm ⊢; omega)

/-- A block of `b` existential quantifiers holds at `ρ` exactly when the matrix holds at `ρ`
followed by some list of `b` reals. -/
theorem prenexToProp_replicate_exists : ∀ (b n : Nat) (φ : Formula) (ρ : Fin n → ℝ),
    prenexToProp n (List.replicate b .existsReal) φ ρ ↔
      ∃ w : List ℝ, w.length = b ∧ holds (List.ofFn ρ ++ w) φ
  | 0, n, φ, ρ => by
    simp only [List.replicate, prenexToProp, toProp_iff_holds]
    constructor
    · intro h; exact ⟨[], rfl, by simpa using h⟩
    · rintro ⟨w, hw, h⟩
      rw [List.length_eq_zero_iff.mp hw] at h
      simpa using h
  | b + 1, n, φ, ρ => by
    simp only [List.replicate, prenexToProp, prenexToProp_replicate_exists b (n + 1), ofFn_append]
    constructor
    · rintro ⟨x, w, hw, h⟩
      exact ⟨x :: w, by simp [hw], by simpa using h⟩
    · rintro ⟨w, hw, h⟩
      match w, hw with
      | x :: w, hw => exact ⟨x, w, by simpa using hw, by simpa using h⟩

/-- A block of `b` universal quantifiers holds at `ρ` exactly when the matrix holds at `ρ` followed
by every list of `b` reals. -/
theorem prenexToProp_replicate_forall : ∀ (b n : Nat) (φ : Formula) (ρ : Fin n → ℝ),
    prenexToProp n (List.replicate b .forallReal) φ ρ ↔
      ∀ w : List ℝ, w.length = b → holds (List.ofFn ρ ++ w) φ
  | 0, n, φ, ρ => by
    simp only [List.replicate, prenexToProp, toProp_iff_holds]
    constructor
    · intro h w hw
      rw [List.length_eq_zero_iff.mp hw]
      simpa using h
    · intro h; simpa using h [] rfl
  | b + 1, n, φ, ρ => by
    simp only [List.replicate, prenexToProp, prenexToProp_replicate_forall b (n + 1), ofFn_append]
    constructor
    · intro h w hw
      match w, hw with
      | x :: w, hw => simpa using h x w (by simpa using hw)
    · intro h x w hw
      simpa using h (x :: w) (by simp [hw])

/-- Exchanging two coordinates of one block of like quantifiers. -/
theorem prenexToProp_exchange (q : Quantifier) {n b j t : Nat} {φ : Formula}
    (hφ : φ.Valid (n + b + 1)) (hj : n ≤ j) (hj' : j ≤ n + b) (ht : n ≤ t) (ht' : t ≤ n + b)
    (ρ : Fin n → ℝ) :
    prenexToProp n (List.replicate (b + 1) q) (Formula.swapTo j t φ) ρ ↔
      prenexToProp n (List.replicate (b + 1) q) φ ρ := by
  have key : ∀ w : List ℝ, w.length = b + 1 →
      (holds (List.ofFn ρ ++ w) (Formula.swapTo j t φ) ↔
        holds (List.ofFn ρ ++ swapList 0 (j - n) (t - n) w) φ) := by
    intro w hw
    have hl : (List.ofFn ρ ++ w).length = n + b + 1 := by simp [hw]; omega
    rw [holds_swapTo (by omega) (by omega) (by rw [hl]; exact hφ),
      swapList_append _ _ (by simp; omega) (by simp; omega)]
    simp only [List.length_ofFn]
  have hlen : ∀ w : List ℝ, w.length = b + 1 →
      (swapList 0 (j - n) (t - n) w).length = b + 1 :=
    fun w hw => by rw [length_swapList, hw]
  have hinv : ∀ w : List ℝ, w.length = b + 1 →
      swapList 0 (j - n) (t - n) (swapList 0 (j - n) (t - n) w) = w :=
    fun w hw => swapList_swapList (by omega) (by omega)
  cases q
  · rw [prenexToProp_replicate_exists, prenexToProp_replicate_exists]
    constructor
    · rintro ⟨w, hw, h⟩
      exact ⟨_, hlen w hw, (key w hw).mp h⟩
    · rintro ⟨w, hw, h⟩
      refine ⟨_, hlen w hw, (key _ (hlen w hw)).mpr ?_⟩
      rwa [hinv w hw]
  · rw [prenexToProp_replicate_forall, prenexToProp_replicate_forall]
    constructor
    · intro h w hw
      have := (key _ (hlen w hw)).mp (h _ (hlen w hw))
      rwa [hinv w hw] at this
    · intro h w hw
      exact (key w hw).mpr (h _ (hlen w hw))

/-- Exchanging a coordinate of one block of like quantifiers with its last. -/
theorem prenexToProp_swap (q : Quantifier) {n b j : Nat} {φ : Formula}
    (hφ : φ.Valid (n + b + 1)) (hj : n ≤ j) (hj' : j ≤ n + b) (ρ : Fin n → ℝ) :
    prenexToProp n (List.replicate (b + 1) q) (Formula.swapTo j (n + b) φ) ρ ↔
      prenexToProp n (List.replicate (b + 1) q) φ ρ :=
  prenexToProp_exchange q hφ hj hj' (by omega) le_rfl ρ

/-- A successful `elimFirst` returns a candidate `j` from `cands` and the result of eliminating
coordinate `m` after moving coordinate `j` to it. -/
theorem elimFirst_spec {q : Quantifier} {m : Nat} {φ : Formula} {budget : Budget}
    {name : Nat → Nat} : ∀ {cands : List Nat} {j : Nat} {ψ : Formula},
      Kernel.elimFirst q m φ budget name cands = .success (j, ψ) →
        j ∈ cands ∧ Kernel.elimQuant q m (Formula.swapTo j m φ) budget = .success ψ
  | [], j, ψ, h => by simp [Kernel.elimFirst] at h
  | i :: is, j, ψ, h => by
    simp only [Kernel.elimFirst] at h
    cases h1 : Kernel.elimQuant q m (Formula.swapTo i m φ) budget with
    | success χ =>
      simp only [h1, ElimResult.success.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.mem_cons_self .., h1⟩
    | declined r =>
      simp only [h1] at h
      cases h2 : Kernel.elimFirst q m φ budget name is with
      | success x =>
        simp only [h2, ElimResult.success.injEq] at h
        subst h
        obtain ⟨hi, h3⟩ := elimFirst_spec h2
        exact ⟨List.mem_cons_of_mem _ hi, h3⟩
      | declined r' => simp [h2] at h

/-- A member of `Order.insert x ys` is `x` or a member of `ys`. -/
theorem mem_insert {x y : (Nat × Nat × Nat) × Nat} :
    ∀ {ys : List ((Nat × Nat × Nat) × Nat)}, y ∈ Order.insert x ys → y = x ∨ y ∈ ys
  | [], h => by simp [Order.insert] at h; exact .inl h
  | z :: zs, h => by
    simp only [Order.insert] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr (List.mem_cons_self ..)
      · rcases mem_insert h with rfl | h
        · exact .inl rfl
        · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inl rfl
      · exact .inr h

/-- Every entry of the ranked insertion of the candidates `cs` has its coordinate in `cs`. -/
theorem mem_foldr_insert (rank : Nat → Nat × Nat × Nat) :
    ∀ (cs : List Nat) {y : (Nat × Nat × Nat) × Nat},
      y ∈ cs.foldr (fun j acc => Order.insert (rank j, j) acc) [] → y.2 ∈ cs
  | [], y, h => by simp at h
  | c :: cs, y, h => by
    simp only [List.foldr_cons] at h
    rcases mem_insert h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_foldr_insert rank cs h)

/-- Every candidate for a block starting at `n` with innermost coordinate `n + b` lies in
`[n, n + b]`. -/
theorem mem_candidates {q : Quantifier} {n b : Nat} {slots : List Nat} {φ : Formula}
    {budget : Budget} {j : Nat} (h : j ∈ Kernel.candidates q n b slots φ budget) :
    n ≤ j ∧ j ≤ n + b := by
  unfold Kernel.candidates at h
  split at h
  · have h := (List.mem_filter.mp h).1
    unfold Order.orderBy at h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, hi, hix⟩ := List.mem_map.mp (mem_foldr_insert _ _ hx)
    simp only [List.mem_range] at hi
    omega
  · simp only [List.mem_singleton] at h
    omega

/-- Every planned candidate for a block starting at `n` with innermost coordinate `n + b` lies in
`[n, n + b]`. -/
theorem mem_planned {q : Quantifier} {n b : Nat} {slots : List Nat} {φ : Formula}
    {budget : Budget} {order : List Nat} {j : Nat}
    (h : j ∈ Kernel.planned q n b slots φ budget order) : n ≤ j ∧ j ≤ n + b := by
  unfold Kernel.planned at h
  split at h
  · split at h
    · rename_i hk
      simp only [List.mem_singleton] at h
      subst h
      simpa using hk
    · exact mem_candidates h
  · exact mem_candidates h

/-- One step of a block: the chosen elimination leaves the rest of the block. -/
theorem elimBlock_step {q : Quantifier} {n b : Nat} {φ χ : Formula} {budget : Budget}
    {name : Nat → Nat} {slots order : List Nat} {j : Nat} (hv : φ.Valid (n + b + 1))
    (h : Kernel.elimFirst q (n + b) φ budget name
      (Kernel.planned q n b slots φ budget order) = .success (j, χ))
    (ρ : Fin n → ℝ) :
    prenexToProp n (List.replicate b q) χ ρ ↔ prenexToProp n (List.replicate (b + 1) q) φ ρ := by
  obtain ⟨hj, hel⟩ := elimFirst_spec h
  obtain ⟨hj1, hj2⟩ := mem_planned hj
  rw [← prenexToProp_swap (j := j) q hv hj1 hj2, List.replicate_succ',
    ← List.append_nil (List.replicate b q)]
  refine (prenexToProp_append (B := [q]) (φ := Formula.swapTo j (n + b) φ) (B' := [])
    (φ' := χ) _ n ρ fun m hm ρ' => ?_).symm.trans (by rw [List.append_nil])
  simp only [List.length_replicate] at hm
  subst hm
  exact (elimQuant_correct hel ρ').symm

/-- A successful elimination of a block of `b` quantifiers `q` is equivalent to the matrix under
that block. -/
theorem elimBlock_correct {q : Quantifier} {n : Nat} {budget : Budget} :
    ∀ (b : Nat) {slots order : List Nat} {φ ψ : Formula},
      Kernel.elimBlock q n budget b slots order φ = .success ψ → ∀ ρ : Fin n → ℝ,
        RealFormula.Kernel.Body.toProp ψ ρ ↔ prenexToProp n (List.replicate b q) φ ρ
  | 0, _, _, φ, ψ, h, ρ => by
    simp only [Kernel.elimBlock, Outcome.success.injEq] at h; subst h; rfl
  | b + 1, slots, order, φ, ψ, h, ρ => by
    unfold Kernel.elimBlock at h
    split at h
    · cases h
    · rename_i hv
      split at h
      · rename_i j χ hχ
        exact (elimBlock_correct b h ρ).trans (elimBlock_step (not_not.mp hv) hχ ρ)
      · cases h

/-- A residual of the elimination of a block of `b` quantifiers `q`, under its remaining prefix, is
equivalent to the matrix under that block. -/
theorem elimBlock_residual {q : Quantifier} {n : Nat} {budget : Budget} :
    ∀ (b : Nat) {slots order : List Nat} {φ ψ : Formula} {qs : List Quantifier} {r : Reason},
      Kernel.elimBlock q n budget b slots order φ = .residual qs ψ r → ∀ ρ : Fin n → ℝ,
        prenexToProp n qs ψ ρ ↔ prenexToProp n (List.replicate b q) φ ρ
  | 0, _, _, φ, ψ, qs, r, h, ρ => by simp [Kernel.elimBlock] at h
  | b + 1, slots, order, φ, ψ, qs, r, h, ρ => by
    unfold Kernel.elimBlock at h
    split at h
    · simp only [Outcome.residual.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    · rename_i hv
      split at h
      · rename_i j χ hχ
        exact (elimBlock_residual b h ρ).trans (elimBlock_step (not_not.mp hv) hχ ρ)
      · simp only [Outcome.residual.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rfl

/-- The prefix of a list of blocks. -/
def flat (bs : List (Quantifier × Nat)) : List Quantifier :=
  bs.flatMap fun x => List.replicate x.2 x.1

/-- Expanding the maximal blocks of a prefix recovers the prefix. -/
theorem flat_blocks : ∀ qs : List Quantifier, flat (Kernel.blocks qs) = qs
  | [] => rfl
  | q :: qs => by
    have ih := flat_blocks qs
    simp only [Kernel.blocks]
    split
    · rename_i q' b bs hbs
      rw [hbs] at ih
      split
      · rename_i hq
        have hq : q = q' := by simpa using hq
        subst hq
        simpa [flat, List.replicate_succ] using ih
      · simpa [flat] using ih
    · rename_i hbs
      rw [hbs] at ih
      simpa [flat] using ih

/-- A successful elimination of the blocks `bs` is equivalent to the matrix under the
prefix `flat bs`. -/
theorem qeBlocks_correct {budget : Budget} :
    ∀ (bs : List (Quantifier × Nat)) {n : Nat} {plan : List (List Nat)} {φ ψ : Formula},
      Kernel.qeBlocks n budget bs plan φ = .success ψ → ∀ ρ : Fin n → ℝ,
        RealFormula.Kernel.Body.toProp ψ ρ ↔ prenexToProp n (flat bs) φ ρ
  | [], n, _, φ, ψ, h, ρ => by
    simp only [Kernel.qeBlocks, Outcome.success.injEq] at h; subst h; rfl
  | (q, b) :: bs, n, plan, φ, ψ, h, ρ => by
    simp only [Kernel.qeBlocks] at h
    cases h' : Kernel.qeBlocks (n + b) budget bs plan.tail φ with
    | success ψ' =>
      simp only [h'] at h
      rw [elimBlock_correct b h ρ, ← List.append_nil (List.replicate b q)]
      refine (prenexToProp_append (B := []) (φ := ψ') (B' := flat bs) (φ' := φ) _ n ρ
        fun m hm ρ' => ?_).trans (by simp [flat])
      simp only [List.length_replicate] at hm
      subst hm
      exact qeBlocks_correct bs h' ρ'
    | residual qs' ψ' r => simp [h'] at h

/-- A residual of the elimination of the blocks `bs`, under its remaining prefix, is equivalent to
the matrix under the prefix `flat bs`. -/
theorem qeBlocks_residual {budget : Budget} :
    ∀ (bs : List (Quantifier × Nat)) {n : Nat} {φ ψ : Formula} {qs : List Quantifier}
      {r : Reason} {plan : List (List Nat)}, Kernel.qeBlocks n budget bs plan φ = .residual qs ψ r →
        ∀ ρ : Fin n → ℝ, prenexToProp n qs ψ ρ ↔ prenexToProp n (flat bs) φ ρ
  | [], n, φ, ψ, qs, r, _, h, ρ => by simp [Kernel.qeBlocks] at h
  | (q, b) :: bs, n, φ, ψ, qs, r, plan, h, ρ => by
    simp only [Kernel.qeBlocks] at h
    cases h' : Kernel.qeBlocks (n + b) budget bs plan.tail φ with
    | success ψ' =>
      simp only [h'] at h
      rw [elimBlock_residual b h ρ, ← List.append_nil (List.replicate b q)]
      refine (prenexToProp_append (B := []) (φ := ψ') (B' := flat bs) (φ' := φ) _ n ρ
        fun m hm ρ' => ?_).trans (by simp [flat])
      simp only [List.length_replicate] at hm
      subst hm
      exact qeBlocks_correct bs h' ρ'
    | residual qs' ψ' r' =>
      simp only [h', Outcome.residual.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine (prenexToProp_append (B := qs') (φ := ψ') (B' := flat bs) (φ' := φ) _ n ρ
        fun m hm ρ' => ?_).trans (by simp [flat])
      simp only [List.length_replicate] at hm
      subst hm
      exact qeBlocks_residual bs h' ρ'

/-- A successful `qeAux` output is equivalent to the matrix under the prefix `qs`. -/
theorem qeAux_correct {n : Nat} {qs : List Quantifier} {φ ψ : Formula} {budget : Budget}
    {plan : List (List Nat)}
    (h : Kernel.qeAux n qs φ budget plan = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ prenexToProp n qs φ ρ := by
  have := qeBlocks_correct _ h ρ
  rwa [flat_blocks] at this

/-- A residual of `qeAux`, under its remaining prefix `qs'`, is equivalent to the matrix under the
prefix `qs`. -/
theorem qeAux_residual {n : Nat} {qs qs' : List Quantifier} {φ ψ : Formula} {budget : Budget}
    {r : Reason} {plan : List (List Nat)} (h : Kernel.qeAux n qs φ budget plan = .residual qs' ψ r) (ρ : Fin n → ℝ) :
    prenexToProp n qs' ψ ρ ↔ prenexToProp n qs φ ρ := by
  have := qeBlocks_residual _ h ρ
  rwa [flat_blocks] at this

/-- A successful list-form prefix elimination is equivalent to the prenex formula with prefix
`qs` and matrix `φ` at every valuation of the `n` free coordinates. -/
theorem qe_correct {n : Nat} {qs : List Quantifier} {φ ψ : Formula} {budget : Budget}
    {plan : List (List Nat)}
    (h : Kernel.qe n qs φ budget plan = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ prenexToProp n qs φ ρ := by
  unfold Kernel.qe at h
  split_ifs at h
  exact qeAux_correct h ρ

/-- A residual of the list-form prefix eliminator, with its remaining prefix `qs'` and matrix
`ψ`, is equivalent to the input at every valuation of the `n` free coordinates. -/
theorem qe_residual {n : Nat} {qs qs' : List Quantifier} {φ ψ : Formula} {budget : Budget}
    {r : Reason} {plan : List (List Nat)} (h : Kernel.qe n qs φ budget plan = .residual qs' ψ r) (ρ : Fin n → ℝ) :
    prenexToProp n qs' ψ ρ ↔ prenexToProp n qs φ ρ := by
  unfold Kernel.qe at h
  split_ifs at h
  · exact qeAux_residual h ρ
  · simp only [Outcome.residual.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

/-- Evaluating a polynomial at the empty point gives the sum of its coefficients. -/
theorem ev_nil_point (p : ListPoly) : ev [] p = (p.foldr (fun t s => t.2 + s) 0 : Int) := by
  induction p with
  | nil => simp
  | cons t ts ih =>
    simp only [ev_cons, ih, List.foldr_cons]
    have : MvPoly.Kernel.evalMono ([] : List ℝ) t.1 = 1 := by cases t.1 <;> rfl
    rw [this]; push_cast; ring

/-- `evalClosed φ` is `true` exactly when `φ` holds in arity zero. -/
theorem evalClosed_correct (φ : Formula) (ρ : Fin 0 → ℝ) :
    evalClosed φ = true ↔ RealFormula.Kernel.Body.toProp φ ρ := by
  rw [toProp_iff_holds, List.ofFn_zero]
  induction φ with
  | atom p c => simp [evalClosed, holds, evalCmp_correct, ev_nil_point]
  | tt | ff => simp [evalClosed, holds]
  | not p ih => simp [evalClosed, holds, ← ih]
  | and p q ihp ihq => simp [evalClosed, holds, ← ihp, ← ihq]
  | or p q ihp ihq => simp [evalClosed, holds, ← ihp, ← ihq]
  | iff p q ihp ihq =>
    simp only [evalClosed, holds, ← ihp, ← ihq]
    cases evalClosed p <;> cases evalClosed q <;> decide

/-- A closed decision of `true` proves the sentence. -/
theorem decide_sound {qs : List Quantifier} {φ : Formula} {budget : Budget}
    {plan : List (List Nat)} (h : Kernel.decide? qs φ budget plan = some true) (ρ : Fin 0 → ℝ) : prenexToProp 0 qs φ ρ := by
  unfold Kernel.decide? at h
  split at h
  · rename_i ψ hψ
    cases h' : evalClosed ψ <;> rw [h'] at h <;> cases h
    exact (qe_correct hψ ρ).mp ((evalClosed_correct ψ ρ).mp h')
  · cases h

/-- A closed decision of `false` refutes the sentence. -/
theorem decide_false {qs : List Quantifier} {φ : Formula} {budget : Budget}
    {plan : List (List Nat)} (h : Kernel.decide? qs φ budget plan = some false) (ρ : Fin 0 → ℝ) :
    ¬ prenexToProp 0 qs φ ρ := by
  unfold Kernel.decide? at h
  split at h
  · rename_i ψ hψ
    cases h' : evalClosed ψ <;> rw [h'] at h <;> cases h
    rw [← qe_correct hψ ρ, ← evalClosed_correct ψ ρ, h']
    simp
  · cases h

/-- Interpretation of a tree of arity `n`. -/
def Tree.toProp : (n : Nat) → Tree → (Fin n → ℝ) → Prop
  | _, .body φ, ρ => RealFormula.Kernel.Body.toProp φ ρ
  | n, .not t, ρ => ¬ t.toProp n ρ
  | n, .and s t, ρ => s.toProp n ρ ∧ t.toProp n ρ
  | n, .or s t, ρ => s.toProp n ρ ∨ t.toProp n ρ
  | n, .iff s t, ρ => (s.toProp n ρ ↔ t.toProp n ρ)
  | n, .quant .existsReal t, ρ => ∃ x, t.toProp (n + 1) (append ρ x)
  | n, .quant .forallReal t, ρ => ∀ x, t.toProp (n + 1) (append ρ x)

/-- A successful nested elimination of a tree is equivalent to the tree at every valuation. -/
theorem nested_correct {n : Nat} {t : Tree} {ψ : Formula} {budget : Budget}
    (h : Kernel.nested n t budget = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ t.toProp n ρ := by
  induction t generalizing n ψ with
  | body φ =>
    simp only [Kernel.nested] at h
    split_ifs at h
    cases h; rfl
  | not t ih =>
    simp only [Kernel.nested] at h
    split at h
    · rename_i h'; cases h
      rw [toProp_iff_holds, holds_mkNot, ← toProp_iff_holds, ih h']; rfl
    · cases h
  | and s t ihs iht =>
    simp only [Kernel.nested] at h
    split at h
    · rename_i hs
      split at h
      · rename_i ht; cases h
        rw [toProp_iff_holds, holds_mkAnd, ← toProp_iff_holds, ← toProp_iff_holds, ihs hs,
          iht ht]; rfl
      · cases h
    · cases h
  | or s t ihs iht =>
    simp only [Kernel.nested] at h
    split at h
    · rename_i hs
      split at h
      · rename_i ht; cases h
        rw [toProp_iff_holds, holds_mkOr, ← toProp_iff_holds, ← toProp_iff_holds, ihs hs,
          iht ht]; rfl
      · cases h
    · cases h
  | iff s t ihs iht =>
    simp only [Kernel.nested] at h
    split at h
    · rename_i hs
      split at h
      · rename_i ht; cases h
        rw [toProp_iff_holds, holds_mkIff, ← toProp_iff_holds, ← toProp_iff_holds, ihs hs,
          iht ht]; rfl
      · cases h
    · cases h
  | quant q t ih =>
    simp only [Kernel.nested] at h
    split at h
    · rename_i ψ' h'
      rw [elimQuant_correct h ρ]
      cases q
      · exact exists_congr fun x => ih h' _
      · exact forall_congr' fun x => ih h' _
    · cases h

/-- A closed scoped decision of `true` proves the tree. -/
theorem decideTree_sound {t : Tree} {budget : Budget}
    (h : Kernel.decideTree t budget = some true) (ρ : Fin 0 → ℝ) : t.toProp 0 ρ := by
  unfold Kernel.decideTree at h
  split at h
  · rename_i ψ hψ
    cases h' : evalClosed ψ <;> rw [h'] at h <;> cases h
    exact (nested_correct hψ ρ).mp ((evalClosed_correct ψ ρ).mp h')
  · cases h

/-! # Trace certificates

A trace replays an elimination one step at a time: the matrix `φ` before the
step, its exchange `σ` and the step's output `χ` are literals, each step closed
by its own two kernel equations. -/

/-- Exchanging two coordinates preserves arity, in both directions. -/
theorem valid_swap_iff {j k n : Nat} : ∀ {φ : Formula}, (Formula.swap j k φ).Valid n ↔ φ.Valid n
  | .atom p c => by
    simp only [Formula.swap, RealFormula.Kernel.Body.Valid, ListPoly.swap, List.mem_map]
    constructor
    · intro h t ht
      have := h _ ⟨t, ht, rfl⟩
      simpa [swapList] using this
    · rintro h _ ⟨t, ht, rfl⟩
      simpa [swapList] using h t ht
  | .tt | .ff => Iff.rfl
  | .not p => valid_swap_iff (φ := p)
  | .and p q | .or p q | .iff p q =>
    and_congr (valid_swap_iff (φ := p)) (valid_swap_iff (φ := q))

/-- `Formula.swapTo j k φ` has arity `n` exactly when `φ` does. -/
theorem valid_swapTo_iff {j k n : Nat} {φ : Formula} :
    (Formula.swapTo j k φ).Valid n ↔ φ.Valid n := by
  unfold Formula.swapTo
  split
  · rfl
  · exact valid_swap_iff

/-- A successful elimination of coordinate `m` had a valid input. -/
theorem elimQuant_valid {q : Quantifier} {m : Nat} {σ χ : Formula} {budget : Budget}
    (h : Kernel.elimQuant q m σ budget = .success χ) : σ.Valid (m + 1) := by
  cases q
  · simp only [Kernel.elimQuant, Kernel.elim] at h
    split at h
    · exact (elimCore_eq ‹_›).1
    · cases h
  · simp only [Kernel.elimQuant, Kernel.elimForall] at h
    split at h
    · rename_i h'
      exact (elimCore_eq h').1
    · cases h

/-- One step of a trace: eliminating coordinate `j` of the innermost block of
`b + 1` quantifiers `q`, after the prefix `A` over the free arity `n`, by its
exchange `σ` to the last coordinate and the elimination of that. -/
theorem traceStep {n : Nat} {qs qs' : List Quantifier} (A : List Quantifier) (q : Quantifier)
    (b j : Nat) {φ σ χ : Formula} {budget : Budget}
    (hq : qs = A ++ List.replicate (b + 1) q) (hq' : qs' = A ++ List.replicate b q)
    (hj : n + A.length ≤ j) (hj' : j ≤ n + A.length + b)
    (hs : Formula.swapTo j (n + A.length + b) φ = σ)
    (he : Kernel.elimQuant q (n + A.length + b) σ budget = .success χ) (ρ : Fin n → ℝ) :
    prenexToProp n qs' χ ρ ↔ prenexToProp n qs φ ρ := by
  subst hq hq'
  refine prenexToProp_append A n ρ fun m hm ρ' => ?_
  subst hm
  have hv : φ.Valid (n + A.length + b + 1) := valid_swapTo_iff.mp (hs ▸ elimQuant_valid he)
  rw [← hs] at he
  rw [← prenexToProp_swap (j := j) q hv hj hj', List.replicate_succ',
    ← List.append_nil (List.replicate b q)]
  refine (prenexToProp_append (B := [q]) (φ := Formula.swapTo j (n + A.length + b) φ) (B' := [])
    (φ' := χ) _ _ ρ' fun m hm ρ'' => ?_).symm.trans (by rw [List.append_nil])
  simp only [List.length_replicate] at hm
  subst hm
  exact (elimQuant_correct he ρ'').symm

/-- A successful batch eliminates the innermost `sel.length` quantifiers. -/
theorem elimBatch_correct {q : Quantifier} {r m : Nat} {sel : List Nat} {φ ψ : Formula}
    (h : Kernel.elimBatch q m sel φ = some ψ) (hr : r + sel.length = m) (ρ : Fin r → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ prenexToProp r (List.replicate sel.length q) φ ρ := by
  have hl : (List.ofFn ρ).length + sel.length = m := by simpa using hr
  have hk : m - sel.length = (List.ofFn ρ).length := by omega
  cases q
  · simp only [Kernel.elimBatch, Option.map_eq_some_iff] at h
    obtain ⟨ψ', h, rfl⟩ := h
    rw [toProp_iff_holds, holds_simplify, hk, Gauss.holds_truncate, prenexToProp_replicate_exists,
      ← Gauss.batch_correct h _ hl]
    simp only [holds_normalizeAtoms]
  · simp only [Kernel.elimBatch, Option.map_eq_some_iff] at h
    obtain ⟨ψ', h, rfl⟩ := h
    rw [toProp_iff_holds, holds_simplify, holds_mkNot, hk, Gauss.holds_truncate,
      prenexToProp_replicate_forall, ← Gauss.batch_correct h _ hl]
    simp [holds, holds_normalizeAtoms]

/-- A batch of a trace: eliminating the innermost `sel.length` coordinates of
the innermost block of `b + 1` quantifiers `q`, after the prefix `A` over the
free arity `n`, by `Kernel.elimBatch`. -/
theorem traceBatch {n : Nat} {qs qs' : List Quantifier} (A : List Quantifier) (q : Quantifier)
    (b : Nat) (sel : List Nat) {φ χ : Formula}
    (hq : qs = A ++ List.replicate (b + 1) q)
    (hq' : qs' = A ++ List.replicate (b + 1 - sel.length) q) (hk : sel.length ≤ b + 1)
    (he : Kernel.elimBatch q (n + A.length + b + 1) sel φ = some χ) (ρ : Fin n → ℝ) :
    prenexToProp n qs' χ ρ ↔ prenexToProp n qs φ ρ := by
  subst hq hq'
  refine prenexToProp_append A n ρ fun m hm ρ' => ?_
  subst hm
  have hb : List.replicate (b + 1) q =
      List.replicate (b + 1 - sel.length) q ++ List.replicate sel.length q := by
    rw [← List.replicate_add]; congr 1; omega
  rw [hb, ← List.append_nil (List.replicate (b + 1 - sel.length) q)]
  refine (prenexToProp_append (B := List.replicate sel.length q) (φ := φ) (B' := [])
    (φ' := χ) _ _ ρ' fun m hm ρ'' => ?_).symm.trans (by rw [List.append_nil])
  simp only [List.length_replicate] at hm
  subst hm
  exact (elimBatch_correct he (by omega) ρ'').symm

/-- An exchange within the innermost block of `b + 1` quantifiers `q`, after
the prefix `A` over the free arity `n`, of a valid matrix, which stays valid. -/
theorem traceSwap {n : Nat} {qs : List Quantifier} (A : List Quantifier) (q : Quantifier)
    (b j t : Nat) {φ σ : Formula} (hq : qs = A ++ List.replicate (b + 1) q)
    (hv : φ.Valid (n + A.length + b + 1))
    (hb : (n + A.length ≤ j && j ≤ n + A.length + b && n + A.length ≤ t &&
      t ≤ n + A.length + b) = true)
    (hs : Formula.swapTo j t φ = σ) :
    σ.Valid (n + A.length + b + 1) ∧
      ∀ ρ : Fin n → ℝ, prenexToProp n qs σ ρ ↔ prenexToProp n qs φ ρ := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨hj, hj'⟩, ht⟩, ht'⟩ := hb
  subst hs hq
  refine ⟨valid_swapTo_iff.mpr hv, fun ρ => ?_⟩
  refine prenexToProp_append A n ρ fun m hm ρ' => ?_
  subst hm
  exact prenexToProp_exchange q hv hj hj' ht ht' ρ'

end Kernel

/-- The list-form tree of a scoped formula. -/
def toTree : Scoped n → Kernel.Tree
  | .matrix p => .body p.kernelBody
  | .not p => .not (toTree p)
  | .and p q => .and (toTree p) (toTree q)
  | .or p q => .or (toTree p) (toTree q)
  | .iff p q => .iff (toTree p) (toTree q)
  | .quant q p => .quant q (toTree p)

/-- The list-form tree of a scoped formula has the same interpretation as the formula. -/
theorem toTree_correct (p : Scoped n) (ρ : Fin n → ℝ) :
    (toTree p).toProp n ρ ↔ p.toProp ρ := by
  induction p with
  | matrix φ => exact QF.kernel_correct φ ρ
  | not p ih => exact not_congr (ih ρ)
  | and p q ihp ihq => exact and_congr (ihp ρ) (ihq ρ)
  | or p q ihp ihq => exact or_congr (ihp ρ) (ihq ρ)
  | iff p q ihp ihq => exact iff_congr (ihp ρ) (ihq ρ)
  | quant q p ih =>
    cases q
    · exact exists_congr fun x => ih _
    · exact forall_congr' fun x => ih _

/-- Pending work of `toTreeGo`: a subformula to convert, or a connective or quantifier to
apply to the trees on top of the result list. -/
inductive TreeTask where
  | visit (n : Nat) (p : Scoped n)
  | not
  | and
  | or
  | iff
  | quant (q : Quantifier)

/-- A bound on the steps `toTreeGo` takes for one pending item. -/
noncomputable def TreeTask.cost : TreeTask → Nat
  | .visit _ p => 3 * sizeOf p + 1
  | _ => 1

/-- `toTree` run over the pending work `todo` onto the results `rs`, at constant native
stack (`toTreeGo_visit`). -/
def toTreeGo : List TreeTask → List Kernel.Tree → Kernel.Tree
  | [], [] => .body .tt
  | [], r :: _ => r
  | .visit _ (.matrix p) :: todo, rs => toTreeGo todo (.body p.kernelBody :: rs)
  | .visit n (.not p) :: todo, rs => toTreeGo (.visit n p :: .not :: todo) rs
  | .visit n (.and p q) :: todo, rs => toTreeGo (.visit n p :: .visit n q :: .and :: todo) rs
  | .visit n (.or p q) :: todo, rs => toTreeGo (.visit n p :: .visit n q :: .or :: todo) rs
  | .visit n (.iff p q) :: todo, rs => toTreeGo (.visit n p :: .visit n q :: .iff :: todo) rs
  | .visit n (.quant q p) :: todo, rs => toTreeGo (.visit (n + 1) p :: .quant q :: todo) rs
  | .not :: todo, [] => toTreeGo todo []
  | .not :: todo, r :: rs => toTreeGo todo (.not r :: rs)
  | .and :: todo, [] => toTreeGo todo []
  | .and :: todo, [r] => toTreeGo todo [r]
  | .and :: todo, r :: s :: rs => toTreeGo todo (.and s r :: rs)
  | .or :: todo, [] => toTreeGo todo []
  | .or :: todo, [r] => toTreeGo todo [r]
  | .or :: todo, r :: s :: rs => toTreeGo todo (.or s r :: rs)
  | .iff :: todo, [] => toTreeGo todo []
  | .iff :: todo, [r] => toTreeGo todo [r]
  | .iff :: todo, r :: s :: rs => toTreeGo todo (.iff s r :: rs)
  | .quant _ :: todo, [] => toTreeGo todo []
  | .quant q :: todo, r :: rs => toTreeGo todo (.quant q r :: rs)
termination_by todo => (todo.map TreeTask.cost).sum
decreasing_by
  all_goals simp_wf
  all_goals simp [TreeTask.cost]
  all_goals omega

/-- Running `toTreeGo` on a pending `visit p` pushes `toTree p` onto the results and continues with
the remaining work. -/
theorem toTreeGo_visit (p : Scoped n) :
    ∀ (todo : List TreeTask) (rs : List Kernel.Tree),
      toTreeGo (.visit n p :: todo) rs = toTreeGo todo (toTree p :: rs) := by
  induction p with
  | matrix p => intro todo rs; simp only [toTreeGo, toTree]
  | not p ih => intro todo rs; simp only [toTreeGo, ih, toTree]
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    intro todo rs; simp only [toTreeGo, ihp, ihq, toTree]
  | quant q p ih => intro todo rs; simp only [toTreeGo, ih, toTree]

/-- `toTree`, recursing natively to depth `k` and converting the subformulas below it with
`toTreeGo` (`toTreeCut_eq`). -/
def toTreeCut : Nat → {n : Nat} → @& Scoped n → Kernel.Tree
  | 0, n, p => toTreeGo [.visit n p] []
  | _ + 1, _, .matrix p => .body p.kernelBody
  | k + 1, _, .not p => .not (toTreeCut k p)
  | k + 1, _, .and p q => .and (toTreeCut k p) (toTreeCut k q)
  | k + 1, _, .or p q => .or (toTreeCut k p) (toTreeCut k q)
  | k + 1, _, .iff p q => .iff (toTreeCut k p) (toTreeCut k q)
  | k + 1, _, .quant q p => .quant q (toTreeCut k p)

/-- `toTreeCut k` computes `toTree` for every depth `k`. -/
theorem toTreeCut_eq : ∀ (k : Nat) {n : Nat} (p : Scoped n), toTreeCut k p = toTree p
  | 0, _, p => by rw [toTreeCut, toTreeGo_visit, toTreeGo]
  | _ + 1, _, .matrix _ => rfl
  | k + 1, _, .not p => by rw [toTreeCut, toTreeCut_eq k p, toTree]
  | k + 1, _, .and p q => by rw [toTreeCut, toTreeCut_eq k p, toTreeCut_eq k q, toTree]
  | k + 1, _, .or p q => by rw [toTreeCut, toTreeCut_eq k p, toTreeCut_eq k q, toTree]
  | k + 1, _, .iff p q => by rw [toTreeCut, toTreeCut_eq k p, toTreeCut_eq k q, toTree]
  | k + 1, _, .quant q p => by rw [toTreeCut, toTreeCut_eq k p, toTree]

/-- `toTree` at bounded native stack (`toTree_eq_toTreeImpl`). -/
@[inline] def toTreeImpl (p : Scoped n) : Kernel.Tree := toTreeCut 64 p

/-- `toTree` is implemented by the bounded-stack `toTreeImpl`. -/
@[csimp] theorem toTree_eq_toTreeImpl : @toTree = @toTreeImpl := by
  funext n p; exact (toTreeCut_eq 64 p).symm

/-- A closed nested decision of `true` proves the sentence. -/
theorem decideScoped_correct {p : Scoped 0} {budget : Budget}
    (h : Kernel.decideTree (toTree p) budget = some true) (ρ : Fin 0 → ℝ) :
    p.toPrenex.toProp ρ :=
  (p.toPrenex_correct ρ).mpr ((toTree_correct p ρ).mp (Kernel.decideTree_sound h ρ))

/-- The kernel parts of a prenex formula have the same interpretation. -/
theorem kernelParts_correct (p : Prenex n) (ρ : Fin n → ℝ) :
    p.toProp ρ ↔ Kernel.prenexToProp n (kernelParts p).1 (kernelParts p).2 ρ := by
  induction p with
  | matrix φ => exact (QF.kernel_correct φ ρ).symm
  | quant q p ih =>
    cases q
    · exact exists_congr fun x => ih _
    · exact forall_congr' fun x => ih _

/-- A closed kernel decision of `true` proves the sentence. -/
theorem decide_correct {p : Sentence} {budget : Budget} {plan : List (List Nat)}
    (h : Kernel.decide? (kernelParts p).1 (kernelParts p).2 budget plan = some true)
    (ρ : Fin 0 → ℝ) : p.toProp ρ :=
  (kernelParts_correct p ρ).mpr (Kernel.decide_sound h ρ)

/-- `decide_correct` for parts `hp` computes once. -/
theorem decideLit_correct {p : Sentence} {qs : List Quantifier} {φ : Formula} {budget : Budget}
    {plan : List (List Nat)} (hp : kernelParts p = (qs, φ))
    (h : Kernel.decide? qs φ budget plan = some true) (ρ : Fin 0 → ℝ) : p.toProp ρ :=
  decide_correct (by rw [hp]; exact h) ρ

/-- A closed kernel decision of `false` refutes the sentence. -/
theorem decide_false {p : Sentence} {budget : Budget} {plan : List (List Nat)}
    (h : Kernel.decide? (kernelParts p).1 (kernelParts p).2 budget plan = some false)
    (ρ : Fin 0 → ℝ) : ¬ p.toProp ρ :=
  fun hp => Kernel.decide_false h ρ ((kernelParts_correct p ρ).mp hp)

/-- A successful typed elimination is equivalent to `∃ x, φ` at every valuation. -/
theorem elim_sound {φ : QF (n + 1)} {ψ : QF n} {budget : Budget}
    (h : elim φ budget = .success ψ) (ρ : Fin n → ℝ) :
    ψ.toProp ρ ↔ ∃ x, φ.toProp (append ρ x) := by
  unfold elim at h
  split at h
  · rename_i ψ' h'
    split at h
    · rename_i χ hχ
      cases h
      rw [← RealFormula.Kernel.Body.decode_correct ψ' ψ ρ hχ, Kernel.elim_sound h' ρ]
      exact exists_congr fun x =>
        RealFormula.Kernel.Body.decode_correct _ φ _ (QF.decode_kernelBody φ)
    · cases h
  · cases h

/-- A successful single-quantifier elimination `elimQuant q φ` is equivalent to the prenex
formula `Prenex.quant q (.matrix φ)`. -/
theorem elimQuant_correct {q : Quantifier} {φ : QF (n + 1)} {ψ : QF n} {budget : Budget}
    (h : elimQuant q φ budget = .success ψ) (ρ : Fin n → ℝ) :
    ψ.toProp ρ ↔ (Prenex.quant q (.matrix φ)).toProp ρ := by
  cases q
  · exact elim_sound h ρ
  · simp only [elimQuant] at h
    split at h
    · rename_i ψ' h'
      split at h
      · cases h
        simp only [QF.toProp, elim_sound h' ρ, Prenex.toProp]
        simp
      · cases h
    · cases h

/-- Prenex formulas equivalent at every valuation stay equivalent under a further quantifier `q`. -/
theorem quant_congr (q : Quantifier) {p p' : Prenex (n + 1)}
    (h : ∀ ρ, p.toProp ρ ↔ p'.toProp ρ) (ρ : Fin n → ℝ) :
    (Prenex.quant q p).toProp ρ ↔ (Prenex.quant q p').toProp ρ := by
  cases q
  · exact exists_congr fun x => h _
  · exact forall_congr' fun x => h _

/-- A successful typed prefix elimination is equivalent to the input at every valuation. -/
theorem qe_correct {p : Prenex n} {ψ : QF n} {budget : Budget}
    (h : qe p budget = .success ψ) (ρ : Fin n → ℝ) : ψ.toProp ρ ↔ p.toProp ρ := by
  induction p with
  | matrix φ => simp only [qe] at h; cases h; rfl
  | quant q p ih =>
    simp only [qe] at h
    cases h' : qe p budget with
    | success ψ' =>
      simp only [h'] at h
      cases hχ : elimQuant q ψ' budget with
      | success χ =>
        simp only [hχ, QeOutcome.success.injEq] at h
        subst h
        rw [elimQuant_correct hχ ρ]
        exact quant_congr q (p := .matrix ψ') (fun ρ' => ih h' ρ') ρ
      | declined r => simp [hχ] at h
    | residual p' r => simp [h'] at h

/-- A typed residual is equivalent to the input at every valuation. -/
theorem qe_residual {p p' : Prenex n} {r : Reason} {budget : Budget}
    (h : qe p budget = .residual p' r) (ρ : Fin n → ℝ) : p'.toProp ρ ↔ p.toProp ρ := by
  induction p with
  | matrix φ => simp [qe] at h
  | quant q p ih =>
    simp only [qe] at h
    cases h' : qe p budget with
    | success ψ' =>
      simp only [h'] at h
      cases hχ : elimQuant q ψ' budget with
      | success χ => simp [hχ] at h
      | declined r' =>
        simp only [hχ, QeOutcome.residual.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact quant_congr q (p := .matrix ψ') (fun ρ' => qe_correct h' ρ') ρ
    | residual p'' r' =>
      simp only [h', QeOutcome.residual.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact quant_congr q (fun ρ' => ih h' ρ') ρ

/-! # Equivalences for the meta-level API -/

/-- Nested elimination of a scoped formula with free coordinates. -/
theorem nestedScoped_correct {p : Scoped n} {ψ : Formula} {budget : Budget}
    (h : Kernel.nested n (toTree p) budget = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ p.toPrenex.toProp ρ :=
  (Kernel.nested_correct h ρ).trans ((toTree_correct p ρ).trans (p.toPrenex_correct ρ).symm)

/-- Prenex elimination of a formula with free coordinates. -/
theorem qeParts_correct {p : Prenex n} {ψ : Formula} {budget : Budget}
    {plan : List (List Nat)}
    (h : Kernel.qe n (kernelParts p).1 (kernelParts p).2 budget plan = .success ψ)
    (ρ : Fin n → ℝ) : RealFormula.Kernel.Body.toProp ψ ρ ↔ p.toProp ρ :=
  (Kernel.qe_correct h ρ).trans (kernelParts_correct p ρ).symm

/-- A prenex residual with free coordinates. -/
theorem qeParts_residual {p : Prenex n} {qs : List Quantifier} {ψ : Formula} {r : Reason}
    {budget : Budget} {plan : List (List Nat)}
    (h : Kernel.qe n (kernelParts p).1 (kernelParts p).2 budget plan = .residual qs ψ r)
    (ρ : Fin n → ℝ) : Kernel.prenexToProp n qs ψ ρ ↔ p.toProp ρ :=
  (Kernel.qe_residual h ρ).trans (kernelParts_correct p ρ).symm

/-- `qeParts_correct` for parts `hp` computes once. -/
theorem qeLit_correct {p : Prenex n} {qs : List Quantifier} {φ ψ : Formula} {budget : Budget}
    {plan : List (List Nat)} (hp : kernelParts p = (qs, φ))
    (h : Kernel.qe n qs φ budget plan = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ p.toProp ρ :=
  qeParts_correct (by rw [hp]; exact h) ρ

/-- `qeParts_residual` for parts `hp` computes once. -/
theorem qeLit_residual {p : Prenex n} {qs qs' : List Quantifier} {φ ψ : Formula} {r : Reason}
    {budget : Budget} {plan : List (List Nat)} (hp : kernelParts p = (qs, φ))
    (h : Kernel.qe n qs φ budget plan = .residual qs' ψ r)
    (ρ : Fin n → ℝ) : Kernel.prenexToProp n qs' ψ ρ ↔ p.toProp ρ :=
  qeParts_residual (by rw [hp]; exact h) ρ

/-- A trace from the literal parts `hp` of `p`. -/
theorem traceLit_correct {p : Prenex n} {qs qs' : List Quantifier} {φ ψ : Formula}
    (hp : kernelParts p = (qs, φ))
    (h : ∀ ρ, Kernel.prenexToProp n qs' ψ ρ ↔ Kernel.prenexToProp n qs φ ρ) (ρ : Fin n → ℝ) :
    Kernel.prenexToProp n qs' ψ ρ ↔ p.toProp ρ := by
  rw [kernelParts_correct p ρ, hp]
  exact h ρ

/-- A complete trace of a sentence whose closed output evaluates to `true`
proves it. -/
theorem traceDecide {p : Sentence} {qs : List Quantifier} {φ ψ : Formula}
    (hp : kernelParts p = (qs, φ))
    (h : ∀ ρ, Kernel.prenexToProp 0 [] ψ ρ ↔ Kernel.prenexToProp 0 qs φ ρ)
    (hc : Kernel.evalClosed ψ = true) (ρ : Fin 0 → ℝ) : p.toProp ρ :=
  (traceLit_correct hp h ρ).mp ((Kernel.evalClosed_correct ψ ρ).mp hc)

end Hex.VirtualSubst
