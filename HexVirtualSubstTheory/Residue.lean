/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealFormulaTheory.Variables
public import HexPolyZTheory
public import HexRCF.Soundness
public import HexVirtualSubstTheory.Soundness

public section

/-! Translation of a parameter-free, one-quantifier elimination residual into
RCF's univariate sentence language, with its equivalence. -/

namespace Hex.VirtualSubst.RCF

open Hex.RealFormula
open scoped HexMvPolyTheory

/-- Collapse a one-coordinate sparse polynomial to a dense integer polynomial. -/
@[expose] def toPoly (p : Poly 1) : ZPoly :=
  (p.termsList.map fun t => DensePoly.monomial (t.1.get 0) t.2).sum

theorem toPoly_correct (p : Poly 1) (x : ℝ) :
    Polynomial.aeval x (HexPolyZTheory.toPolynomial (toPoly p)) =
      p.eval (fun _ => x) := by
  have hm (i : Nat) (c : Int) :
      HexPolyTheory.toPolynomial (DensePoly.monomial i c) =
        Polynomial.monomial i c := by
    ext j
    simp [Polynomial.coeff_monomial]
  have hs (ts : List (Mono 1 × Int)) :
      Polynomial.aeval x (HexPolyTheory.toPolynomial
        (ts.map fun t => DensePoly.monomial (t.1.get 0) t.2).sum) =
      (ts.map fun t => (t.2 : ℝ) * x ^ t.1.get 0).sum := by
    induction ts with
    | nil => simp
    | cons t ts ih => simp [HexPolyTheory.toPolynomial_add, hm, ih]
  rw [toPoly, hs, Poly.eval, MvPoly.eval₂_eq,
    ← List.foldl_map, ← List.sum_eq_foldl]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [HexMvPolyTheory.monoProd_eq_prod, Fin.prod_univ_one,
    HexMvPolyTheory.monoEquiv_apply]
  rfl

/-- `toPoly` by adding each term's coefficient into an array of the dense coefficients, sized by
the largest exponent (`toPoly_eq_toPolyImpl`), instead of a sum of dense monomials. -/
def toPolyImpl (p : Poly 1) : ZPoly :=
  let ts := p.termsList
  let d := ts.foldl (fun m t => max m (t.1.get 0)) 0
  DensePoly.ofCoeffs (ts.foldl (fun a t => a.modify (t.1.get 0) (· + t.2))
    (Array.replicate (d + 1) 0))

theorem coeff_sum_monomial (ts : List (Mono 1 × Int)) (i : Nat) :
    ((ts.map fun t => DensePoly.monomial (t.1.get 0) t.2).sum).coeff i =
      (ts.map fun t => if i = t.1.get 0 then t.2 else 0).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, DensePoly.coeff_add _ _ _ rfl, ih,
      DensePoly.coeff_monomial, List.map_cons, List.sum_cons]
    rfl

theorem getD_foldl_modify (ts : List (Mono 1 × Int)) (a : Array Int) (i : Nat)
    (h : ∀ t ∈ ts, t.1.get 0 < a.size) :
    (ts.foldl (fun a t => a.modify (t.1.get 0) (· + t.2)) a).getD i 0 =
      a.getD i 0 + (ts.map fun t => if i = t.1.get 0 then t.2 else 0).sum := by
  induction ts generalizing a with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons, ih _ fun u hu => by
      rw [Array.size_modify]; exact h u (List.mem_cons_of_mem t hu)]
    rw [List.map_cons, List.sum_cons, ← Int.add_assoc]
    congr 1
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    have ht := h t List.mem_cons_self
    by_cases hi : t.1.get 0 = i
    · subst hi
      simp [Array.getElem?_eq_getElem ht]
    · simp [hi, Ne.symm hi]

theorem le_foldl_max (ts : List (Mono 1 × Int)) (m : Nat) :
    m ≤ ts.foldl (fun m t => max m (t.1.get 0)) m ∧
      ∀ t ∈ ts, t.1.get 0 ≤ ts.foldl (fun m t => max m (t.1.get 0)) m := by
  induction ts generalizing m with
  | nil => exact ⟨Nat.le_refl m, fun _ h => nomatch h⟩
  | cons t ts ih =>
    obtain ⟨h₁, h₂⟩ := ih (max m (t.1.get 0))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h₁, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact Nat.le_trans (Nat.le_max_right _ _) h₁
    · exact h₂ u hu

@[csimp] theorem toPoly_eq_toPolyImpl : @toPoly = @toPolyImpl := by
  funext p
  apply DensePoly.ext_coeff
  intro i
  rw [toPoly, coeff_sum_monomial, toPolyImpl, DensePoly.coeff_ofCoeffs]
  change _ = Array.getD _ i 0
  rw [getD_foldl_modify _ _ _ fun t ht => by
    rw [Array.size_replicate]; exact Nat.lt_succ_of_le ((le_foldl_max _ 0).2 t ht)]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> simp

/-- Preserve the six comparison operators. -/
@[expose] def toCmp : Hex.RealFormula.Cmp → Hex.RCF.Cmp
  | .eq => .eq | .ne => .ne | .lt => .lt
  | .le => .le | .gt => .gt | .ge => .ge

theorem toCmp_correct (c : Hex.RealFormula.Cmp) (x : ℝ) :
    (toCmp c).toProp x 0 ↔ c.toProp x := by cases c <;> rfl

/-- Every quantifier-free formula with one coordinate is an RCF formula. -/
@[expose] def toFormula : QF 1 → Hex.RCF.Formula
  | .atom a => .atom ⟨toPoly a.p, toCmp a.cmp⟩
  | .tt => .tt | .ff => .ff
  | .not p => .not (toFormula p)
  | .and p q => .and (toFormula p) (toFormula q)
  | .or p q => .or (toFormula p) (toFormula q)
  | .iff p q => Formula.expandIff .not .and .or (toFormula p) (toFormula q)

theorem toFormula_correct (p : QF 1) (x : ℝ) :
    (toFormula p).toProp x ↔ p.toProp (fun _ => x) := by
  induction p with
  | atom a =>
    change (toCmp a.cmp).toProp _ 0 ↔ _
    rw [toPoly_correct]
    exact toCmp_correct _ _
  | tt | ff => rfl
  | not p ih => exact not_congr ih
  | and p q ihp ihq => exact and_congr ihp ihq
  | or p q ihp ihq => exact or_congr ihp ihq
  | iff p q ihp ihq =>
    exact (and_congr (or_congr (not_congr ihp) ihq) (or_congr (not_congr ihq) ihp)).trans
      (show ((¬ p.toProp (fun _ => x) ∨ q.toProp (fun _ => x)) ∧
          (¬ q.toProp (fun _ => x) ∨ p.toProp (fun _ => x))) ↔
          (p.toProp (fun _ => x) ↔ q.toProp (fun _ => x)) by tauto)

/-- Pending work of `toFormulaGo`: a subformula to convert, or a connective to apply to the
formulas on top of the result list. -/
inductive FormulaTask where
  | visit (p : QF 1)
  | not
  | and
  | or
  | iff

/-- A bound on the steps `toFormulaGo` takes for one pending item. -/
noncomputable def FormulaTask.cost : FormulaTask → Nat
  | .visit p => 3 * sizeOf p + 1
  | _ => 1

/-- `toFormula` run over the pending work `todo` onto the results `rs`, at constant native
stack (`toFormulaGo_visit`). -/
def toFormulaGo : List FormulaTask → List Hex.RCF.Formula → Hex.RCF.Formula
  | [], [] => .tt
  | [], r :: _ => r
  | .visit (.atom a) :: todo, rs => toFormulaGo todo (.atom ⟨toPoly a.p, toCmp a.cmp⟩ :: rs)
  | .visit .tt :: todo, rs => toFormulaGo todo (.tt :: rs)
  | .visit .ff :: todo, rs => toFormulaGo todo (.ff :: rs)
  | .visit (.not p) :: todo, rs => toFormulaGo (.visit p :: .not :: todo) rs
  | .visit (.and p q) :: todo, rs => toFormulaGo (.visit p :: .visit q :: .and :: todo) rs
  | .visit (.or p q) :: todo, rs => toFormulaGo (.visit p :: .visit q :: .or :: todo) rs
  | .visit (.iff p q) :: todo, rs => toFormulaGo (.visit p :: .visit q :: .iff :: todo) rs
  | .not :: todo, [] => toFormulaGo todo []
  | .not :: todo, r :: rs => toFormulaGo todo (.not r :: rs)
  | .and :: todo, [] => toFormulaGo todo []
  | .and :: todo, [r] => toFormulaGo todo [r]
  | .and :: todo, r :: s :: rs => toFormulaGo todo (.and s r :: rs)
  | .or :: todo, [] => toFormulaGo todo []
  | .or :: todo, [r] => toFormulaGo todo [r]
  | .or :: todo, r :: s :: rs => toFormulaGo todo (.or s r :: rs)
  | .iff :: todo, [] => toFormulaGo todo []
  | .iff :: todo, [r] => toFormulaGo todo [r]
  | .iff :: todo, r :: s :: rs => toFormulaGo todo (Formula.expandIff .not .and .or s r :: rs)
termination_by todo => (todo.map FormulaTask.cost).sum
decreasing_by
  all_goals simp_wf
  all_goals simp [FormulaTask.cost]
  all_goals omega

theorem toFormulaGo_visit (p : QF 1) :
    ∀ (todo : List FormulaTask) (rs : List Hex.RCF.Formula),
      toFormulaGo (.visit p :: todo) rs = toFormulaGo todo (toFormula p :: rs) := by
  induction p with
  | atom a => intro todo rs; simp only [toFormulaGo, toFormula]
  | tt | ff => intro todo rs; simp only [toFormulaGo, toFormula]
  | not p ih => intro todo rs; simp only [toFormulaGo, ih, toFormula]
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    intro todo rs; simp only [toFormulaGo, ihp, ihq, toFormula]

/-- `toFormula`, recursing natively to depth `k` and converting the subformulas below it with
`toFormulaGo` (`toFormulaCut_eq`). -/
def toFormulaCut : Nat → @& QF 1 → Hex.RCF.Formula
  | 0, p => toFormulaGo [.visit p] []
  | _ + 1, .atom a => .atom ⟨toPoly a.p, toCmp a.cmp⟩
  | _ + 1, .tt => .tt
  | _ + 1, .ff => .ff
  | k + 1, .not p => .not (toFormulaCut k p)
  | k + 1, .and p q => .and (toFormulaCut k p) (toFormulaCut k q)
  | k + 1, .or p q => .or (toFormulaCut k p) (toFormulaCut k q)
  | k + 1, .iff p q => Formula.expandIff .not .and .or (toFormulaCut k p) (toFormulaCut k q)

theorem toFormulaCut_eq : ∀ (k : Nat) (p : QF 1), toFormulaCut k p = toFormula p
  | 0, p => by rw [toFormulaCut, toFormulaGo_visit, toFormulaGo]
  | _ + 1, .atom _ | _ + 1, .tt | _ + 1, .ff => rfl
  | k + 1, .not p => by rw [toFormulaCut, toFormulaCut_eq k p, toFormula]
  | k + 1, .and p q => by rw [toFormulaCut, toFormulaCut_eq k p, toFormulaCut_eq k q, toFormula]
  | k + 1, .or p q => by rw [toFormulaCut, toFormulaCut_eq k p, toFormulaCut_eq k q, toFormula]
  | k + 1, .iff p q => by rw [toFormulaCut, toFormulaCut_eq k p, toFormulaCut_eq k q, toFormula]

/-- `toFormula` at bounded native stack (`toFormula_eq_toFormulaImpl`). -/
@[inline] def toFormulaImpl (p : QF 1) : Hex.RCF.Formula := toFormulaCut 64 p

@[csimp] theorem toFormula_eq_toFormulaImpl : @toFormula = @toFormulaImpl := by
  funext p; exact (toFormulaCut_eq 64 p).symm

/-- A monomial's value depends only on the coordinates it contains. -/
private theorem prod_congr (m : Mono n) (ρ ρ' : Fin n → ℝ) (h : ∀ i, m[i] ≠ 0 → ρ i = ρ' i) :
    Mono.prod ρ m = Mono.prod ρ' m := by
  rw [HexMvPolyTheory.monoProd_eq_prod, HexMvPolyTheory.monoProd_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : m[i] = 0
  · have hm : HexMvPolyTheory.monoEquiv m i = 0 := by simpa using hi
    rw [hm, pow_zero, pow_zero]
  · rw [h i hi]

/-- A polynomial's value depends only on the coordinates of positive degree. -/
private theorem eval_congr (p : RealFormula.Poly n) (ρ ρ' : Fin n → ℝ)
    (h : ∀ i, p.degreeOf i ≠ 0 → ρ i = ρ' i) : p.eval ρ = p.eval ρ' := by
  unfold Poly.eval
  rw [MvPoly.eval₂_eq, MvPoly.eval₂_eq]
  apply List.foldl_congr
  intro acc t ht
  have ht' : t.1 ∈ p.monomials := List.mem_map.mpr ⟨t, ht, rfl⟩
  rw [prod_congr t.1 ρ ρ' fun i hi => h i fun h0 => hi (Nat.eq_zero_of_le_zero
    ((MvPoly.degreeOf_monomial_le i p ht').trans_eq h0))]

/-- A formula's value depends only on the coordinates of positive degree. -/
private theorem toProp_congr (p : QF n) (ρ ρ' : Fin n → ℝ)
    (h : ∀ i, p.degree i ≠ 0 → ρ i = ρ' i) : p.toProp ρ ↔ p.toProp ρ' := by
  induction p with
  | atom a =>
    change a.cmp.toProp _ ↔ a.cmp.toProp _
    rw [eval_congr a.p ρ ρ' h]
  | tt | ff => rfl
  | not p ih => exact not_congr (ih h)
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    have hp := ihp fun i hi => h i fun h0 => hi (Nat.eq_zero_of_le_zero ((Nat.le_max_left ..).trans_eq h0))
    have hq := ihq fun i hi => h i fun h0 => hi (Nat.eq_zero_of_le_zero ((Nat.le_max_right ..).trans_eq h0))
    first | exact and_congr hp hq | exact or_congr hp hq | exact iff_congr hp hq

/-- The formula in its last coordinate alone, when every other coordinate (each a parameter) is
absent: one degree query per parameter, then one projection onto the last coordinate. -/
@[expose] def univariate? : {n : Nat} → QF (n + 1) → Option (QF 1)
  | 0, p => some p
  | n + 1, p =>
    if (List.finRange (n + 1)).all (fun i => p.degree i.castSucc == 0) then
      some (p.rename fun _ => 0)
    else none

theorem univariate_correct {n : Nat} {p : QF (n + 1)} {u : QF 1}
    (h : univariate? p = some u) (ρ : Fin (n + 1) → ℝ) :
    u.toProp (fun _ => ρ ⟨n, Nat.lt_succ_self n⟩) ↔ p.toProp ρ := by
  cases n with
  | zero =>
    simp only [univariate?, Option.some.injEq] at h
    subst u
    have hv : (fun _ : Fin 1 => ρ ⟨0, Nat.lt_succ_self 0⟩) = ρ := by
      funext i
      apply congrArg ρ
      apply Fin.ext
      omega
    rw [hv]
  | succ n =>
    rw [univariate?.eq_2] at h
    split at h
    next hd =>
      simp only [Option.some.injEq] at h
      subst u
      rw [QF.rename_correct]
      apply toProp_congr
      intro i hi
      simp only [Function.comp_apply]
      congr 1
      apply Fin.ext
      show n + 1 = i.val
      have hlt : ¬ i.val < n + 1 := fun hlt => hi (by
        have := List.all_eq_true.mp hd ⟨i.val, hlt⟩ (List.mem_finRange _)
        simpa [Fin.castSucc] using this)
      have := i.isLt
      omega
    next => simp at h

/-- `univariate?`, checking the parameters with `paramsFree` (`univariate_eq_univariateImpl`). -/
def univariateImpl : {n : Nat} → QF (n + 1) → Option (QF 1)
  | 0, p => some p
  | _ + 1, p => if paramsFree p then some (p.rename fun _ => 0) else none

@[csimp] theorem univariate_eq_univariateImpl : @univariate? = @univariateImpl := by
  funext n p
  cases n with
  | zero => rfl
  | succ n => simp only [univariate?, univariateImpl, paramsFree_iff]

/-- The RCF sentence quantifying a one-coordinate formula. -/
@[expose] def sentence (q : Quantifier) (p : QF 1) : Hex.RCF.Sentence :=
  match q with
  | .existsReal => .existsReal (toFormula p)
  | .forallReal => .forallReal (toFormula p)

/-- An innermost residue is eligible only after every symbolic parameter is absent. -/
@[expose] def residue? (q : Quantifier) (p : QF (n + 1)) : Option Hex.RCF.Sentence :=
  (univariate? p).map (sentence q)

theorem residue_correct {q : Quantifier} {p : QF (n + 1)} {s : Hex.RCF.Sentence}
    (h : residue? q p = some s) (ρ : Fin n → ℝ) :
    s.toProp ↔ (Prenex.quant q (.matrix p)).toProp ρ := by
  obtain ⟨u, hu, hs⟩ := Option.map_eq_some_iff.mp h
  cases q <;> subst s
  · apply exists_congr
    intro x
    exact (toFormula_correct u x).trans (by simpa [append, Prenex.toProp] using univariate_correct hu (append ρ x))
  · apply forall_congr'
    intro x
    exact (toFormula_correct u x).trans (by simpa [append, Prenex.toProp] using univariate_correct hu (append ρ x))

theorem sentence_correct (q : Quantifier) (p : QF 1) (ρ : Fin 0 → ℝ) :
    (sentence q p).toProp ↔ (Prenex.quant q (.matrix p)).toProp ρ :=
  residue_correct (n := 0) rfl ρ

/-- The largest exponent in a list-form formula. -/
@[expose] def maxExponent : Hex.VirtualSubst.Formula → Nat
  | .atom p _ => p.foldl (fun m t => max m (t.1.foldl max 0)) 0
  | .tt | .ff => 0
  | .not p => maxExponent p
  | .and p q | .or p q | .iff p q => max (maxExponent p) (maxExponent q)

/-- The largest exponent of one atom polynomial, as `maxExponent` reads it. -/
def atomMax (p : ListPoly) : Nat := p.foldl (fun m t => max m (t.1.foldl max 0)) 0

/-- The larger of `m` and the largest exponent of one node, if it is an atom. -/
def maxNode (m : Nat) : Hex.VirtualSubst.Formula → Nat
  | .atom p _ => max m (atomMax p)
  | _ => m

theorem fold_maxExponent (b : Nat) (φ : Hex.VirtualSubst.Formula) :
    Hex.VirtualSubst.Formula.fold maxNode b φ = max b (maxExponent φ) := by
  induction φ generalizing b <;>
    simp only [Hex.VirtualSubst.Formula.fold, maxNode, maxExponent, atomMax, *] <;> omega

/-- `maxExponent`, with at most `k` binary nodes pending on the native stack and the
subformulas below them walked on a list (`maxExponentCut_eq`). -/
def maxExponentCut : Nat → @& Hex.VirtualSubst.Formula → Nat
  | 0, φ => Hex.VirtualSubst.Formula.walk maxNode 0 [φ]
  | _ + 1, .atom p _ => atomMax p
  | _ + 1, .tt | _ + 1, .ff => 0
  | k + 1, .not p => maxExponentCut (k + 1) p
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q =>
    max (maxExponentCut k p) (maxExponentCut k q)

theorem maxExponentCut_eq :
    ∀ (k : Nat) (φ : Hex.VirtualSubst.Formula), maxExponentCut k φ = maxExponent φ
  | 0, φ => by
    rw [maxExponentCut, Hex.VirtualSubst.Formula.walk_single, fold_maxExponent, Nat.zero_max]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => rfl
  | k + 1, .not p => by rw [maxExponentCut, maxExponentCut_eq (k + 1) p, maxExponent]
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q => by
    rw [maxExponentCut, maxExponentCut_eq k p, maxExponentCut_eq k q, maxExponent]

/-- `maxExponent` at bounded native stack (`maxExponent_eq_maxExponentImpl`). -/
@[inline] def maxExponentImpl (φ : Hex.VirtualSubst.Formula) : Nat := maxExponentCut 64 φ

@[csimp] theorem maxExponent_eq_maxExponentImpl : @maxExponent = @maxExponentImpl := by
  funext φ; exact (maxExponentCut_eq 64 φ).symm

/-- Check an `rcf` certificate for the residual of prenex elimination on a
sentence: the eliminator must stop with exactly one quantifier left (so the
residual has no symbolic parameter), the residual matrix must decode, and the
certificate must prove the resulting univariate sentence. -/
@[expose] def check (qs : List Quantifier) (φ : Hex.VirtualSubst.Formula) (budget : Budget)
    (cert : Hex.RCF.Certificate) (plan : List (List Nat) := []) : Bool :=
  match Kernel.qe 0 qs φ budget plan with
  | .residual [q] ψ _ =>
    match RealFormula.Kernel.Body.decode 1 ψ with
    | some p => cert.check (sentence q p)
    | none => false
  | _ => false

/-- An accepted residual certificate proves the sentence. -/
theorem check_sound {p : Sentence} {budget : Budget}
    {cert : Hex.RCF.Certificate} {plan : List (List Nat)}
    (h : check (kernelParts p).1 (kernelParts p).2 budget cert plan = true)
    (ρ : Fin 0 → ℝ) : p.toProp ρ := by
  unfold check at h
  split at h
  · rename_i q ψ r hqe
    split at h
    · rename_i u hdec
      have h1 := (sentence_correct q u ρ).mp (Hex.RCF.check_sound _ cert h)
      have h2 : Kernel.prenexToProp 0 [q] ψ ρ := by
        cases q
        · obtain ⟨x, hx⟩ := h1
          exact ⟨x, (RealFormula.Kernel.Body.decode_correct ψ u _ hdec).mpr hx⟩
        · intro x
          exact (RealFormula.Kernel.Body.decode_correct ψ u _ hdec).mpr (h1 x)
      exact (qeParts_residual hqe ρ).mp h2
    · cases h
  · cases h

/-- `check_sound` for parts `hp` computes once. -/
theorem checkLit_sound {p : Sentence} {qs : List Quantifier} {φ : Hex.VirtualSubst.Formula}
    {budget : Budget} {cert : Hex.RCF.Certificate} {plan : List (List Nat)}
    (hp : kernelParts p = (qs, φ)) (h : check qs φ budget cert plan = true)
    (ρ : Fin 0 → ℝ) : p.toProp ρ :=
  check_sound (by rw [hp]; exact h) ρ

end Hex.VirtualSubst.RCF
