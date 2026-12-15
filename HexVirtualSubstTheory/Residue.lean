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

/-- Remove only parameters proved absent, retaining the final coordinate. -/
@[expose] def univariate? : {n : Nat} → QF (n + 1) → Option (QF 1)
  | 0, p => some p
  | n + 1, p => (p.drop? 0).bind (univariate? (n := n))

theorem univariate_correct {n : Nat} {p : QF (n + 1)} {u : QF 1}
    (h : univariate? p = some u) (ρ : Fin (n + 1) → ℝ) :
    u.toProp (fun _ => ρ ⟨n, Nat.lt_succ_self n⟩) ↔ p.toProp ρ := by
  induction n with
  | zero =>
    simp only [univariate?, Option.some.injEq] at h
    subst u
    have hv : (fun _ : Fin 1 => ρ ⟨0, Nat.lt_succ_self 0⟩) = ρ := by
      funext i
      apply congrArg ρ
      apply Fin.ext
      omega
    rw [hv]
  | succ n ih =>
    obtain ⟨v, hv, hu⟩ := Option.bind_eq_some_iff.mp h
    unfold QF.drop? at hv
    split at hv
    next hd =>
      simp only [Option.some.injEq] at hv
      subst v
      have hi := ih hu (ρ ∘ (0 : Fin (n + 2)).succAbove)
      have he : (0 : Fin (n + 2)).succAbove ⟨n, Nat.lt_succ_self n⟩ =
          ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by ext; simp
      simpa only [Function.comp_apply, he] using hi.trans (QF.drop_correct 0 p hd ρ)
    next hd => simp at hv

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

/-- The largest exponent in a list-form formula; it bounds the dense
coefficient arrays the RCF translation allocates. -/
@[expose] def maxExponent : Hex.VirtualSubst.Formula → Nat
  | .atom p _ => p.foldl (fun m t => max m (t.1.foldl max 0)) 0
  | .tt | .ff => 0
  | .not p => maxExponent p
  | .and p q | .or p q => max (maxExponent p) (maxExponent q)

/-- Check an `rcf` certificate for the residual of prenex elimination on a
sentence: the eliminator must stop with exactly one quantifier left (so the
residual has no symbolic parameter), the residual matrix must decode with no
exponent above `maxDegree`, and the certificate must prove the resulting
univariate sentence. -/
@[expose] def check (qs : List Quantifier) (φ : Hex.VirtualSubst.Formula) (budget : Budget)
    (maxDegree : Nat) (cert : Hex.RCF.Certificate) (plan : List (List Nat) := []) : Bool :=
  match Kernel.qe 0 qs φ budget plan with
  | .residual [q] ψ _ =>
    if maxExponent ψ ≤ maxDegree then
      match RealFormula.Kernel.Body.decode 1 ψ with
      | some p => cert.check (sentence q p)
      | none => false
    else false
  | _ => false

/-- An accepted residual certificate proves the sentence. -/
theorem check_sound {p : Sentence} {budget : Budget} {maxDegree : Nat}
    {cert : Hex.RCF.Certificate} {plan : List (List Nat)}
    (h : check (kernelParts p).1 (kernelParts p).2 budget maxDegree cert plan = true)
    (ρ : Fin 0 → ℝ) : p.toProp ρ := by
  unfold check at h
  split at h
  · rename_i q ψ r hqe
    split_ifs at h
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
    {budget : Budget} {maxDegree : Nat} {cert : Hex.RCF.Certificate} {plan : List (List Nat)}
    (hp : kernelParts p = (qs, φ)) (h : check qs φ budget maxDegree cert plan = true)
    (ρ : Fin 0 → ℝ) : p.toProp ρ :=
  check_sound (by rw [hp]; exact h) ρ

end Hex.VirtualSubst.RCF
