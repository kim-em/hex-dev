/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexReflectTheory.Carrier
public import HexMvPolyTheory

public section

/-!
The `MvPolynomial` form of the conversion theorem.

For a sealed environment of size `n` over a Mathlib ring `R`, applying
`HexMvPolyTheory.equiv` to the converted `Hex.MvPoly` and evaluating with
`MvPolynomial.eval₂` at the integer cast homomorphism and the atom valuation
gives the Grind denotation of the reflected source. The proof composes the
Mathlib-free soundness theorem with `HexMvPolyTheory.eval₂_toMvPolynomial`;
it does not reify the source again. `eval₂_equiv_classified` states the same
for the provider's exact classified Grind ring, which shares zero, one,
addition and multiplication with Mathlib's structure.
-/

namespace HexReflectTheory

open Hex Hex.Reflect
open Lean.Grind.CommRing (Expr)

universe u

variable {R : Type u} [CommRing R] {n : Nat}
  {cmp : Mono n → Mono n → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

section General

variable {C : Type} [CommRing C] [DecidableEq C] [BEq C] [LawfulBEq C]
  (f : C →+* R) (ofInt : Int → C)

omit [DecidableEq C] in
/-- Any coefficient ring homomorphism that agrees with the integer cast on
the reflected coefficients evaluates a converted term list to the Grind
denotation. -/
theorem eval₂_ringHom_ofIntTerms (hf : ∀ k : Int, f (ofInt k) = (k : R)) (ctx : Lean.RArray R) {e : RingExpr}
    {ts : List (Mono n × Int)} (h : convertTerms? n none e = some ts) :
    MvPoly.eval₂ f (ctxValuation ctx n) (ofIntTerms (cmp := cmp) ofInt ts) = e.denote ctx :=
  eval₂_convertTerms_ctx (coeffLaws_ofRingHom f ofInt hf) ctx h

omit [DecidableEq C] in
/-- The characteristic-aware form of `eval₂_ringHom_ofIntTerms`. -/
theorem eval₂_ringHom_ofIntTermsC {c : Nat} [Lean.Grind.IsCharP R c] (hf : ∀ k : Int, f (ofInt k) = (k : R)) (ctx : Lean.RArray R)
    {e : RingExpr} {ts : List (Mono n × Int)} (h : convertTerms? n (some c) e = some ts) :
    MvPoly.eval₂ f (ctxValuation ctx n) (ofIntTerms (cmp := cmp) ofInt ts) = e.denote ctx :=
  eval₂_convertTermsC_ctx (coeffLaws_ofRingHom f ofInt hf) ctx h

/-- Conversion commutes with interpretation through Mathlib's multivariate
polynomials: evaluating the transported converted polynomial at a coefficient
homomorphism compatible with the reflected coefficients and at the atom
valuation gives the denotation of the reflected source. -/
theorem eval₂_equiv_ringHom_ofIntTerms (hf : ∀ k : Int, f (ofInt k) = (k : R)) (ctx : Lean.RArray R) {e : RingExpr}
    {ts : List (Mono n × Int)} (h : convertTerms? n none e = some ts) :
    MvPolynomial.eval₂ f (ctxValuation ctx n)
        (HexMvPolyTheory.equiv (ofIntTerms (cmp := cmp) ofInt ts)) =
      e.denote ctx := by
  rw [HexMvPolyTheory.equiv_apply, HexMvPolyTheory.eval₂_toMvPolynomial]
  exact eval₂_ringHom_ofIntTerms f ofInt hf ctx h

/-- The characteristic-aware form of `eval₂_equiv_ringHom_ofIntTerms`. -/
theorem eval₂_equiv_ringHom_ofIntTermsC {c : Nat} [Lean.Grind.IsCharP R c]
    (hf : ∀ k : Int, f (ofInt k) = (k : R)) (ctx : Lean.RArray R) {e : RingExpr} {ts : List (Mono n × Int)}
    (h : convertTerms? n (some c) e = some ts) :
    MvPolynomial.eval₂ f (ctxValuation ctx n)
        (HexMvPolyTheory.equiv (ofIntTerms (cmp := cmp) ofInt ts)) =
      e.denote ctx := by
  rw [HexMvPolyTheory.equiv_apply, HexMvPolyTheory.eval₂_toMvPolynomial]
  exact eval₂_ringHom_ofIntTermsC f ofInt hf ctx h

end General

section Classified

/-- Polynomial evaluation reads only zero, one, addition and multiplication of
the target semiring, so two Grind semiring structures agreeing on these
evaluate every polynomial identically. -/
theorem eval₂_congr {S : Type u} {C : Type} [Zero C] (s t : Lean.Grind.Semiring S)
    (zero_eq : (letI := s; (0 : S)) = (letI := t; (0 : S)))
    (one_eq : (letI := s; (1 : S)) = (letI := t; (1 : S)))
    (add_eq : (letI := s; (fun a b : S => a + b)) = (letI := t; (fun a b : S => a + b)))
    (mul_eq : (letI := s; (fun a b : S => a * b)) = (letI := t; (fun a b : S => a * b)))
    (f : C → S) (x : Fin n → S) (p : MvPoly n C cmp) :
    (letI := s; MvPoly.eval₂ f x p) = (letI := t; MvPoly.eval₂ f x p) := by
  have hAdd : s.toAdd = t.toAdd := by
    cases hs : s.toAdd with
    | mk as =>
      cases ht : t.toAdd with
      | mk at' =>
        rw [hs, ht] at add_eq
        congr 1
  have hMul : s.toMul = t.toMul := by
    cases hs : s.toMul with
    | mk ms =>
      cases ht : t.toMul with
      | mk mt =>
        rw [hs, ht] at mul_eq
        congr 1
  have hOne : @One.ofOfNat1 S (s.ofNat 1) = @One.ofOfNat1 S (t.ofNat 1) := by
    show One.mk _ = One.mk _
    congr 1
  unfold MvPoly.eval₂
  rw [hAdd, hMul, hOne, zero_eq]

variable {C : Type} [CommSemiring C] [DecidableEq C] [BEq C] [LawfulBEq C]
  (f : C →+* R) (ofInt : Int → C)

/-- Conversion soundness for the exact classified ring `r` of a sealed
reflection environment, transported to Mathlib's multivariate polynomials. The
classified ring may differ from Mathlib's elsewhere, but must share zero, one,
addition and multiplication; its coefficient laws are those the provider
validates. -/
theorem eval₂_equiv_classified (r : Lean.Grind.CommRing R)
    (laws : @CoeffLaws C R _ _ r.toRing ofInt f)
    (zero_eq : @OfNat.ofNat R 0 (r.ofNat 0) = 0) (one_eq : @OfNat.ofNat R 1 (r.ofNat 1) = 1)
    (add_eq : ∀ a b : R, @HAdd.hAdd R R R (@instHAdd R r.toAdd) a b = a + b)
    (mul_eq : ∀ a b : R, @HMul.hMul R R R (@instHMul R r.toMul) a b = a * b)
    (ctx : Lean.RArray R) {e : RingExpr} {ts : List (Mono n × Int)}
    (h : convertTerms? n none e = some ts) :
    MvPolynomial.eval₂ f (ctxValuation ctx n)
        (HexMvPolyTheory.equiv (ofIntTerms (cmp := cmp) ofInt ts)) =
      @Lean.Grind.CommRing.Expr.denote R r.toRing ctx e := by
  rw [HexMvPolyTheory.equiv_apply, HexMvPolyTheory.eval₂_toMvPolynomial]
  refine (eval₂_congr _ r.toSemiring (by exact zero_eq.symm) (by exact one_eq.symm)
    (by funext a b; exact (add_eq a b).symm) (by funext a b; exact (mul_eq a b).symm)
    _ _ _).trans ?_
  exact (letI := r; eval₂_convertTerms_ctx (cmp := cmp) laws ctx h)

/-- The characteristic-aware form of `eval₂_equiv_classified`. -/
theorem eval₂_equiv_classifiedC (r : Lean.Grind.CommRing R) {c : Nat}
    (hc : letI := r; Lean.Grind.IsCharP R c)
    (laws : @CoeffLaws C R _ _ r.toRing ofInt f)
    (zero_eq : @OfNat.ofNat R 0 (r.ofNat 0) = 0) (one_eq : @OfNat.ofNat R 1 (r.ofNat 1) = 1)
    (add_eq : ∀ a b : R, @HAdd.hAdd R R R (@instHAdd R r.toAdd) a b = a + b)
    (mul_eq : ∀ a b : R, @HMul.hMul R R R (@instHMul R r.toMul) a b = a * b)
    (ctx : Lean.RArray R) {e : RingExpr} {ts : List (Mono n × Int)}
    (h : convertTerms? n (some c) e = some ts) :
    MvPolynomial.eval₂ f (ctxValuation ctx n)
        (HexMvPolyTheory.equiv (ofIntTerms (cmp := cmp) ofInt ts)) =
      @Lean.Grind.CommRing.Expr.denote R r.toRing ctx e := by
  rw [HexMvPolyTheory.equiv_apply, HexMvPolyTheory.eval₂_toMvPolynomial]
  refine (eval₂_congr _ r.toSemiring (by exact zero_eq.symm) (by exact one_eq.symm)
    (by funext a b; exact (add_eq a b).symm) (by funext a b; exact (mul_eq a b).symm)
    _ _ _).trans ?_
  exact (letI := r; eval₂_convertTermsC_ctx (cmp := cmp) laws ctx h)

end Classified

section Integer

/-- The executable evaluation of a converted term list through the integer
cast homomorphism is the Grind denotation. -/
theorem eval₂_intCastRingHom_ofIntTerms (ctx : Lean.RArray R) {e : RingExpr}
    {ts : List (Mono n × Int)} (h : convertTerms? n none e = some ts) :
    MvPoly.eval₂ (Int.castRingHom R) (ctxValuation ctx n) (ofIntTerms (cmp := cmp) id ts) =
      e.denote ctx :=
  eval₂_ringHom_ofIntTerms (Int.castRingHom R) id (fun _ => rfl) ctx h

/-- The integer specialization of `eval₂_equiv_ringHom_ofIntTerms`. -/
theorem eval₂_equiv_ofIntTerms (ctx : Lean.RArray R) {e : RingExpr}
    {ts : List (Mono n × Int)} (h : convertTerms? n none e = some ts) :
    MvPolynomial.eval₂ (Int.castRingHom R) (ctxValuation ctx n)
        (HexMvPolyTheory.equiv (ofIntTerms (cmp := cmp) id ts)) =
      e.denote ctx :=
  eval₂_equiv_ringHom_ofIntTerms (Int.castRingHom R) id (fun _ => rfl) ctx h

/-- The integer specialization of `eval₂_equiv_ringHom_ofIntTermsC`. -/
theorem eval₂_equiv_ofIntTermsC {c : Nat} [Lean.Grind.IsCharP R c] (ctx : Lean.RArray R)
    {e : RingExpr} {ts : List (Mono n × Int)} (h : convertTerms? n (some c) e = some ts) :
    MvPolynomial.eval₂ (Int.castRingHom R) (ctxValuation ctx n)
        (HexMvPolyTheory.equiv (ofIntTerms (cmp := cmp) id ts)) =
      e.denote ctx :=
  eval₂_equiv_ringHom_ofIntTermsC (Int.castRingHom R) id (fun _ => rfl) ctx h

/-- The algebra form: with `ℤ` acting through `algebraMap`, the transported
converted polynomial evaluates by `MvPolynomial.aeval`. -/
theorem aeval_algEquiv_ofIntTerms (ctx : Lean.RArray R) {e : RingExpr}
    {ts : List (Mono n × Int)} (h : convertTerms? n none e = some ts) :
    MvPolynomial.aeval (R := Int) (ctxValuation ctx n)
        (HexMvPolyTheory.algEquiv (n := n) (R := Int) (cmp := cmp)
          (ofIntTerms (cmp := cmp) id ts)) =
      e.denote ctx := by
  rw [HexMvPolyTheory.algEquiv_apply, ← HexMvPolyTheory.aevalMathlib_apply,
    HexMvPolyTheory.aevalMathlib_eq_eval₂, algebraMap_int_eq]
  exact eval₂_intCastRingHom_ofIntTerms ctx h

end Integer

end HexReflectTheory
