/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Model
public import HexCoverings.Refute
public import TauCeti.Algebra.MvPolynomial.Equiv

/-!
# Fibres of kernel term lists

A covering level with `j` base coordinates has members in `j + 1` variables, stored as kernel
term lists. Over a base point `y` its member `f` restricts to the univariate polynomial
`fibre f y` in the new coordinate, with `(fibre f y).eval t` the value of `f` at `y ++ [t]`.

`map_finSuccEquiv_eq_fibre` identifies `fibre f` with the fibre that Tau Ceti's delineability
theorem uses for the member in the form of `HexResultantTheory`'s projection correspondence:
`f` with its last coordinate moved to the front (`Cert.toFront`), split at coordinate `0`.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula

namespace HexCoveringsTheory

/-- The univariate restriction of a term list to the coordinate after the base point `y`. -/
noncomputable def fibre (f : KPoly) (y : List ℝ) : ℝ[X] :=
  (f.map fun u ↦ C ((u.2 : ℝ) * MvPoly.Kernel.evalMono y u.1) * X ^ u.1.getD y.length 0).sum

/-- The fibre of the empty term list is `0`. -/
@[simp] theorem fibre_nil (y : List ℝ) : fibre [] y = 0 := rfl

/-- For a monomial with at most `y.length + 1` exponents, its value at `y ++ [t]` is its value at
`y` times `t` raised to its exponent at index `y.length`, which is `0` when the exponent list is
shorter. -/
private theorem evalMono_append_singleton (y : List ℝ) (t : ℝ) :
    ∀ e : List ℕ, e.length ≤ y.length + 1 →
      MvPoly.Kernel.evalMono (y ++ [t]) e =
        MvPoly.Kernel.evalMono y e * t ^ e.getD y.length 0 := by
  induction y with
  | nil =>
    intro e he
    match e, he with
    | [], _ => simp [MvPoly.Kernel.evalMono]
    | [a], _ => simp [MvPoly.Kernel.evalMono, kernel_pow_eq]
  | cons x y ih =>
    intro e he
    match e, he with
    | [], _ => simp [MvPoly.Kernel.evalMono]
    | a :: e, he =>
      simp only [List.cons_append, MvPoly.Kernel.evalMono, List.length_cons,
        List.getD_cons_succ]
      rw [ih e (by simp at he; omega), mul_assoc]

/-- The fibre of `f` over `y`, evaluated at `t`, is the value of `f` at `y ++ [t]`, for a term
list in at most `y.length + 1` variables. -/
theorem eval_fibre {f : KPoly} {y : List ℝ} (hf : ∀ u ∈ f, u.1.length ≤ y.length + 1)
    (t : ℝ) : (fibre f y).eval t = Kernel.evalPoly (y ++ [t]) f := by
  induction f with
  | nil => simp [Kernel.evalPoly]
  | cons u f ih =>
    have hu := hf u (List.mem_cons_self ..)
    have hrest := ih fun v hv ↦ hf v (List.mem_cons_of_mem _ hv)
    simp only [fibre, List.map_cons, List.sum_cons, eval_add] at hrest ⊢
    rw [hrest, Kernel.evalPoly, evalMono_append_singleton y t _ hu]
    simp [mul_assoc]

private theorem evalMono_take (ρ : List ℝ) (m : ℕ) :
    ∀ e : List ℕ, e.length ≤ m → MvPoly.Kernel.evalMono (ρ.take m) e = MvPoly.Kernel.evalMono ρ e := by
  induction ρ generalizing m with
  | nil => simp
  | cons x ρ ih =>
    intro e he
    match m, e, he with
    | _, [], _ => simp [MvPoly.Kernel.evalMono]
    | m + 1, a :: e, he =>
      simp only [List.take_succ_cons, MvPoly.Kernel.evalMono]
      rw [ih m e (by simp at he; omega)]

/-- A term list whose exponent lists have length at most `m` only reads the first `m`
coordinates. -/
theorem evalPoly_take (ρ : List ℝ) {m : ℕ} {f : KPoly} (hf : ∀ u ∈ f, u.1.length ≤ m) :
    Kernel.evalPoly (ρ.take m) f = Kernel.evalPoly ρ f := by
  induction f with
  | nil => rfl
  | cons u f ih =>
    simp only [Kernel.evalPoly]
    rw [evalMono_take ρ m _ (hf u (List.mem_cons_self ..)),
      ih fun v hv ↦ hf v (List.mem_cons_of_mem _ hv)]

/-- Moving the last coordinate to the front with `Cert.toFront` and evaluating at `Fin.cons t x`
is evaluating at `Fin.snoc x t`. -/
private theorem toFront_eq (k : ℕ) (x : Fin k → ℝ) (t : ℝ) :
    (Fin.cons t x : Fin (k + 1) → ℝ) ∘ Cert.toFront k = Fin.snoc x t := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Cert.toFront]
  · have hj : (j.castSucc : Fin (k + 1)).val ≠ k := by simp; omega
    simp only [Function.comp_apply, Cert.toFront, hj, dite_false, Fin.snoc_castSucc]
    exact Fin.cons_succ (α := fun _ ↦ ℝ) t x j

/-- A term list with exponent lists of length `n` evaluates as its denotation. -/
theorem evalPoly_ofFn {n : ℕ} {f : KPoly} (hf : ∀ u ∈ f, u.1.length = n) (ρ : Fin n → ℝ) :
    Kernel.evalPoly (List.ofFn ρ) f = RealFormula.Poly.eval (MvPoly.Kernel.denote f) ρ := by
  rw [Kernel.evalPoly_denote f _ List.length_ofFn hf]
  congr 1
  funext i
  simp [List.getD_eq_getElem?_getD, i.isLt]

/-- Let every exponent list of `f` have length `k + 1`. Rename the variables of the denotation
of `f` by `Cert.toFront k`, which moves the last variable to position `0` and shifts the others
up by one, single out variable `0` with `finSuccEquiv`, and evaluate the coefficients at
`x ∈ ℝᵏ`. The result is `fibre f (List.ofFn x)`, the polynomial `t ↦ f(x, t)` in the last
variable. -/
theorem map_finSuccEquiv_eq_fibre {k : ℕ} {f : KPoly} (hf : ∀ u ∈ f, u.1.length = k + 1)
    (x : Fin k → ℝ) :
    (MvPolynomial.finSuccEquiv ℤ k (HexMvPolyTheory.toMvPolynomial
        (MvPoly.rename Mono.lex (Cert.toFront k) (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1))))).map
      (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) = fibre f (List.ofFn x) := by
  refine Polynomial.funext fun t ↦ ?_
  rw [MvPolynomial.polynomial_eval_map_finSuccEquiv, HexMvPolyTheory.eval₂_toMvPolynomial,
    eval_fibre (by simpa using fun u hu ↦ (hf u hu).le) t]
  change RealFormula.Poly.eval _ _ = _
  erw [RealFormula.Poly.rename_correct (Cert.toFront k)]
  rw [toFront_eq, ← evalPoly_ofFn hf, List.ofFn_succ', List.concat_eq_append]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

end HexCoveringsTheory
