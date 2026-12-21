/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexReflect.Kernel
public import HexReflect.Proof
public import HexMvPolyTheory.Aeval

public section

/-!
Interpretation of `hex-reflect`'s integer kernel replay. `Hex.Reflect.Kernel.ringList k e`
replays a reflected ring expression as a canonical term list by structural recursion.
When `varBound e ≤ k`, `eval_ringList` proves that its denotation evaluates to
`e.denote ctx` under the atom valuation, and `eval_checked` transfers this, under the same
bound, to any list that passes the structural `Hex.MvPoly.Kernel.beq` check, which is a
certificate's only computational premise.
-/

namespace HexReflectTheory.Kernel

open Hex Hex.Reflect Hex.Reflect.Kernel Hex.MvPoly.Kernel
open scoped HexMvPolyTheory
attribute [local instance 2000] Ring.toGrindRing

private theorem zeroExp_getD (k j : Nat) : (zeroExp k).getD j 0 = 0 := by
  induction k generalizing j with
  | zero => simp [zeroExp]
  | succ k ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

/-- Entry `j` of the unit exponent list `unitExp k i` is `1` at `i` and `0` elsewhere. -/
theorem unitExp_getD (k i j : Nat) (hj : j < k) :
    (unitExp k i).getD j 0 = if j = i then 1 else 0 := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => simpa only [unitExp, List.getD_cons_succ, Nat.succ_ne_zero, ite_false]
          using zeroExp_getD k j
    | succ i =>
      cases j with
      | zero => simp [unitExp]
      | succ j => simpa only [unitExp, List.getD_cons_succ, Nat.succ.injEq]
          using ih i j (by omega)

/-- The unit exponent list for `i` decodes to the unit monomial at `i`. -/
theorem mono_unitExp (k i : Nat) (hi : i < k) :
    mono k (unitExp k i) = Mono.unit ⟨i, hi⟩ := by
  apply Vector.ext
  intro j hj
  let j' : Fin k := ⟨j, hj⟩
  change (mono k (unitExp k i))[j'] = (Mono.unit ⟨i, hi⟩)[j']
  rw [get_mono, unitExp_getD k i j hj, Mono.getElem_unit]
  simp [j', Fin.ext_iff]

/-- The replayed atom `i` denotes the variable `X i`. -/
theorem denote_atom (k i : Nat) (hi : i < k) :
    denote (cmp := Mono.grevlex) (atom k i) =
      (MvPoly.X ⟨i, hi⟩ : MvPoly k Int Mono.grevlex) := by
  simp only [atom, denote, mono_unitExp k i hi, MvPoly.add_zero]
  rfl

/-- The replayed integer constant `z` denotes `C z`. -/
theorem denote_constant (k : Nat) (z : Int) :
    denote (cmp := Mono.grevlex) (constant k z) =
      (MvPoly.C z : MvPoly k Int Mono.grevlex) := by
  rw [constant, denote_smul, denote_one, MvPoly.mul_one]

/-- The exponent split used by squaring: `d ^ n` from `d ^ (n / 2)`. -/
theorem pow_halves {M : Type u} [Monoid M] (d : M) (n : Nat) :
    d ^ n = if n % 2 = 0 then d ^ (n / 2) * d ^ (n / 2) else d ^ (n / 2) * d ^ (n / 2) * d := by
  split
  · rw [← pow_add]; congr 1; omega
  · rw [← pow_add, ← pow_succ]; congr 1; omega

/-- Repeated squaring with enough fuel denotes the `n`-th power of a canonical list. -/
theorem denote_powBySq (k : Nat) (p : PolyList Int) (hp : Canonical k p) (fuel n : Nat)
    (hn : n ≤ fuel) :
    denote (cmp := Mono.grevlex) (powBySq k p fuel n) =
      (denote (cmp := Mono.grevlex) p : MvPoly k Int Mono.grevlex) ^ n := by
  induction fuel generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    simpa only [powBySq, pow_zero] using
      (denote_one (n := k) (κ := Int) (cmp := Mono.grevlex))
  | succ fuel ih =>
    simp only [powBySq]
    split
    · next h0 =>
      obtain rfl : n = 0 := by simpa using h0
      simpa only [pow_zero] using (denote_one (n := k) (κ := Int) (cmp := Mono.grevlex))
    · next h0 =>
      have hh := canonical_powBySq k p fuel (n / 2) hp
      have ih' := ih (n / 2) (by simp at h0; omega)
      rw [pow_halves]
      split
      · next he =>
        rw [ite_eq_left (by simpa using he), denote_mul _ _ hh.1 hh.1, ih']
      · next he =>
        rw [ite_eq_right (by simpa using he), denote_mul _ _ (mul_canonical hh hh).1 hp.1,
          denote_mul _ _ hh.1 hh.1, ih']

/-- Multiplying every exponent by `n` scales the decoded monomial by `n`. -/
theorem mono_scaleExp (k n : Nat) (e : List Nat) :
    mono k (e.map (· * n)) = Mono.scale n (mono k e) := by
  apply Vector.ext
  intro j hj
  let j' : Fin k := ⟨j, hj⟩
  change (mono k (e.map (· * n)))[j'] = (Mono.scale n (mono k e))[j']
  rw [get_mono, Mono.getElem_scale, get_mono]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases e[j']? <;> simp [Nat.mul_comm]

/-- Scaling the exponent list of a coefficient-one monomial is exponentiation. -/
theorem denote_scaleExp {κ : Type u} [CommSemiring κ] [BEq κ] [LawfulBEq κ] [DecidableEq κ]
    (k n : Nat) (e : List Nat) :
    denote (cmp := Mono.grevlex) [(e.map (· * n), (1 : κ))] =
      (denote (cmp := Mono.grevlex) [(e, (1 : κ))] : MvPoly k κ Mono.grevlex) ^ n := by
  simp only [denote, MvPoly.add_zero, mono_scaleExp]
  induction n with
  | zero =>
    rw [Mono.zero_scale, pow_zero]
    rfl
  | succ n ih =>
    rw [pow_succ, ← ih]
    rw [MvPoly.monomial_mul_monomial, Lean.Grind.Semiring.mul_one]
    congr 1
    apply Vector.ext
    intro j hj
    simp [Mono.mul, Mono.scale, Nat.add_mul]

/-- The replayed power `power k p n` of a canonical list denotes the `n`-th power. -/
theorem denote_power (k : Nat) (p : PolyList Int) (n : Nat) (hp : Canonical k p) :
    denote (cmp := Mono.grevlex) (power k p n) =
      (denote (cmp := Mono.grevlex) p : MvPoly k Int Mono.grevlex) ^ n := by
  unfold power
  split
  · next h0 =>
    obtain rfl : n = 0 := by simpa using h0
    simpa only [pow_zero] using (denote_one (n := k) (κ := Int) (cmp := Mono.grevlex))
  split
  · split
    · rename_i e c hc
      have hc1 : c = 1 := by simpa using hc
      subst hc1
      exact denote_scaleExp k n e
    · exact denote_powBySq k _ hp n n le_rfl
  · exact denote_powBySq k _ hp n n le_rfl

variable {F : Type u} [CommRing F]

/-- The sealed atom environment's evaluation homomorphism. -/
noncomputable abbrev hom (k : Nat) (ctx : Lean.RArray F) :
    MvPoly k Int Mono.grevlex →+* F :=
  HexMvPolyTheory.eval₂MathlibHom (Int.castRingHom F) (ctxValuation ctx k)

/-- The evaluation homomorphism sends the constant `C z` to the cast of `z`. -/
theorem eval_C (k : Nat) (ctx : Lean.RArray F) (z : Int) :
    hom k ctx (MvPoly.C z) = (z : F) := by
  change hom k ctx (z : MvPoly k Int Mono.grevlex) = (z : F)
  exact map_intCast (hom k ctx) z

/-- Evaluation of a scaled list is the cast scalar times the evaluation of the list. -/
theorem eval_smul (k : Nat) (ctx : Lean.RArray F) (z : Int) (p : PolyList Int) :
    hom k ctx (denote (cmp := Mono.grevlex) (smul z p)) =
      (z : F) * hom k ctx (denote (cmp := Mono.grevlex) p) := by
  rw [denote_smul, map_mul, eval_C]

/-- Interpretation of the structurally replayed reflected syntax. -/
theorem eval_ringList (k : Nat) (ctx : Lean.RArray F) (e : RingExpr)
    (h : RingExpr.varBound e ≤ k) :
    hom k ctx (denote (cmp := Mono.grevlex) (ringList k e)) = e.denote ctx := by
  induction e with
  | num z | intCast z =>
    rw [ringList, denote_constant]
    simp [hom, HexMvPolyTheory.eval₂MathlibHom, HexMvPolyTheory.equiv_apply,
      HexMvPolyTheory.toMvPolynomial_C, Lean.Grind.CommRing.Expr.denote,
      Lean.Grind.CommRing.denoteInt_eq]
    all_goals exact map_intCast (MvPolynomial.eval₂Hom (Int.castRingHom F) (ctxValuation ctx k)) z
  | natCast z =>
    rw [ringList, denote_constant]
    simp [hom, HexMvPolyTheory.eval₂MathlibHom, HexMvPolyTheory.equiv_apply,
      HexMvPolyTheory.toMvPolynomial_C, Lean.Grind.CommRing.Expr.denote]
  | var i =>
    rw [ringList, denote_atom k i (by simp only [RingExpr.varBound] at h; omega)]
    simp [hom, HexMvPolyTheory.eval₂MathlibHom, HexMvPolyTheory.equiv_apply,
      HexMvPolyTheory.toMvPolynomial_X, Lean.Grind.CommRing.Expr.denote, Lean.Grind.CommRing.Var.denote, ctxValuation]
  | add a b ha hb =>
    rw [ringList, denote_add, map_add, ha (by simp [RingExpr.varBound] at h; omega),
      hb (by simp [RingExpr.varBound] at h; omega)]
    rfl
  | sub a b ha hb =>
    rw [ringList, denote_sub, map_sub, ha (by simp [RingExpr.varBound] at h; omega),
      hb (by simp [RingExpr.varBound] at h; omega)]
    rfl
  | mul a b ha hb =>
    rw [ringList, denote_mul _ _ (canonical_ringList k a).1 (canonical_ringList k b).1,
      map_mul, ha (by simp [RingExpr.varBound] at h; omega),
      hb (by simp [RingExpr.varBound] at h; omega)]
    rfl
  | neg a ha =>
    rw [ringList, denote_neg, map_neg, ha h]
    rfl
  | pow a n ha =>
    rw [ringList, denote_power k _ n (canonical_ringList k a), map_pow, ha h]
    rfl

/-- An entry's quoted polynomial is defined by its canonical list. The only
computational premise is structural list equality, not equality of trees. -/
theorem eval_checked (k : Nat) (ctx : Lean.RArray F) (e : RingExpr) (p : PolyList Int)
    (hbound : RingExpr.varBound e ≤ k)
    (h : beq (ringList k e) p = true) :
    hom k ctx (denote (cmp := Mono.grevlex) p) = e.denote ctx := by
  rw [← beq_eq_true_iff.mp h]
  exact eval_ringList k ctx e hbound

end HexReflectTheory.Kernel
