/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexReflectTheory.Kernel
public import HexReflectTheory.Residue
public import HexReflect.KernelResidue
public import HexMvPolyTheory.KernelResidue

public section

/-!
Interpretation of `hex-reflect`'s residue kernel replay. `Hex.Reflect.Kernel.ringListMod p k e`
replays a reflected expression with coefficients reduced modulo `p`. For
`[Hex.ZMod64.Bounds p]`, a commutative ring of characteristic `p > 1` and `varBound e ≤ k`,
`eval_ringListMod` proves that the residue denotation `denoteMod p` of that list evaluates
to `e.denote ctx` through `residueHom p`, and `eval_checkedMod` transfers this, under the
same hypotheses, to any list that passes the structural `Hex.MvPoly.Kernel.beq` check.
-/

namespace HexReflectTheory.Kernel

open Hex Hex.Reflect Hex.Reflect.Kernel Hex.MvPoly.Kernel
open scoped HexMvPolyTheory HexModArithTheory.ZMod64

variable (p : Nat) [Hex.ZMod64.Bounds p]

/-- The sealed environment's evaluation in characteristic `p`. -/
noncomputable abbrev homMod {F : Type u} [CommRing F] [CharP F p]
    (k : Nat) (ctx : Lean.RArray F) : MvPoly k (Hex.ZMod64 p) Mono.grevlex →+* F :=
  HexMvPolyTheory.eval₂MathlibHom (residueHom p F) (ctxValuation ctx k)

/-- The replayed residue constant `z` denotes `C z` over `ZMod64 p`. -/
theorem denote_constantMod (k : Nat) (z : Int) :
    denoteMod p (cmp := Mono.grevlex) (constantMod p k z) =
      (MvPoly.C (z : Hex.ZMod64 p) : MvPoly k (Hex.ZMod64 p) Mono.grevlex) := by
  cases z with
  | ofNat n =>
    rw [constantMod, denoteMod_smulMod p n (oneMod_canonical p k), denoteMod_oneMod, mul_one]
    rfl
  | negSucc n =>
    rw [constantMod, denoteMod_negMod p (smulMod_canonical p (n + 1) (oneMod_canonical p k)),
      denoteMod_smulMod p (n + 1) (oneMod_canonical p k), denoteMod_oneMod, mul_one]
    change -(MvPoly.C ((n + 1 : Nat) : Hex.ZMod64 p)) = MvPoly.C (-((n + 1 : Nat) : Hex.ZMod64 p))
    symm
    apply HexMvPolyTheory.equiv.injective
    simp [HexMvPolyTheory.equiv_apply, HexMvPolyTheory.toMvPolynomial_C]

/-- For `1 < p`, the replayed residue atom `i` denotes the variable `X i`. -/
theorem denote_atomMod (hp : 1 < p) (k i : Nat) (hi : i < k) :
    denoteMod p (cmp := Mono.grevlex) (atomMod p k i) =
      (MvPoly.X ⟨i, hi⟩ : MvPoly k (Hex.ZMod64 p) Mono.grevlex) := by
  simp only [atomMod, Nat.blt_eq.mpr hp, ↓reduceIte, denoteMod, toResidues,
    CoeffMap.map, List.map_cons, List.map_nil, denote, mono_unitExp k i hi, MvPoly.add_zero]
  rfl

/-- Residue repeated squaring with enough fuel denotes the `n`-th power of a canonical
residue list. -/
theorem denote_powBySqMod (k : Nat) (a : PolyList Nat) (ha : CanonicalMod p k a)
    (fuel n : Nat) (hn : n ≤ fuel) :
    denoteMod p (cmp := Mono.grevlex) (powBySqMod p k a fuel n) =
      (denoteMod p (cmp := Mono.grevlex) a : MvPoly k (Hex.ZMod64 p) Mono.grevlex) ^ n := by
  induction fuel generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    simpa only [powBySqMod, pow_zero] using
      (denoteMod_oneMod p (n := k) (cmp := Mono.grevlex))
  | succ fuel ih =>
    simp only [powBySqMod]
    split
    · next h0 =>
      obtain rfl : n = 0 := by simpa using h0
      simpa only [pow_zero] using (denoteMod_oneMod p (n := k) (cmp := Mono.grevlex))
    · next h0 =>
      have hh := canonical_powBySqMod p k a fuel (n / 2) ha
      have ih' := ih (n / 2) (by simp at h0; omega)
      rw [pow_halves]
      split
      · next he =>
        rw [ite_eq_left (by simpa using he), denoteMod_mulMod p hh hh, ih']
      · next he =>
        rw [ite_eq_right (by simpa using he), denoteMod_mulMod p (mulMod_canonical p hh hh) ha,
          denoteMod_mulMod p hh hh, ih']

/-- The replayed residue power `powerMod p k a n` of a canonical list denotes the `n`-th
power. -/
theorem denote_powerMod (k : Nat) (a : PolyList Nat) (n : Nat) (ha : CanonicalMod p k a) :
    denoteMod p (cmp := Mono.grevlex) (powerMod p k a n) =
      (denoteMod p (cmp := Mono.grevlex) a : MvPoly k (Hex.ZMod64 p) Mono.grevlex) ^ n := by
  unfold powerMod
  split
  · next h0 =>
    obtain rfl : n = 0 := by simpa using h0
    simpa only [pow_zero] using (denoteMod_oneMod p (n := k) (cmp := Mono.grevlex))
  split
  · split
    · rename_i e c hc
      have hc1 : c = 1 := by simpa using hc
      subst hc1
      simp only [denoteMod, toResidues, CoeffMap.map, List.map_cons, List.map_nil]
      exact denote_scaleExp k n e
    · exact denote_powBySqMod p k _ ha n n le_rfl
  · exact denote_powBySqMod p k _ ha n n le_rfl

variable {F : Type u} [CommRing F] [CharP F p]

/-- The residue evaluation homomorphism sends the variable `X i` to the atom at `i`. -/
@[simp] theorem eval_XMod (k : Nat) (ctx : Lean.RArray F) (i : Fin k) :
    homMod p k ctx (MvPoly.X i) = ctxValuation ctx k i := by
  simp [homMod, HexMvPolyTheory.eval₂MathlibHom, HexMvPolyTheory.equiv_apply,
    HexMvPolyTheory.toMvPolynomial_X]

/-- Natural-residue replay agrees with the original ring expression. -/
theorem eval_ringListMod (hp : 1 < p) (k : Nat) (ctx : Lean.RArray F) (e : RingExpr)
    (h : RingExpr.varBound e ≤ k) :
    homMod p k ctx (denoteMod p (cmp := Mono.grevlex) (ringListMod p k e)) = e.denote ctx := by
  induction e with
  | num z | intCast z =>
    rw [ringListMod, denote_constantMod]
    change homMod p k ctx (z : MvPoly k (Hex.ZMod64 p) Mono.grevlex) = _
    rw [map_intCast]
    simp [Lean.Grind.CommRing.Expr.denote, Lean.Grind.CommRing.denoteInt_eq]
  | natCast z =>
    rw [ringListMod, denote_constantMod]
    change homMod p k ctx ((z : Int) : MvPoly k (Hex.ZMod64 p) Mono.grevlex) = _
    rw [map_intCast]
    simp [Lean.Grind.CommRing.Expr.denote]
  | var i =>
    rw [ringListMod, denote_atomMod p hp k i (by simp only [RingExpr.varBound] at h; omega),
      eval_XMod]
    simp [Lean.Grind.CommRing.Expr.denote, Lean.Grind.CommRing.Var.denote, ctxValuation]
  | add a b ha hb =>
    rw [ringListMod, denoteMod_addMod p (canonical_ringListMod p k a) (canonical_ringListMod p k b),
      map_add, ha (by simp [RingExpr.varBound] at h; omega), hb (by simp [RingExpr.varBound] at h; omega)]
    rfl
  | sub a b ha hb =>
    rw [ringListMod, denoteMod_subMod p (canonical_ringListMod p k a) (canonical_ringListMod p k b),
      map_sub, ha (by simp [RingExpr.varBound] at h; omega), hb (by simp [RingExpr.varBound] at h; omega)]
    rfl
  | mul a b ha hb =>
    rw [ringListMod, denoteMod_mulMod p (canonical_ringListMod p k a) (canonical_ringListMod p k b),
      map_mul, ha (by simp [RingExpr.varBound] at h; omega), hb (by simp [RingExpr.varBound] at h; omega)]
    rfl
  | neg a ha =>
    rw [ringListMod, denoteMod_negMod p (canonical_ringListMod p k a), map_neg, ha h]
    rfl
  | pow a n ha =>
    rw [ringListMod, denote_powerMod p k _ n (canonical_ringListMod p k a), map_pow, ha h]
    rfl

/-- Structural equality identifies a quoted residue polynomial with an entry. -/
theorem eval_checkedMod (hp : 1 < p) (k : Nat) (ctx : Lean.RArray F) (e : RingExpr)
    (a : PolyList Nat) (hbound : RingExpr.varBound e ≤ k)
    (h : beq (ringListMod p k e) a = true) :
    homMod p k ctx (denoteMod p (cmp := Mono.grevlex) a) = e.denote ctx := by
  rw [← beq_eq_true_iff.mp h]
  exact eval_ringListMod p hp k ctx e hbound

end HexReflectTheory.Kernel
