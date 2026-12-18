/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexReflect.Provider
public import HexBasic.Fold

public section

/-!
Conversion commutes with interpretation.

The theorems here relate `Hex.MvPoly.eval₂` of a converted polynomial to the
Grind denotation of the reflected source. They are proved from the denotation
theorems of `toPoly` and `toPolyC` (`denote_toPoly`, `denote_toPolyC`), which
follow core's `Expr.denote_toPoly` and `Expr.denote_toPolyC` with the power
lemma `denote_powPoly`, together with the evaluation laws of `Hex.MvPoly`.
The valuation of the sealed atoms is read from the same `RArray` context that
denotes the reflected syntax, so no side condition relates the two.
-/

namespace Hex.Reflect

open Lean.Grind.CommRing

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

universe u

variable {α : Type u} {n : Nat}

/-- The specification monomial evaluates to the Grind monomial's denotation. -/
theorem prod_monoSpec [Lean.Grind.CommSemiring α] (ctx : Lean.RArray α) (x : Fin n → α)
    (hx : ∀ i : Fin n, x i = ctx.get i.val) :
    ∀ (m : Mon) (mo : Mono n), monoSpec? n m = some mo →
      Mono.prod x mo = m.denote ctx
  | .unit, mo, h => by
    simp only [monoSpec?_unit, Option.some.injEq] at h
    subst h
    simp [Mon.denote, Mono.prod_zero]
  | .mult pw m, mo, h => by
    rw [monoSpec?_mult] at h
    split at h
    · rename_i hlt
      cases hrest : monoSpec? n m with
      | none => simp [hrest] at h
      | some rest =>
        simp only [hrest, Option.map_some, Option.some.injEq] at h
        subst h
        rw [Mono.prod_mul, Mono.prod_scale_unit, prod_monoSpec ctx x hx m rest hrest]
        simp [Mon.denote, Power.denote_eq, hx]
        rfl
    · cases h

/-- A translated monomial evaluates to the Grind monomial's denotation. -/
theorem prod_monoOfMon [Lean.Grind.CommSemiring α] (ctx : Lean.RArray α) (x : Fin n → α)
    (hx : ∀ i : Fin n, x i = ctx.get i.val) (m : Mon) (mo : Mono n)
    (h : monoOfMon? n m = some mo) : Mono.prod x mo = m.denote ctx :=
  prod_monoSpec ctx x hx m mo (monoOfMon_eq n m ▸ h)

/-- A translated term list sums to the Grind polynomial's denotation. -/
theorem foldl_polyTerms [Lean.Grind.CommRing α] (ctx : Lean.RArray α) (x : Fin n → α)
    (hx : ∀ i : Fin n, x i = ctx.get i.val) :
    ∀ (p : Poly) (ts : List (Mono n × Int)), polyTerms? n p = some ts →
      ts.foldl (fun acc t => acc + (t.2 : α) * Mono.prod x t.1) 0 = p.denote ctx
  | .num k, ts, h => by
    simp only [polyTerms?, Option.some.injEq] at h
    subst h
    by_cases hk : k = 0
    · subst hk
      simp [Poly.denote, Lean.Grind.Ring.intCast_zero]
    · simp [hk, Poly.denote, Mono.prod_zero, Lean.Grind.Semiring.mul_one,
        Lean.Grind.AddCommMonoid.zero_add]
  | .add k m p, ts, h => by
    simp only [polyTerms?, bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨mo, hmo, rest, hrest, rfl⟩ := h
    rw [List.foldl_cons, List.foldl_add_eq_add_foldl, foldl_polyTerms ctx x hx p rest hrest]
    simp [Poly.denote, Lean.Grind.Ring.zsmul_eq_intCast_mul,
      prod_monoOfMon ctx x hx m mo hmo, Lean.Grind.AddCommMonoid.zero_add]

section Powers

open Lean.Grind

variable [Lean.Grind.CommRing α] (ctx : Lean.RArray α)

/-- Squaring computes the power for any product that denotes multiplication. -/
theorem denote_powSq {mul : Poly → Poly → Poly}
    (hmul : ∀ a b, (mul a b).denote ctx = a.denote ctx * b.denote ctx) (p : Poly) :
    ∀ fuel n, n ≤ fuel → (powSq mul p fuel n).denote ctx = p.denote ctx ^ n
  | 0, n, hn => by
    obtain rfl : n = 0 := by omega
    simp [powSq, Poly.denote, Ring.intCast_one, Semiring.pow_zero]
  | fuel + 1, n, hn => by
    unfold powSq
    split
    · next h0 =>
      obtain rfl : n = 0 := by simpa using h0
      simp [Poly.denote, Ring.intCast_one, Semiring.pow_zero]
    split
    · next h1 =>
      obtain rfl : n = 1 := by simpa using h1
      rw [Semiring.pow_one]
    have ih := denote_powSq hmul p fuel (n / 2) (by omega)
    dsimp only
    split
    · next he =>
      rw [hmul, ih, ← Semiring.pow_add]
      congr 1
      have : n % 2 = 0 := by simpa using he
      omega
    · next he =>
      rw [hmul, hmul, ih, ← Semiring.pow_add, CommSemiring.mul_comm, ← Semiring.pow_succ]
      congr 1
      have : n % 2 = 1 := by simp at he; omega
      omega

/-- `powPoly` with integer products is the power. -/
theorem denote_powPoly (p : Poly) (n : Nat) :
    (powPoly Poly.mul p n).denote ctx = p.denote ctx ^ n := by
  unfold powPoly
  split
  · next h0 =>
    obtain rfl : n = 0 := by simpa using h0
    simp [Poly.denote, Ring.intCast_one, Semiring.pow_zero]
  split
  · exact denote_powSq ctx (Poly.denote_mul ctx) p n n (Nat.le_refl n)
  · next h0 _ =>
    rw [mulRuns_eq_pow p n (by simpa using h0), Poly.denote_pow]

/-- `powPoly` with products modulo the characteristic is the power. -/
theorem denote_powPolyC {c : Nat} [Lean.Grind.IsCharP α c] (p : Poly) (n : Nat) :
    (powPoly (fun p q => p.mulC q c) p n).denote ctx = p.denote ctx ^ n := by
  unfold powPoly
  split
  · next h0 =>
    obtain rfl : n = 0 := by simpa using h0
    simp [Poly.denote, Ring.intCast_one, Semiring.pow_zero]
  split
  · exact denote_powSq ctx (fun a b => Poly.denote_mulC ctx a b) p n n (Nat.le_refl n)
  · next h0 _ =>
    rw [mulRuns_eq_powC c p n (by simpa using h0), Poly.denote_powC]

open Lean.Grind.AddCommMonoid Lean.Grind.Semiring Lean.Grind.Ring in
/-- `toPoly` denotes the reflected expression. -/
theorem denote_toPoly (e : RingExpr) : (toPoly e).denote ctx = e.denote ctx := by
  fun_induction toPoly
    <;> simp [Expr.denote, Poly.denote, Poly.denote_ofVar, Poly.denote_combine,
          Poly.denote_mul, Poly.denote_mulConst, denote_powPoly, litPow_eq, intCast_pow, intCast_neg,
          intCast_one, neg_mul, one_mul, sub_eq_add_neg, denoteInt_eq, *]
  next => rw [Ring.intCast_natCast]
  next a k h => simp at h; simp [h, Semiring.pow_zero]
  next => rw [Ring.intCast_natCast]
  next => simp [Poly.denote_ofMon, Mon.denote, Power.denote_eq, mul_one]

open Lean.Grind.AddCommMonoid Lean.Grind.Semiring Lean.Grind.Ring in
/-- `toPolyC c` denotes the reflected expression in characteristic `c`. -/
theorem denote_toPolyC {c : Nat} [Lean.Grind.IsCharP α c] (e : RingExpr) :
    (toPolyC c e).denote ctx = e.denote ctx := by
  fun_induction toPolyC
    <;> simp [Expr.denote, Poly.denote, Poly.denote_ofVar, Poly.denote_combineC,
          Poly.denote_mulC, Poly.denote_mulConstC, denote_powPolyC, litPow_eq, denoteInt_eq, *]
  case case1 | case3 => rw [IsCharP.intCast_emod]
  case case2 => rw [IsCharP.intCast_emod, Ring.intCast_natCast]
  case case7 => rw [intCast_neg, neg_mul, intCast_one, one_mul]
  case case8 => rw [intCast_neg, neg_mul, intCast_one, one_mul, sub_eq_add_neg]
  case case9 h => simp at h; simp [h, Semiring.pow_zero, intCast_one]
  case case10 => rw [IsCharP.intCast_emod, intCast_pow]
  case case11 => simp [Poly.denote_ofMon, Mon.denote, Power.denote_eq, mul_one]

end Powers

section Conversion

variable {C : Type} [Zero C] [Add C] [BEq C] [LawfulBEq C]
  {cmp : Mono n → Mono n → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
  {ofInt : Int → C} {interp : C → α}

/-- Evaluating the polynomial built from a translated term list through a
lawful coefficient interpretation gives the Grind polynomial's
denotation. -/
theorem eval₂_ofIntTerms [Lean.Grind.CommRing α] (laws : CoeffLaws ofInt interp)
    (ctx : Lean.RArray α) (x : Fin n → α) (hx : ∀ i : Fin n, x i = ctx.get i.val)
    {p : Poly} {ts : List (Mono n × Int)} (h : polyTerms? n p = some ts) :
    MvPoly.eval₂ interp x (ofIntTerms (cmp := cmp) ofInt ts) = p.denote ctx := by
  letI : DecidableEq C := instDecidableEqOfLawfulBEq
  unfold ofIntTerms
  rw [MvPoly.eval₂_ofTerms interp x laws.interp_zero laws.interp_add, List.foldl_map,
    ← foldl_polyTerms ctx x hx p ts h]
  apply List.foldl_congr
  intro acc t _
  rw [laws.interp_ofInt]

/-- Conversion without characteristic evidence commutes with
interpretation. -/
theorem eval₂_convertTerms [Lean.Grind.CommRing α] (laws : CoeffLaws ofInt interp)
    (ctx : Lean.RArray α) (x : Fin n → α) (hx : ∀ i : Fin n, x i = ctx.get i.val)
    {e : RingExpr} {ts : List (Mono n × Int)} (h : convertTerms? n none e = some ts) :
    MvPoly.eval₂ interp x (ofIntTerms (cmp := cmp) ofInt ts) = e.denote ctx := by
  rw [eval₂_ofIntTerms laws ctx x hx (polyTerms_of_convertTerms h)]
  exact denote_toPoly ctx e

/-- Conversion modulo the characteristic commutes with interpretation. -/
theorem eval₂_convertTermsC [Lean.Grind.CommRing α] {c : Nat} [Lean.Grind.IsCharP α c]
    (laws : CoeffLaws ofInt interp)
    (ctx : Lean.RArray α) (x : Fin n → α) (hx : ∀ i : Fin n, x i = ctx.get i.val)
    {e : RingExpr} {ts : List (Mono n × Int)} (h : convertTerms? n (some c) e = some ts) :
    MvPoly.eval₂ interp x (ofIntTerms (cmp := cmp) ofInt ts) = e.denote ctx := by
  rw [eval₂_ofIntTerms laws ctx x hx (polyTerms_of_convertTerms h)]
  exact denote_toPolyC ctx e

set_option linter.deprecated false in
/-- The `convert?` form of `eval₂_convertTerms`. Unused; scheduled for removal. -/
@[deprecated eval₂_convertTerms (since := "2026-12-18")]
theorem eval₂_convert [Lean.Grind.CommRing α] (laws : CoeffLaws ofInt interp)
    (ctx : Lean.RArray α) (x : Fin n → α) (hx : ∀ i : Fin n, x i = ctx.get i.val)
    {e : RingExpr} {q : MvPoly n C cmp} (h : convert? n none cmp ofInt e = some q) :
    MvPoly.eval₂ interp x q = e.denote ctx := by
  unfold convert? at h
  cases hts : convertTerms? n none e with
  | none => rw [hts] at h; cases h
  | some ts =>
    rw [hts, Option.map_some, Option.some.injEq] at h
    subst h
    exact eval₂_convertTerms laws ctx x hx hts

set_option linter.deprecated false in
/-- The `convert?` form of `eval₂_convertTermsC`. Unused; scheduled for removal. -/
@[deprecated eval₂_convertTermsC (since := "2026-12-18")]
theorem eval₂_convertC [Lean.Grind.CommRing α] {c : Nat} [Lean.Grind.IsCharP α c]
    (laws : CoeffLaws ofInt interp)
    (ctx : Lean.RArray α) (x : Fin n → α) (hx : ∀ i : Fin n, x i = ctx.get i.val)
    {e : RingExpr} {q : MvPoly n C cmp} (h : convert? n (some c) cmp ofInt e = some q) :
    MvPoly.eval₂ interp x q = e.denote ctx := by
  unfold convert? at h
  cases hts : convertTerms? n (some c) e with
  | none => rw [hts] at h; cases h
  | some ts =>
    rw [hts, Option.map_some, Option.some.injEq] at h
    subst h
    exact eval₂_convertTermsC laws ctx x hx hts


/-- The valuation read directly from the denotation context. -/
abbrev ctxValuation (ctx : Lean.RArray α) (n : Nat) : Fin n → α :=
  fun i => ctx.get i.val

/-- `eval₂_convertTerms` at the context valuation, with the term list as the
certificate. -/
theorem eval₂_convertTerms_ctx [Lean.Grind.CommRing α] (laws : CoeffLaws ofInt interp)
    (ctx : Lean.RArray α) {e : RingExpr} {ts : List (Mono n × Int)}
    (h : convertTerms? n none e = some ts) :
    MvPoly.eval₂ interp (ctxValuation ctx n) (ofIntTerms (cmp := cmp) ofInt ts) =
      e.denote ctx :=
  eval₂_convertTerms laws ctx _ (fun _ => rfl) h

/-- `eval₂_convertTermsC` at the context valuation, with the term list as the
certificate. -/
theorem eval₂_convertTermsC_ctx [Lean.Grind.CommRing α] {c : Nat} [Lean.Grind.IsCharP α c]
    (laws : CoeffLaws ofInt interp)
    (ctx : Lean.RArray α) {e : RingExpr} {ts : List (Mono n × Int)}
    (h : convertTerms? n (some c) e = some ts) :
    MvPoly.eval₂ interp (ctxValuation ctx n) (ofIntTerms (cmp := cmp) ofInt ts) =
      e.denote ctx :=
  eval₂_convertTermsC laws ctx _ (fun _ => rfl) h

/-- Interpretation of a normalized polynomial at the context valuation, from a
sparse certificate: the normal form `p` is checked against `normalize`, and its
variables against `n`, without building exponent vectors. The proof
reconstruction uses this form. -/
theorem eval₂_normalize_ctx [Lean.Grind.CommRing α] (laws : CoeffLaws ofInt interp)
    (ctx : Lean.RArray α) {e : RingExpr} {p : Poly} (hv : varsBelow n p = true)
    (h : normalize none e = p) :
    MvPoly.eval₂ interp (ctxValuation ctx n)
        (ofIntTerms (cmp := cmp) ofInt ((polyTerms? n p).getD [])) =
      e.denote ctx := by
  obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.mp (polyTerms?_isSome hv)
  rw [hts, Option.getD_some, eval₂_ofIntTerms laws ctx _ (fun _ => rfl) hts, ← h]
  exact denote_toPoly ctx e

/-- `eval₂_normalize_ctx` modulo the characteristic. -/
theorem eval₂_normalizeC_ctx [Lean.Grind.CommRing α] {c : Nat} [Lean.Grind.IsCharP α c]
    (laws : CoeffLaws ofInt interp)
    (ctx : Lean.RArray α) {e : RingExpr} {p : Poly} (hv : varsBelow n p = true)
    (h : normalize (some c) e = p) :
    MvPoly.eval₂ interp (ctxValuation ctx n)
        (ofIntTerms (cmp := cmp) ofInt ((polyTerms? n p).getD [])) =
      e.denote ctx := by
  obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.mp (polyTerms?_isSome hv)
  rw [hts, Option.getD_some, eval₂_ofIntTerms laws ctx _ (fun _ => rfl) hts, ← h]
  exact denote_toPolyC ctx e

end Conversion

end Hex.Reflect
