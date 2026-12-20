/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRCF.CoeffListCheck
public import HexRealRootsTheory.IsolateRoots

public section

/-!
# Reflected real polynomial expressions

`RealExpr` is the syntax of the real polynomial expressions that `rcf`
accepts: one variable, numerals, scientific literals such as `0.5`, casts of
integer and rational literals, `+`, `-`, `*`,
negation, natural powers, and inversion and division by expressions that evaluate to nonzero constants.
`RealExpr.denote x e` is built from the same operations and instances as the
source syntax, so a source expression is definitionally equal to the
denotation of its reflection.

`RealExpr.toRaw` computes, by kernel reduction on raw coefficient lists, an
integer coefficient list `l` and a positive denominator `d` with
`d · denote x e = l(x)`. `RealExpr.check e p s` accepts exactly when
`d · p = s · l` as coefficient lists, and `RealExpr.check_sound` turns
acceptance into the scaled evaluation identity that `rcf` needs for an atom:
`aeval x p = s · denote x e`. `RealExpr.checkEndpoint_sound` does the same for a
closed endpoint and a dyadic literal.
-/

namespace Hex.RCF

/-- Reflected real polynomial expressions in one variable. -/
inductive RealExpr where
  /-- The bound variable. -/
  | var
  /-- The numeral `0`. -/
  | zero
  /-- The numeral `1`. -/
  | one
  /-- A natural number through `Nat.cast`: a numeral `n ≥ 2`, or a cast
  `((n : ℕ) : ℝ)` of a natural literal, including `0` and `1`. -/
  | nat (n : Nat)
  /-- Sum. -/
  | add (a b : RealExpr)
  /-- Difference. -/
  | sub (a b : RealExpr)
  /-- Product. -/
  | mul (a b : RealExpr)
  /-- Negation. -/
  | neg (a : RealExpr)
  /-- Natural power. -/
  | pow (a : RealExpr) (n : Nat)
  /-- Inverse of a nonzero constant. -/
  | inv (a : RealExpr)
  /-- Quotient by a nonzero constant. -/
  | div (a b : RealExpr)
  /-- A scientific literal `OfScientific.ofScientific m s e`: `m / 10 ^ e` when
  `s`, and `m * 10 ^ e` otherwise. -/
  | sci (m : Nat) (s : Bool) (e : Nat)
  /-- An integer cast `((z : ℤ) : ℝ)`. -/
  | int (z : Int)
  /-- A rational cast `((q : ℚ) : ℝ)`. -/
  | rat (q : Rat)

namespace RealExpr

/-- The value at `x`. -/
@[expose]
noncomputable def denote (x : ℝ) (e : RealExpr) : ℝ :=
  RealExpr.rec (motive := fun _ => ℝ) x 0 1 (fun n => (n : ℝ))
    (fun _ _ a b => a + b) (fun _ _ a b => a - b) (fun _ _ a b => a * b)
    (fun _ a => -a) (fun _ n a => a ^ n) (fun _ a => a⁻¹) (fun _ _ a b => a / b)
    (fun m s e => (OfScientific.ofScientific m s e : ℝ)) (fun z => (z : ℝ)) (fun q => (q : ℝ)) e

/-- Repeated product of a coefficient list. -/
@[expose]
noncomputable def mulPow (l : List Int) (n : Nat) : List Int :=
  Nat.rec [Int.ofNat 1] (fun _ r => CoeffList.mul l r) n

/-- Coefficients of `x ^ n`. -/
@[expose]
noncomputable def monomial (n : Nat) : List Int :=
  Nat.rec [Int.ofNat 1] (fun _ r => Int.ofNat 0 :: r) n

/-- `c ^ n`, computed with the kernel's `Nat.pow`. -/
@[expose]
noncomputable def intPow (c : Int) (n : Nat) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => Int.ofNat (Nat.pow m n))
    (fun m => Bool.rec (motive := fun _ => Int) (Int.ofNat (Nat.pow (Nat.succ m) n))
      (Int.neg (Int.ofNat (Nat.pow (Nat.succ m) n))) (Nat.beq (Nat.mod n 2) 1))
    c

/-- Power of a coefficient list, computing a constant's power directly. -/
@[expose]
noncomputable def powConst (l : List Int) (n : Nat) : List Int :=
  List.rec (motive := fun _ => List Int) (mulPow [] n)
    (fun c rest _ => Bool.rec (motive := fun _ => List Int) (mulPow (c :: rest) n)
      [intPow c n] (CoeffList.eq rest []))
    l

/-- Power of a coefficient list, reading off `x ^ n` and constant powers
directly. -/
@[expose]
noncomputable def powList (l : List Int) (n : Nat) : List Int :=
  Bool.rec (powConst l n) (monomial n) (CoeffList.eq l [Int.ofNat 0, Int.ofNat 1])

/-- Inverse of a raw constant `c / d`: `sign c · d / |c|`, or `none` if the
list is not a nonzero constant. -/
@[expose]
noncomputable def invRaw (l : List Int) (d : Nat) : Option (List Int × Nat) :=
  List.rec (motive := fun _ => Option (List Int × Nat)) none
    (fun c rest _ =>
      Bool.rec (motive := fun _ => Option (List Int × Nat)) none
        (some ([Int.mul (Int.sign c) (Int.ofNat d)], Int.natAbs c))
        (Bool.and (CoeffList.eq rest []) (Bool.not (Nat.beq (Int.natAbs c) 0))))
    l


/-- Apply `f` to a raw value. -/
@[expose]
noncomputable def liftRaw (f : List Int → Nat → Option (List Int × Nat))
    (a : Option (List Int × Nat)) : Option (List Int × Nat) :=
  Option.rec none (fun p => f p.1 p.2) a

/-- Combine two raw values. -/
@[expose]
noncomputable def bind2 (a b : Option (List Int × Nat))
    (f : List Int → Nat → List Int → Nat → Option (List Int × Nat)) :
    Option (List Int × Nat) :=
  liftRaw (fun l d => liftRaw (fun m e => f l d m e) b) a

/-- Raw sum `l/d + m/e = (e·l + d·m) / (d·e)`. -/
@[expose]
noncomputable def addRaw (l : List Int) (d : Nat) (m : List Int) (e : Nat) :
    Option (List Int × Nat) :=
  some (CoeffList.add (CoeffList.scale (Int.ofNat e) l) (CoeffList.scale (Int.ofNat d) m),
    Nat.mul d e)

/-- Raw difference. -/
@[expose]
noncomputable def subRaw (l : List Int) (d : Nat) (m : List Int) (e : Nat) :
    Option (List Int × Nat) :=
  some (CoeffList.sub (CoeffList.scale (Int.ofNat e) l) (CoeffList.scale (Int.ofNat d) m),
    Nat.mul d e)

/-- Raw product. -/
@[expose]
noncomputable def mulRaw (l : List Int) (d : Nat) (m : List Int) (e : Nat) :
    Option (List Int × Nat) :=
  some (CoeffList.mul l m, Nat.mul d e)

/-- Raw quotient `(l/d) / (m/e)` for a nonzero constant `m/e`. -/
@[expose]
noncomputable def divRaw (l : List Int) (d : Nat) (m : List Int) (e : Nat) :
    Option (List Int × Nat) :=
  liftRaw (mulRaw l d) (invRaw m e)

/-- Raw negation. -/
@[expose]
noncomputable def negRaw (l : List Int) (d : Nat) : Option (List Int × Nat) :=
  some (CoeffList.scale (Int.negSucc 0) l, d)

/-- Raw power. -/
@[expose]
noncomputable def powRaw (n : Nat) (l : List Int) (d : Nat) : Option (List Int × Nat) :=
  some (powList l n, Nat.pow d n)

/-- Raw value of a scientific literal: `[m] / 10 ^ e` when `s`, and
`[m · 10 ^ e] / 1` otherwise. -/
@[expose]
noncomputable def sciRaw (m : Nat) (s : Bool) (e : Nat) : Option (List Int × Nat) :=
  Bool.rec (motive := fun _ => Option (List Int × Nat))
    (some ([Int.ofNat (Nat.mul m (Nat.pow 10 e))], 1)) (some ([Int.ofNat m], Nat.pow 10 e)) s

/-- Raw integer numerator list and positive denominator of an expression, or
`none` if a divisor is not a nonzero constant. -/
@[expose]
noncomputable def toRaw (e : RealExpr) : Option (List Int × Nat) :=
  RealExpr.rec (motive := fun _ => Option (List Int × Nat))
    (some ([Int.ofNat 0, Int.ofNat 1], 1))
    (some ([], 1))
    (some ([Int.ofNat 1], 1))
    (fun n => some ([Int.ofNat n], 1))
    (fun _ _ a b => bind2 a b addRaw)
    (fun _ _ a b => bind2 a b subRaw)
    (fun _ _ a b => bind2 a b mulRaw)
    (fun _ a => liftRaw negRaw a)
    (fun _ n a => liftRaw (powRaw n) a)
    (fun _ a => liftRaw invRaw a)
    (fun _ _ a b => bind2 a b divRaw)
    sciRaw
    (fun z => some ([z], 1))
    (fun q => some ([q.num], q.den))
    e

/-- Accept `p` and scale `s` for `e` when `d · p = s · l` for the raw value
`l / d` of `e`. -/
@[expose]
noncomputable def check (e : RealExpr) (p : ZPoly) (s : Nat) : Bool :=
  Option.rec false
    (fun r => CoeffList.eq (CoeffList.scale (Int.ofNat r.2) (CoeffList.of p))
      (CoeffList.scale (Int.ofNat s) r.1))
    (toRaw e)

/-- Accept the dyadic `n / 2^k` for a closed expression `e` when its raw value
`l / d` satisfies `2^k · l = [n · d]`. -/
@[expose]
noncomputable def checkEndpoint (e : RealExpr) (n : Int) (k : Nat) : Bool :=
  Option.rec false
    (fun r => CoeffList.eq (CoeffList.scale (Int.ofNat (Nat.pow 2 k)) r.1)
      [Int.mul n (Int.ofNat r.2)])
    (toRaw e)

/-! ## Soundness -/

/-- Real value of a coefficient list. -/
noncomputable def evalList (x : ℝ) (l : List Int) : ℝ :=
  Polynomial.aeval x (HexPolyZTheory.toPolynomial (CoeffList.denote l))

private theorem aeval_C (x : ℝ) (c : Int) :
    Polynomial.aeval x (HexPolyZTheory.toPolynomial (DensePoly.C c)) = (c : ℝ) := by
  rw [HexPolyZTheory.toPolynomial_C, Polynomial.aeval_C, eq_intCast]

private theorem evalList_add (x : ℝ) (a b : List Int) :
    evalList x (CoeffList.add a b) = evalList x a + evalList x b := by
  simp only [evalList, CoeffList.denote_add, HexPolyZTheory.toPolynomial_add, map_add]

private theorem evalList_scale (x : ℝ) (c : Int) (a : List Int) :
    evalList x (CoeffList.scale c a) = c * evalList x a := by
  simp only [evalList, CoeffList.denote_scale, ← ZPoly.C_mul_eq_scale,
    HexPolyZTheory.toPolynomial_mul, map_mul, aeval_C]

private theorem evalList_sub (x : ℝ) (a b : List Int) :
    evalList x (CoeffList.sub a b) = evalList x a - evalList x b := by
  simp only [evalList, CoeffList.denote_sub, HexPolyZTheory.toPolynomial_sub, map_sub]

private theorem evalList_mul (x : ℝ) (a b : List Int) :
    evalList x (CoeffList.mul a b) = evalList x a * evalList x b := by
  simp only [evalList, CoeffList.denote_mul, HexPolyZTheory.toPolynomial_mul, map_mul]

private theorem evalList_nil (x : ℝ) : evalList x [] = 0 := by
  have h : CoeffList.denote [] = DensePoly.C 0 := by
    apply DensePoly.ext_coeff
    intro n
    rw [DensePoly.coeff_C]
    show ([] : List Int).getD n 0 = _
    split <;> rfl
  rw [evalList, h, aeval_C, Int.cast_zero]

private theorem evalList_cons (x : ℝ) (c : Int) (l : List Int) :
    evalList x (c :: l) = c + x * evalList x l := by
  rw [evalList, CoeffList.denote_cons, ← DensePoly.monomial_one_mul_poly_eq_shift,
    HexPolyZTheory.toPolynomial_add, HexPolyZTheory.toPolynomial_mul, map_add, map_mul,
    aeval_C, evalList]
  have hX : HexPolyZTheory.toPolynomial (DensePoly.monomial 1 (1 : Int)) = Polynomial.X := by
    show HexPolyTheory.toPolynomial _ = _
    rw [HexPolyTheory.toPolynomial_monomial, Polynomial.X]
  rw [hX, Polynomial.aeval_X]

private theorem evalList_mulPow (x : ℝ) (l : List Int) (n : Nat) :
    evalList x (mulPow l n) = evalList x l ^ n := by
  induction n with
  | zero =>
      show evalList x [Int.ofNat 1] = _
      rw [evalList_cons, evalList_nil]
      simp
  | succ n ih =>
      show evalList x (CoeffList.mul l (mulPow l n)) = _
      rw [evalList_mul, ih, pow_succ']

private theorem evalList_monomial (x : ℝ) (n : Nat) : evalList x (monomial n) = x ^ n := by
  induction n with
  | zero =>
      show evalList x [Int.ofNat 1] = _
      rw [evalList_cons, evalList_nil]
      simp
  | succ n ih =>
      show evalList x (Int.ofNat 0 :: monomial n) = _
      rw [evalList_cons, ih, pow_succ']
      simp

private theorem intPow_cast (c : Int) (n : Nat) : ((intPow c n : Int) : ℝ) = (c : ℝ) ^ n := by
  cases c with
  | ofNat m =>
      show ((Int.ofNat (m ^ n) : Int) : ℝ) = _
      rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_pow, Int.ofNat_eq_natCast,
        Int.cast_natCast]
  | negSucc m =>
      have hc : ((Int.negSucc m : Int) : ℝ) = -((m + 1 : Nat) : ℝ) := by
        rw [Int.cast_negSucc]
      rw [hc]
      rcases Nat.even_or_odd n with he | ho
      · have hm : Nat.mod n 2 = 0 := Nat.even_iff.mp he
        show ((Bool.rec (motive := fun _ => Int) (Int.ofNat ((m + 1) ^ n))
          (Int.neg (Int.ofNat ((m + 1) ^ n))) (Nat.beq (Nat.mod n 2) 1) : Int) : ℝ) = _
        rw [hm, he.neg_pow]
        show ((Int.ofNat ((m + 1) ^ n) : Int) : ℝ) = _
        rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_pow]
      · have hm : Nat.mod n 2 = 1 := Nat.odd_iff.mp ho
        show ((Bool.rec (motive := fun _ => Int) (Int.ofNat ((m + 1) ^ n))
          (Int.neg (Int.ofNat ((m + 1) ^ n))) (Nat.beq (Nat.mod n 2) 1) : Int) : ℝ) = _
        rw [hm, ho.neg_pow]
        show ((Int.neg (Int.ofNat ((m + 1) ^ n)) : Int) : ℝ) = _
        rw [show Int.neg (Int.ofNat ((m + 1) ^ n)) = -(((m + 1) ^ n : Nat) : Int) from rfl,
          Int.cast_neg, Int.cast_natCast, Nat.cast_pow]

private theorem evalList_powConst (x : ℝ) (l : List Int) (n : Nat) :
    evalList x (powConst l n) = evalList x l ^ n := by
  cases l with
  | nil => exact evalList_mulPow x [] n
  | cons c rest =>
      cases h : CoeffList.eq rest [] with
      | false =>
          show evalList x (Bool.rec _ _ (CoeffList.eq rest [])) = _
          rw [h]
          exact evalList_mulPow x _ n
      | true =>
          show evalList x (Bool.rec _ _ (CoeffList.eq rest [])) = _
          rw [h]
          have hr : evalList x rest = 0 := by
            rw [evalList, CoeffList.denote_eq_of_eq h, ← evalList, evalList_nil]
          rw [evalList_cons, evalList_nil, evalList_cons, hr, intPow_cast]
          simp

private theorem evalList_powList (x : ℝ) (l : List Int) (n : Nat) :
    evalList x (powList l n) = evalList x l ^ n := by
  cases h : CoeffList.eq l [Int.ofNat 0, Int.ofNat 1] with
  | false =>
      show evalList x (Bool.rec _ _ (CoeffList.eq l _)) = _
      rw [h]
      exact evalList_powConst x l n
  | true =>
      show evalList x (Bool.rec _ _ (CoeffList.eq l _)) = _
      rw [h]
      have hl : evalList x l = x := by
        rw [evalList, CoeffList.denote_eq_of_eq h, ← evalList, evalList_cons, evalList_cons,
          evalList_nil]
        simp
      rw [hl]
      exact evalList_monomial x n

/-- `r` is a positive-denominator representation `l / d` of `v`. -/
def Represents (x : ℝ) (v : ℝ) (r : Option (List Int × Nat)) : Prop :=
  ∀ (l : List Int) (d : Nat), r = some (l, d) → 0 < d ∧ (d : ℝ) * v = evalList x l

private theorem liftRaw_spec {x u w : ℝ} {a : Option (List Int × Nat)}
    {f : List Int → Nat → Option (List Int × Nat)} (ha : Represents x u a)
    (hf : ∀ (l : List Int) (d : Nat), 0 < d → (d : ℝ) * u = evalList x l →
      Represents x w (f l d)) :
    Represents x w (liftRaw f a) := by
  intro l d hr
  cases a with
  | none => exact absurd hr (by simp [liftRaw])
  | some p =>
      obtain ⟨hp1, hp2⟩ := ha p.1 p.2 rfl
      exact hf p.1 p.2 hp1 hp2 l d hr

private theorem bind2_spec {x u v w : ℝ} {a b : Option (List Int × Nat)}
    {f : List Int → Nat → List Int → Nat → Option (List Int × Nat)}
    (ha : Represents x u a) (hb : Represents x v b)
    (hf : ∀ (l : List Int) (d : Nat) (m : List Int) (e : Nat), 0 < d →
      (d : ℝ) * u = evalList x l → 0 < e → (e : ℝ) * v = evalList x m →
      Represents x w (f l d m e)) :
    Represents x w (bind2 a b f) :=
  liftRaw_spec ha fun l d hd hl => liftRaw_spec hb fun m e he hm => hf l d m e hd hl he hm

private theorem some_spec {x v : ℝ} {l : List Int} {d : Nat} (hd : 0 < d)
    (h : (d : ℝ) * v = evalList x l) : Represents x v (some (l, d)) := by
  intro l' d' hr
  simp only [Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨hd, h⟩

private theorem invRaw_spec {x v : ℝ} {l : List Int} {d : Nat} (hd : 0 < d)
    (h : (d : ℝ) * v = evalList x l) : Represents x v⁻¹ (invRaw l d) := by
  cases l with
  | nil => intro m e hr; exact absurd hr (by simp [invRaw])
  | cons c rest =>
      show Represents x v⁻¹ (Bool.rec none _ _)
      cases hb : (Bool.and (CoeffList.eq rest []) (Bool.not (Nat.beq (Int.natAbs c) 0))) with
      | false => intro m e hr; exact absurd hr (by simp)
      | true =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
          have hrest : evalList x rest = 0 := by
            rw [evalList, CoeffList.denote_eq_of_eq hb.1, ← evalList, evalList_nil]
          have hc : c ≠ 0 := by
            intro hc
            rw [hc] at hb
            exact absurd hb.2 (by decide)
          rw [evalList_cons, hrest, mul_zero, add_zero] at h
          refine some_spec (Int.natAbs_pos.mpr hc) ?_
          rw [evalList_cons, evalList_nil, mul_zero, add_zero]
          have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
          have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
          have hv : v = c / d := by
            rw [eq_div_iff hdR, mul_comm, h]
          have habs : ((c.natAbs : ℕ) : ℝ) = |(c : ℝ)| := by
            rw [Nat.cast_natAbs, Int.cast_abs]
          rw [hv, inv_div, habs]
          rcases lt_trichotomy c 0 with hneg | hzero | hpos
          · rw [Int.sign_eq_neg_one_of_neg hneg, abs_of_neg (by exact_mod_cast hneg)]
            show _ = (((-1) * (d : Int) : Int) : ℝ)
            push_cast
            field_simp
          · exact absurd hzero hc
          · rw [Int.sign_eq_one_of_pos hpos, abs_of_pos (by exact_mod_cast hpos)]
            show _ = ((1 * (d : Int) : Int) : ℝ)
            push_cast
            field_simp

/-- `toRaw` is a positive-denominator representation of `denote`. -/
theorem toRaw_spec (x : ℝ) (e : RealExpr) : Represents x (denote x e) (toRaw e) := by
  induction e with
  | var =>
      refine some_spec Nat.one_pos ?_
      rw [evalList_cons, evalList_cons, evalList_nil]
      simp [denote]
  | zero => exact some_spec Nat.one_pos (by rw [evalList_nil]; simp [denote])
  | one =>
      refine some_spec Nat.one_pos ?_
      rw [evalList_cons, evalList_nil]
      simp [denote]
  | nat n =>
      refine some_spec Nat.one_pos ?_
      rw [evalList_cons, evalList_nil]
      simp [denote]
  | add a b iha ihb =>
      refine bind2_spec iha ihb fun l d m e hd hl he hm => some_spec (Nat.mul_pos hd he) ?_
      rw [evalList_add, evalList_scale, evalList_scale, ← hl, ← hm]
      show ((d * e : Nat) : ℝ) * (denote x a + denote x b) = _
      try simp only [Int.ofNat_eq_natCast]
      push_cast
      ring
  | sub a b iha ihb =>
      refine bind2_spec iha ihb fun l d m e hd hl he hm => some_spec (Nat.mul_pos hd he) ?_
      rw [evalList_sub, evalList_scale, evalList_scale, ← hl, ← hm]
      show ((d * e : Nat) : ℝ) * (denote x a - denote x b) = _
      try simp only [Int.ofNat_eq_natCast]
      push_cast
      ring
  | mul a b iha ihb =>
      refine bind2_spec iha ihb fun l d m e hd hl he hm => some_spec (Nat.mul_pos hd he) ?_
      rw [evalList_mul, ← hl, ← hm]
      show ((d * e : Nat) : ℝ) * (denote x a * denote x b) = _
      try simp only [Int.ofNat_eq_natCast]
      push_cast
      ring
  | neg a iha =>
      refine liftRaw_spec iha fun l d hd hl => some_spec hd ?_
      rw [evalList_scale, ← hl]
      show (d : ℝ) * -denote x a = _
      try simp only [Int.ofNat_eq_natCast]
      push_cast
      ring
  | pow a n iha =>
      refine liftRaw_spec iha fun l d hd hl => some_spec (Nat.pow_pos hd) ?_
      rw [evalList_powList, ← hl]
      show ((d ^ n : Nat) : ℝ) * denote x a ^ n = _
      try simp only [Int.ofNat_eq_natCast]
      push_cast
      ring
  | inv a iha => exact liftRaw_spec iha fun l d hd hl => invRaw_spec hd hl
  | div a b iha ihb =>
      refine bind2_spec iha ihb fun l d m e hd hl he hm => ?_
      refine liftRaw_spec (invRaw_spec he hm) fun q k hk hq => some_spec (Nat.mul_pos hd hk) ?_
      rw [evalList_mul, ← hl, ← hq]
      show ((d * k : Nat) : ℝ) * (denote x a / denote x b) = _
      push_cast
      rw [div_eq_mul_inv]
      ring
  | sci m s e =>
      cases s with
      | false =>
          refine some_spec Nat.one_pos ?_
          rw [evalList_cons, evalList_nil]
          show ((1 : Nat) : ℝ) * (OfScientific.ofScientific m false e : ℝ) = _
          rw [NNRatCast.ofScientific_eq_ite, ite_eq_right Bool.false_ne_true]
          simp only [Nat.mul_eq, Nat.pow_eq, Int.ofNat_eq_natCast, Int.cast_natCast]
          push_cast
          ring
      | true =>
          refine some_spec (Nat.pow_pos (by decide)) ?_
          rw [evalList_cons, evalList_nil]
          show ((Nat.pow 10 e : Nat) : ℝ) * (OfScientific.ofScientific m true e : ℝ) = _
          rw [NNRatCast.ofScientific_eq_ite, ite_eq_left rfl, NNRat.cast_divNat]
          have h : ((Nat.pow 10 e : Nat) : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.pow_pos (by decide : 0 < 10)).ne'
          simp only [Nat.pow_eq, Int.ofNat_eq_natCast, Int.cast_natCast, mul_zero,
            add_zero] at h ⊢
          field_simp
  | int z =>
      refine some_spec Nat.one_pos ?_
      rw [evalList_cons, evalList_nil, mul_zero, add_zero]
      show ((1 : Nat) : ℝ) * (z : ℝ) = _
      rw [Nat.cast_one, one_mul]
  | rat q =>
      refine some_spec q.den_pos ?_
      rw [evalList_cons, evalList_nil, mul_zero, add_zero]
      show (q.den : ℝ) * (q : ℝ) = _
      have h : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
      rw [Rat.cast_def]
      field_simp

/-- An accepted reflection gives the scaled evaluation identity of an atom. -/
theorem check_sound (x : ℝ) (e : RealExpr) (p : ZPoly) (s : Nat)
    (h : check e p s = true) :
    Polynomial.aeval x (HexPolyZTheory.toPolynomial p) = (s : ℝ) * denote x e := by
  unfold check at h
  cases hr : toRaw e with
  | none => rw [hr] at h; exact absurd h Bool.false_ne_true
  | some r =>
      rw [hr] at h
      obtain ⟨hd, hv⟩ := toRaw_spec x e r.1 r.2 hr
      have heq := congrArg (fun q => Polynomial.aeval x (HexPolyZTheory.toPolynomial q))
        (CoeffList.denote_eq_of_eq h)
      change evalList x _ = evalList x _ at heq
      rw [evalList_scale, evalList_scale, ← hv, evalList, CoeffList.denote_of] at heq
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at heq
      have hdR : (r.2 : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      apply mul_left_cancel₀ hdR
      rw [heq]
      ring

/-- An accepted endpoint reflection identifies the dyadic `n / 2^k` with the
closed source expression. -/
theorem checkEndpoint_sound (e : RealExpr) (n : Int) (k : Nat)
    (h : checkEndpoint e n k = true) :
    (n : ℝ) * (2 : ℝ) ^ (-(k : Int)) = denote 0 e := by
  unfold checkEndpoint at h
  cases hr : toRaw e with
  | none => rw [hr] at h; exact absurd h Bool.false_ne_true
  | some r =>
      rw [hr] at h
      obtain ⟨hd, hv⟩ := toRaw_spec 0 e r.1 r.2 hr
      have heq := congrArg (fun q => Polynomial.aeval (0 : ℝ) (HexPolyZTheory.toPolynomial q))
        (CoeffList.denote_eq_of_eq h)
      change evalList 0 _ = evalList 0 _ at heq
      rw [evalList_scale, ← hv, evalList_cons, evalList_nil] at heq
      have hdR : (r.2 : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have h2 : (2 : ℝ) ^ (k : Int) ≠ 0 := by positivity
      have hpow : ((Int.ofNat (Nat.pow 2 k) : Int) : ℝ) = (2 : ℝ) ^ (k : Int) := by
        simp
      rw [hpow, show Int.mul n (Int.ofNat r.2) = n * (r.2 : Int) from rfl] at heq
      push_cast at heq
      rw [zpow_neg, ← div_eq_mul_inv, div_eq_iff h2]
      apply mul_left_cancel₀ hdR
      linear_combination (-1 : ℝ) * heq

end RealExpr

end Hex.RCF
