/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHensel.Modulus
public import HexPolyFp
public import HexPolyZ
public import HexModArith.Modulus

@[expose] public section

/-!
The univariate correction equation used at the bottom of multivariate Hensel
lifting.

The working modulus is an arbitrary-precision prime power, so `solveUni` does
not pretend that it is a `ZMod64` modulus.  Only `witnessOf?` works at the
word-sized residue prime: it computes the partial-fraction tuple there with
`DensePoly.xgcd`, then lifts the tuple one power of the prime at a time.
-/

namespace Hex.MvHensel

open Hex

/- These direct-array arithmetic wrappers keep the executable producer out of
the noncomputable reference definitions used to state polynomial laws. -/
/-- Executable addition of integer polynomials on the underlying coefficient
arrays. -/
def zAdd (f g : ZPoly) : ZPoly := DensePoly.addImpl f g
/-- Executable subtraction of integer polynomials on the underlying coefficient
arrays. -/
def zSub (f g : ZPoly) : ZPoly := DensePoly.subImpl f g
/-- Executable multiplication of integer polynomials on the underlying
coefficient arrays. -/
def zMul (f g : ZPoly) : ZPoly := DensePoly.mulImpl f g

/-- Coefficientwise reduction into the bounded residue field. -/
def toFp (p : Nat) [ZMod64.Bounds p] (f : ZPoly) : FpPoly p :=
  DensePoly.ofCoeffs (f.toArray.map fun c => ZMod64.intCast p c)

/-- Lift residue coefficients to their standard nonnegative representatives. -/
def fromFp {p : Nat} [ZMod64.Bounds p] (f : FpPoly p) : ZPoly :=
  DensePoly.ofCoeffs (f.toArray.map fun c => (c.toNat : Int))

/-- Where a multivariate lift takes place.  The coordinate fields are already
needed by the witness-producing API even though the univariate layer only
inspects `prime` and `exponent`. -/
structure Setup (n : Nat) where
  /-- The variable retained in the univariate image. -/
  main : Fin (n + 1)
  /-- Values assigned to the remaining variables. -/
  point : Fin n → Int
  /-- The bounded residue prime used to initialise the lift. -/
  prime : ZMod64.Prime
  /-- The requested prime-power exponent. -/
  exponent : Nat

namespace Setup

/-- The arbitrary-precision working modulus `p ^ l`. -/
def modulus (s : Setup n) : Nat := s.prime.m ^ s.exponent

end Setup

/-! # Integer-polynomial modular arithmetic -/

/-- Coefficientwise symmetric reduction of an integer polynomial. -/
def reduceUni (q : Nat) (f : ZPoly) : ZPoly :=
  DensePoly.ofCoeffs (f.toArray.map fun c => Modular.symMod c q)

/-- Coefficientwise congruence of integer polynomials modulo `q`. -/
def UniCongr (q : Nat) (f g : ZPoly) : Prop :=
  ∀ k : Nat, (f.coeff k - g.coeff k) % (q : Int) = 0

/-- Every coefficient, including the implicit zeros past the stored ones, satisfies
`-q < 2 * c ≤ q`, so it lies in the symmetric interval `(-q/2, q/2]`. The predicate fails for
every polynomial when `q = 0`. -/
def UniSymCanonical (q : Nat) (f : ZPoly) : Prop :=
  ∀ k : Nat, -(q : Int) < 2 * f.coeff k ∧ 2 * f.coeff k ≤ (q : Int)

/-- Reading an entry of a mapped array, with default `0`, applies a zero-preserving map to the
entry read from the original array. -/
private theorem arrayMap_getD {R S : Type} [Zero R] [Zero S]
    (f : R → S) (hzero : f 0 = 0) (a : Array R) (k : Nat) :
    (a.map f).getD k 0 = f (a.getD k 0) := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_map]
  cases h : a[k]? <;> simp [hzero]

/-- Each coefficient of `reduceUni q f` is the symmetric residue of the corresponding
coefficient of `f` modulo `q`. -/
private theorem reduceUni_coeff (q : Nat) (f : ZPoly) (k : Nat) :
    (reduceUni q f).coeff k = Modular.symMod (f.coeff k) q := by
  unfold reduceUni
  rw [DensePoly.coeff_ofCoeffs]
  calc
    (f.toArray.map fun c => Modular.symMod c q).getD k 0 =
        Modular.symMod (f.toArray.getD k 0) q :=
      arrayMap_getD _ (symMod_zero q) _ _
    _ = Modular.symMod (f.coeff k) q :=
      congrArg (fun c => Modular.symMod c q) (DensePoly.toArray_getD f k)

/-- For `q > 0`, `reduceUni q f` has all coefficients in the symmetric residue range modulo `q`. -/
private theorem reduceUni_symCanonical (q : Nat) (hq : 0 < q)
    (f : ZPoly) : UniSymCanonical q (reduceUni q f) := by
  intro k
  rw [reduceUni_coeff]
  let x := Modular.symMod (f.coeff k) q
  have hbound : 2 * x.natAbs ≤ q := Modular.symMod_le hq
  have hbound' : ((2 * x.natAbs : Nat) : Int) ≤ (q : Int) :=
    Int.ofNat_le.mpr hbound
  have hlower : -(q : Int) < 2 * x := by
    unfold x Modular.symMod
    rw [ite_eq_right (Nat.ne_of_gt hq)]
    simp only
    have hrem : 0 ≤ f.coeff k % (q : Int) :=
      Int.emod_nonneg _ (by omega)
    split <;> omega
  constructor
  · exact hlower
  · by_cases hx : 0 ≤ x
    · rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg hx] at hbound'
      exact hbound'
    · omega

/-- For `0 < q`, the zero polynomial is symmetric-canonical modulo `q`. -/
private theorem zero_symCanonical (q : Nat) (hq : 0 < q) :
    UniSymCanonical q 0 := by
  intro k
  rw [DensePoly.coeff_zero]
  omega

/-- Ordered product of a list of integer polynomials. -/
def uniProduct (fs : List ZPoly) : ZPoly :=
  fs.foldl zMul 1

/-- Products omitting each list entry, built with one prefix and one suffix
pass.  The order of the retained entries is preserved. -/
def complementProducts {α : Type} (mul : α → α → α) (one : α)
    (xs : List α) : List α :=
  let prefixes := xs.scanl mul one
  let suffixes :=
    (xs.reverse.scanl (fun suffix x => mul x suffix) one).reverse.drop 1
  List.zipWith mul prefixes suffixes

/-- Complementary products `b_j = ∏_{m ≠ j} F_m`, in image order. -/
def complements (images : List ZPoly) : List ZPoly :=
  complementProducts zMul 1 images

/-- The partial-fraction linear combination `Σ_j σ_j b_j`. -/
def uniCombination (coeffs bases : List ZPoly) : ZPoly :=
  (coeffs.zip bases).foldl
    (fun acc pair => zAdd acc (zMul pair.1 pair.2)) 0

/-- Whether every coefficient of `f` is divisible by `q`. -/
def coeffsDivisible (q : Nat) (f : ZPoly) : Bool :=
  f.toArray.all fun c => c % (q : Int) = 0

/-- Exact coefficientwise division, used only after a divisibility check. -/
def divCoeffs? (q : Nat) (f : ZPoly) : Option ZPoly :=
  if q = 0 then none
  else if coeffsDivisible q f then
    some (DensePoly.ofCoeffs (f.toArray.map fun c => c / (q : Int)))
  else none

/-- Invert an integer modulo `q`, returning the symmetric representative. -/
def invMod? (a : Int) (q : Nat) : Option Int :=
  if q ≤ 1 then none
  else
    let eg := Hex.pureIntExtGcd a (q : Int)
    if eg.1 = 1 then some (Modular.symMod eg.2.1 q) else none

/-- GMP-backed runtime implementation of `invMod?`. -/
def invModImpl? (a : Int) (q : Nat) : Option Int :=
  if q ≤ 1 then none
  else
    let eg := HexArith.Int.extGcd a (q : Int)
    if eg.1 = 1 then some (Modular.symMod eg.2.1 q) else none

/-- The runtime extended-gcd attachment computes the reference inverse. -/
theorem invMod_eq_impl : invMod? = invModImpl? := by
  funext a q
  simp only [invMod?, invModImpl?, HexArith.Int.extGcd]
  rfl

/-- Compile `invMod?` through the extended-gcd implementation `invModImpl?`. -/
@[csimp] theorem invMod_csimp : @invMod? = @invModImpl? := invMod_eq_impl

/-- Fuelled long remainder in `(Z/qZ)[x]` by `g`, given `invLead`, an inverse modulo `q` of the
leading coefficient of `g`. Each step reduces modulo `q` and cancels the leading term; when the
fuel runs out it returns the reduced current remainder. The checked entry point `remUnit?`
reduces the divisor first and computes the inverse of its leading coefficient. -/
def remUnitAux (q : Nat) (g : ZPoly) (invLead : Int) :
    Nat → ZPoly → ZPoly
  | 0, r => reduceUni q r
  | fuel + 1, r =>
      let r := reduceUni q r
      if r.size < g.size then
        r
      else
        let k := r.size - g.size
        let c := Modular.symMod (r.leadingCoeff * invLead) q
        let cancel := DensePoly.scaleImpl c (DensePoly.shiftImpl k g)
        remUnitAux q g invLead fuel (zSub r cancel)

/-- Checked remainder of `f` modulo `g` in `(Z/qZ)[x]`. The divisor is first reduced modulo `q`;
the result is `none` when that reduction is zero or its leading coefficient is not a unit modulo
`q` (always for `q ≤ 1`, where `invMod?` declines), and otherwise the remainder computed by
`remUnitAux` with the inverse of that leading coefficient. -/
def remUnit? (q : Nat) (f g : ZPoly) : Option ZPoly :=
  let g := reduceUni q g
  if g.size = 0 then none
  else
    match invMod? g.leadingCoeff q with
    | none => none
    | some invLead => some (remUnitAux q g invLead (f.size + 1) f)

/-- For `0 < q`, the remainder loop `remUnitAux` returns a polynomial with symmetric-canonical
coefficients modulo `q`. -/
private theorem remUnitAux_symCanonical (q : Nat) (hq : 0 < q)
    (g : ZPoly) (invLead : Int) (fuel : Nat) (r : ZPoly) :
    UniSymCanonical q (remUnitAux q g invLead fuel r) := by
  induction fuel generalizing r with
  | zero =>
      exact reduceUni_symCanonical q hq r
  | succ fuel ih =>
      simp only [remUnitAux]
      split
      · exact reduceUni_symCanonical q hq r
      · exact ih _

/-- For `0 < q`, the remainder `remUnit? q f g`, defaulting to `0`, has symmetric-canonical
coefficients modulo `q`. -/
private theorem remUnit_canonical (q : Nat) (hq : 0 < q)
    (f g : ZPoly) : UniSymCanonical q ((remUnit? q f g).getD 0) := by
  unfold remUnit?
  dsimp only
  split
  · exact zero_symCanonical q hq
  · split
    · exact zero_symCanonical q hq
    · exact remUnitAux_symCanonical q hq _ _ _ _

/-- Pairwise worker for `solveUni`.  Equal list lengths are part of the checked
lift input; the total fallback truncates at the shorter list. -/
def solveUniGo (q : Nat) (c : ZPoly) :
    List ZPoly → List ZPoly → List ZPoly
  | F :: Fs, sigma :: sigmas =>
      (remUnit? q (zMul sigma c) F).getD 0 :: solveUniGo q c Fs sigmas
  | _, _ => []

/-- The candidate solution of the univariate correction equation: entry `j` is the remainder of
`witness[j] * c` modulo `images[j]` in `(Z/qZ)[x]` computed by `remUnit?`, or `0` where
`remUnit?` returns `none`; the result is truncated to the shorter of the two lists. For `0 < q`
its entries have symmetric-canonical coefficients. `solveUni_spec` shows it solves the equation
when `UniValid q images witness` holds and the reduced right-hand side has degree below that of
the product of the images. -/
def solveUni (q : Nat) (images witness : List ZPoly) (c : ZPoly) :
    List ZPoly :=
  solveUniGo q c images witness

/-- For `0 < q`, every entry of `solveUniGo q c images witness`, read with default `0`, has
symmetric-canonical coefficients modulo `q`. -/
private theorem solveUniGo_symCanonical (q : Nat) (hq : 0 < q) (c : ZPoly) :
    ∀ (images witness : List ZPoly) (j : Nat),
      UniSymCanonical q ((solveUniGo q c images witness).getD j 0)
  | F :: Fs, sigma :: sigmas, 0 => by
      simp only [solveUniGo, List.getD_cons_zero]
      exact remUnit_canonical q hq _ _
  | F :: Fs, sigma :: sigmas, j + 1 => by
      simp only [solveUniGo, List.getD_cons_succ]
      exact solveUniGo_symCanonical q hq c Fs sigmas j
  | [], _, j => by
      simp only [solveUniGo, List.getD_nil]
      exact zero_symCanonical q hq
  | _ :: _, [], j => by
      simp only [solveUniGo, List.getD_nil]
      exact zero_symCanonical q hq

/-! # Congruence algebra modulo `q`

The contract proofs below work with "every coefficient is divisible by `q`"
and with congruence modulo `q` and one further polynomial. Ring identities
in `ZPoly` are discharged by `grind` through the dense-polynomial
`Lean.Grind.CommRing` instance. -/

/-- Every coefficient of `d` is divisible by `q`. -/
private def QDvd (q : Nat) (d : ZPoly) : Prop :=
  ∀ k, d.coeff k % (q : Int) = 0

/-- Coefficientwise congruence modulo `q` is divisibility of the difference by `q`. -/
private theorem qdvd_iff {q : Nat} {f g : ZPoly} :
    UniCongr q f g ↔ QDvd q (f - g) := by
  unfold UniCongr QDvd
  simp only [DensePoly.coeff_sub_ring]

/-- Every coefficient of `0` is divisible by `q`. -/
private theorem qdvd_zero (q : Nat) : QDvd q 0 := by
  intro k
  rw [DensePoly.coeff_zero]
  rfl

/-- `QDvd q` transfers along an equality. -/
private theorem qdvd_of_eq {q : Nat} {a b : ZPoly} (h : a = b)
    (ha : QDvd q a) : QDvd q b := h ▸ ha

/-- `QDvd q` is closed under addition. -/
private theorem qdvd_add {q : Nat} {a b : ZPoly} (ha : QDvd q a)
    (hb : QDvd q b) : QDvd q (a + b) := by
  intro k
  rw [DensePoly.coeff_add_semiring, Int.add_emod, ha k, hb k]
  rfl

/-- `QDvd q` is closed under subtraction. -/
private theorem qdvd_sub {q : Nat} {a b : ZPoly} (ha : QDvd q a)
    (hb : QDvd q b) : QDvd q (a - b) := by
  intro k
  rw [DensePoly.coeff_sub_ring, Int.sub_emod, ha k, hb k]
  rfl

/-- A polynomial congruent to `0` modulo `q` has every multiple congruent to `0` modulo `q`. -/
private theorem qdvd_mul {q : Nat} {a : ZPoly} (b : ZPoly)
    (ha : QDvd q a) : QDvd q (a * b) := by
  have hc := ZPoly.congr_mul a b 0 b q
    (fun k => by
      rw [DensePoly.coeff_zero]
      simpa using ha k)
    (ZPoly.congr_refl b q)
  have h0 : (0 : ZPoly) * b = 0 := by grind
  intro k
  have hk := hc k
  rw [h0, DensePoly.coeff_zero] at hk
  simpa using hk

/-- For `0 < q`, the symmetric residue of `a` modulo `q` differs from `a` by a multiple of `q`. -/
private theorem symMod_dvd {q : Nat} (hq : 0 < q) (a : Int) :
    (q : Int) ∣ Modular.symMod a q - a :=
  Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Modular.symMod_emod hq))

/-- For `0 < q`, a multiple of `q` has symmetric residue `0`. -/
private theorem symMod_eq_zero {q : Nat} (hq : 0 < q) {a : Int}
    (h : (q : Int) ∣ a) : Modular.symMod a q = 0 := by
  unfold Modular.symMod
  rw [ite_eq_right (Nat.ne_of_gt hq)]
  simp only [Int.emod_eq_zero_of_dvd h]
  rw [ite_eq_right (by omega)]

/-- For `0 < q`, `reduceUni q r - r` has every coefficient divisible by `q`. -/
private theorem qdvd_reduce {q : Nat} (hq : 0 < q) (r : ZPoly) :
    QDvd q (reduceUni q r - r) := by
  intro k
  rw [DensePoly.coeff_sub_ring, reduceUni_coeff]
  exact Int.emod_eq_zero_of_dvd (symMod_dvd hq _)

/-- For `0 < q`, `r - reduceUni q r` has every coefficient divisible by `q`. -/
private theorem qdvd_reduce' {q : Nat} (hq : 0 < q) (r : ZPoly) :
    QDvd q (r - reduceUni q r) := by
  intro k
  rw [DensePoly.coeff_sub_ring, reduceUni_coeff]
  have h := symMod_dvd hq (r.coeff k)
  apply Int.emod_eq_zero_of_dvd
  obtain ⟨w, hw⟩ := h
  exact ⟨-w, by rw [Int.mul_neg, ← hw]; omega⟩

/-- Symmetric reduction does not increase the size of a polynomial. -/
private theorem size_reduceUni_le (q : Nat) (r : ZPoly) :
    (reduceUni q r).size ≤ r.size := by
  unfold reduceUni
  refine Nat.le_trans (DensePoly.size_ofCoeffs_le _) ?_
  simp

/-- An integer with a Bezout certificate against `q`, i.e. a unit modulo `q`. -/
private def UnitMod (q : Nat) (a : Int) : Prop :=
  ∃ s t : Int, s * a + t * q = 1

/-- An integer coprime to `q` is a unit modulo `q`. -/
private theorem unitMod_of_gcd {q : Nat} {a : Int} (h : Int.gcd a q = 1) :
    UnitMod q a := by
  refine ⟨(pureIntExtGcd a q).2.1, (pureIntExtGcd a q).2.2, ?_⟩
  have hb := pureIntExtGcd_bezout_proj a (q : Int)
  rw [pureIntExtGcd_fst, h] at hb
  simpa using hb

/-- A unit modulo `q` is coprime to `q`. -/
private theorem gcd_of_unitMod {q : Nat} {a : Int} (h : UnitMod q a) :
    Int.gcd a q = 1 := by
  obtain ⟨s, t, hst⟩ := h
  have ha := Int.gcd_dvd_left a (q : Int)
  have hq := Int.gcd_dvd_right a (q : Int)
  have h1 : ((Int.gcd a q : Nat) : Int) ∣ 1 := by
    rw [← hst]
    exact Int.dvd_add (Int.dvd_trans ha (Int.dvd_mul_left s a))
      (Int.dvd_trans hq (Int.dvd_mul_left t _))
  have := Int.eq_one_of_dvd_one (Int.natCast_nonneg _) h1
  omega

/-- Units modulo `q` are closed under multiplication. -/
private theorem unitMod_mul {q : Nat} {a b : Int} (ha : UnitMod q a)
    (hb : UnitMod q b) : UnitMod q (a * b) := by
  obtain ⟨s, t, h⟩ := ha
  obtain ⟨u, v, h'⟩ := hb
  exact ⟨s * u, s * a * v + t * (u * b) + t * v * q, by grind⟩

/-- An integer congruent modulo `q` to a unit modulo `q` is a unit modulo `q`. -/
private theorem unitMod_congr {q : Nat} {a a' : Int} (ha : UnitMod q a)
    (h : (q : Int) ∣ a' - a) : UnitMod q a' := by
  obtain ⟨s, t, hst⟩ := ha
  obtain ⟨w, hw⟩ := h
  exact ⟨s, t - s * w, by grind⟩

/-- If `b` is a unit modulo `q` and `q ∣ a * b`, then `q ∣ a`. -/
private theorem dvd_of_unitMod {q : Nat} {a b : Int} (hb : UnitMod q b)
    (h : (q : Int) ∣ a * b) : (q : Int) ∣ a := by
  obtain ⟨s, t, hst⟩ := hb
  obtain ⟨w, hw⟩ := h
  exact ⟨s * w + a * t, by grind⟩

/-- Degree-bounded polynomials congruent to a multiple of a unit-leading
polynomial are congruent to zero. -/
private theorem qdvd_of_low {q : Nat} (hq : 1 < q) {m d A : ZPoly}
    (hm : 0 < m.size) (hunit : UnitMod q (m.coeff (m.size - 1)))
    (h : QDvd q (d - A * m))
    (hlow : ∀ k, m.size - 1 ≤ k → d.coeff k = 0) : QDvd q d := by
  have hq0 : 0 < q := by omega
  let B := reduceUni q A
  have hB : QDvd q (d - B * m) :=
    qdvd_of_eq (by grind) (qdvd_add h (qdvd_mul m (qdvd_reduce' hq0 A)))
  by_cases hB0 : B.size = 0
  · have hz : B = 0 := (DensePoly.size_eq_zero_iff B).mp hB0
    rw [hz] at hB
    exact qdvd_of_eq (by grind) hB
  · exfalso
    have hBpos : 0 < B.size := Nat.pos_of_ne_zero hB0
    have htop := ZPoly.coeff_mul_top B m hBpos hm
    have hk := hB (B.size - 1 + (m.size - 1))
    rw [DensePoly.coeff_sub_ring, hlow _ (by omega), htop, Int.zero_sub] at hk
    have hdvd : (q : Int) ∣ B.coeff (B.size - 1) * m.coeff (m.size - 1) :=
      Int.dvd_neg.mp (Int.dvd_of_emod_eq_zero hk)
    have hlc := dvd_of_unitMod hunit hdvd
    have hne := DensePoly.coeff_last_ne_zero_of_pos_size B hBpos
    have hsym : B.coeff (B.size - 1) =
        Modular.symMod (A.coeff (B.size - 1)) q := reduceUni_coeff q A _
    have hle := Modular.symMod_le (a := A.coeff (B.size - 1)) hq0
    rw [hsym] at hlc hne
    apply hne
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hlc
    simp only [Int.natAbs_natCast]
    omega

/-! # The modular remainder -/

/-- The executable subtraction `zSub` is ring subtraction. -/
private theorem zSub_eq (f g : ZPoly) : zSub f g = f - g := by
  simp [zSub, ← DensePoly.sub_eq_subImpl]
  rfl

/-- The executable product `zMul` agrees with polynomial multiplication, so facts
about `*` transfer to the executable solver. -/
theorem zMul_eq (f g : ZPoly) : zMul f g = f * g := by
  simp [zMul, ← DensePoly.mul_eq_mulImpl]
  rfl

/-- The executable addition `zAdd` is ring addition. -/
private theorem zAdd_eq (f g : ZPoly) : zAdd f g = f + g := by
  simp [zAdd, ← DensePoly.add_eq_addImpl]
  rfl

/-- Shifting `g` by `k` and scaling by `c` is multiplication by the term `c X^k`. -/
private theorem cancel_eq (c : Int) (k : Nat) (g : ZPoly) :
    DensePoly.scaleImpl c (DensePoly.shiftImpl k g) =
      (DensePoly.C c * DensePoly.monomial k 1) * g := by
  rw [← DensePoly.shift_eq_shiftImpl, ← DensePoly.scale_eq_scaleImpl,
    ← DensePoly.monomial_one_mul_poly_eq_shift, ← ZPoly.C_mul_eq_scale]
  grind

/-- The coefficient at `t` of `g` shifted by `k` and scaled by `c` is `c` times the coefficient of
`g` at `t - k`, and `0` below `k`. -/
private theorem cancel_coeff (c : Int) (k : Nat) (g : ZPoly) (t : Nat) :
    (DensePoly.scaleImpl c (DensePoly.shiftImpl k g)).coeff t =
      c * (if t < k then 0 else g.coeff (t - k)) := by
  rw [← DensePoly.shift_eq_shiftImpl, ← DensePoly.scale_eq_scaleImpl,
    DensePoly.coeff_scale c _ t (Int.mul_zero c), DensePoly.coeff_shift]
  rfl

/-- Each fuelled step cancels the leading coefficient modulo `q`. -/
private theorem remUnitAux_spec {q : Nat} (hq : 1 < q) {g : ZPoly}
    {inv : Int} (hg : 0 < g.size)
    (hinv : (q : Int) ∣ inv * g.coeff (g.size - 1) - 1) :
    ∀ fuel r, (reduceUni q r).size < g.size + fuel →
      (remUnitAux q g inv fuel r).size < g.size ∧
        ∃ A, QDvd q (r - remUnitAux q g inv fuel r - A * g)
  | 0, r, h => by
      have hq0 : 0 < q := by omega
      simp only [remUnitAux]
      exact ⟨by omega, 0, qdvd_of_eq (by grind) (qdvd_reduce' hq0 r)⟩
  | fuel + 1, r, h => by
      have hq0 : 0 < q := by omega
      have hr1 := qdvd_reduce' hq0 r
      simp only [remUnitAux]
      generalize hr : reduceUni q r = r1 at h hr1
      split
      · rename_i hsmall
        exact ⟨hsmall, 0, qdvd_of_eq (by grind) hr1⟩
      · rename_i hbig
        have hr1pos : 0 < r1.size := by omega
        generalize hc : Modular.symMod (r1.leadingCoeff * inv) q = c
        rw [zSub_eq]
        have hcoef := cancel_coeff c (r1.size - g.size) g
        generalize hX : DensePoly.scaleImpl c
          (DensePoly.shiftImpl (r1.size - g.size) g) = X at hcoef
        have hXeq : X = (DensePoly.C c *
            DensePoly.monomial (r1.size - g.size) 1) * g := by
          rw [← hX]
          exact cancel_eq _ _ _
        have hsize : (reduceUni q (r1 - X)).size < g.size + fuel := by
          have hle : (reduceUni q (r1 - X)).size ≤ r1.size - 1 := by
            apply size_le_of_coeff
            intro t ht
            rw [reduceUni_coeff, DensePoly.coeff_sub_ring, hcoef]
            apply symMod_eq_zero hq0
            rcases Nat.lt_or_ge t r1.size with htlt | htge
            · have ht' : t = r1.size - 1 := by omega
              subst ht'
              rw [ite_eq_right (by omega)]
              have hidx : r1.size - 1 - (r1.size - g.size) = g.size - 1 := by
                omega
              rw [hidx]
              have hlead := DensePoly.leadingCoeff_eq_coeff_last r1 hr1pos
              have hcd := symMod_dvd hq0 (r1.leadingCoeff * inv)
              rw [hc, hlead] at hcd
              obtain ⟨u, hu⟩ := hcd
              obtain ⟨v, hv⟩ := hinv
              exact ⟨-(u * g.coeff (g.size - 1)) -
                r1.coeff (r1.size - 1) * v, by grind⟩
            · rw [DensePoly.coeff_eq_zero_of_size_le r1 htge]
              rw [ite_eq_right (by omega),
                DensePoly.coeff_eq_zero_of_size_le g (by omega)]
              exact ⟨0, show (0 : Int) - c * 0 = q * 0 by omega⟩
          omega
        obtain ⟨hout, A, hA⟩ := remUnitAux_spec hq hg hinv fuel (r1 - X) hsize
        refine ⟨hout, A + DensePoly.C c *
          DensePoly.monomial (r1.size - g.size) 1, ?_⟩
        exact qdvd_of_eq (by rw [hXeq]; grind) (qdvd_add hr1 hA)

/-- For `q > 1` and `a` a unit modulo `q`, `invMod? a q` returns an inverse of `a` modulo `q`. -/
private theorem invMod_spec {q : Nat} (hq : 1 < q) {a : Int}
    (ha : UnitMod q a) :
    ∃ inv, invMod? a q = some inv ∧ (q : Int) ∣ inv * a - 1 := by
  have hg : Int.gcd a q = 1 := gcd_of_unitMod ha
  have hq0 : 0 < q := by omega
  refine ⟨Modular.symMod (pureIntExtGcd a q).2.1 q, ?_, ?_⟩
  · unfold invMod?
    rw [ite_eq_right (by omega)]
    simp only [pureIntExtGcd_fst, hg]
    rfl
  · have hb := pureIntExtGcd_bezout_proj a (q : Int)
    rw [pureIntExtGcd_fst, hg] at hb
    obtain ⟨w, hw⟩ := symMod_dvd hq0 (pureIntExtGcd a q).2.1
    exact ⟨w * a - (pureIntExtGcd a q).2.2, by
      simp only [Int.natCast_one] at hb
      grind⟩

/-- The modular remainder succeeds for a unit-leading divisor, lands below the
divisor's size, and differs from its input by a multiple of the divisor. -/
private theorem remUnit_spec {q : Nat} (hq : 1 < q) (f F : ZPoly)
    (hF : 0 < F.size) (hunit : UnitMod q (F.coeff (F.size - 1))) :
    ∃ r, remUnit? q f F = some r ∧ r.size < F.size ∧
      ∃ A, QDvd q (f - r - A * F) := by
  have hq0 : 0 < q := by omega
  have hlast : (reduceUni q F).coeff (F.size - 1) =
      Modular.symMod (F.coeff (F.size - 1)) q := reduceUni_coeff q F _
  have hlastne : (reduceUni q F).coeff (F.size - 1) ≠ 0 := by
    rw [hlast]
    intro hz
    have hd := symMod_dvd hq0 (F.coeff (F.size - 1))
    rw [hz, Int.zero_sub, Int.dvd_neg] at hd
    have h1 := dvd_of_unitMod (a := 1) hunit (by rw [Int.one_mul]; exact hd)
    have := Int.eq_one_of_dvd_one (Int.natCast_nonneg q) h1
    omega
  have hgsize : (reduceUni q F).size = F.size := by
    apply Nat.le_antisymm (size_reduceUni_le q F)
    rcases Nat.lt_or_ge (reduceUni q F).size F.size with hlt | hge
    · exact absurd (DensePoly.coeff_eq_zero_of_size_le _ (by omega)) hlastne
    · exact hge
  have hgunit : UnitMod q ((reduceUni q F).coeff ((reduceUni q F).size - 1)) := by
    rw [hgsize, hlast]
    exact unitMod_congr hunit (symMod_dvd hq0 _)
  have hglead : (reduceUni q F).leadingCoeff =
      (reduceUni q F).coeff ((reduceUni q F).size - 1) :=
    DensePoly.leadingCoeff_eq_coeff_last _ (by omega)
  obtain ⟨inv, hinvEq, hinv⟩ := invMod_spec hq hgunit
  have haux := remUnitAux_spec hq (g := reduceUni q F) (by omega) hinv
    (f.size + 1) f (by
      have := size_reduceUni_le q f
      omega)
  refine ⟨remUnitAux q (reduceUni q F) inv (f.size + 1) f, ?_, ?_, ?_⟩
  · unfold remUnit?
    simp only
    rw [ite_eq_right (by omega), hglead, hinvEq]
  · rw [← hgsize]
    exact haux.1
  · obtain ⟨A, hA⟩ := haux.2
    exact ⟨A, qdvd_of_eq (by grind)
      (qdvd_add hA (qdvd_mul A (qdvd_reduce hq0 F)))⟩

/-- A successful `invMod? a q` has `1 < q` and returns an inverse of `a` modulo `q`. -/
private theorem invMod_some {q : Nat} {a inv : Int} (h : invMod? a q = some inv) :
    1 < q ∧ (q : Int) ∣ inv * a - 1 := by
  have hq : 1 < q := by
    unfold invMod? at h
    split at h
    · contradiction
    · omega
  have hg : Int.gcd a q = 1 := by
    unfold invMod? at h
    rw [ite_eq_right (by omega)] at h
    simp only at h
    split at h
    · rename_i heg
      rw [pureIntExtGcd_fst] at heg
      exact_mod_cast heg
    · contradiction
  obtain ⟨inv', h', hdvd⟩ := invMod_spec hq (unitMod_of_gcd hg)
  rw [h] at h'
  cases h'
  exact ⟨hq, hdvd⟩

/-- The remainder `remUnit? q f F`, defaulting to `0`, is zero or has fewer stored
coefficients than `F`. -/
private theorem remUnit_size (q : Nat) (f F : ZPoly) :
    (remUnit? q f F).getD 0 = 0 ∨ ((remUnit? q f F).getD 0).size < F.size := by
  unfold remUnit?
  simp only
  split
  · exact Or.inl rfl
  · rename_i hg
    split
    · exact Or.inl rfl
    · rename_i inv hinv
      obtain ⟨hq, hdvd⟩ := invMod_some hinv
      rw [DensePoly.leadingCoeff_eq_coeff_last _ (by omega)] at hdvd
      have haux := remUnitAux_spec hq (g := reduceUni q F) (by omega) hdvd
        (f.size + 1) f (by have := size_reduceUni_le q f; omega)
      exact Or.inr (Nat.lt_of_lt_of_le haux.1 (size_reduceUni_le q F))

/-! # Producing and lifting the partial-fraction tuple -/

/-- Compute the inverse of the complementary product modulo image `j` over
the residue prime. -/
def baseWitnessAt? (p : Nat) [ZMod64.Bounds p]
    (images bases : List ZPoly)
    (j : Nat) : Option ZPoly :=
  let F := images.getD j 0
  let Fp := toFp p F
  if F.size < 2 || Fp.size != F.size then
    none
  else
    let bp := toFp p (bases.getD j 1)
    let raw := DensePoly.xgcd bp Fp
    if raw.gcd.size != 1 || raw.gcd.leadingCoeff = 0 then
      none
    else
      let scale := raw.gcd.leadingCoeff⁻¹
      let sigma := DensePoly.scaleImpl scale raw.left % Fp
      some (fromFp sigma)

/-- Compute the partial-fraction tuple modulo the residue prime. -/
def baseWitness? (prime : ZMod64.Prime)
    (images bases : List ZPoly) : Option (List ZPoly) :=
  letI : ZMod64.Bounds prime.m := prime.bounds
  letI : ZMod64.PrimeModulus prime.m :=
    ZMod64.primeModulusOfPrime prime.prime
  if images.isEmpty then none
  else do
    let tuple ← (List.range images.length).mapM
      (baseWitnessAt? prime.m images bases)
    let identity := uniCombination tuple bases
    if coeffsDivisible prime.m (zSub identity 1) then
      some tuple
    else none

/-- Solve one correction equation modulo the residue prime using the base
partial-fraction tuple. -/
def solveBase? (prime : ZMod64.Prime) (images base : List ZPoly)
    (c : ZPoly) : Option (List ZPoly) :=
  letI : ZMod64.Bounds prime.m := prime.bounds
  letI : ZMod64.PrimeModulus prime.m :=
    ZMod64.primeModulusOfPrime prime.prime
  if images.length != base.length then none
  else
    (List.range images.length).mapM fun j =>
      let Fp := toFp prime.m (images.getD j 0)
      if Fp.size = 0 then none
      else
        let sigma := toFp prime.m (base.getD j 0)
        let ep := toFp prime.m c
        some (fromFp ((DensePoly.mulImpl sigma ep) % Fp))

/-- Add the scaled correction tuple without reducing by the image factors.
This preservation is essential: such a reduction would generally destroy the
lifted partial-fraction identity. -/
def addScaled (scale : Nat) : List ZPoly → List ZPoly → List ZPoly
  | sigma :: sigmas, tau :: taus =>
      zAdd sigma (DensePoly.scaleImpl (scale : Int) tau) ::
        addScaled scale sigmas taus
  | [], [] => []
  | _, _ => []

/-- The changing part of a partial-fraction witness lift. -/
structure WitnessState where
  /-- The prime power at which `tuple` is currently valid. -/
  modulus : Nat
  /-- The current lifted partial-fraction tuple. -/
  tuple : List ZPoly

/-- Lift an already valid mod-`p` tuple through `steps` further powers. -/
def liftWitness (prime : ZMod64.Prime)
    (images bases base : List ZPoly) :
    Nat → WitnessState → Option WitnessState
  | 0, state => some state
  | steps + 1, state => do
      let residual := zSub (1 : ZPoly)
        (uniCombination state.tuple bases)
      let error ← divCoeffs? state.modulus residual
      let correction ← solveBase? prime images base error
      let next := addScaled state.modulus state.tuple correction
      let nextModulus := state.modulus * prime.m
      if coeffsDivisible nextModulus
          (zSub (uniCombination next bases) 1) then
        liftWitness prime images bases base steps
          { modulus := nextModulus, tuple := next }
      else none

/-- Produce the partial-fraction tuple modulo `p ^ l`, or `none` if the image
list is empty, an image is zero, is constant, or loses degree modulo `p`, the
images are not pairwise coprime there, or the requested exponent is zero. -/
def witnessOf? (s : Setup n) (images : List ZPoly) : Option (List ZPoly) := do
  if s.exponent = 0 then none else pure ()
  let bases := complements images
  let base ← baseWitness? s.prime images bases
  let lifted ← liftWitness s.prime images bases base (s.exponent - 1)
    { modulus := s.prime.m, tuple := base }
  if coeffsDivisible lifted.modulus
      (zSub (uniCombination lifted.tuple bases) 1) then
    some lifted.tuple
  else none

/-! # Products and partial-fraction combinations -/

/-- Right-nested product, the normal form for `uniProduct` and `complements`. -/
private def prodR : List ZPoly → ZPoly
  | [] => 1
  | x :: xs => x * prodR xs

/-- A left fold of `zMul` from `a` is `a` times the right-nested product. -/
private theorem foldl_zMul (a : ZPoly) (xs : List ZPoly) :
    xs.foldl zMul a = a * prodR xs := by
  induction xs generalizing a with
  | nil =>
      simp only [List.foldl, prodR]
      grind
  | cons x xs ih =>
      simp only [List.foldl, prodR, ih, zMul_eq]
      grind

/-- A right fold of `zMul` from `1` is the right-nested product. -/
private theorem foldr_zMul (xs : List ZPoly) :
    xs.foldr (fun x y => zMul x y) 1 = prodR xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldr, prodR]
      rw [ih, zMul_eq]

/-- `uniProduct` is the right-nested product. -/
private theorem uniProduct_eq (xs : List ZPoly) : uniProduct xs = prodR xs := by
  rw [uniProduct, foldl_zMul]
  grind

/-- A `zMul` scan started at `a * b` is the scan started at `b` with every entry multiplied by
`a`. -/
private theorem scanl_zMul (a b : ZPoly) (xs : List ZPoly) :
    xs.scanl zMul (a * b) = (xs.scanl zMul b).map (a * ·) := by
  induction xs generalizing b with
  | nil => simp
  | cons y ys ih =>
      simp only [List.scanl_cons, List.map_cons]
      rw [show zMul (a * b) y = a * zMul b y by rw [zMul_eq, zMul_eq]; grind, ih]

/-- Suffix products, longest suffix first, as computed by `complementProducts`. -/
private def suffixProducts (xs : List ZPoly) : List ZPoly :=
  (xs.reverse.scanl (fun suffix x => zMul x suffix) 1).reverse

/-- The suffix products of `x :: xs` are the product of the whole list followed by the suffix
products of `xs`. -/
private theorem suffixProducts_cons (x : ZPoly) (xs : List ZPoly) :
    suffixProducts (x :: xs) = prodR (x :: xs) :: suffixProducts xs := by
  unfold suffixProducts
  rw [List.reverse_cons, List.scanl_append]
  simp only [List.scanl_cons, List.scanl_nil, List.tail_cons,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  rw [List.foldl_reverse, foldr_zMul, zMul_eq]
  rfl

/-- The first suffix product is the product of the whole list. -/
private theorem suffixProducts_eq (xs : List ZPoly) :
    suffixProducts xs = prodR xs :: (suffixProducts xs).drop 1 := by
  cases xs with
  | nil => simp [suffixProducts, prodR]
  | cons x xs => rw [suffixProducts_cons]; rfl

/-- Multiplying the first list by `x` multiplies every pairwise product of `zipWith zMul` by `x`. -/
private theorem zipWith_map_mul (x : ZPoly) : ∀ (P S : List ZPoly),
    List.zipWith zMul (P.map (x * ·)) S = (List.zipWith zMul P S).map (x * ·)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: P, s :: S => by
      simp only [List.map_cons, List.zipWith_cons_cons]
      rw [zipWith_map_mul x P S, zMul_eq, zMul_eq]
      congr 1
      grind

/-- Recursion for complementary products: the first entry is the product of the tail, and the
others are the tail's complements times the head. -/
private theorem complements_cons (x : ZPoly) (xs : List ZPoly) :
    complements (x :: xs) =
      prodR xs :: (complements xs).map (x * ·) := by
  have hsuf : ∀ ys : List ZPoly,
      (ys.reverse.scanl (fun suffix y => zMul y suffix) 1).reverse.drop 1 =
        (suffixProducts ys).drop 1 := fun _ => rfl
  unfold complements complementProducts
  simp only [hsuf, List.scanl_cons]
  rw [suffixProducts_cons, List.drop_succ_cons, List.drop_zero,
    suffixProducts_eq xs, List.zipWith_cons_cons,
    show zMul 1 x = x * 1 by rw [zMul_eq]; grind, scanl_zMul,
    zipWith_map_mul, zMul_eq]
  congr 1
  grind

/-- An in-range entry of a list multiplied by `x` is `x` times the entry. -/
private theorem getD_map_mul (x : ZPoly) : ∀ (l : List ZPoly) (j : Nat),
    j < l.length → (l.map (x * ·)).getD j 0 = x * l.getD j 0
  | [], _, h => absurd h (by simp)
  | _ :: _, 0, _ => rfl
  | _ :: l, j + 1, h => by
      simp only [List.map_cons, List.getD_cons_succ]
      exact getD_map_mul x l j (by simpa using h)

/-- Within range, reading the `j`-th entry of a mapped list with default `0` is
the image of the `j`-th entry of the original list. -/
theorem getD_map_of_lt {α β : Type} [Zero α] [Zero β] (f : α → β) : ∀ (l : List α) (j : Nat),
    j < l.length → (l.map f).getD j 0 = f (l.getD j 0)
  | [], _, h => absurd h (by simp)
  | _ :: _, 0, _ => rfl
  | _ :: l, j + 1, h => by
      simp only [List.map_cons, List.getD_cons_succ]
      exact getD_map_of_lt f l j (by simpa using h)

/-- There is one complement per image. -/
private theorem complements_length : ∀ xs : List ZPoly,
    (complements xs).length = xs.length
  | [] => by simp [complements, complementProducts]
  | x :: xs => by
      rw [complements_cons]
      simp [complements_length xs]

/-- Each factor times its complementary product is the full product. -/
private theorem complements_prod : ∀ (xs : List ZPoly) (j : Nat),
    j < xs.length → xs.getD j 0 * (complements xs).getD j 0 = prodR xs
  | [], _, h => absurd h (by simp)
  | x :: xs, 0, _ => by
      rw [complements_cons]
      rfl
  | x :: xs, j + 1, h => by
      have hj : j < xs.length := by simpa using h
      rw [complements_cons]
      simp only [List.getD_cons_succ, prodR]
      rw [getD_map_mul x _ j (by rw [complements_length]; exact hj)]
      have := complements_prod xs j hj
      grind

/-- For `k ≠ j`, the `j`-th factor divides the `k`-th complementary product. -/
private theorem complements_dvd : ∀ (xs : List ZPoly) (j k : Nat),
    j < xs.length → k < xs.length → k ≠ j →
      ∃ e, (complements xs).getD k 0 = xs.getD j 0 * e
  | [], _, _, h, _, _ => absurd h (by simp)
  | x :: xs, 0, 0, _, _, hne => absurd rfl hne
  | x :: xs, j + 1, 0, hj, _, _ => by
      have hj' : j < xs.length := by simpa using hj
      refine ⟨(complements xs).getD j 0, ?_⟩
      rw [complements_cons]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact (complements_prod xs j hj').symm
  | x :: xs, 0, k + 1, _, hk, _ => by
      have hk' : k < xs.length := by simpa using hk
      refine ⟨(complements xs).getD k 0, ?_⟩
      rw [complements_cons]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact getD_map_mul x _ k (by rw [complements_length]; exact hk')
  | x :: xs, j + 1, k + 1, hj, hk, hne => by
      have hj' : j < xs.length := by simpa using hj
      have hk' : k < xs.length := by simpa using hk
      obtain ⟨e, he⟩ := complements_dvd xs j k hj' hk' (by omega)
      refine ⟨x * e, ?_⟩
      rw [complements_cons]
      simp only [List.getD_cons_succ]
      rw [getD_map_mul x _ k (by rw [complements_length]; exact hk'), he]
      grind

/-- A product of polynomials whose leading coefficients are units modulo `q` is nonzero and has
leading coefficient a unit modulo `q`. -/
private theorem prodR_unit {q : Nat} : ∀ xs : List ZPoly,
    (∀ j, j < xs.length → 0 < (xs.getD j 0).size ∧
      UnitMod q ((xs.getD j 0).coeff ((xs.getD j 0).size - 1))) →
    0 < (prodR xs).size ∧
      UnitMod q ((prodR xs).coeff ((prodR xs).size - 1))
  | [], _ => by
      have hs : (1 : ZPoly).size = 1 := by decide
      have hc : (1 : ZPoly).coeff 0 = 1 := by decide
      show 0 < (1 : ZPoly).size ∧
        UnitMod q ((1 : ZPoly).coeff ((1 : ZPoly).size - 1))
      rw [hs, Nat.sub_self, hc]
      exact ⟨by omega, 1, 0, by omega⟩
  | x :: xs, h => by
      obtain ⟨hxs, hxu⟩ := h 0 (by simp)
      obtain ⟨hps, hpu⟩ := prodR_unit xs (fun j hj => h (j + 1) (by simpa using hj))
      simp only [List.getD_cons_zero] at hxs hxu
      simp only [prodR]
      have hsize := ZPoly.mul_size_eq_top_succ_of_nonzero x (prodR xs) hxs hps
      rw [hsize]
      refine ⟨by omega, ?_⟩
      rw [show x.size + (prodR xs).size - 1 - 1 =
          x.size - 1 + ((prodR xs).size - 1) by omega,
        ZPoly.coeff_mul_top x (prodR xs) hxs hps]
      exact unitMod_mul hxu hpu

/-- A partial-fraction combination fold started at `a` is `a` plus the fold started at `0`. -/
private theorem comb_acc (a : ZPoly) (l : List (ZPoly × ZPoly)) :
    l.foldl (fun acc pair => zAdd acc (zMul pair.1 pair.2)) a =
      a + l.foldl (fun acc pair => zAdd acc (zMul pair.1 pair.2)) 0 := by
  induction l generalizing a with
  | nil =>
      simp only [List.foldl]
      grind
  | cons p l ih =>
      simp only [List.foldl]
      rw [ih (zAdd a _), ih (zAdd 0 _), zAdd_eq, zAdd_eq, zMul_eq]
      grind

/-- The partial-fraction combination of a cons splits off its first product: `x b` plus the
combination of the tails. -/
private theorem comb_cons (x b : ZPoly) (xs bs : List ZPoly) :
    uniCombination (x :: xs) (b :: bs) = x * b + uniCombination xs bs := by
  unfold uniCombination
  simp only [List.zip_cons_cons, List.foldl_cons]
  rw [comb_acc, zAdd_eq, zMul_eq]
  grind

/-- The partial-fraction combination with no coefficients is `0`. -/
private theorem comb_nil (bs : List ZPoly) : uniCombination [] bs = 0 := by
  unfold uniCombination
  simp

/-- If every base is a multiple of `m`, so is the partial-fraction combination. -/
private theorem comb_multiple {m : ZPoly} : ∀ (xs bs : List ZPoly),
    xs.length = bs.length →
    (∀ k, k < bs.length → ∃ e, bs.getD k 0 = m * e) →
    ∃ A, uniCombination xs bs = A * m
  | [], _, _, _ => ⟨0, by rw [comb_nil]; grind⟩
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, b :: bs, hl, h => by
      obtain ⟨e, he⟩ := h 0 (by simp)
      obtain ⟨A, hA⟩ := comb_multiple xs bs (by simpa using hl)
        (fun k hk => h (k + 1) (by simpa using hk))
      simp only [List.getD_cons_zero] at he
      refine ⟨x * e + A, ?_⟩
      rw [comb_cons, hA, he]
      grind

/-- Modulo `m`, a combination keeps only the term whose basis `m` does not
divide. -/
private theorem comb_isolate {m : ZPoly} : ∀ (xs bs : List ZPoly) (j : Nat),
    xs.length = bs.length → j < bs.length →
    (∀ k, k < bs.length → k ≠ j → ∃ e, bs.getD k 0 = m * e) →
    ∃ A, uniCombination xs bs = xs.getD j 0 * bs.getD j 0 + A * m
  | [], _, _, hl, hj, _ => by simp at hl; omega
  | _ :: _, [], _, h, _, _ => by simp at h
  | x :: xs, b :: bs, 0, hl, _, h => by
      obtain ⟨A, hA⟩ := comb_multiple (m := m) xs bs (by simpa using hl)
        (fun k hk => h (k + 1) (by simpa using hk) (by omega))
      refine ⟨A, ?_⟩
      rw [comb_cons, hA]
      rfl
  | x :: xs, b :: bs, j + 1, hl, hj, h => by
      obtain ⟨e, he⟩ := h 0 (by simp) (by omega)
      obtain ⟨A, hA⟩ := comb_isolate xs bs j (by simpa using hl)
        (by simpa using hj)
        (fun k hk hkj => h (k + 1) (by simpa using hk) (by omega))
      simp only [List.getD_cons_zero] at he
      refine ⟨x * e + A, ?_⟩
      rw [comb_cons, hA, he]
      simp only [List.getD_cons_succ]
      grind

/-- Termwise congruences modulo `(q, P)` add up. -/
private theorem comb_rel {q : Nat} {P : ZPoly} : ∀ (xs ys bs : List ZPoly),
    xs.length = bs.length → ys.length = bs.length →
    (∀ k, k < bs.length → ∃ A,
      QDvd q ((xs.getD k 0 - ys.getD k 0) * bs.getD k 0 - A * P)) →
    ∃ A, QDvd q (uniCombination xs bs - uniCombination ys bs - A * P)
  | [], [], _, _, _, _ =>
      ⟨0, qdvd_of_eq (by simp only [comb_nil]; grind) (qdvd_zero q)⟩
  | [], _ :: _, _, h1, h2, _ => by simp at h1 h2; omega
  | _ :: _, [], _, h1, h2, _ => by simp at h1 h2; omega
  | _ :: _, _ :: _, [], h1, _, _ => by simp at h1
  | x :: xs, y :: ys, b :: bs, h1, h2, h => by
      obtain ⟨A0, hA0⟩ := h 0 (by simp)
      obtain ⟨A, hA⟩ := comb_rel xs ys bs (by simpa using h1)
        (by simpa using h2) (fun k hk => h (k + 1) (by simpa using hk))
      simp only [List.getD_cons_zero] at hA0
      refine ⟨A0 + A, ?_⟩
      rw [comb_cons, comb_cons]
      exact qdvd_of_eq (by grind) (qdvd_add hA0 hA)

/-- Multiplying every coefficient by `c` multiplies the partial-fraction combination by `c`. -/
private theorem comb_map (c : ZPoly) : ∀ (xs bs : List ZPoly),
    uniCombination (xs.map (· * c)) bs = c * uniCombination xs bs
  | [], bs => by rw [List.map_nil, comb_nil]; grind
  | x :: xs, [] => by
      unfold uniCombination
      simp only [List.map_cons, List.zip_nil_right, List.foldl_nil]
      grind
  | x :: xs, b :: bs => by
      rw [List.map_cons, comb_cons, comb_cons, comb_map c xs bs]
      grind

/-- If every term `σ_k * b_k` has no coefficient in degree `n` or higher, neither does their
sum. -/
private theorem comb_low {n : Nat} : ∀ (xs bs : List ZPoly),
    xs.length = bs.length →
    (∀ k, k < bs.length → ∀ t, n ≤ t →
      (xs.getD k 0 * bs.getD k 0).coeff t = 0) →
    ∀ t, n ≤ t → (uniCombination xs bs).coeff t = 0
  | [], _, _, _, t, _ => by
      rw [comb_nil, DensePoly.coeff_zero]
  | _ :: _, [], h, _, _, _ => by simp at h
  | x :: xs, b :: bs, hl, h, t, ht => by
      have h0 := h 0 (by simp) t ht
      simp only [List.getD_cons_zero] at h0
      rw [comb_cons, DensePoly.coeff_add_semiring, h0,
        comb_low xs bs (by simpa using hl)
          (fun k hk => h (k + 1) (by simpa using hk)) t ht]
      rfl

/-! # The univariate solver -/

/-- For equal-length image and witness lists, the univariate solver returns one
correction per image factor. -/
theorem solveUniGo_length (q : Nat) (c : ZPoly) :
    ∀ (images witness : List ZPoly), witness.length = images.length →
      (solveUniGo q c images witness).length = images.length
  | [], witness, _ => by cases witness <;> rfl
  | _ :: _, [], h => by simp at h
  | F :: Fs, s :: ss, h => by
      simp only [solveUniGo, List.length_cons]
      rw [solveUniGo_length q c Fs ss (by simpa using h)]

/-- For a witness list of the same length as the images, the `j`-th entry of
`solveUniGo q c images witness` is the remainder modulo `q` of `σ_j c` by the `j`-th image,
defaulting to `0` when `remUnit?` declines. -/
private theorem solveUniGo_getD (q : Nat) (c : ZPoly) :
    ∀ (images witness : List ZPoly) (j : Nat),
      witness.length = images.length → j < images.length →
      (solveUniGo q c images witness).getD j 0 =
        (remUnit? q (zMul (witness.getD j 0) c) (images.getD j 0)).getD 0
  | [], _, _, _, h => absurd h (by simp)
  | _ :: _, [], _, h, _ => by simp at h
  | F :: Fs, s :: ss, 0, _, _ => by
      simp only [solveUniGo, List.getD_cons_zero]
  | F :: Fs, s :: ss, j + 1, h, hj => by
      simp only [solveUniGo, List.getD_cons_succ]
      exact solveUniGo_getD q c Fs ss j (by simpa using h) (by simpa using hj)

/-- Every entry of `solveUniGo q c images witness`, read with default `0`, is `0` or the
remainder of `σ_j c` by the `j`-th image. -/
private theorem solveUniGo_getD_cases (q : Nat) (c : ZPoly) :
    ∀ (images witness : List ZPoly) (j : Nat),
      (solveUniGo q c images witness).getD j 0 = 0 ∨
        (solveUniGo q c images witness).getD j 0 =
          (remUnit? q (zMul (witness.getD j 0) c) (images.getD j 0)).getD 0
  | _ :: _, _ :: _, 0 => Or.inr rfl
  | _ :: Fs, _ :: ss, j + 1 => solveUniGo_getD_cases q c Fs ss j
  | [], _, _ => Or.inl rfl
  | _ :: _, [], _ => Or.inl rfl

/-! # The checked mathematical contract -/

/-- The hypotheses on the univariate images and partial-fraction witness that
a valid multivariate lift input supplies. -/
structure UniValid (q : Nat) (images witness : List ZPoly) : Prop where
  /-- A working prime power is nontrivial. -/
  modulus : 1 < q
  /-- There is one witness component per image. -/
  lengths : witness.length = images.length
  /-- Constant images have already been removed as content. -/
  positiveDegree : ∀ j, j < images.length → 0 < (images.getD j 0).natDegree
  /-- Every image has unit leading coefficient modulo the prime power. -/
  unitLeading : ∀ j, j < images.length →
    Int.gcd (images.getD j 0).leadingCoeff (q : Int) = 1
  /-- The supplied tuple is a partial-fraction identity. -/
  identity : UniCongr q (uniCombination witness (complements images)) 1
  /-- Witness components use their degree-bounded representatives. -/
  witnessDegree : ∀ j, j < images.length →
    (witness.getD j 0).natDegree <
      (images.getD j 0).natDegree

/-- A polynomial of positive degree stores at least two coefficients. -/
private theorem one_lt_size {F : ZPoly} (hpos : 0 < F.natDegree) : 1 < F.size := by
  rw [DensePoly.natDegree_eq_size_sub_one] at hpos
  omega

/-- A leading coefficient coprime to `q` is a unit modulo `q`. -/
private theorem unitMod_last {q : Nat} {F : ZPoly}
    (hunit : Int.gcd F.leadingCoeff (q : Int) = 1) :
    UnitMod q (F.coeff (F.size - 1)) := by
  by_cases h : F.size = 0
  · have h0 : F = 0 := (DensePoly.size_eq_zero_iff F).mp h
    subst h0
    rw [DensePoly.leadingCoeff_zero] at hunit
    rw [DensePoly.coeff_zero]
    exact unitMod_of_gcd hunit
  · rw [DensePoly.leadingCoeff_eq_coeff_last _ (by omega)] at hunit
    exact unitMod_of_gcd hunit

/-- Modulo `q > 1`, a polynomial whose leading coefficient is coprime to `q` is nonzero. -/
private theorem size_pos_of_gcd {q : Nat} {F : ZPoly} (hq : 1 < q)
    (hunit : Int.gcd F.leadingCoeff (q : Int) = 1) : 0 < F.size := by
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [(DensePoly.size_eq_zero_iff F).mp h, DensePoly.leadingCoeff_zero, Int.gcd_zero_left,
    Int.natAbs_natCast] at hunit
  omega

/-- Under `UniValid`, every image has degree at least one. -/
private theorem UniValid.size {q : Nat} {images witness : List ZPoly}
    (h : UniValid q images witness) (j : Nat) (hj : j < images.length) :
    1 < (images.getD j 0).size :=
  one_lt_size (h.positiveDegree j hj)

/-- Under `UniValid`, the leading coefficient of every image is a unit modulo `q`. -/
private theorem UniValid.unit {q : Nat} {images witness : List ZPoly}
    (h : UniValid q images witness) (j : Nat) (hj : j < images.length) :
    UnitMod q ((images.getD j 0).coeff ((images.getD j 0).size - 1)) :=
  unitMod_last (h.unitLeading j hj)

/-- Component `j` of `solveUni` is the remainder of `σ_j * c` modulo `F_j`. -/
private theorem solveUni_rem {q : Nat} {images witness : List ZPoly}
    {c : ZPoly} (hq : 1 < q) (hw : witness.length = images.length) (j : Nat)
    (hunit : Int.gcd (images.getD j 0).leadingCoeff (q : Int) = 1) :
    ((solveUni q images witness c).getD j 0).size < (images.getD j 0).size ∧
      ∃ A, QDvd q (witness.getD j 0 * c -
        (solveUni q images witness c).getD j 0 - A * images.getD j 0) := by
  have hsize := size_pos_of_gcd hq hunit
  have hj : j < images.length := by
    refine Nat.lt_of_not_le fun hj => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj, Option.getD_none] at hsize
    simp at hsize
  obtain ⟨r, hr, hrs, A, hA⟩ := remUnit_spec hq
    (zMul (witness.getD j 0) c) _ hsize (unitMod_last hunit)
  unfold solveUni
  rw [solveUniGo_getD q c images witness j hw hj, hr]
  simp only [Option.getD_some]
  rw [zMul_eq] at hA
  exact ⟨hrs, A, hA⟩

/-- `solveUni` reconstructs every right-hand side below the product degree. -/
theorem solveUni_spec {q : Nat} {images witness : List ZPoly} {c : ZPoly}
    (h : UniValid q images witness)
    (hc : (reduceUni q c).natDegree <
      (uniProduct images).natDegree) :
    UniCongr q
      (uniCombination (solveUni q images witness c) (complements images)) c := by
  have hq := h.modulus
  have hq0 : 0 < q := by omega
  have hlb := complements_length images
  have hls : (solveUni q images witness c).length = images.length :=
    solveUniGo_length q c images witness h.lengths
  rw [uniProduct_eq] at hc
  have hPu := prodR_unit (q := q) images
    (fun j hj => ⟨by have := h.size j hj; omega, h.unit j hj⟩)
  obtain ⟨A, hA⟩ := comb_rel (q := q) (P := prodR images)
    (solveUni q images witness c) (witness.map (· * c)) (complements images)
    (by rw [hls, hlb]) (by rw [List.length_map, h.lengths, hlb]) (by
      intro k hk
      rw [hlb] at hk
      obtain ⟨-, Ak, hAk⟩ := solveUni_rem (c := c) h.modulus h.lengths k
        (h.unitLeading k hk)
      refine ⟨0 - Ak, ?_⟩
      have hP := complements_prod images k hk
      rw [getD_map_of_lt _ _ k (by rw [h.lengths]; exact hk)]
      exact qdvd_of_eq (by rw [← hP]; grind)
        (qdvd_sub (qdvd_zero q) (qdvd_mul ((complements images).getD k 0) hAk)))
  rw [comb_map] at hA
  have hX := qdvd_iff.mp h.identity
  have hred := qdvd_reduce hq0 c
  have hD : QDvd q ((uniCombination (solveUni q images witness c)
      (complements images) - reduceUni q c) - A * prodR images) :=
    qdvd_of_eq (by grind) (qdvd_sub (qdvd_add hA (qdvd_mul c hX)) hred)
  have hPsize : 1 < (prodR images).size := by
    rw [DensePoly.natDegree_eq_size_sub_one,
      DensePoly.natDegree_eq_size_sub_one] at hc
    omega
  have hlow : ∀ t, (prodR images).size - 1 ≤ t →
      (uniCombination (solveUni q images witness c) (complements images) -
        reduceUni q c).coeff t = 0 := by
    intro t ht
    rw [DensePoly.coeff_sub_ring]
    have hcsize : (reduceUni q c).size ≤ (prodR images).size - 1 := by
      rw [DensePoly.natDegree_eq_size_sub_one,
        DensePoly.natDegree_eq_size_sub_one] at hc
      omega
    rw [DensePoly.coeff_eq_zero_of_size_le (reduceUni q c) (by omega)]
    rw [comb_low (n := (prodR images).size - 1) _ _ (by rw [hls, hlb]) (by
      intro k hk t ht
      rw [hlb] at hk
      obtain ⟨hs, -⟩ := solveUni_rem (c := c) h.modulus h.lengths k
        (h.unitLeading k hk)
      have hP := complements_prod images k hk
      have hF := h.size k hk
      have hbpos : 0 < ((complements images).getD k 0).size := by
        rcases Nat.eq_zero_or_pos ((complements images).getD k 0).size with
          hz | hz
        · have hb0 := (DensePoly.size_eq_zero_iff _).mp hz
          rw [hb0, show images.getD k 0 * (0 : ZPoly) = 0 by grind] at hP
          rw [← hP] at hPsize
          simp at hPsize
        · exact hz
      have hPs := ZPoly.mul_size_eq_top_succ_of_nonzero _ _
        (by omega : 0 < (images.getD k 0).size) hbpos
      rw [hP] at hPs
      have hm := DensePoly.size_mul_le ((solveUni q images witness c).getD k 0)
        ((complements images).getD k 0)
      exact DensePoly.coeff_eq_zero_of_size_le _ (by omega)) t ht]
    rfl
  have hfin := qdvd_of_low hq (by omega) hPu.2 hD hlow
  exact qdvd_iff.mpr (qdvd_of_eq (by grind) (qdvd_add hfin hred))

/-- Each component returned by `solveUni` has degree below its image, whenever that image
has positive degree. -/
theorem solveUni_degree {q : Nat} {images witness : List ZPoly} {c : ZPoly} (j : Nat)
    (hpos : 0 < (images.getD j 0).natDegree) :
    ((solveUni q images witness c).getD j 0).natDegree <
      (images.getD j 0).natDegree := by
  have h2 := one_lt_size hpos
  have hlt : ∀ r : ZPoly, r = 0 ∨ r.size < (images.getD j 0).size →
      r.natDegree < (images.getD j 0).natDegree := by
    rintro r (rfl | hr)
    · exact hpos
    · rw [DensePoly.natDegree_eq_size_sub_one, DensePoly.natDegree_eq_size_sub_one]
      omega
  unfold solveUni
  rcases solveUniGo_getD_cases q c images witness j with h | h <;> rw [h]
  · exact hpos
  · exact hlt _ (remUnit_size q _ _)

/-- `solveUni` chooses the symmetric representative of each residue class. -/
theorem solveUni_symCanonical {q : Nat} {images witness : List ZPoly}
    {c : ZPoly} (hq : 0 < q) (j : Nat) :
    UniSymCanonical q ((solveUni q images witness c).getD j 0) :=
  solveUniGo_symCanonical q hq c images witness j

/-- Degree-bounded solutions are unique coefficientwise modulo `q`. -/
theorem solveUni_unique {q : Nat} {images witness tau : List ZPoly}
    {c : ZPoly} (hq : 1 < q) (hw : witness.length = images.length)
    (hunit : ∀ j, j < images.length →
      Int.gcd (images.getD j 0).leadingCoeff (q : Int) = 1)
    (hid : UniCongr q (uniCombination witness (complements images)) 1)
    (hlen : tau.length = images.length)
    (hdegree : ∀ j, j < images.length →
      (tau.getD j 0).natDegree <
        (images.getD j 0).natDegree)
    (hsum : UniCongr q (uniCombination tau (complements images)) c) :
    ∀ j, j < images.length →
      UniCongr q (tau.getD j 0)
        ((solveUni q images witness c).getD j 0) := by
  have hpos : ∀ j, j < images.length → 0 < (images.getD j 0).natDegree :=
    fun j hj => Nat.lt_of_le_of_lt (Nat.zero_le _) (hdegree j hj)
  intro j hj
  obtain ⟨hs, A3, hA3⟩ := solveUni_rem (c := c) hq hw j (hunit j hj)
  have hlb := complements_length images
  have hdvd : ∀ k, k < (complements images).length → k ≠ j →
      ∃ e, (complements images).getD k 0 = images.getD j 0 * e :=
    fun k hk hkj => complements_dvd images j k hj (hlb ▸ hk) hkj
  obtain ⟨A1, hA1⟩ := comb_isolate (m := images.getD j 0) tau
    (complements images) j (by rw [hlb, hlen]) (by rw [hlb]; exact hj) hdvd
  obtain ⟨A2, hA2⟩ := comb_isolate (m := images.getD j 0) witness
    (complements images) j (by rw [hlb, hw]) (by rw [hlb]; exact hj) hdvd
  have hX := qdvd_iff.mp hid
  have hY := qdvd_iff.mp hsum
  rw [hA2] at hX
  rw [hA1] at hY
  have hF := one_lt_size (hpos j hj)
  have hτ := hdegree j hj
  rw [DensePoly.natDegree_eq_size_sub_one,
    DensePoly.natDegree_eq_size_sub_one] at hτ
  rw [qdvd_iff]
  apply qdvd_of_low hq (m := images.getD j 0)
    (A := tau.getD j 0 * A2 - witness.getD j 0 * A1 + A3) (by omega)
    (unitMod_last (hunit j hj))
  · exact qdvd_of_eq (by grind)
      (qdvd_sub (qdvd_add (qdvd_mul (witness.getD j 0) hY) hA3)
        (qdvd_mul (tau.getD j 0) hX))
  · intro k hk
    rw [DensePoly.coeff_sub_ring,
      DensePoly.coeff_eq_zero_of_size_le (tau.getD j 0) (by omega),
      DensePoly.coeff_eq_zero_of_size_le _ (by omega)]
    rfl

/-- Two symmetric-canonical representatives of the same coefficientwise
residue class are equal. -/
theorem UniSymCanonical.eq_of_congr {q : Nat} {f g : ZPoly}
    (hf : UniSymCanonical q f) (hg : UniSymCanonical q g)
    (hfg : UniCongr q f g) : f = g := by
  apply DensePoly.ext_coeff
  intro k
  have hf' := hf k
  have hg' := hg k
  have hq : 0 < q := by omega
  have hdvd : (q : Int) ∣ f.coeff k - g.coeff k :=
    Int.dvd_of_emod_eq_zero (hfg k)
  have hlt : (f.coeff k - g.coeff k).natAbs < q := by
    by_cases hnonneg : 0 ≤ f.coeff k - g.coeff k
    · rw [← Int.ofNat_lt, Int.natAbs_of_nonneg hnonneg]
      omega
    · have hnonpos : f.coeff k - g.coeff k ≤ 0 := by omega
      rw [← Int.ofNat_lt, Int.ofNat_natAbs_of_nonpos hnonpos]
      omega
  have hzero : f.coeff k - g.coeff k = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
    simpa using hlt
  omega

/-- A symmetric-canonical degree-bounded solution is the exact tuple
component selected by `solveUni`, not merely a congruent representative. -/
theorem solveUni_eq {q : Nat} {images witness tau : List ZPoly}
    {c : ZPoly} (h : UniValid q images witness)
    (hlen : tau.length = images.length)
    (hdegree : ∀ j, j < images.length →
      (tau.getD j 0).natDegree <
        (images.getD j 0).natDegree)
    (hsum : UniCongr q (uniCombination tau (complements images)) c)
    (hcanonical : ∀ j, j < images.length →
      UniSymCanonical q (tau.getD j 0)) :
    ∀ j, j < images.length →
      tau.getD j 0 = (solveUni q images witness c).getD j 0 := by
  intro j hj
  apply UniSymCanonical.eq_of_congr (hcanonical j hj)
    (solveUni_symCanonical (Nat.lt_trans Nat.zero_lt_one h.modulus) j)
  exact solveUni_unique h.modulus h.lengths h.unitLeading h.identity hlen hdegree hsum j hj

end Hex.MvHensel
