/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import Batteries.Linter.Misc
import HexBasic.Fold
public import HexModArith.Modulus
public import HexMvGcd.CertData
public import HexMvGcd.Gauss
public import HexPolyFp

@[expose] public section
set_option backward.proofsInPublic true

/-!
Checked recursive certificates for multivariate gcd and content.

The three datatypes are mutually inductive because positive-arity coprimality
certificates contain checked coefficient-content folds, whose steps are gcd
certificates one arity lower.  Every cycle therefore decreases the arity.
-/

namespace Hex.MvPoly

universe u v

/-- Coefficientwise map for dense polynomials, allowing leading coefficients
to vanish. -/
def denseMapCoeffs {S : Type u} {T : Type v}
    [Zero S] [DecidableEq S] [Zero T] [DecidableEq T]
    (f : S → T) (p : DensePoly S) : DensePoly T :=
  DensePoly.ofCoeffs <| Array.ofFn (n := p.size) fun k => f (p.coeff k)

/-- Coefficients of `denseMapCoeffs f p` are the images of the coefficients of `p`, provided `f 0 =
0`. -/
@[simp] theorem coeff_denseMapCoeffs {S : Type u} {T : Type v}
    [Zero S] [DecidableEq S] [Zero T] [DecidableEq T]
    (f : S → T) (hzero : f 0 = 0) (p : DensePoly S) (k : Nat) :
    (denseMapCoeffs f p).coeff k = f (p.coeff k) := by
  rw [denseMapCoeffs, DensePoly.coeff_ofCoeffs,
    Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases hk : k < p.size
  · rw [dite_eq_left hk, Option.getD_some]
  · rw [dite_eq_right hk, Option.getD_none,
      DensePoly.coeff_eq_zero_of_size_le p (Nat.le_of_not_gt hk)]
    exact hzero.symm

/-- Mapping coefficients by a ring homomorphism commutes with dense polynomial multiplication. -/
theorem denseMapCoeffs_mul {S : Type u} {T : Type v}
    [Lean.Grind.CommRing S] [DecidableEq S]
    [Lean.Grind.CommRing T] [DecidableEq T]
    (f : S → T) (hzero : f 0 = 0)
    (hadd : ∀ a b, f (a + b) = f a + f b)
    (hmul : ∀ a b, f (a * b) = f a * f b)
    (p q : DensePoly S) :
    denseMapCoeffs f (p * q) = denseMapCoeffs f p * denseMapCoeffs f q := by
  apply DensePoly.ext_coeff
  intro k
  rw [coeff_denseMapCoeffs f hzero, DensePoly.coeff_mul,
    DensePoly.mulCoeffSum_eq_diagonal,
    DensePoly.diagonalSum_eq_degree_bound]
  rw [DensePoly.coeff_mul, DensePoly.mulCoeffSum_eq_diagonal,
    DensePoly.diagonalSum_eq_degree_bound]
  have hfold : ∀ (xs : List Nat) (acc : S),
      f (xs.foldl
          (fun z i => z + DensePoly.diagonalMulCoeffTerm p q k i) acc) =
        xs.foldl
          (fun z i => z + DensePoly.diagonalMulCoeffTerm
            (denseMapCoeffs f p) (denseMapCoeffs f q) k i) (f acc) := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons i is ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih, hadd]
        congr 1
        unfold DensePoly.diagonalMulCoeffTerm
        by_cases hki : k < i
        · simp [hki, hzero]
        · simp only [hki, ite_false, hmul,
            coeff_denseMapCoeffs f hzero]
  simpa [hzero] using hfold (List.range (k + 1)) 0

/-- Mapping coefficients by a zero-preserving function sends the zero polynomial to zero. -/
@[simp] theorem denseMapCoeffs_zero {S : Type u} {T : Type v}
    [Lean.Grind.CommRing S] [DecidableEq S]
    [Lean.Grind.CommRing T] [DecidableEq T]
    (f : S → T) (hzero : f 0 = 0) :
    denseMapCoeffs f (0 : DensePoly S) = 0 := by
  apply DensePoly.ext_coeff
  intro k
  rw [coeff_denseMapCoeffs f hzero, DensePoly.coeff_zero,
    DensePoly.coeff_zero, hzero]

/-- Mapping coefficients by an additive zero-preserving function commutes with addition. -/
theorem denseMapCoeffs_add {S : Type u} {T : Type v}
    [Lean.Grind.CommRing S] [DecidableEq S]
    [Lean.Grind.CommRing T] [DecidableEq T]
    (f : S → T) (hzero : f 0 = 0)
    (hadd : ∀ a b, f (a + b) = f a + f b)
    (p q : DensePoly S) :
    denseMapCoeffs f (p + q) = denseMapCoeffs f p + denseMapCoeffs f q := by
  apply DensePoly.ext_coeff
  intro k
  rw [coeff_denseMapCoeffs f hzero, DensePoly.coeff_add_semiring,
    hadd, DensePoly.coeff_add_semiring, coeff_denseMapCoeffs f hzero,
    coeff_denseMapCoeffs f hzero]

/-- Recursive evaluation through univariate views.  This form is used by the
modular certificate checker because its ring laws follow directly from the
corresponding view and dense-evaluation laws. -/
def evalAt {S : Type u}
    [Lean.Grind.CommRing S] [DecidableEq S] [BEq S] [LawfulBEq S] :
    (n : Nat) → (cmp : Mono n → Mono n → Ordering) →
      [Std.TransCmp cmp] → [Std.LawfulEqCmp cmp] →
      (Fin n → S) → MvPoly n S cmp → S
  | 0, _, _, _, _, p => coeff Mono.zero p
  | n + 1, _, _, _, x, p =>
      DensePoly.eval
        (denseMapCoeffs
          (evalAt n Mono.lex (fun j => x j.succ))
          (toUnivariate 0 Mono.lex p))
        (x 0)

/-- Evaluating the zero polynomial gives zero. -/
@[simp] theorem evalAt_zero {n : Nat} {S : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing S] [DecidableEq S] [BEq S] [LawfulBEq S]
    (x : Fin n → S) : evalAt n cmp x 0 = 0 := by
  induction n with
  | zero => exact coeff_zero Mono.zero
  | succ n ih =>
      simp only [evalAt, toUnivariate_zero,
        denseMapCoeffs_zero _ (ih (fun j => x j.succ)), DensePoly.eval_zero]

/-- Evaluation at a point is additive. -/
theorem evalAt_add {n : Nat} {S : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing S] [DecidableEq S] [BEq S] [LawfulBEq S]
    (x : Fin n → S) (p q : MvPoly n S cmp) :
    evalAt n cmp x (p + q) = evalAt n cmp x p + evalAt n cmp x q := by
  induction n with
  | zero =>
      simp only [evalAt, coeff_add]
  | succ n ih =>
      simp only [evalAt, toUnivariate_add,
        denseMapCoeffs_add _ (evalAt_zero (fun j => x j.succ))
          (ih (fun j => x j.succ)),
        DensePoly.eval_add_semiring]

/-- Evaluation at a point is multiplicative; with `evalAt_add` this makes `evalAt` a ring
homomorphism, which is what the modular coprimality checker relies on. -/
theorem evalAt_mul {n : Nat} {S : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing S] [DecidableEq S] [BEq S] [LawfulBEq S]
    (x : Fin n → S) (p q : MvPoly n S cmp) :
    evalAt n cmp x (p * q) = evalAt n cmp x p * evalAt n cmp x q := by
  induction n with
  | zero =>
      simp only [evalAt, coeff_mul, Mono.splits]
      grind
  | succ n ih =>
      simp only [evalAt, toUnivariate_mul,
        denseMapCoeffs_mul _ (evalAt_zero (fun j => x j.succ))
          (evalAt_add (fun j => x j.succ)) (ih (fun j => x j.succ)),
        DensePoly.eval_mul_commring]

/-- Coefficientwise image followed by evaluation of all remaining variables,
leaving one dense univariate polynomial over the bundled prime field. -/
def imageAt {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R]
    (P : ZMod64.Prime)
    (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (a : Fin n → @ZMod64 P.m P.bounds)
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (f : MvPoly (n + 1) R cmp) :
    @FpPoly P.m P.bounds :=
  letI : ZMod64.Bounds P.m := P.bounds
  letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
  let q := toUnivariate i cmp' f
  denseMapCoeffs
    (fun c => evalAt n cmp' a (MvPoly.mapCoeffs φ.toField c)) q

/-- The modular evaluation image of the zero polynomial is zero. -/
@[simp] theorem imageAt_zero {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    (P : ZMod64.Prime)
    (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (a : Fin n → @ZMod64 P.m P.bounds)
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] :
    imageAt P φ a i cmp' (0 : MvPoly (n + 1) R cmp) = 0 := by
  letI : ZMod64.Bounds P.m := P.bounds
  letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
  unfold imageAt
  rw [toUnivariate_zero]
  apply denseMapCoeffs_zero
  rw [mapCoeffs_zero φ.map_zero, evalAt_zero]

/-- The modular evaluation image is multiplicative, so a Bézout identity for the images is the image
of a polynomial identity. -/
theorem imageAt_mul {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    (P : ZMod64.Prime)
    (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (a : Fin n → @ZMod64 P.m P.bounds)
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (f h : MvPoly (n + 1) R cmp) :
    imageAt P φ a i cmp' (f * h) =
      imageAt P φ a i cmp' f * imageAt P φ a i cmp' h := by
  letI : ZMod64.Bounds P.m := P.bounds
  letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
  unfold imageAt
  rw [toUnivariate_mul]
  apply denseMapCoeffs_mul
  · rw [mapCoeffs_zero φ.map_zero, evalAt_zero]
  · intro x y
    rw [mapCoeffs_add φ.map_zero φ.map_add, evalAt_add]
  · intro x y
    rw [mapCoeffs_mul φ.map_zero φ.map_add φ.map_mul, evalAt_mul]

/-! # Term-wise images

`imageAt` evaluates through recursive views, which its ring laws need. The
compiled checker instead runs `imageTerms`, which adds each term's value to
the coefficient of its exponent of `x_i`; `imageAt_eq_imageTerms` proves the
two equal. -/

/-- The index in `Fin (n + 1)` of the `j`-th variable other than `x_i`. -/
private def skipVar {n : Nat} (i : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

/-- The variables of `Fin (n + 1)` are, up to permutation, `i` followed by the images under
`skipVar i` of the variables of `Fin n`. -/
private theorem finRange_perm_skipVar {n : Nat} (i : Fin (n + 1)) :
    (List.finRange (n + 1)).Perm (i :: (List.finRange n).map (skipVar i)) := by
  have hinj : ∀ j k : Fin n, skipVar i j = skipVar i k → j = k := by
    intro j k h
    unfold skipVar at h
    apply Fin.ext
    split at h <;> split at h <;> simp only [Fin.mk.injEq] at h <;> omega
  have hne : ∀ j : Fin n, skipVar i j ≠ i := by
    intro j h
    unfold skipVar at h
    split at h <;> simp only [Fin.ext_iff] at h <;> omega
  refine (List.perm_ext_iff_of_nodup (List.nodup_finRange _) ?_).mpr ?_
  · refine List.nodup_cons.mpr ⟨?_, List.Pairwise.map (skipVar i)
      (fun a b hab h => hab (hinj a b h)) (List.nodup_finRange n)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨j, _, hj⟩
    exact hne j hj
  · intro k
    simp only [List.mem_finRange, List.mem_cons, List.mem_map, true_and, true_iff]
    by_cases hk : k = i
    · exact Or.inl hk
    · right
      by_cases hlt : k.val < i.val
      · refine ⟨⟨k.val, by omega⟩, ?_⟩
        unfold skipVar
        simp [hlt]
      · have hgt : i.val < k.val := by
          have : k.val ≠ i.val := fun h => hk (Fin.ext h)
          omega
        refine ⟨⟨k.val - 1, by omega⟩, ?_⟩
        unfold skipVar
        have hn : ¬ k.val - 1 < i.val := by omega
        simp only [hn, ite_false]
        apply Fin.ext
        simp only
        omega

/-- A left fold of products starting at `z` is `z` times the same fold starting at `1`. -/
private theorem foldl_mul_start {α : Type v} {S : Type u} [Lean.Grind.CommSemiring S]
    (xs : List α) (f : α → S) (z : S) :
    xs.foldl (fun acc x => acc * f x) z = z * xs.foldl (fun acc x => acc * f x) 1 := by
  induction xs generalizing z with
  | nil => simp [Lean.Grind.Semiring.mul_one]
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [ih (z * f x), ih (1 * f x)]
      grind

/-- A monomial value splits into the power of `x_i` and the value of the
remaining exponents at the remaining coordinates. -/
private theorem prod_split {n : Nat} {S : Type u} [Lean.Grind.CommSemiring S]
    (g : Fin (n + 1) → S) (i : Fin (n + 1)) (m : Mono (n + 1)) :
    Mono.prod g m = g i ^ m[i] * Mono.prod (fun j => g (skipVar i j)) (removeVar i m) := by
  unfold Mono.prod
  rw [List.foldl_mul_perm _ (finRange_perm_skipVar i), List.foldl_cons, List.foldl_map,
    foldl_mul_start, Mono.powBySq_eq_pow]
  congr 1
  · exact Lean.Grind.Semiring.one_mul _
  · apply List.foldl_mul_congr
    intro j _
    rw [Mono.powBySq_eq_pow, Mono.powBySq_eq_pow]
    congr 1
    unfold skipVar removeVar
    by_cases hj : j.val < i.val <;> simp [hj, Hex.Vector.ofFn']


/-- The point `a` of the other variables, with `1` at `x_i`. -/
def insertPoint {n : Nat} {S : Type u} [One S] (a : Fin n → S) (i : Fin (n + 1)) :
    Fin (n + 1) → S := fun j =>
  if h : j.val < i.val then a ⟨j.val, by omega⟩
  else if h' : j.val = i.val then 1
  else a ⟨j.val - 1, by omega⟩

/-- Evaluating a monomial at `insertPoint a i` ignores its exponent of `x_i`: it equals the
evaluation at `a` of the monomial with `x_i` removed. -/
private theorem prod_insertPoint {n : Nat} {S : Type u} [Lean.Grind.CommSemiring S]
    (a : Fin n → S) (i : Fin (n + 1)) (m : Mono (n + 1)) :
    Mono.prod (insertPoint a i) m = Mono.prod a (removeVar i m) := by
  rw [prod_split _ i]
  have hi : insertPoint a i i = 1 := by simp [insertPoint]
  have ha : (fun j => insertPoint a i (skipVar i j)) = a := by
    funext j
    unfold insertPoint skipVar
    by_cases hj : j.val < i.val
    · simp [hj]
    · have h1 : ¬ j.val + 1 < i.val := by omega
      have h2 : j.val + 1 ≠ i.val := by omega
      simp [hj, h1, h2]
  rw [hi, ha, Lean.Grind.Semiring.one_pow, Lean.Grind.Semiring.one_mul]

/-- Evaluating a monomial splits off the factor of variable `0`: `x 0 ^ m₀` times the
evaluation of the remaining exponents at the remaining coordinates. -/
private theorem prod_succ {n : Nat} {S : Type u} [Lean.Grind.CommSemiring S]
    (x : Fin (n + 1) → S) (m : Mono (n + 1)) :
    Mono.prod x m = x 0 ^ m[(0 : Fin (n + 1))] *
      Mono.prod (fun j => x j.succ) (removeVar 0 m) := by
  rw [prod_split x 0]
  congr 2

/-- The view of a monomial in `x_i` has one coefficient. -/
private theorem toUnivariate_monomial {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    {cmp' : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    (i : Fin (n + 1)) (m : Mono (n + 1)) (c : R) :
    toUnivariate i cmp' (monomial m c : MvPoly (n + 1) R cmp) =
      DensePoly.monomial m[i] (monomial (removeVar i m) c) := by
  apply DensePoly.ext_coeff
  intro k
  apply MvPoly.ext
  intro m'
  rw [toUnivariate_coeff, coeff_monomial, DensePoly.coeff_monomial]
  by_cases hk : k = m[i]
  · rw [ite_eq_left hk, coeff_monomial]
    have hiff : insertVar i k m' = m ↔ m' = removeVar i m := by
      constructor
      · intro h
        rw [← h, removeVar_insertVar]
      · intro h
        rw [h, hk]
        exact insertVar_removeVar i m
    by_cases hm : m' = removeVar i m
    · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
    · rw [ite_eq_right (fun h => hm (hiff.mp h)), ite_eq_right hm]
  · rw [ite_eq_right hk]
    have hne : insertVar i k m' ≠ m := by
      intro h
      apply hk
      have := congrArg (Mono.degreeOf i) h
      rw [degreeOf_insertVar] at this
      exact this
    rw [ite_eq_right hne]
    exact (coeff_zero m').symm

/-- A zero-preserving coefficient map sends the dense monomial `b X^e` to `(f b) X^e`. -/
private theorem denseMapCoeffs_monomial {S : Type u} {T : Type v}
    [Zero S] [DecidableEq S] [Zero T] [DecidableEq T]
    (f : S → T) (hzero : f 0 = 0) (e : Nat) (b : S) :
    denseMapCoeffs f (DensePoly.monomial e b) = DensePoly.monomial e (f b) := by
  apply DensePoly.ext_coeff
  intro k
  rw [coeff_denseMapCoeffs f hzero, DensePoly.coeff_monomial, DensePoly.coeff_monomial]
  by_cases hk : k = e
  · rw [ite_eq_left hk, ite_eq_left hk]
  · rw [ite_eq_right hk, ite_eq_right hk]
    exact hzero

/-- A zero-preserving coefficient map sends the monomial `c m` to `(φ c) m`. -/
private theorem mapCoeffs_monomial {n : Nat} {R : Type u} {S : Type v}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Zero R] [BEq R] [LawfulBEq R] [DecidableEq R]
    [Zero S] [BEq S] [LawfulBEq S] [DecidableEq S]
    {φ : R → S} (hzero : φ 0 = 0) (m : Mono n) (c : R) :
    mapCoeffs φ (monomial m c : MvPoly n R cmp) = monomial m (φ c) := by
  apply MvPoly.ext
  intro k
  rw [coeff_mapCoeffs hzero, coeff_monomial, coeff_monomial]
  by_cases hk : k = m
  · rw [ite_eq_left hk, ite_eq_left hk]
  · rw [ite_eq_right hk, ite_eq_right hk]
    exact hzero

/-- Evaluating a monomial gives its coefficient times its value. -/
private theorem evalAt_monomial {S : Type u}
    [Lean.Grind.CommRing S] [DecidableEq S] [BEq S] [LawfulBEq S] :
    (n : Nat) → {cmp : Mono n → Mono n → Ordering} → [Std.TransCmp cmp] →
    [Std.LawfulEqCmp cmp] → (x : Fin n → S) → (m : Mono n) → (c : S) →
    evalAt n cmp x (monomial m c) = c * Mono.prod x m
  | 0, cmp, _, _, x, m, c => by
      have hm : m = Mono.zero := by
        apply Vector.ext
        intro j hj
        omega
      subst hm
      rw [Mono.prod_zero, Lean.Grind.Semiring.mul_one]
      unfold evalAt
      rw [coeff_monomial, ite_eq_left rfl]
  | n + 1, cmp, _, _, x, m, c => by
      unfold evalAt
      rw [toUnivariate_monomial, denseMapCoeffs_monomial _ (evalAt_zero _),
        DensePoly.eval_monomial_semiring, evalAt_monomial n, prod_succ x m]
      rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm (x 0 ^ _)]


/-- The modular evaluation image is additive. -/
private theorem imageAt_add {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    (P : ZMod64.Prime)
    (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (a : Fin n → @ZMod64 P.m P.bounds)
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (f h : MvPoly (n + 1) R cmp) :
    imageAt P φ a i cmp' (f + h) =
      imageAt P φ a i cmp' f + imageAt P φ a i cmp' h := by
  letI : ZMod64.Bounds P.m := P.bounds
  letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
  unfold imageAt
  rw [toUnivariate_add]
  apply denseMapCoeffs_add
  · rw [mapCoeffs_zero φ.map_zero, evalAt_zero]
  · intro x y
    rw [mapCoeffs_add φ.map_zero φ.map_add, evalAt_add]

/-- The image of a monomial is one coefficient at its exponent of `x_i`. -/
private theorem imageAt_monomial {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    (P : ZMod64.Prime)
    (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (a : Fin n → @ZMod64 P.m P.bounds)
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (m : Mono (n + 1)) (c : R) :
    letI : ZMod64.Bounds P.m := P.bounds
    imageAt P φ a i cmp' (monomial m c : MvPoly (n + 1) R cmp) =
      DensePoly.monomial m[i] (φ.toField c * Mono.prod (insertPoint a i) m) := by
  letI : ZMod64.Bounds P.m := P.bounds
  letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
  unfold imageAt
  rw [toUnivariate_monomial, denseMapCoeffs_monomial _ (by
      rw [mapCoeffs_zero φ.map_zero, evalAt_zero]; rfl)]
  erw [mapCoeffs_monomial φ.map_zero, evalAt_monomial, prod_insertPoint]

/-- A polynomial is the sum of its terms. -/
private theorem sum_terms {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.Semiring R] [DecidableEq R] [BEq R] [LawfulBEq R]
    (p : MvPoly n R cmp) :
    p = p.termsList.foldl (fun acc t => acc + monomial t.1 t.2) 0 := by
  have hof : (ofTerms p.termsList : MvPoly n R cmp) = p := by
    apply MvPoly.ext
    intro m
    rw [coeff_ofTerms, coeff_terms]
  have hfold : ∀ (ts : List (Mono n × R)) (acc : MvPoly n R cmp),
      ts.foldl (fun p t => addMonomial p t.1 t.2) acc =
        ts.foldl (fun acc t => acc + monomial t.1 t.2) acc := by
    intro ts
    induction ts with
    | nil => intro acc; rfl
    | cons t ts ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [addMonomial_eq, ih]
  calc
    p = ofTerms p.termsList := hof.symm
    _ = _ := hfold _ _

/-- One step of `imageTerms`: add `v` to the coefficient at `e`, leaving the
array unchanged when `e` is out of range. -/
def addCoeffAt {S : Type u} [Zero S] [Add S] (coeffs : Array S) (e : Nat) (v : S) :
    Array S :=
  if e < coeffs.size then coeffs.set! e (coeffs.getD e 0 + v) else coeffs

/-- The univariate image of a term list: each term `c·xᵐ` adds
`φ(c)·∏_{j≠i} a_jᵐʲ` to the coefficient of `x_i^{m_i}` in an array of length
`size`. The point is materialized once. -/
def termImage {n : Nat} {R : Type u} [Lean.Grind.CommRing R]
    (P : ZMod64.Prime) (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (a : Fin n → @ZMod64 P.m P.bounds) (i : Fin (n + 1)) (size : Nat)
    (terms : List (Mono (n + 1) × R)) : @FpPoly P.m P.bounds :=
  letI : ZMod64.Bounds P.m := P.bounds
  let x := (Vector.ofFn (insertPoint a i)).get
  DensePoly.ofCoeffs <| terms.foldl
    (fun coeffs t => addCoeffAt coeffs t.1[i] (φ.toField t.2 * Mono.prod x t.1))
    (Array.replicate size 0)

/-- `imageAt` computed term by term, by `termImage`. It keeps the signature of
`imageAt`, which `@[csimp]` requires. -/
@[nolint unusedArguments]
def imageTerms {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R]
    (P : ZMod64.Prime)
    (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (a : Fin n → @ZMod64 P.m P.bounds)
    (i : Fin (n + 1)) (_cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder _cmp'] (f : MvPoly (n + 1) R cmp) :
    @FpPoly P.m P.bounds :=
  termImage P φ a i (toUnivariateSize i f.termsList) f.termsList


/-- The image is the sum of the images of the terms. -/
private theorem imageAt_eq_sum {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    (P : ZMod64.Prime)
    (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (a : Fin n → @ZMod64 P.m P.bounds)
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (f : MvPoly (n + 1) R cmp) :
    letI : ZMod64.Bounds P.m := P.bounds
    imageAt P φ a i cmp' f = f.termsList.foldl (fun acc t =>
      acc + DensePoly.monomial t.1[i] (φ.toField t.2 * Mono.prod (insertPoint a i) t.1)) 0 := by
  letI : ZMod64.Bounds P.m := P.bounds
  letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
  have hfold : ∀ (ts : List (Mono (n + 1) × R)) (acc : MvPoly (n + 1) R cmp),
      imageAt P φ a i cmp' (ts.foldl (fun acc t => acc + monomial t.1 t.2) acc) =
        ts.foldl (fun acc t => acc + DensePoly.monomial t.1[i]
          (φ.toField t.2 * Mono.prod (insertPoint a i) t.1)) (imageAt P φ a i cmp' acc) := by
    intro ts
    induction ts with
    | nil => intro acc; rfl
    | cons t ts ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih, imageAt_add, imageAt_monomial]
  have h := hfold f.termsList 0
  rw [← sum_terms f, imageAt_zero] at h
  exact h

/-- For an in-range exponent `e`, `addCoeffAt coeffs e v` adds `v` to the coefficient at `e`
and leaves every other coefficient unchanged. -/
private theorem getD_addCoeffAt {S : Type u} [Zero S] [Add S]
    (coeffs : Array S) (e k : Nat) (v : S) (he : e < coeffs.size) :
    (addCoeffAt coeffs e v).getD k 0 =
      if k = e then coeffs.getD k 0 + v else coeffs.getD k 0 := by
  unfold addCoeffAt
  rw [if_pos he]
  by_cases hk : k = e
  · subst k
    simp [Array.getD, he]
  · by_cases hk' : k < coeffs.size
    · unfold Array.getD
      simp [Array.set!_eq_setIfInBounds, he, hk', hk, Ne.symm hk]
    · unfold Array.getD
      simp [Array.set!_eq_setIfInBounds, hk', hk]

/-- The term-wise image equals the recursive one. -/
theorem imageAt_eq_imageTerms_apply {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R]
    (P : ZMod64.Prime)
    (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (a : Fin n → @ZMod64 P.m P.bounds)
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (f : MvPoly (n + 1) R cmp) :
    imageAt P φ a i cmp' f = imageTerms P φ a i cmp' f := by
  letI : BEq R := @_root_.instBEqOfDecidableEq R _
  haveI : LawfulBEq R := inferInstance
  letI : ZMod64.Bounds P.m := P.bounds
  letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
  let x := insertPoint a i
  let val : Mono (n + 1) × R → ZMod64 P.m := fun t => φ.toField t.2 * Mono.prod x t.1
  have hx : (Vector.ofFn (insertPoint a i)).get = x := by
    funext j
    simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
    rfl
  have key : ∀ (ts : List (Mono (n + 1) × R)) (coeffs : Array (ZMod64 P.m))
      (D : @FpPoly P.m P.bounds),
      (∀ t ∈ ts, t.1[i] < coeffs.size) → (∀ k, coeffs.getD k 0 = D.coeff k) →
      ∀ k, (ts.foldl (fun coeffs t => addCoeffAt coeffs t.1[i] (val t)) coeffs).getD k 0 =
        (ts.foldl (fun acc t => acc + DensePoly.monomial t.1[i] (val t)) D).coeff k := by
    intro ts
    induction ts with
    | nil => intro coeffs D _ h k; exact h k
    | cons t ts ih =>
        intro coeffs D hb h k
        simp only [List.foldl_cons]
        apply ih
        · intro u hu
          have := hb u (List.mem_cons_of_mem t hu)
          unfold addCoeffAt
          split
          · rw [Array.size_set!]
            exact this
          · exact this
        · intro k
          erw [getD_addCoeffAt _ _ _ _ (hb t (List.mem_cons_self ..)), h k]
          rw [DensePoly.coeff_add_semiring, DensePoly.coeff_monomial]
          by_cases hk : k = t.1[i]
          · rw [ite_eq_left hk, ite_eq_left hk]
          · rw [ite_eq_right hk, ite_eq_right hk]
            exact (Lean.Grind.Semiring.add_zero _).symm
  rw [imageAt_eq_sum]
  unfold imageTerms termImage
  dsimp only
  rw [hx]
  apply DensePoly.ext_coeff
  intro k
  rw [DensePoly.coeff_ofCoeffs]
  refine (key f.termsList _ 0 ?_ ?_ k).symm
  · intro t ht
    have := List.le_foldl_max_of_mem f.termsList
      (fun term => Mono.degreeOf i term.1 + 1) (init := 0) ht
    simp only [Array.size_replicate, toUnivariateSize]
    simp only [Mono.degreeOf] at this ⊢
    omega
  · intro k
    simp [Array.getD]
    rfl

/-- Compiled code computes `imageAt` term by term. -/
@[csimp] theorem imageAt_eq_imageTerms : @imageAt = @imageTerms := by
  funext n R cmp _ _ _ _ P φ a i cmp' _ f
  exact imageAt_eq_imageTerms_apply P φ a i cmp' f

/-- Weighted sum of selected coefficients, `Σ c * coeff m f` over the
`(m, c)` entries. A monomial may be absent from `f`; replay reads its actual
coefficient. -/
def coeffSum {n : Nat} {S : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing S]
    (w : List (Mono n × S)) (f : MvPoly n S cmp) : S :=
  w.foldr (fun t acc => t.2 * coeff t.1 f + acc) 0

/-- Replay one probe of variable `i`. Without a point, one input must be
nonzero and constant in `x_i`; a scan of its terms gates the recursive view, so
a large exponent of `x_i` in either input never allocates a dense view. With a
point `a`, both images at `a` must keep the size of their view in `x_i`, read
off the terms, and the images must have a constant nonzero gcd. -/
@[reducible] def Cert.probeCheck {n : Nat} {S : Type u}
    [Lean.Grind.CommRing S] [DecidableEq S]
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (P : ZMod64.Prime) (φ : @CoeffHom S P.m _ _ _ _ P.bounds)
    (f h : MvPoly (n + 1) S cmp) (i : Fin (n + 1)) :
    Option (Fin n → @ZMod64 P.m P.bounds) → Bool
  | none =>
      (toUnivariateSize i f.termsList == 1 && decide ((toUnivariate i cmp' f).size = 1)) ||
        (toUnivariateSize i h.termsList == 1 && decide ((toUnivariate i cmp' h).size = 1))
  | some a =>
      letI : ZMod64.Bounds P.m := P.bounds
      letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
      let fImage := imageAt P φ a i cmp' f
      let hImage := imageAt P φ a i cmp' h
      (fImage.size == toUnivariateSize i f.termsList) &&
        (hImage.size == toUnivariateSize i h.termsList) &&
        ((DensePoly.gcd fImage hImage).size == 1)

/-- Replay one probe per listed variable, requiring the two lists to end
together. -/
@[reducible] def Cert.probesCheck {n : Nat} {S : Type u}
    [Lean.Grind.CommRing S] [DecidableEq S] [BEq S] [LawfulBEq S]
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (P : ZMod64.Prime) (φ : @CoeffHom S P.m _ _ _ _ P.bounds)
    (f h : MvPoly (n + 1) S cmp) :
    List (Fin (n + 1)) → List (Option (Fin n → @ZMod64 P.m P.bounds)) → Bool
  | [], [] => true
  | i :: is, probe :: probes =>
      Cert.probeCheck cmp' P φ f h i probe &&
        Cert.probesCheck cmp' P φ f h is probes
  | _, _ => false

/-- Reduction and evaluation can only lower the length of the univariate view, so the image degree
is at most the original degree in variable `i`. -/
theorem imageAt_size_le {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R]
    (P : ZMod64.Prime)
    (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (a : Fin n → @ZMod64 P.m P.bounds)
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (f : MvPoly (n + 1) R cmp) :
    (imageAt P φ a i cmp' f).size ≤ (toUnivariate i cmp' f).size := by
  letI : ZMod64.Bounds P.m := P.bounds
  letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
  unfold imageAt denseMapCoeffs
  exact Nat.le_trans (DensePoly.size_ofCoeffs_le _) (by simp)

/-- Coefficientwise cast from the integer model used by `ratLift`. -/
def intModelToRat {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (p : MvPoly n Int cmp) : MvPoly n Rat cmp :=
  mapCoeffs (fun z : Int => (z : Rat)) p

/-- The canonical identification of the proof-only integer fraction field
with Lean's rational numbers. -/
private instance : Hex.Fraction.NonzeroOne Int := ⟨by decide⟩

/-- The canonical map from the fraction field of `Int` to `Rat`, sending `num / den` to
`Rat.divInt num den`. -/
private def fractionIntToRat : Hex.Fraction Int → Rat :=
  Quotient.lift (fun r : Hex.Fraction.Rep Int => Rat.divInt r.num r.den) (by
    intro a b hab
    exact (Rat.divInt_eq_divInt_iff a.den_ne b.den_ne).mpr hab)

/-- The canonical map from the fraction field of `Int` to `Rat` is injective. -/
private theorem fractionIntToRat_injective :
    Function.Injective fractionIntToRat := by
  intro x y h
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      apply Quotient.sound
      exact (Rat.divInt_eq_divInt_iff a.den_ne b.den_ne).mp h

/-- `fractionIntToRat` sends the class of a representative `num / den` to `Rat.divInt num den`. -/
private theorem fractionIntToRat_ofRep (r : Hex.Fraction.Rep Int) :
    fractionIntToRat (Hex.Fraction.ofRep r) = Rat.divInt r.num r.den := by
  rfl

/-- `fractionIntToRat` sends `0` to `0`. -/
private theorem fractionIntToRat_zero : fractionIntToRat 0 = 0 := by
  change Rat.divInt 0 1 = 0
  exact Rat.zero_divInt 1

/-- `fractionIntToRat` sends `1` to `1`. -/
private theorem fractionIntToRat_one : fractionIntToRat 1 = 1 := by
  change Rat.divInt 1 1 = 1
  exact Rat.divInt_self' (by decide)

/-- `fractionIntToRat` sends the embedded integer `z` to `(z : Rat)`. -/
private theorem fractionIntToRat_ofCoeff (z : Int) :
    fractionIntToRat (Hex.Fraction.ofCoeff z) = (z : Rat) := by
  change Rat.divInt z 1 = (z : Rat)
  calc
    Rat.divInt z 1 = mkRat z 1 := Rat.divInt_ofNat z 1
    _ = (z : Rat) := by simpa using Rat.mkRat_self (z : Rat)

/-- `fractionIntToRat` is additive. -/
private theorem fractionIntToRat_add (x y : Hex.Fraction Int) :
    fractionIntToRat (x + y) = fractionIntToRat x + fractionIntToRat y := by
  induction x, y using Quotient.inductionOn₂ with
  | _ a b =>
    change fractionIntToRat
        (Hex.Fraction.ofRep a + Hex.Fraction.ofRep b) =
      fractionIntToRat (Hex.Fraction.ofRep a) +
        fractionIntToRat (Hex.Fraction.ofRep b)
    rw [show Hex.Fraction.ofRep a + Hex.Fraction.ofRep b =
      Hex.Fraction.ofRep (Hex.Fraction.Rep.add a b) from rfl]
    rw [fractionIntToRat_ofRep, fractionIntToRat_ofRep,
      fractionIntToRat_ofRep]
    simp only [Hex.Fraction.Rep.add]
    change Rat.divInt (a.num * b.den + b.num * a.den) (a.den * b.den) =
      Rat.divInt a.num a.den + Rat.divInt b.num b.den
    exact (Rat.divInt_add_divInt a.num b.num a.den_ne b.den_ne).symm

/-- `fractionIntToRat` is multiplicative. -/
private theorem fractionIntToRat_mul (x y : Hex.Fraction Int) :
    fractionIntToRat (x * y) = fractionIntToRat x * fractionIntToRat y := by
  induction x, y using Quotient.inductionOn₂ with
  | _ a b =>
    change fractionIntToRat
        (Hex.Fraction.ofRep a * Hex.Fraction.ofRep b) =
      fractionIntToRat (Hex.Fraction.ofRep a) *
        fractionIntToRat (Hex.Fraction.ofRep b)
    rw [Hex.Fraction.mul_ofRep, fractionIntToRat_ofRep,
      fractionIntToRat_ofRep, fractionIntToRat_ofRep]
    simp only [Hex.Fraction.Rep.mul]
    change Rat.divInt (a.num * b.num) (a.den * b.den) =
      Rat.divInt a.num a.den * Rat.divInt b.num b.den
    exact (Rat.divInt_mul_divInt a.num b.num).symm

/-- The inverse of `fractionIntToRat`: a rational number as the fraction of its reduced
numerator and denominator. -/
private def ratToFraction (q : Rat) : Hex.Fraction Int :=
  Hex.Fraction.ofRep
    ⟨q.num, (q.den : Int), by simpa using q.den_nz⟩

/-- `ratToFraction` is a right inverse of `fractionIntToRat`. -/
private theorem fractionIntToRat_ratToFraction (q : Rat) :
    fractionIntToRat (ratToFraction q) = q := by
  change Rat.divInt q.num (q.den : Int) = q
  exact Rat.num_divInt_den q

/-- `ratToFraction` sends `0` to `0`. -/
private theorem ratToFraction_zero : ratToFraction 0 = 0 := by
  apply fractionIntToRat_injective
  rw [fractionIntToRat_ratToFraction, fractionIntToRat_zero]

/-- `ratToFraction` is additive. -/
private theorem ratToFraction_add (x y : Rat) :
    ratToFraction (x + y) = ratToFraction x + ratToFraction y := by
  apply fractionIntToRat_injective
  rw [fractionIntToRat_ratToFraction, fractionIntToRat_add,
    fractionIntToRat_ratToFraction, fractionIntToRat_ratToFraction]

/-- `ratToFraction` is multiplicative. -/
private theorem ratToFraction_mul (x y : Rat) :
    ratToFraction (x * y) = ratToFraction x * ratToFraction y := by
  apply fractionIntToRat_injective
  rw [fractionIntToRat_ratToFraction, fractionIntToRat_mul,
    fractionIntToRat_ratToFraction, fractionIntToRat_ratToFraction]

/-- `ratToFraction` sends `(z : Rat)` to the embedded integer `z`. -/
private theorem ratToFraction_intCast (z : Int) :
    ratToFraction (z : Rat) = Hex.Fraction.ofCoeff z := by
  apply fractionIntToRat_injective
  rw [fractionIntToRat_ratToFraction, fractionIntToRat_ofCoeff]

/-- Coefficientwise image of a polynomial over the fraction field of `Int` in `Rat`. -/
private def fractionPolyToRat {n : Nat}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (p : MvPoly n (Hex.Fraction Int) cmp) : MvPoly n Rat cmp :=
  mapCoeffs fractionIntToRat p

/-- Coefficientwise image of a rational polynomial in the fraction field of `Int`. -/
private def ratPolyToFraction {n : Nat}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (p : MvPoly n Rat cmp) : MvPoly n (Hex.Fraction Int) cmp :=
  mapCoeffs ratToFraction p

/-- `fractionPolyToRat` sends `1` to `1`. -/
private theorem fractionPolyToRat_one {n : Nat}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] :
    fractionPolyToRat (1 : MvPoly n (Hex.Fraction Int) cmp) = 1 :=
  mapCoeffs_one fractionIntToRat_zero fractionIntToRat_one

/-- `fractionPolyToRat` is multiplicative. -/
private theorem fractionPolyToRat_mul {n : Nat}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (p q : MvPoly n (Hex.Fraction Int) cmp) :
    fractionPolyToRat (p * q) =
      fractionPolyToRat p * fractionPolyToRat q :=
  mapCoeffs_mul fractionIntToRat_zero fractionIntToRat_add
    fractionIntToRat_mul p q

/-- `ratPolyToFraction` is multiplicative. -/
private theorem ratPolyToFraction_mul {n : Nat}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (p q : MvPoly n Rat cmp) :
    ratPolyToFraction (p * q) =
      ratPolyToFraction p * ratPolyToFraction q :=
  mapCoeffs_mul ratToFraction_zero ratToFraction_add
    ratToFraction_mul p q

/-- `ratPolyToFraction` is a right inverse of `fractionPolyToRat`: mapping a rational
polynomial into the fraction field of `Int` and back returns it. -/
private theorem fractionPolyToRat_ratPolyToFraction {n : Nat}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (p : MvPoly n Rat cmp) :
    fractionPolyToRat (ratPolyToFraction p) = p := by
  apply ext
  intro m
  rw [fractionPolyToRat, ratPolyToFraction,
    coeff_mapCoeffs fractionIntToRat_zero,
    coeff_mapCoeffs ratToFraction_zero,
    fractionIntToRat_ratToFraction]

/-- Casting an integer polynomial to `Rat` and then into the fraction field of `Int` agrees with
the direct embedding `fractionMap`. -/
private theorem ratPolyToFraction_intModelToRat {n : Nat}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (p : MvPoly n Int cmp) :
    ratPolyToFraction (intModelToRat p) = fractionMap p := by
  apply ext
  intro m
  rw [ratPolyToFraction, intModelToRat, fractionMap,
    coeff_mapCoeffs ratToFraction_zero,
    coeff_mapCoeffs (show ((0 : Int) : Rat) = 0 from rfl),
    coeff_mapCoeffs Hex.Fraction.ofCoeff_zero,
    ratToFraction_intCast]

/-- The three replay operations at one arity.  Packaging them by arity avoids
Lean's well-founded mutual-recursion compiler: recursive certificate calls
always move to the already-built lower-arity package, while content folds are
ordinary structural recursion on their two lists. -/
structure Cert.CheckOpsAt (R : Type u) [Lean.Grind.CommRing R]
    (E : Cert.Leaves.{v}) (n : Nat) : Type (max (u + 1) (v + 1)) where
  /-- Replays a coprimality certificate for two polynomials at this arity. -/
  coprime : (cmp : Mono n → Mono n → Ordering) → [IsMonomialOrder cmp] →
    MvPoly n R cmp → MvPoly n R cmp → Cert.Coprime R E n cmp → Bool
  /-- Replays a gcd certificate for two polynomials at this arity. -/
  gcd : (cmp : Mono n → Mono n → Ordering) → [IsMonomialOrder cmp] →
    MvPoly n R cmp → MvPoly n R cmp → Cert.Gcd R E n cmp → Bool
  /-- Replays a content certificate for a list of polynomials at this arity. -/
  content : (cmp : Mono n → Mono n → Ordering) → [IsMonomialOrder cmp] →
    List (MvPoly n R cmp) → Cert.Content R E n cmp → Bool

/-- Replays a gcd certificate: the claimed gcd times each cofactor must reproduce the inputs, the
gcd must be normalized, and the cofactors must pass the supplied coprimality checker. -/
@[reducible] def checkGcdUsing {n : Nat} {R : Type u} {E : Cert.Leaves.{v}}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [GcdOps R] [IsMonomialOrder cmp]
    (coprime : MvPoly n R cmp → MvPoly n R cmp →
      Cert.Coprime R E n cmp → Bool)
    (f h : MvPoly n R cmp) (cert : Cert.Gcd R E n cmp) : Bool :=
  (cert.gcd * cert.cofL == f) &&
    (cert.gcd * cert.cofR == h) &&
    (polyNormalize cert.gcd == cert.gcd) &&
    coprime cert.cofL cert.cofR cert.coprime

/-- Content replay with an explicit running gcd `acc`: each step must certify
the gcd of `acc` and the next coefficient, and the final accumulator must equal
`value`. The public checker fixes the accumulator to zero; keeping the general
recursion named lets producer proofs state the natural induction invariant. -/
@[reducible] def checkContentSteps {n : Nat} {R : Type u} {E : Cert.Leaves.{v}}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [IsMonomialOrder cmp]
    (gcd : MvPoly n R cmp → MvPoly n R cmp → Cert.Gcd R E n cmp → Bool)
    (value acc : MvPoly n R cmp) :
    List (MvPoly n R cmp) → List (Cert.Gcd R E n cmp) → Bool
  | [], [] => acc == value
  | q :: qs, step :: steps =>
      gcd acc q step && checkContentSteps gcd value step.gcd qs steps
  | _, _ => false

/-- Replays a content certificate for `coeffs`, starting the running gcd at zero. -/
@[reducible] def checkContentUsing {n : Nat} {R : Type u} {E : Cert.Leaves.{v}}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [IsMonomialOrder cmp]
    (gcd : MvPoly n R cmp → MvPoly n R cmp → Cert.Gcd R E n cmp → Bool)
    (coeffs : List (MvPoly n R cmp)) (cert : Cert.Content R E n cmp) : Bool :=
  checkContentSteps gcd cert.value 0 coeffs cert.steps

/-- Coprimality replay at arity zero: a unit input, a scalar or polynomial Bézout identity, or a
leaf certificate. -/
@[reducible] def Cert.baseCheck {S : Type u} {E : Cert.Leaves.{v}}
    [Lean.Grind.CommRing S] [DecidableEq S] [BEq S] [LawfulBEq S]
    [GcdOps S]
    {cmp : Mono 0 → Mono 0 → Ordering}
    [IsMonomialOrder cmp]
    (checkLeaf : MvPoly 0 S cmp → MvPoly 0 S cmp → E 0 cmp → Bool)
    (f h : MvPoly 0 S cmp) (cert : Cert.Coprime S E 0 cmp) : Bool :=
  match cert with
  | .unit => polyIsUnit f || polyIsUnit h
  | .base u v => u * coeff Mono.zero f + v * coeff Mono.zero h == 1
  | .bezout u v => u * f + v * h == 1
  | .leaf data => checkLeaf f h data

/-- Coprimality replay at arity `n + 1`. Besides units, Bézout identities and leaves, a `split`
certificate checks a Bézout identity between degree-preserving modular evaluation images and
recursively checks that the contents in variable `i` are coprime; a `splitBezout` certificate checks
a Bézout identity up to a nonzero constant in variable `i`, with the same content recursion. -/
@[reducible] def Cert.succCheck {n : Nat} {S : Type u} {E : Cert.Leaves.{v}}
    [Lean.Grind.CommRing S] [DecidableEq S] [BEq S] [LawfulBEq S]
    [GcdOps S]
    (lower : Cert.CheckOpsAt S E n)
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp]
    (checkLeaf : MvPoly (n + 1) S cmp → MvPoly (n + 1) S cmp → E (n + 1) cmp → Bool)
    (f h : MvPoly (n + 1) S cmp)
    (cert : Cert.Coprime S E (n + 1) cmp) : Bool := by
  cases cert with
  | unit => exact polyIsUnit f || polyIsUnit h
  | bezout u v => exact u * f + v * h == 1
  | leaf data => exact checkLeaf f h data
  | split i cmp' P φ a α β left right rest =>
      letI : ZMod64.Bounds P.m := P.bounds
      letI : ZMod64.PrimeModulus P.m :=
        ZMod64.primeModulusOfPrime P.prime
      let fImage := imageAt P φ a i cmp' f
      let hImage := imageAt P φ a i cmp' h
      let fView := toUnivariate i cmp' f
      let hView := toUnivariate i cmp' h
      exact decide (fImage.degree? = fView.degree?) &&
        decide (hImage.degree? = hView.degree?) &&
        (α * fImage + β * hImage == 1) &&
        lower.content cmp' fView.toArray.toList left &&
        lower.content cmp' hView.toArray.toList right &&
        lower.coprime cmp' left.value right.value rest
  | splitBezout i cmp' u v r left right rest =>
      let fView := toUnivariate i cmp' f
      let hView := toUnivariate i cmp' h
      exact decide (r ≠ 0) &&
        (u * f + v * h == constIn i cmp' r) &&
        lower.content cmp' fView.toArray.toList left &&
        lower.content cmp' hView.toArray.toList right &&
        lower.coprime cmp' left.value right.value rest
  | probes cmp' P φ ps u v =>
      exact Cert.probesCheck cmp' P φ f h (List.finRange (n + 1)) ps &&
        (coeffSum u f + coeffSum v h == 1)

/-- Generic replay parameterized by a leaf checker. Soundness requires a
separate contract for that callback; the public checkers fix it to `checkRatLeaf`. -/
@[reducible] def Cert.checkOps {S : Type u} {E : Cert.Leaves.{v}}
    [Lean.Grind.CommRing S] [DecidableEq S] [BEq S] [LawfulBEq S]
    [Dvd S] [GcdOps S]
    (checkLeaf : (n : Nat) → (cmp : Mono n → Mono n → Ordering) →
      [IsMonomialOrder cmp] → MvPoly n S cmp → MvPoly n S cmp → E n cmp → Bool) :
    (n : Nat) → Cert.CheckOpsAt S E n
  | 0 =>
      { coprime := fun cmp _ => Cert.baseCheck (cmp := cmp) (checkLeaf 0 cmp)
        gcd := fun cmp _ => checkGcdUsing (Cert.baseCheck (cmp := cmp) (checkLeaf 0 cmp))
        content := fun cmp _ => checkContentUsing
          (checkGcdUsing (Cert.baseCheck (cmp := cmp) (checkLeaf 0 cmp))) }
  | n + 1 =>
      let lower := Cert.checkOps checkLeaf n
      { coprime := fun cmp _ => Cert.succCheck lower (cmp := cmp) (checkLeaf (n + 1) cmp)
        gcd := fun cmp _ => checkGcdUsing (Cert.succCheck lower (cmp := cmp) (checkLeaf (n + 1) cmp))
        content := fun cmp _ => checkContentUsing
          (checkGcdUsing (Cert.succCheck lower (cmp := cmp) (checkLeaf (n + 1) cmp))) }

/-- Replay rational scaling and primitive integer-model coprimality. -/
@[reducible] def checkRatLift {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp]
    (f h : MvPoly n Rat cmp) (lift : RatLiftCert n cmp) : Bool :=
  decide (lift.scaleL ≠ 0) && decide (lift.scaleR ≠ 0) &&
    (f == C lift.scaleL * intModelToRat lift.left) &&
    (h == C lift.scaleR * intModelToRat lift.right) &&
    decide (scalarContent lift.left = 1) &&
    decide (scalarContent lift.right = 1) &&
    (Cert.checkOps (S := Int) (E := Cert.NoLeaves)
      (fun _ _ _ _ _ impossible => nomatch impossible) n).coprime
        cmp lift.left lift.right lift.cert

/-- Replay a rational leaf entirely with canonical `Int` and `Rat` operations. -/
@[reducible] def checkRatLeaf {n : Nat} {R : Type u} [Lean.Grind.CommRing R]
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    (f h : MvPoly n R cmp) (leaf : RatLeaf R n cmp) : Bool :=
  checkRatLift (mapCoeffs leaf.model.toRat f) (mapCoeffs leaf.model.toRat h) leaf.data

/-- Replay package for certificates with canonical rational leaves. -/
abbrev CheckOpsAt (R : Type u) [Lean.Grind.CommRing R] (n : Nat) :=
  Cert.CheckOpsAt R (RatLeaf R) n

/-- Coprimality replay at arity zero with canonical rational leaves. -/
@[reducible] def baseCheckCoprime {R : Type u}
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [GcdOps R]
    {cmp : Mono 0 → Mono 0 → Ordering} [IsMonomialOrder cmp]
    (f h : MvPoly 0 R cmp) (cert : CoprimeCert 0 R cmp) : Bool :=
  Cert.baseCheck checkRatLeaf f h cert

/-- Coprimality replay at arity `n + 1` with canonical rational leaves. -/
@[reducible] def succCheckCoprime {n : Nat} {R : Type u}
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [GcdOps R] (lower : CheckOpsAt R n)
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering} [IsMonomialOrder cmp]
    (f h : MvPoly (n + 1) R cmp) (cert : CoprimeCert (n + 1) R cmp) : Bool :=
  Cert.succCheck lower checkRatLeaf f h cert

/-- The public replay operations at every arity, built by recursion on arity with canonical rational
leaves. -/
@[reducible] def checkOps {R : Type u}
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] : (n : Nat) → CheckOpsAt R n
  | 0 =>
      { coprime := fun cmp _ => baseCheckCoprime (cmp := cmp)
        gcd := fun cmp _ => checkGcdUsing (baseCheckCoprime (cmp := cmp))
        content := fun cmp _ => checkContentUsing
          (checkGcdUsing (baseCheckCoprime (cmp := cmp))) }
  | n + 1 =>
      let lower := checkOps n
      { coprime := fun cmp _ => succCheckCoprime lower (cmp := cmp)
        gcd := fun cmp _ => checkGcdUsing (succCheckCoprime lower (cmp := cmp))
        content := fun cmp _ => checkContentUsing
          (checkGcdUsing (succCheckCoprime lower (cmp := cmp))) }

/-- The public replay package is the generic core at rational leaves. -/
theorem checkOps_eq {R : Type u}
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] (n : Nat) :
    checkOps (R := R) n = Cert.checkOps (fun _ _ => checkRatLeaf) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [checkOps, Cert.checkOps, ih]

/-- The leaf checker for certificates with no optional leaves; it is never called, since
`Cert.NoLeaves` is empty. -/
@[reducible] private def checkNoLeaf (n : Nat)
    (cmp : Mono n → Mono n → Ordering) [IsMonomialOrder cmp]
    (_ _ : MvPoly n Int cmp) (data : Cert.NoLeaves n cmp) : Bool :=
  nomatch data

/-- Replay recursive coprimality evidence. -/
@[reducible] def checkCoprime {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [IsMonomialOrder cmp]
    (f h : MvPoly n R cmp) (cert : CoprimeCert n R cmp) : Bool :=
  (checkOps (R := R) n).coprime cmp f h cert

/-- Replay a gcd candidate and its coprimality evidence. -/
@[reducible] def checkGcd {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [IsMonomialOrder cmp]
    (f h : MvPoly n R cmp) (cert : GcdCert n R cmp) : Bool :=
  (checkOps (R := R) n).gcd cmp f h cert

/-- Replay a coefficient gcd fold, starting from zero and requiring exactly
one checked gcd step per coefficient. -/
@[reducible] def checkContent {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [IsMonomialOrder cmp]
    (coeffs : List (MvPoly n R cmp)) (cert : ContentCert n R cmp) : Bool :=
  (checkOps (R := R) n).content cmp coeffs cert

/-- Computation rule for the recursive Bezout constructor. Keeping this rule
named avoids exposing the dependent eliminator generated by `Cert.Coprime`. -/
theorem checkCoprime_splitBezout {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    {cmp' : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [IsMonomialOrder cmp] [IsMonomialOrder cmp']
    (i : Fin (n + 1)) (f h u v : MvPoly (n + 1) R cmp)
    (r : MvPoly n R cmp')
    (left right : ContentCert n R cmp') (rest : CoprimeCert n R cmp') :
    checkCoprime f h (.splitBezout i cmp' u v r left right rest) =
      (decide (r ≠ 0) &&
        (u * f + v * h == constIn i cmp' r) &&
        checkContent (toUnivariate i cmp' f).toArray.toList left &&
        checkContent (toUnivariate i cmp' h).toArray.toList right &&
        checkCoprime left.value right.value rest) := by
  cases n <;> rfl

/-- Computation rule for the unit constructor. -/
theorem checkCoprime_unit {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [IsMonomialOrder cmp]
    (f h : MvPoly n R cmp) :
    checkCoprime f h .unit = (polyIsUnit f || polyIsUnit h) := by
  cases n <;> rfl

/-- Computation rule for a complete gcd certificate. -/
theorem checkGcd_mk {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [IsMonomialOrder cmp]
    (f h g cofL cofR : MvPoly n R cmp) (cert : CoprimeCert n R cmp) :
    checkGcd f h (.mk g cofL cofR cert) =
      ((g * cofL == f) && (g * cofR == h) &&
        (polyNormalize g == g) && checkCoprime cofL cofR cert) := by
  cases n <;> rfl

/-- The semantic property witnessed by a coprimality certificate. -/
def CoprimeCofactors {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    (f h : MvPoly n R cmp) : Prop :=
  ∀ d, d ∣ f → d ∣ h → ∃ u, d * u = 1

/-- If `f` is a unit polynomial, then `f` and `h` are coprime cofactors. -/
private theorem coprime_of_unit_left {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R]
    {f h : MvPoly n R cmp} (hf : polyIsUnit f = true) :
    CoprimeCofactors f h := by
  intro d hdf _
  rcases hdf with ⟨q, hq⟩
  rcases (polyIsUnit_iff f).mp hf with ⟨v, hv⟩
  refine ⟨q * v, ?_⟩
  calc
    d * (q * v) = (q * d) * v := by grind
    _ = f * v := by rw [← hq]
    _ = 1 := hv

/-- If `h` is a unit polynomial, then `f` and `h` are coprime cofactors. -/
private theorem coprime_of_unit_right {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R]
    {f h : MvPoly n R cmp} (hh : polyIsUnit h = true) :
    CoprimeCofactors f h := by
  intro d _ hdh
  rcases hdh with ⟨q, hq⟩
  rcases (polyIsUnit_iff h).mp hh with ⟨v, hv⟩
  refine ⟨q * v, ?_⟩
  calc
    d * (q * v) = (q * d) * v := by grind
    _ = h * v := by rw [← hq]
    _ = 1 := hv

/-- A polynomial Bezout identity `u * f + v * h = 1` makes every common divisor of `f` and `h` a
unit. -/
private theorem coprime_of_bezout {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    {f h u v : MvPoly n R cmp} (hbez : u * f + v * h = 1) :
    CoprimeCofactors f h := by
  intro d hdf hdh
  rcases hdf with ⟨a, ha⟩
  rcases hdh with ⟨b, hb⟩
  refine ⟨u * a + v * b, ?_⟩
  calc
    d * (u * a + v * b) = u * (a * d) + v * (b * d) := by grind
    _ = u * f + v * h := by rw [← ha, ← hb]
    _ = 1 := hbez

/-- A polynomial in zero variables is the constant given by its coefficient at the zero monomial. -/
private theorem zero_arity_eq_C {R : Type u}
    {cmp : Mono 0 → Mono 0 → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    (f : MvPoly 0 R cmp) : f = C (coeff Mono.zero f) := by
  apply eq_C_of_vars_eq_nil
  cases hvars : f.vars with
  | nil => rfl
  | cons i is => exact Fin.elim0 i

/-- In zero variables, a Bézout identity `u f + v h = 1` between the constant coefficients
makes `f` and `h` coprime cofactors. -/
private theorem coprime_of_base {R : Type u}
    {cmp : Mono 0 → Mono 0 → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    {f h : MvPoly 0 R cmp} {u v : R}
    (hbez : u * coeff Mono.zero f + v * coeff Mono.zero h = 1) :
    CoprimeCofactors f h := by
  apply coprime_of_bezout
    (u := C u) (v := C v)
  rw [zero_arity_eq_C f, zero_arity_eq_C h]
  apply ext
  intro m
  have hm : m = Mono.zero := by
    apply Vector.ext
    intro i hi
    exact Fin.elim0 ⟨i, hi⟩
  subst m
  simp only [coeff_add, coeff_one, ite_true, coeff_C_mul, coeff_C]
  exact hbez

/-- Direct semantic payload of a checked gcd certificate. -/
def CheckedGcdResult {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [GcdOps R] [IsMonomialOrder cmp]
    (f h g cofL cofR : MvPoly n R cmp) : Prop :=
  f = g * cofL ∧ h = g * cofR ∧ polyNormalize g = g ∧
    CoprimeCofactors cofL cofR

/-- A checked result plus greatest-common-divisor maximality. -/
def IsGcdCertResult {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [GcdOps R] [IsMonomialOrder cmp]
    (f h g cofL cofR : MvPoly n R cmp) : Prop :=
  CheckedGcdResult f h g cofL cofR ∧
    ∀ d, d ∣ f → d ∣ h → d ∣ g

/-- Soundness package matching the mutually recursive certificate replay
operations at one arity. -/
structure Cert.SoundOpsAt (R : Type u) [Lean.Grind.CommRing R]
    [DecidableEq R] [BEq R] [LawfulBEq R] [Dvd R] [GcdOps R]
    (E : Cert.Leaves.{v}) (n : Nat) (ops : Cert.CheckOpsAt R E n) :
    Prop where
  /-- An accepted coprimality certificate proves that the inputs have only unit common divisors. -/
  coprime : (cmp : Mono n → Mono n → Ordering) → [IsMonomialOrder cmp] →
    ∀ {f h : MvPoly n R cmp} {cert : Cert.Coprime R E n cmp},
      ops.coprime cmp f h cert = true → CoprimeCofactors f h
  /-- An accepted gcd certificate proves that the claimed gcd is a normalized greatest common
  divisor with the stated cofactors. -/
  gcd : (cmp : Mono n → Mono n → Ordering) → [IsMonomialOrder cmp] →
    ∀ {f h : MvPoly n R cmp} {cert : Cert.Gcd R E n cmp},
      ops.gcd cmp f h cert = true →
        IsGcdCertResult f h cert.gcd cert.cofL cert.cofR
  /-- An accepted content certificate proves that its value is a greatest common divisor of all the
  listed polynomials. -/
  content : (cmp : Mono n → Mono n → Ordering) → [IsMonomialOrder cmp] →
    ∀ {coeffs : List (MvPoly n R cmp)} {cert : Cert.Content R E n cmp},
      ops.content cmp coeffs cert = true →
        (∀ q ∈ coeffs, cert.value ∣ q) ∧
          ∀ d, (∀ q ∈ coeffs, d ∣ q) → d ∣ cert.value

/-- Maximality of a checked gcd: if `f = g * cofL` and `h = g * cofR` with coprime cofactors,
then every common divisor of `f` and `h` divides `g`. -/
private theorem checkedGcd_greatest {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [GcdOps R] [IsMonomialOrder cmp]
    [CoprimeCancelLaws (MvPoly n R cmp)]
    {f h g cofL cofR : MvPoly n R cmp}
    (hc : CheckedGcdResult f h g cofL cofR) :
    ∀ d, d ∣ f → d ∣ h → d ∣ g := by
  intro d hdf hdh
  rcases hc with ⟨hf, hh, _, hcop⟩
  rw [hf] at hdf
  rw [hh] at hdh
  exact CoprimeCancelLaws.cancel_coprime g cofL cofR d hcop hdf hdh

/-- Soundness of gcd replay: if `checkGcdUsing check` accepts, that is, both product identities
`cert.gcd * cert.cofL = f` and `cert.gcd * cert.cofR = h` and the normalization
`polyNormalize cert.gcd = cert.gcd` replay and the cofactors pass the sound coprimality
checker `check`, then the certificate is a gcd result for `f` and `h`, including maximality. -/
private theorem checkGcdUsing_sound {n : Nat} {R : Type u}
    {E : Cert.Leaves.{v}} {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R] [IsMonomialOrder cmp]
    (check : MvPoly n R cmp → MvPoly n R cmp →
      Cert.Coprime R E n cmp → Bool)
    (sound : ∀ {f h cert}, check f h cert = true → CoprimeCofactors f h)
    {f h : MvPoly n R cmp} {cert : Cert.Gcd R E n cmp}
    (hc : checkGcdUsing check f h cert = true) :
    IsGcdCertResult f h cert.gcd cert.cofL cert.cofR := by
  simp only [checkGcdUsing, Bool.and_eq_true, beq_iff_eq] at hc
  let payload : CheckedGcdResult f h cert.gcd cert.cofL cert.cofR :=
    ⟨hc.1.1.1.symm, hc.1.1.2.symm, hc.1.2, sound hc.2⟩
  exact ⟨payload, checkedGcd_greatest payload⟩

/-- Soundness of content replay with a running gcd: `value` divides `acc` and every coefficient,
and every common divisor of `acc` and the coefficients divides `value`. -/
private theorem checkContentSteps_sound {n : Nat} {R : Type u}
    {E : Cert.Leaves.{v}} {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R] [IsMonomialOrder cmp]
    (check : MvPoly n R cmp → MvPoly n R cmp →
      Cert.Gcd R E n cmp → Bool)
    (sound : ∀ {f h cert}, check f h cert = true →
      IsGcdCertResult f h cert.gcd cert.cofL cert.cofR)
    (value acc : MvPoly n R cmp) (coeffs : List (MvPoly n R cmp))
    (steps : List (Cert.Gcd R E n cmp))
    (hc : checkContentSteps check value acc coeffs steps = true) :
    (value ∣ acc ∧ ∀ q ∈ coeffs, value ∣ q) ∧
      ∀ d, d ∣ acc → (∀ q ∈ coeffs, d ∣ q) → d ∣ value := by
  induction coeffs generalizing acc steps with
  | nil =>
      cases steps with
      | nil =>
          simp only [checkContentSteps, beq_iff_eq] at hc
          subst value
          refine ⟨⟨?_, by simp⟩, ?_⟩
          · exact ⟨1, (MvPoly.one_mul acc).symm⟩
          · intro d hd _
            exact hd
      | cons step steps => simp [checkContentSteps] at hc
  | cons q qs ih =>
      cases steps with
      | nil => simp [checkContentSteps] at hc
      | cons step steps =>
          simp only [checkContentSteps, Bool.and_eq_true] at hc
          have hstep := sound hc.1
          have htail := ih step.gcd steps hc.2
          have hstepAcc : step.gcd ∣ acc :=
            ⟨step.cofL, hstep.1.1.trans (MvPoly.mul_comm _ _)⟩
          have hstepQ : step.gcd ∣ q :=
            ⟨step.cofR, hstep.1.2.1.trans (MvPoly.mul_comm _ _)⟩
          refine ⟨⟨Hex.dvdTrans htail.1.1 hstepAcc, ?_⟩, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact Hex.dvdTrans htail.1.1 hstepQ
            · exact htail.1.2 x hx
          · intro d hdacc hdcoeff
            apply htail.2 d
            · exact hstep.2 d hdacc (hdcoeff q (List.mem_cons_self ..))
            · intro x hx
              exact hdcoeff x (List.mem_cons_of_mem q hx)

/-- Soundness of content replay: the certified value is a gcd of the listed coefficients. -/
private theorem checkContentUsing_sound {n : Nat} {R : Type u}
    {E : Cert.Leaves.{v}} {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R] [IsMonomialOrder cmp]
    (check : MvPoly n R cmp → MvPoly n R cmp →
      Cert.Gcd R E n cmp → Bool)
    (sound : ∀ {f h cert}, check f h cert = true →
      IsGcdCertResult f h cert.gcd cert.cofL cert.cofR)
    {coeffs : List (MvPoly n R cmp)} {cert : Cert.Content R E n cmp}
    (hc : checkContentUsing check coeffs cert = true) :
    (∀ q ∈ coeffs, cert.value ∣ q) ∧
      ∀ d, (∀ q ∈ coeffs, d ∣ q) → d ∣ cert.value := by
  have hs := checkContentSteps_sound check sound cert.value 0 coeffs cert.steps hc
  refine ⟨hs.1.2, ?_⟩
  intro d hd
  apply hs.2 d
  · apply (GcdDomainLaws.dvd_iff d 0).mpr
    exact ⟨0, (MvPoly.mul_zero d).symm⟩
  · exact hd

/-- A factor of a nonzero polynomial constant in `x_i` is itself constant in `x_i`. -/
private theorem eq_constIn_of_mul_eq_constIn {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    {cmp' : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R]
    (i : Fin (n + 1)) {d q : MvPoly (n + 1) R cmp}
    {r : MvPoly n R cmp'} (hr : r ≠ 0)
    (hprod : q * d = constIn i cmp' r) :
    ∃ c : MvPoly n R cmp', d = constIn i cmp' c := by
  let dv := toUnivariate i cmp' d
  let qv := toUnivariate i cmp' q
  have hview : qv * dv = DensePoly.C r := by
    calc
      qv * dv = toUnivariate i cmp' (q * d) :=
        (toUnivariate_mul i q d).symm
      _ = DensePoly.C r := by rw [hprod, toUnivariate_constIn]
  have hCr : DensePoly.C r ≠ (0 : DensePoly (MvPoly n R cmp')) := by
    intro hzero
    have hsize := congrArg DensePoly.size hzero
    rw [DensePoly.size_C_of_ne_zero hr, DensePoly.size_zero] at hsize
    omega
  have hmul : qv * dv ≠ 0 := by rw [hview]; exact hCr
  have hqv : qv ≠ 0 := by
    intro hzero
    apply hmul
    rw [hzero, DensePoly.zero_mul]
  have hdv : dv ≠ 0 := by
    intro hzero
    apply hmul
    rw [DensePoly.mul_comm_poly qv, hzero, DensePoly.zero_mul]
  have hqpos : 0 < qv.size := Nat.pos_of_ne_zero fun hzero =>
    hqv ((DensePoly.size_eq_zero_iff qv).mp hzero)
  have hdpos : 0 < dv.size := Nat.pos_of_ne_zero fun hzero =>
    hdv ((DensePoly.size_eq_zero_iff dv).mp hzero)
  have htop : qv.leadingCoeff * dv.leadingCoeff ≠ 0 := by
    intro hzero
    rcases GcdDomainLaws.no_zero_div qv.leadingCoeff dv.leadingCoeff hzero with
      hq | hd
    · exact DensePoly.leadingCoeff_ne_zero_of_pos_size qv hqpos hq
    · exact DensePoly.leadingCoeff_ne_zero_of_pos_size dv hdpos hd
  have hsize := DensePoly.size_mul_of_top_ne qv dv hqpos hdpos htop
  have hdle : dv.size ≤ 1 := by
    rw [hview, DensePoly.size_C_of_ne_zero hr] at hsize
    omega
  let c := dv.coeff 0
  have hdense : dv = DensePoly.C c := by
    apply DensePoly.ext_coeff
    intro k
    rw [DensePoly.coeff_C]
    by_cases hk : k = 0
    · rw [ite_eq_left hk, hk]
    · rw [ite_eq_right hk]
      exact DensePoly.coeff_eq_zero_of_size_le dv (by omega)
  refine ⟨c, ?_⟩
  calc
    d = ofUnivariate (cmp := cmp) i cmp' dv :=
      (ofUnivariate_toUnivariate i d).symm
    _ = ofUnivariate (cmp := cmp) i cmp' (DensePoly.C c) := by rw [hdense]
    _ = constIn i cmp' c := rfl

/-- If a polynomial `c` constant in `x_i` divides `f`, then `c` divides every coefficient of `f`
viewed as a polynomial in `x_i`. -/
private theorem coeff_dvd_of_constIn_dvd {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    {cmp' : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    (i : Fin (n + 1)) {c : MvPoly n R cmp'}
    {d f : MvPoly (n + 1) R cmp}
    (hd : d = constIn i cmp' c) (hdf : d ∣ f) (k : Nat) :
    c ∣ (toUnivariate i cmp' f).coeff k := by
  rcases hdf with ⟨q, hq⟩
  refine ⟨(toUnivariate i cmp' q).coeff k, ?_⟩
  calc
    (toUnivariate i cmp' f).coeff k =
        (toUnivariate i cmp' (q * d)).coeff k := by rw [hq]
    _ = (toUnivariate i cmp' (constIn i cmp' c * q)).coeff k := by
      rw [hd, MvPoly.mul_comm q]
    _ = c * (toUnivariate i cmp' q).coeff k := coeff_constIn_mul i c q k
    _ = (toUnivariate i cmp' q).coeff k * c := MvPoly.mul_comm _ _

/-- Modular degree argument: if `f = q * d`, the image of `f` at a point modulo `p` is nonzero
and keeps its degree in `x_i`, and the image of `d` is a unit, then `d` is constant in `x_i`. -/
private theorem constIn_of_image_unit {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    {cmp' : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R]
    [IsMonomialOrder cmp']
    (P : ZMod64.Prime)
    (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (a : Fin n → @ZMod64 P.m P.bounds) (i : Fin (n + 1))
    {d q f : MvPoly (n + 1) R cmp}
    (hf : f = q * d)
    (hdegree : (imageAt P φ a i cmp' f).degree? =
      (toUnivariate i cmp' f).degree?)
    (himage : imageAt P φ a i cmp' f ≠ 0)
    (hunit : ∃ w, imageAt P φ a i cmp' d * w = 1) :
    ∃ c : MvPoly n R cmp', d = constIn i cmp' c := by
  letI : ZMod64.Bounds P.m := P.bounds
  letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
  let dImage := imageAt P φ a i cmp' d
  let qImage := imageAt P φ a i cmp' q
  let fImage := imageAt P φ a i cmp' f
  let dView := toUnivariate i cmp' d
  let qView := toUnivariate i cmp' q
  let fView := toUnivariate i cmp' f
  have hImageProd : fImage = qImage * dImage := by
    dsimp only [fImage, qImage, dImage]
    rw [hf, imageAt_mul]
  have hViewProd : fView = qView * dView := by
    dsimp only [fView, qView, dView]
    rw [hf, toUnivariate_mul]
  rcases hunit with ⟨w, hdw⟩
  have hdUnit : GcdOps.isUnit dImage = true :=
    (LawfulGcdOps.isUnit_iff dImage).mpr ⟨w, hdw⟩
  have hdImageSize : dImage.size = 1 := by
    change decide (dImage.size = 1) = true at hdUnit
    exact of_decide_eq_true hdUnit
  have hdImage : dImage ≠ 0 := by
    intro hz
    simp [hz] at hdImageSize
  have hqImage : qImage ≠ 0 := by
    intro hz
    apply himage
    change fImage = 0
    rw [hImageProd, hz]
    exact DensePoly.zero_mul dImage
  have hqImagePos : 0 < qImage.size :=
    FpPoly.size_pos_of_ne_zero hqImage
  have hqViewPos : 0 < qView.size := by
    have hle := imageAt_size_le P φ a i cmp' q
    change qImage.size ≤ qView.size at hle
    omega
  have hdViewPos : 0 < dView.size := by
    have hle := imageAt_size_le P φ a i cmp' d
    change dImage.size ≤ dView.size at hle
    omega
  have htop : qView.leadingCoeff * dView.leadingCoeff ≠ 0 := by
    intro hz
    rcases GcdDomainLaws.no_zero_div qView.leadingCoeff dView.leadingCoeff hz with
      hq | hd
    · exact DensePoly.leadingCoeff_ne_zero_of_pos_size qView hqViewPos hq
    · exact DensePoly.leadingCoeff_ne_zero_of_pos_size dView hdViewPos hd
  have hViewSize :=
    DensePoly.size_mul_of_top_ne qView dView hqViewPos hdViewPos htop
  have hImageSize :=
    FpPoly.size_mul_eq_add_sub_one qImage dImage hqImage hdImage
  have hfImagePos : 0 < fImage.size := FpPoly.size_pos_of_ne_zero himage
  have hfViewPos : 0 < fView.size := by
    rw [hViewProd, hViewSize]
    omega
  have hsameSize : fImage.size = fView.size := by
    change fImage.degree? = fView.degree? at hdegree
    rw [DensePoly.degree?_eq_some_of_pos_size fImage hfImagePos,
      DensePoly.degree?_eq_some_of_pos_size fView hfViewPos] at hdegree
    simp only [Option.some.injEq] at hdegree
    omega
  have hqSizeLe := imageAt_size_le P φ a i cmp' q
  change qImage.size ≤ qView.size at hqSizeLe
  have hdViewSize : dView.size = 1 := by
    rw [hImageProd, hImageSize, hdImageSize] at hsameSize
    rw [hViewProd, hViewSize] at hsameSize
    omega
  let c := dView.coeff 0
  have hdense : dView = DensePoly.C c := by
    apply DensePoly.ext_coeff
    intro k
    rw [DensePoly.coeff_C]
    by_cases hk : k = 0
    · rw [ite_eq_left hk, hk]
    · rw [ite_eq_right hk]
      exact DensePoly.coeff_eq_zero_of_size_le dView (by omega)
  refine ⟨c, ?_⟩
  calc
    d = ofUnivariate (cmp := cmp) i cmp' dView :=
      (ofUnivariate_toUnivariate i d).symm
    _ = ofUnivariate (cmp := cmp) i cmp' (DensePoly.C c) := by rw [hdense]
    _ = constIn i cmp' c := rfl

/-- A common divisor of `f` and `h` that is constant in `x_i` divides both `x_i`-contents, so it
is a unit when those contents are coprime. -/
private theorem unit_of_constIn_common {n : Nat} {R : Type u}
    {E : Cert.Leaves.{v}}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    {cmp' : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    (i : Fin (n + 1)) {d f h : MvPoly (n + 1) R cmp}
    {c : MvPoly n R cmp'} {left right : Cert.Content R E n cmp'}
    (hd : d = constIn i cmp' c) (hdf : d ∣ f) (hdh : d ∣ h)
    (hleft :
      (∀ q ∈ (toUnivariate i cmp' f).toArray.toList, left.value ∣ q) ∧
        ∀ e, (∀ q ∈ (toUnivariate i cmp' f).toArray.toList, e ∣ q) →
          e ∣ left.value)
    (hright :
      (∀ q ∈ (toUnivariate i cmp' h).toArray.toList, right.value ∣ q) ∧
        ∀ e, (∀ q ∈ (toUnivariate i cmp' h).toArray.toList, e ∣ q) →
          e ∣ right.value)
    (hrest : CoprimeCofactors left.value right.value) :
    ∃ w, d * w = 1 := by
  have hcLeft : c ∣ left.value := by
    apply hleft.2 c
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨k, hk, hx⟩
    have hk' : k < (toUnivariate i cmp' f).toArray.size := by simpa using hk
    rw [← hx, Array.getElem_toList,
      Array.getElem_eq_getD (0 : MvPoly n R cmp')]
    change c ∣ (toUnivariate i cmp' f).coeff k
    exact coeff_dvd_of_constIn_dvd i hd hdf k
  have hcRight : c ∣ right.value := by
    apply hright.2 c
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨k, hk, hx⟩
    have hk' : k < (toUnivariate i cmp' h).toArray.size := by simpa using hk
    rw [← hx, Array.getElem_toList,
      Array.getElem_eq_getD (0 : MvPoly n R cmp')]
    change c ∣ (toUnivariate i cmp' h).coeff k
    exact coeff_dvd_of_constIn_dvd i hd hdh k
  rcases hrest c hcLeft hcRight with ⟨w, hw⟩
  refine ⟨constIn i cmp' w, ?_⟩
  rw [hd, ← constIn_mul, hw, constIn_one]

/-- Coprimality from one modular probe: if the images of `f` and `h` at a point modulo `p` keep
their degrees in `x_i` and satisfy a Bezout identity, and the `x_i`-contents of `f` and `h` are
coprime, then `f` and `h` are coprime. -/
private theorem coprime_of_split {n : Nat} {R : Type u}
    {E : Cert.Leaves.{v}}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    {cmp' : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R]
    [IsMonomialOrder cmp']
    (P : ZMod64.Prime)
    (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (a : Fin n → @ZMod64 P.m P.bounds) (i : Fin (n + 1))
    {f h : MvPoly (n + 1) R cmp} {α β : @FpPoly P.m P.bounds}
    {left right : Cert.Content R E n cmp'}
    (hfDegree : (imageAt P φ a i cmp' f).degree? =
      (toUnivariate i cmp' f).degree?)
    (hhDegree : (imageAt P φ a i cmp' h).degree? =
      (toUnivariate i cmp' h).degree?)
    (hbez : α * imageAt P φ a i cmp' f +
      β * imageAt P φ a i cmp' h = 1)
    (hleft :
      (∀ q ∈ (toUnivariate i cmp' f).toArray.toList, left.value ∣ q) ∧
        ∀ d, (∀ q ∈ (toUnivariate i cmp' f).toArray.toList, d ∣ q) →
          d ∣ left.value)
    (hright :
      (∀ q ∈ (toUnivariate i cmp' h).toArray.toList, right.value ∣ q) ∧
        ∀ d, (∀ q ∈ (toUnivariate i cmp' h).toArray.toList, d ∣ q) →
          d ∣ right.value)
    (hrest : CoprimeCofactors left.value right.value) :
    CoprimeCofactors f h := by
  letI : ZMod64.Bounds P.m := P.bounds
  letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
  intro d hdf hdh
  rcases hdf with ⟨qf, hqf⟩
  rcases hdh with ⟨qh, hqh⟩
  let dImage := imageAt P φ a i cmp' d
  let qfImage := imageAt P φ a i cmp' qf
  let qhImage := imageAt P φ a i cmp' qh
  let fImage := imageAt P φ a i cmp' f
  let hImage := imageAt P φ a i cmp' h
  have hfImage : fImage = qfImage * dImage := by
    dsimp only [fImage, qfImage, dImage]
    rw [hqf, imageAt_mul]
  have hhImage : hImage = qhImage * dImage := by
    dsimp only [hImage, qhImage, dImage]
    rw [hqh, imageAt_mul]
  have rotate (x y z : @FpPoly P.m P.bounds) : x * (y * z) = y * (z * x) := by
    calc
      x * (y * z) = (x * y) * z := (DensePoly.mul_assoc_poly x y z).symm
      _ = (y * x) * z := congrArg (fun t => t * z) (DensePoly.mul_comm_poly x y)
      _ = y * (x * z) := DensePoly.mul_assoc_poly y x z
      _ = y * (z * x) := congrArg (fun t => y * t) (DensePoly.mul_comm_poly x z)
  have hdUnit : ∃ w, dImage * w = 1 := by
    refine ⟨α * qfImage + β * qhImage, ?_⟩
    calc
      dImage * (α * qfImage + β * qhImage) =
          dImage * (α * qfImage) + dImage * (β * qhImage) :=
        DensePoly.mul_add_right_poly _ _ _
      _ = α * (qfImage * dImage) + β * (qhImage * dImage) := by
        rw [rotate dImage α qfImage, rotate dImage β qhImage]
      _ = α * fImage + β * hImage := by rw [hfImage, hhImage]
      _ = 1 := hbez
  have hone : (1 : @FpPoly P.m P.bounds) ≠ 0 := LawfulGcdOps.one_ne_zero
  by_cases hfZero : fImage = 0
  · have hhNonzero : hImage ≠ 0 := by
      intro hhZero
      apply hone
      calc
        1 = α * fImage + β * hImage := hbez.symm
        _ = 0 := by
          rw [hfZero, hhZero, FpPoly.mul_zero, FpPoly.mul_zero]
          exact DensePoly.zero_add_semiring 0
    have hdEq := constIn_of_image_unit P φ a i hqh hhDegree hhNonzero hdUnit
    rcases hdEq with ⟨c, hd⟩
    exact unit_of_constIn_common i hd ⟨qf, hqf⟩ ⟨qh, hqh⟩
      hleft hright hrest
  · have hdEq := constIn_of_image_unit P φ a i hqf hfDegree hfZero hdUnit
    rcases hdEq with ⟨c, hd⟩
    exact unit_of_constIn_common i hd ⟨qf, hqf⟩ ⟨qh, hqh⟩
      hleft hright hrest

/-- A common divisor of `f` and `h` is a unit when the image of `f` keeps its
degree, is coprime to the image of `h`, and `f` has no common factor of its
coefficients in `i`. Unlike `coprime_of_split`, nothing about the
coefficients of `h` is needed. -/
theorem coprime_of_primitive_image {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    {cmp' : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R]
    [IsMonomialOrder cmp']
    (P : ZMod64.Prime)
    (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (a : Fin n → @ZMod64 P.m P.bounds) (i : Fin (n + 1))
    {f h : MvPoly (n + 1) R cmp} {α β : @FpPoly P.m P.bounds}
    (hprimitive : ∀ c : MvPoly n R cmp',
      (∀ k, c ∣ (toUnivariate i cmp' f).coeff k) → ∃ w, c * w = 1)
    (hfDegree : (imageAt P φ a i cmp' f).degree? =
      (toUnivariate i cmp' f).degree?)
    (hfImage : imageAt P φ a i cmp' f ≠ 0)
    (hbez : α * imageAt P φ a i cmp' f +
      β * imageAt P φ a i cmp' h = 1) :
    CoprimeCofactors f h := by
  letI : ZMod64.Bounds P.m := P.bounds
  letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
  intro d hdf hdh
  rcases hdf with ⟨qf, hqf⟩
  rcases hdh with ⟨qh, hqh⟩
  let dImage := imageAt P φ a i cmp' d
  let qfImage := imageAt P φ a i cmp' qf
  let qhImage := imageAt P φ a i cmp' qh
  have hfImageEq : imageAt P φ a i cmp' f = qfImage * dImage := by
    dsimp only [qfImage, dImage]
    rw [hqf, imageAt_mul]
  have hhImageEq : imageAt P φ a i cmp' h = qhImage * dImage := by
    dsimp only [qhImage, dImage]
    rw [hqh, imageAt_mul]
  have rotate (x y z : @FpPoly P.m P.bounds) : x * (y * z) = y * (z * x) := by
    calc
      x * (y * z) = (x * y) * z := (DensePoly.mul_assoc_poly x y z).symm
      _ = (y * x) * z := congrArg (fun t => t * z) (DensePoly.mul_comm_poly x y)
      _ = y * (x * z) := DensePoly.mul_assoc_poly y x z
      _ = y * (z * x) := congrArg (fun t => y * t) (DensePoly.mul_comm_poly x z)
  have hdUnit : ∃ w, dImage * w = 1 := by
    refine ⟨α * qfImage + β * qhImage, ?_⟩
    calc
      dImage * (α * qfImage + β * qhImage) =
          dImage * (α * qfImage) + dImage * (β * qhImage) :=
        DensePoly.mul_add_right_poly _ _ _
      _ = α * (qfImage * dImage) + β * (qhImage * dImage) := by
        rw [rotate dImage α qfImage, rotate dImage β qhImage]
      _ = α * imageAt P φ a i cmp' f + β * imageAt P φ a i cmp' h := by
        rw [hfImageEq, hhImageEq]
      _ = 1 := hbez
  rcases constIn_of_image_unit P φ a i hqf hfDegree hfImage hdUnit with ⟨c, hd⟩
  rcases hprimitive c (coeff_dvd_of_constIn_dvd i hd ⟨qf, hqf⟩) with ⟨w, hw⟩
  refine ⟨constIn i cmp' w, ?_⟩
  rw [hd, ← constIn_mul, hw, constIn_one]

/-- Coprimality from a Bezout identity `u * f + v * h = r` with `r` nonzero and constant in
`x_i`, together with coprime `x_i`-contents of `f` and `h`. -/
private theorem coprime_of_splitBezout {n : Nat} {R : Type u}
    {E : Cert.Leaves.{v}}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    {cmp' : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R]
    (i : Fin (n + 1)) {f h u v : MvPoly (n + 1) R cmp} {r : MvPoly n R cmp'}
    {left right : Cert.Content R E n cmp'}
    (hr : r ≠ 0) (hbez : u * f + v * h = constIn (cmp := cmp) i cmp' r)
    (hleft :
      (∀ q ∈ (toUnivariate i cmp' f).toArray.toList, left.value ∣ q) ∧
        ∀ d, (∀ q ∈ (toUnivariate i cmp' f).toArray.toList, d ∣ q) →
          d ∣ left.value)
    (hright :
      (∀ q ∈ (toUnivariate i cmp' h).toArray.toList, right.value ∣ q) ∧
        ∀ d, (∀ q ∈ (toUnivariate i cmp' h).toArray.toList, d ∣ q) →
          d ∣ right.value)
    (hrest : CoprimeCofactors left.value right.value) :
    CoprimeCofactors f h := by
  intro d hdf hdh
  rcases hdf with ⟨qf, hqf⟩
  rcases hdh with ⟨qh, hqh⟩
  have hdConst : d ∣ constIn (cmp := cmp) i cmp' r := by
    refine ⟨u * qf + v * qh, ?_⟩
    calc
      constIn (cmp := cmp) i cmp' r = u * f + v * h := hbez.symm
      _ = u * (qf * d) + v * (qh * d) := by rw [hqf, hqh]
      _ = (u * qf + v * qh) * d := by grind
  rcases hdConst with ⟨q, hq⟩
  have hdEq : ∃ c : MvPoly n R cmp', d = constIn i cmp' c :=
    eq_constIn_of_mul_eq_constIn i hr hq.symm
  rcases hdEq with ⟨c, hd⟩
  exact unit_of_constIn_common i hd ⟨qf, hqf⟩ ⟨qh, hqh⟩
    hleft hright hrest

/-- The size of a view in `x_i` is at most the bound read off the terms. -/
private theorem size_toUnivariate_le {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    {cmp' : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    [Lean.Grind.Semiring R] [DecidableEq R]
    (i : Fin (n + 1)) (f : MvPoly (n + 1) R cmp) :
    (toUnivariate i cmp' f).size ≤ toUnivariateSize i f.termsList := by
  have key : ∀ (ts : List (Mono (n + 1) × R)) (c : Array (MvPoly n R cmp')),
      (ts.foldl (fun coeffs term => toUnivariateStep (cmp' := cmp') i coeffs term)
        c).size = c.size := by
    intro ts
    induction ts with
    | nil => intro c; rfl
    | cons t ts ih =>
        intro c
        rw [List.foldl_cons, ih]
        simp [toUnivariateStep]
  unfold toUnivariate toUnivariateCoeffs
  refine Nat.le_trans (DensePoly.size_ofCoeffs_le _) (Nat.le_of_eq ?_)
  rw [key]
  simp

/-- An image whose size is the bound read off the terms keeps the degree of
the view. -/
private theorem degree_eq_of_size {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R]
    (P : ZMod64.Prime)
    (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (a : Fin n → @ZMod64 P.m P.bounds) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    {f : MvPoly (n + 1) R cmp}
    (hsize : (imageAt P φ a i cmp' f).size = toUnivariateSize i f.termsList) :
    (imageAt P φ a i cmp' f).degree? = (toUnivariate i cmp' f).degree? := by
  have h1 := imageAt_size_le P φ a i cmp' f
  have h2 := size_toUnivariate_le (cmp' := cmp') i f
  have heq : (imageAt P φ a i cmp' f).size = (toUnivariate i cmp' f).size := by
    omega
  simp only [DensePoly.degree?, heq]

/-- At a point preserving both degrees in `x_i`, images with a constant
nonzero gcd make every common divisor constant in `x_i`. -/
private theorem constIn_of_image_gcd {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    {cmp' : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R]
    [IsMonomialOrder cmp']
    (P : ZMod64.Prime)
    (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (a : Fin n → @ZMod64 P.m P.bounds) (i : Fin (n + 1))
    {d f h qf qh : MvPoly (n + 1) R cmp}
    (hqf : f = qf * d) (hqh : h = qh * d)
    (hfDegree : (imageAt P φ a i cmp' f).degree? =
      (toUnivariate i cmp' f).degree?)
    (hhDegree : (imageAt P φ a i cmp' h).degree? =
      (toUnivariate i cmp' h).degree?)
    (hgcd : letI : ZMod64.Bounds P.m := P.bounds
      letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
      (DensePoly.gcd (imageAt P φ a i cmp' f) (imageAt P φ a i cmp' h)).size = 1) :
    ∃ c : MvPoly n R cmp', d = constIn i cmp' c := by
  letI : ZMod64.Bounds P.m := P.bounds
  letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
  let dImage := imageAt P φ a i cmp' d
  let fImage := imageAt P φ a i cmp' f
  let hImage := imageAt P φ a i cmp' h
  have hdf : dImage ∣ fImage := by
    refine ⟨imageAt P φ a i cmp' qf, ?_⟩
    dsimp only [fImage, dImage]
    rw [hqf, imageAt_mul]
    exact DensePoly.mul_comm_poly _ _
  have hdh : dImage ∣ hImage := by
    refine ⟨imageAt P φ a i cmp' qh, ?_⟩
    dsimp only [hImage, dImage]
    rw [hqh, imageAt_mul]
    exact DensePoly.mul_comm_poly _ _
  have hg : DensePoly.gcd fImage hImage ≠ 0 := by
    intro hz
    change (DensePoly.gcd fImage hImage).size = 1 at hgcd
    rw [hz] at hgcd
    simp at hgcd
  rcases DensePoly.dvd_gcd dImage fImage hImage hdf hdh with ⟨w, hw⟩
  have hd0 : dImage ≠ 0 := by
    intro hz
    apply hg
    rw [hw, hz]
    exact DensePoly.zero_mul w
  have hw0 : w ≠ 0 := by
    intro hz
    apply hg
    rw [hw, hz]
    exact FpPoly.mul_zero dImage
  have hs := FpPoly.size_mul_eq_add_sub_one dImage w hd0 hw0
  have hdpos := FpPoly.size_pos_of_ne_zero hd0
  have hwpos := FpPoly.size_pos_of_ne_zero hw0
  have hgsize : (DensePoly.gcd fImage hImage).size = 1 := hgcd
  have hdSize : dImage.size = 1 := by
    rw [← hw, hgsize] at hs
    omega
  have hunit : ∃ w, dImage * w = 1 :=
    (LawfulGcdOps.isUnit_iff dImage).mp (by
      change decide (dImage.size = 1) = true
      exact decide_eq_true hdSize)
  by_cases hfZero : fImage = 0
  · have hhNonzero : hImage ≠ 0 := by
      intro hhZero
      apply hg
      rw [hfZero, hhZero]
      exact DensePoly.gcd_zero_zero
    exact constIn_of_image_unit P φ a i hqh hhDegree hhNonzero hunit
  · exact constIn_of_image_unit P φ a i hqf hfDegree hfZero hunit

/-- A divisor of a nonzero polynomial constant in `x_i` is constant in `x_i`. -/
private theorem constIn_of_size_one {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    {cmp' : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R]
    (i : Fin (n + 1)) {d q f : MvPoly (n + 1) R cmp}
    (hf : f = q * d) (hsize : (toUnivariate i cmp' f).size = 1) :
    ∃ c : MvPoly n R cmp', d = constIn i cmp' c := by
  let view := toUnivariate i cmp' f
  have hsize' : view.size = 1 := hsize
  have hr : view.coeff 0 ≠ 0 := by
    have h := DensePoly.coeff_last_ne_zero_of_pos_size view (by omega)
    rw [hsize'] at h
    exact h
  have hdense : view = DensePoly.C (view.coeff 0) := by
    apply DensePoly.ext_coeff
    intro k
    rw [DensePoly.coeff_C]
    by_cases hk : k = 0
    · rw [ite_eq_left hk, hk]
    · rw [ite_eq_right hk]
      exact DensePoly.coeff_eq_zero_of_size_le view (by omega)
  apply eq_constIn_of_mul_eq_constIn i hr
  calc
    q * d = f := hf.symm
    _ = ofUnivariate (cmp := cmp) i cmp' view :=
      (ofUnivariate_toUnivariate i f).symm
    _ = ofUnivariate (cmp := cmp) i cmp' (DensePoly.C (view.coeff 0)) := by
      rw [← hdense]
    _ = constIn i cmp' (view.coeff 0) := rfl

/-- A polynomial constant in every variable is a constant. -/
private theorem eq_C_of_constIn {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    {cmp' : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    {d : MvPoly (n + 1) R cmp}
    (hd : ∀ i : Fin (n + 1), ∃ c : MvPoly n R cmp', d = constIn i cmp' c) :
    d = C (coeff Mono.zero d) := by
  apply ext
  intro m
  rw [coeff_C]
  by_cases hm : m = Mono.zero
  · rw [ite_eq_left hm, hm]
  · rw [ite_eq_right hm]
    have hvar : ∃ i : Fin (n + 1), Mono.degreeOf i m ≠ 0 := by
      apply Classical.byContradiction
      intro hnone
      apply hm
      apply Vector.ext
      intro j hj
      have hj' : Mono.degreeOf ⟨j, hj⟩ m = 0 := Classical.not_not.mp
        (fun hne => hnone ⟨⟨j, hj⟩, hne⟩)
      have h0 : (Mono.zero : Mono (n + 1))[(⟨j, hj⟩ : Fin (n + 1))] = 0 :=
        Mono.getElem_zero ⟨j, hj⟩
      exact hj'.trans h0.symm
    rcases hvar with ⟨i, hi⟩
    rcases hd i with ⟨c, hc⟩
    rw [hc, coeff_constIn_term, ite_eq_right hi]

/-- The scalar content argument: if `d = C r` divides `f` and `h` and a
weighted sum of their coefficients is `1`, then `d` is a unit. -/
private theorem unit_of_coeffSum {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    {d f h qf qh : MvPoly n R cmp} {u v : List (Mono n × R)} {r : R}
    (hd : d = C r)
    (hqf : f = qf * d) (hqh : h = qh * d)
    (hsum : coeffSum u f + coeffSum v h = 1) :
    ∃ w, d * w = 1 := by
  have hscale : ∀ (w : List (Mono n × R)) (q : MvPoly n R cmp),
      coeffSum w (q * d) = r * coeffSum w q := by
    intro w q
    induction w with
    | nil =>
        show (0 : R) = r * 0
        grind
    | cons t ts ih =>
        change t.2 * coeff t.1 (q * d) + coeffSum ts (q * d) =
          r * (t.2 * coeff t.1 q + coeffSum ts q)
        rw [ih, MvPoly.mul_comm q d, hd, coeff_C_mul]
        grind
  refine ⟨C (coeffSum u qf + coeffSum v qh), ?_⟩
  have hunit : r * (coeffSum u qf + coeffSum v qh) = 1 := by
    rw [← hsum, hqf, hqh, hscale, hscale]
    grind
  rw [hd]
  apply ext
  intro m
  rw [coeff_C_mul, coeff_C, coeff_one]
  by_cases hm : m = Mono.zero
  · rw [ite_eq_left hm, ite_eq_left hm]
    exact hunit
  · rw [ite_eq_right hm, ite_eq_right hm]
    grind

/-- Coprimality from modular probes and a scalar Bezout identity: if the probes show every
common divisor of `f` and `h` is constant in each variable, and a weighted sum of their
coefficients equals `1`, then `f` and `h` are coprime. -/
private theorem coprime_of_probes {n : Nat} {R : Type u}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    {cmp' : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R]
    [IsMonomialOrder cmp']
    (P : ZMod64.Prime) (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    {f h : MvPoly (n + 1) R cmp} {probes : List (Option (Fin n → @ZMod64 P.m P.bounds))}
    {u v : List (Mono (n + 1) × R)}
    (hprobes : Cert.probesCheck cmp' P φ f h (List.finRange (n + 1)) probes = true)
    (hsum : coeffSum u f + coeffSum v h = 1) :
    CoprimeCofactors f h := by
  letI : ZMod64.Bounds P.m := P.bounds
  letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
  have hall : ∀ (is : List (Fin (n + 1)))
      (ps : List (Option (Fin n → @ZMod64 P.m P.bounds))),
      Cert.probesCheck cmp' P φ f h is ps = true →
        ∀ i ∈ is, ∃ p, Cert.probeCheck cmp' P φ f h i p = true := by
    intro is
    induction is with
    | nil => intro _ _ i hi; nomatch hi
    | cons j js ih =>
        intro ps hps i hi
        cases ps with
        | nil => simp [Cert.probesCheck] at hps
        | cons p ps =>
            simp only [Cert.probesCheck, Bool.and_eq_true] at hps
            rcases List.mem_cons.mp hi with hij | hij
            · exact ⟨p, hij ▸ hps.1⟩
            · exact ih ps hps.2 i hij
  intro d hdf hdh
  rcases hdf with ⟨qf, hqf⟩
  rcases hdh with ⟨qh, hqh⟩
  have hconst : ∀ i : Fin (n + 1), ∃ c : MvPoly n R cmp', d = constIn i cmp' c := by
    intro i
    rcases hall _ _ hprobes i (List.mem_finRange i) with ⟨p, hp⟩
    cases p with
    | none =>
        simp only [Cert.probeCheck, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at hp
        rcases hp with ⟨_, hf⟩ | ⟨_, hh⟩
        · exact constIn_of_size_one i hqf hf
        · exact constIn_of_size_one i hqh hh
    | some a =>
        simp only [Cert.probeCheck, Bool.and_eq_true, beq_iff_eq] at hp
        rcases hp with ⟨⟨hfSize, hhSize⟩, hgcd⟩
        exact constIn_of_image_gcd P φ a i hqf hqh
          (degree_eq_of_size P φ a i cmp' hfSize)
          (degree_eq_of_size P φ a i cmp' hhSize) hgcd
  exact unit_of_coeffSum (eq_C_of_constIn hconst) hqf hqh hsum

/-- Soundness of arity-zero coprimality replay, given a sound leaf checker. -/
private theorem baseCheck_sound {R : Type u} {E : Cert.Leaves.{v}}
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R]
    {cmp : Mono 0 → Mono 0 → Ordering} [IsMonomialOrder cmp]
    (checkLeaf : MvPoly 0 R cmp → MvPoly 0 R cmp → E 0 cmp → Bool)
    (leafSound : ∀ {f h data}, checkLeaf f h data = true →
      CoprimeCofactors f h)
    {f h : MvPoly 0 R cmp} {cert : Cert.Coprime R E 0 cmp}
    (hc : Cert.baseCheck checkLeaf f h cert = true) :
    CoprimeCofactors f h := by
  cases cert with
  | unit =>
      simp only [Cert.baseCheck, Bool.or_eq_true] at hc
      rcases hc with hf | hh
      · exact coprime_of_unit_left hf
      · exact coprime_of_unit_right hh
  | base u v =>
      simp only [Cert.baseCheck, beq_iff_eq] at hc
      exact coprime_of_base hc
  | bezout u v =>
      simp only [Cert.baseCheck, beq_iff_eq] at hc
      exact coprime_of_bezout hc
  | leaf data =>
      exact leafSound hc

/-- Soundness of coprimality replay at arity `n + 1`, given sound replay at arity `n` and a
sound leaf checker. -/
private theorem succCheck_sound {n : Nat} {R : Type u} {E : Cert.Leaves.{v}}
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R]
    (lower : Cert.CheckOpsAt R E n)
    (lowerSound : Cert.SoundOpsAt R E n lower)
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp]
    (checkLeaf : MvPoly (n + 1) R cmp → MvPoly (n + 1) R cmp →
      E (n + 1) cmp → Bool)
    (leafSound : ∀ {f h data}, checkLeaf f h data = true →
      CoprimeCofactors f h)
    {f h : MvPoly (n + 1) R cmp}
    {cert : Cert.Coprime R E (n + 1) cmp}
    (hc : Cert.succCheck lower checkLeaf f h cert = true) :
    CoprimeCofactors f h := by
  cases cert with
  | unit =>
      simp only [Cert.succCheck, Bool.or_eq_true] at hc
      rcases hc with hf | hh
      · exact coprime_of_unit_left hf
      · exact coprime_of_unit_right hh
  | bezout u v =>
      simp only [Cert.succCheck, beq_iff_eq] at hc
      exact coprime_of_bezout hc
  | leaf data =>
      exact leafSound hc
  | split i cmp' P φ a α β left right rest =>
      letI : ZMod64.Bounds P.m := P.bounds
      letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
      change
        (decide ((imageAt P φ a i cmp' f).degree? =
              (toUnivariate i cmp' f).degree?) &&
          decide ((imageAt P φ a i cmp' h).degree? =
              (toUnivariate i cmp' h).degree?) &&
          (α * imageAt P φ a i cmp' f + β * imageAt P φ a i cmp' h == 1) &&
          lower.content cmp' (toUnivariate i cmp' f).toArray.toList left &&
          lower.content cmp' (toUnivariate i cmp' h).toArray.toList right &&
          lower.coprime cmp' left.value right.value rest) = true at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨hfDegree, hhDegree⟩, hbez⟩, hleft⟩,
        hright⟩, hrest⟩
      exact coprime_of_split P φ a i hfDegree hhDegree hbez
        (lowerSound.content cmp' hleft) (lowerSound.content cmp' hright)
        (lowerSound.coprime cmp' hrest)
  | splitBezout i cmp' u v r left right rest =>
      change
        (decide (r ≠ 0) &&
          (u * f + v * h == constIn i cmp' r) &&
          lower.content cmp' (toUnivariate i cmp' f).toArray.toList left &&
          lower.content cmp' (toUnivariate i cmp' h).toArray.toList right &&
          lower.coprime cmp' left.value right.value rest) = true at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨⟨hr, hbez⟩, hleft⟩, hright⟩, hrest⟩
      exact coprime_of_splitBezout i hr hbez
        (lowerSound.content cmp' hleft) (lowerSound.content cmp' hright)
        (lowerSound.coprime cmp' hrest)
  | probes cmp' P φ ps u v =>
      change (Cert.probesCheck cmp' P φ f h (List.finRange (n + 1)) ps &&
        (coeffSum u f + coeffSum v h == 1)) = true at hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact coprime_of_probes P φ hc.1 hc.2

/-- The replay operations built from a sound leaf checker are sound at every arity. -/
private theorem certCheckOps_sound {R : Type u} {E : Cert.Leaves.{v}}
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R]
    (checkLeaf : (n : Nat) → (cmp : Mono n → Mono n → Ordering) →
      [IsMonomialOrder cmp] → MvPoly n R cmp → MvPoly n R cmp →
        E n cmp → Bool)
    (leafSound : (n : Nat) → (cmp : Mono n → Mono n → Ordering) →
      [IsMonomialOrder cmp] →
      ∀ {f h : MvPoly n R cmp} {data : E n cmp},
        checkLeaf n cmp f h data = true → CoprimeCofactors f h) :
    (n : Nat) → Cert.SoundOpsAt R E n (Cert.checkOps checkLeaf n) := by
  intro n
  induction n with
  | zero =>
      refine { coprime := ?_, gcd := ?_, content := ?_ }
      · intro cmp _ f h cert hc
        exact baseCheck_sound (checkLeaf 0 cmp) (leafSound 0 cmp) hc
      · intro cmp _ f h cert hc
        exact checkGcdUsing_sound (Cert.baseCheck (checkLeaf 0 cmp))
          (fun hc => baseCheck_sound (checkLeaf 0 cmp) (leafSound 0 cmp) hc) hc
      · intro cmp _ coeffs cert hc
        exact checkContentUsing_sound
          (checkGcdUsing (Cert.baseCheck (checkLeaf 0 cmp)))
          (fun hc => checkGcdUsing_sound (Cert.baseCheck (checkLeaf 0 cmp))
            (fun hc => baseCheck_sound (checkLeaf 0 cmp) (leafSound 0 cmp) hc) hc)
          hc
  | succ n ih =>
      let lower := Cert.checkOps checkLeaf n
      have lowerSound : Cert.SoundOpsAt R E n lower := ih
      refine { coprime := ?_, gcd := ?_, content := ?_ }
      · intro cmp _ f h cert hc
        exact succCheck_sound lower lowerSound (checkLeaf (n + 1) cmp)
          (leafSound (n + 1) cmp) hc
      · intro cmp _ f h cert hc
        exact checkGcdUsing_sound
          (Cert.succCheck lower (checkLeaf (n + 1) cmp))
          (fun hc => succCheck_sound lower lowerSound (checkLeaf (n + 1) cmp)
            (leafSound (n + 1) cmp) hc) hc
      · intro cmp _ coeffs cert hc
        exact checkContentUsing_sound
          (checkGcdUsing (Cert.succCheck lower (checkLeaf (n + 1) cmp)))
          (fun hc => checkGcdUsing_sound
            (Cert.succCheck lower (checkLeaf (n + 1) cmp))
            (fun hc => succCheck_sound lower lowerSound (checkLeaf (n + 1) cmp)
              (leafSound (n + 1) cmp) hc) hc)
          hc

/-- Soundness of the leaf-free integer coprimality replay: an accepted `Cert.NoLeaves`
coprimality certificate shows that `f` and `h` are coprime. -/
private theorem checkNoLeaves_sound {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    {f h : MvPoly n Int cmp} {cert : Cert.Coprime Int Cert.NoLeaves n cmp}
    (hc : (Cert.checkOps checkNoLeaf n).coprime cmp f h cert = true) :
    CoprimeCofactors f h := by
  have hs := certCheckOps_sound checkNoLeaf
    (fun _ _ _ _ _ data _ => nomatch data) n
  exact hs.coprime cmp hc

/-- Coprimality of integer polynomials is preserved by the coefficientwise cast to rational
polynomials. -/
private theorem coprime_intModelToRat {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    {f h : MvPoly n Int cmp} (hc : CoprimeCofactors f h) :
    CoprimeCofactors (intModelToRat f) (intModelToRat h) := by
  have hfrac : CoprimeOverFraction f h :=
    coprimeOverFraction_of_coprime hc
  intro d hdf hdh
  have hdf' : ratPolyToFraction d ∣ fractionMap f := by
    rcases hdf with ⟨q, hq⟩
    refine ⟨ratPolyToFraction q, ?_⟩
    calc
      fractionMap f = ratPolyToFraction (intModelToRat f) :=
        (ratPolyToFraction_intModelToRat f).symm
      _ = ratPolyToFraction (q * d) := by rw [hq]
      _ = ratPolyToFraction q * ratPolyToFraction d :=
        ratPolyToFraction_mul q d
  have hdh' : ratPolyToFraction d ∣ fractionMap h := by
    rcases hdh with ⟨q, hq⟩
    refine ⟨ratPolyToFraction q, ?_⟩
    calc
      fractionMap h = ratPolyToFraction (intModelToRat h) :=
        (ratPolyToFraction_intModelToRat h).symm
      _ = ratPolyToFraction (q * d) := by rw [hq]
      _ = ratPolyToFraction q * ratPolyToFraction d :=
        ratPolyToFraction_mul q d
  rcases hfrac (ratPolyToFraction d) hdf' hdh' with ⟨u, hu⟩
  refine ⟨fractionPolyToRat u, ?_⟩
  calc
    d * fractionPolyToRat u =
        fractionPolyToRat (ratPolyToFraction d) * fractionPolyToRat u := by
      rw [fractionPolyToRat_ratPolyToFraction]
    _ = fractionPolyToRat (ratPolyToFraction d * u) :=
      (fractionPolyToRat_mul _ _).symm
    _ = fractionPolyToRat 1 := by rw [hu]
    _ = 1 := fractionPolyToRat_one

/-- Constants multiply as their rational coefficients: `C a * C b = C (a * b)`. -/
private theorem rat_C_mul_C {n : Nat}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (a b : Rat) :
    (C a : MvPoly n Rat cmp) * C b = C (a * b) := by
  change monomial Mono.zero a * monomial Mono.zero b = monomial Mono.zero (a * b)
  rw [monomial_mul_monomial, Mono.zero_mul]

/-- Divisibility is unaffected by a nonzero rational scalar: if `f = C s * p` with `s ≠ 0`
and `d ∣ f`, then `d ∣ p`. -/
private theorem dvd_of_rat_scale_dvd {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    {s : Rat} (hs : s ≠ 0) {p f d : MvPoly n Rat cmp}
    (hf : f = C s * p) (hdf : d ∣ f) : d ∣ p := by
  rcases hdf with ⟨q, hq⟩
  refine ⟨C s⁻¹ * q, ?_⟩
  calc
    p = 1 * p := (MvPoly.one_mul p).symm
    _ = C (s⁻¹ * s) * p := by
      rw [Rat.inv_mul_cancel s hs]
      change C 1 * p = C 1 * p
      rfl
    _ = (C s⁻¹ * C s) * p := by rw [rat_C_mul_C]
    _ = C s⁻¹ * (C s * p) := MvPoly.mul_assoc _ _ _
    _ = C s⁻¹ * f := by rw [← hf]
    _ = C s⁻¹ * (q * d) := by rw [hq]
    _ = (C s⁻¹ * q) * d := (MvPoly.mul_assoc _ _ _).symm

/-- Rational-lift replay proves coprimality of the rational inputs. -/
theorem checkRatLift_sound {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    {f h : MvPoly n Rat cmp} {lift : RatLiftCert n cmp}
    (hc : checkRatLift f h lift = true) : CoprimeCofactors f h := by
  change
    (decide (lift.scaleL ≠ 0) && decide (lift.scaleR ≠ 0) &&
      (f == C lift.scaleL * intModelToRat lift.left) &&
      (h == C lift.scaleR * intModelToRat lift.right) &&
      decide (scalarContent lift.left = 1) &&
      decide (scalarContent lift.right = 1) &&
      (Cert.checkOps (S := Int) (E := Cert.NoLeaves)
        (fun _ _ _ _ _ impossible => nomatch impossible) n).coprime
          cmp lift.left lift.right lift.cert) = true at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hscaleL, hscaleR⟩, hf⟩, hh⟩, _⟩, _⟩, hcert⟩
  have hInt : CoprimeCofactors lift.left lift.right :=
    checkNoLeaves_sound hcert
  have hRat := coprime_intModelToRat hInt
  intro d hdf hdh
  apply hRat d
  · exact dvd_of_rat_scale_dvd hscaleL hf hdf
  · exact dvd_of_rat_scale_dvd hscaleR hh hdh

/-- The `fromRat` map of a rational model sends `0` to `0`. -/
private theorem RatModel.from_zero {R : Type u} [Lean.Grind.CommRing R]
    (model : RatModel R) : model.fromRat 0 = 0 := by
  have h := model.left_inv (0 : R)
  rw [model.map_zero] at h
  exact h

/-- The `fromRat` map of a rational model sends `1` to `1`. -/
private theorem RatModel.from_one {R : Type u} [Lean.Grind.CommRing R]
    (model : RatModel R) : model.fromRat 1 = 1 := by
  have h := model.left_inv (1 : R)
  rw [model.map_one] at h
  exact h

/-- The `fromRat` map of a rational model is additive. -/
private theorem RatModel.from_add {R : Type u} [Lean.Grind.CommRing R]
    (model : RatModel R) (x y : Rat) :
    model.fromRat (x + y) = model.fromRat x + model.fromRat y := by
  apply model.injective
  rw [model.right_inv, model.map_add, model.right_inv, model.right_inv]

/-- The `fromRat` map of a rational model is multiplicative. -/
private theorem RatModel.from_mul {R : Type u} [Lean.Grind.CommRing R]
    (model : RatModel R) (x y : Rat) :
    model.fromRat (x * y) = model.fromRat x * model.fromRat y := by
  apply model.injective
  rw [model.right_inv, model.map_mul, model.right_inv, model.right_inv]

/-- Mapping a polynomial's coefficients to `Rat` by `toRat` and back by `fromRat` returns it. -/
private theorem RatModel.poly_left_inv {n : Nat} {R : Type u}
    [Lean.Grind.CommRing R] [BEq R] [LawfulBEq R]
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (model : RatModel R) (p : MvPoly n R cmp) :
    mapCoeffs model.fromRat (mapCoeffs model.toRat p) = p := by
  apply ext
  intro m
  rw [coeff_mapCoeffs model.from_zero,
    coeff_mapCoeffs model.map_zero, model.left_inv]

/-- Soundness of a rational leaf: if its replay over `Rat` succeeds, then `f` and `h` are
coprime. -/
private theorem checkRatLeaf_sound {n : Nat} {R : Type u}
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    {f h : MvPoly n R cmp} {leaf : RatLeaf R n cmp}
    (hc : checkRatLeaf f h leaf = true) : CoprimeCofactors f h := by
  have hRat : CoprimeCofactors
      (mapCoeffs leaf.model.toRat f) (mapCoeffs leaf.model.toRat h) :=
    checkRatLift_sound hc
  intro d hdf hdh
  have hdfRat : mapCoeffs leaf.model.toRat d ∣
      mapCoeffs leaf.model.toRat f := by
    rcases hdf with ⟨q, hq⟩
    refine ⟨mapCoeffs leaf.model.toRat q, ?_⟩
    calc
      mapCoeffs leaf.model.toRat f = mapCoeffs leaf.model.toRat (q * d) := by
        rw [hq]
      _ = mapCoeffs leaf.model.toRat q *
          mapCoeffs leaf.model.toRat d :=
        mapCoeffs_mul leaf.model.map_zero leaf.model.map_add
          leaf.model.map_mul q d
  have hdhRat : mapCoeffs leaf.model.toRat d ∣
      mapCoeffs leaf.model.toRat h := by
    rcases hdh with ⟨q, hq⟩
    refine ⟨mapCoeffs leaf.model.toRat q, ?_⟩
    calc
      mapCoeffs leaf.model.toRat h = mapCoeffs leaf.model.toRat (q * d) := by
        rw [hq]
      _ = mapCoeffs leaf.model.toRat q *
          mapCoeffs leaf.model.toRat d :=
        mapCoeffs_mul leaf.model.map_zero leaf.model.map_add
          leaf.model.map_mul q d
  rcases hRat (mapCoeffs leaf.model.toRat d) hdfRat hdhRat with ⟨u, hu⟩
  refine ⟨mapCoeffs leaf.model.fromRat u, ?_⟩
  have hback := congrArg (mapCoeffs leaf.model.fromRat) hu
  rw [mapCoeffs_mul leaf.model.from_zero leaf.model.from_add
      leaf.model.from_mul,
    mapCoeffs_one leaf.model.from_zero leaf.model.from_one,
    leaf.model.poly_left_inv] at hback
  exact hback

/-- Rational leaf replay is sound at every arity and monomial order. -/
private theorem ratLeaves_sound {R : Type u}
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    :
    (n : Nat) → (cmp : Mono n → Mono n → Ordering) →
      [IsMonomialOrder cmp] →
      ∀ {f h : MvPoly n R cmp} {leaf : RatLeaf R n cmp},
        checkRatLeaf f h leaf = true → CoprimeCofactors f h := by
  intro _ _ _ _ _ _ hc
  exact checkRatLeaf_sound hc

/-- Simultaneous checker soundness: recursive coprimality replay. -/
theorem checkCoprime_sound {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R] [IsMonomialOrder cmp]
    {f h : MvPoly n R cmp} {cert : CoprimeCert n R cmp}
    (hc : checkCoprime f h cert = true) : CoprimeCofactors f h := by
  have hs := certCheckOps_sound
    (fun n cmp _ => checkRatLeaf (n := n) (cmp := cmp))
    (ratLeaves_sound (R := R)) n
  apply hs.coprime cmp
  rw [← checkOps_eq (R := R) n]
  exact hc

/-- Simultaneous checker soundness: a content fold is both a common divisor
and greatest among common divisors. -/
theorem checkContent_sound {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R] [IsMonomialOrder cmp]
    {coeffs : List (MvPoly n R cmp)} {cert : ContentCert n R cmp}
    (hc : checkContent coeffs cert = true) :
    (∀ q ∈ coeffs, cert.value ∣ q) ∧
      ∀ d, (∀ q ∈ coeffs, d ∣ q) → d ∣ cert.value := by
  have hs := certCheckOps_sound
    (fun n cmp _ => checkRatLeaf (n := n) (cmp := cmp))
    (ratLeaves_sound (R := R)) n
  apply hs.content cmp
  rw [← checkOps_eq (R := R) n]
  exact hc

/-- Simultaneous checker soundness: exact cofactors, normalization, and
coprimality. -/
theorem checkGcd_sound {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R] [IsMonomialOrder cmp]
    {f h : MvPoly n R cmp} {cert : GcdCert n R cmp}
    (hc : checkGcd f h cert = true) :
    CheckedGcdResult f h cert.gcd cert.cofL cert.cofR := by
  cases n with
  | zero =>
      simp only [checkGcd, checkGcdUsing, Bool.and_eq_true,
        beq_iff_eq] at hc
      exact ⟨hc.1.1.1.symm, hc.1.1.2.symm, hc.1.2,
        checkCoprime_sound hc.2⟩
  | succ n =>
      simp only [checkGcd, checkGcdUsing, Bool.and_eq_true,
        beq_iff_eq] at hc
      exact ⟨hc.1.1.1.symm, hc.1.1.2.symm, hc.1.2,
        checkCoprime_sound hc.2⟩

/-- Separate gcd-domain cancellation turns checked coprime cofactors into
maximality. -/
theorem CheckedGcdResult.greatest {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [GcdOps R] [IsMonomialOrder cmp]
    [CoprimeCancelLaws (MvPoly n R cmp)]
    {f h g cofL cofR : MvPoly n R cmp}
    (hc : CheckedGcdResult f h g cofL cofR) :
    ∀ d, d ∣ f → d ∣ h → d ∣ g := by
  intro d hdf hdh
  rcases hc with ⟨hf, hh, _, hcop⟩
  rw [hf] at hdf
  rw [hh] at hdh
  exact CoprimeCancelLaws.cancel_coprime g cofL cofR d hcop hdf hdh

/-- Full semantic payload of an accepted certificate. -/
theorem checkGcd_greatest {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] [LawfulGcdOps R] [IsMonomialOrder cmp]
    [CoprimeCancelLaws (MvPoly n R cmp)]
    {f h : MvPoly n R cmp} {cert : GcdCert n R cmp}
    (hc : checkGcd f h cert = true) :
    IsGcdCertResult f h cert.gcd cert.cofL cert.cofR := by
  exact ⟨checkGcd_sound hc, (checkGcd_sound hc).greatest⟩

end Hex.MvPoly
