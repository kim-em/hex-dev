/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvFactor.Kronecker
public import HexMvHensel.Complete

@[expose] public section
set_option backward.proofsInPublic true

/-!
Laws of mixed-radix Kronecker substitution.

Inside the degree box, the mixed-radix encoding is injective and decoded by
`decodeExponentWith?`; Kronecker substitution is multiplicative and preserves
the coefficients of polynomials supported in the box.
-/

namespace Hex.MvFactor

open Hex
open Hex.MvPoly

/-! # Mixed-radix arithmetic -/

/-- A monomial lies in the degree box. -/
def InBox {n : Nat} (d : Fin n → Nat) (m : Mono n) : Prop :=
  ∀ i : Fin n, m[i] ≤ d i

/-- A product fold with initial value `c` is `c` times the fold from `1`. -/
private theorem foldl_mul_one (l : List Nat) (c : Nat) :
    l.foldl (· * ·) c = c * l.foldl (· * ·) 1 := by
  induction l generalizing c with
  | nil => simp
  | cons b l ih =>
      simp only [List.foldl_cons]
      rw [ih (c * b), ih (1 * b), Nat.one_mul, Nat.mul_assoc]

/-- The `i`-th running product is the fold of the first `i` bases. -/
theorem getElem_prefixProducts (bases : List Nat) (weight i : Nat)
    (h : i < (prefixProducts bases weight).length) :
    (prefixProducts bases weight)[i] = (bases.take i).foldl (· * ·) weight := by
  induction bases generalizing weight i with
  | nil => simp [prefixProducts] at h
  | cons base bases ih =>
      cases i with
      | zero => simp [prefixProducts]
      | succ i => simp [prefixProducts, ih]

/-- The `i`-th mixed-radix weight is the product of the bases `d j + 1` for `j < i`. -/
theorem radixWeights_get {n : Nat} (d : Fin n → Nat) (i : Fin n) :
    (radixWeights d)[i] =
      ((List.ofFn fun j => d j + 1).take i).foldl (· * ·) 1 := by
  simp only [radixWeights, Fin.getElem_fin, Vector.getElem_mk, List.getElem_toArray,
    Hex.Vector.ofFn'_eq_ofFn, Vector.toList_ofFn]
  exact getElem_prefixProducts _ _ _ _

/-- The first mixed-radix weight is `1`. -/
theorem radixWeights_zero {n : Nat} (d : Fin (n + 1) → Nat) :
    (radixWeights d)[(0 : Fin (n + 1))] = 1 := by
  rw [radixWeights_get]
  simp

/-- Mixed-radix weights after the first are `d 0 + 1` times the weights of the remaining
coordinates, the recursion used for induction on the arity. -/
theorem radixWeights_succ {n : Nat} (d : Fin (n + 1) → Nat) (i : Fin n) :
    (radixWeights d)[i.succ] =
      (d 0 + 1) * (radixWeights fun j : Fin n => d j.succ)[i] := by
  rw [radixWeights_get, radixWeights_get, List.ofFn_succ]
  simp only [Fin.val_succ, List.take_succ_cons, List.foldl_cons]
  rw [foldl_mul_one, Nat.one_mul]

/-- The box size `∏ (d i + 1)` splits off the factor `d 0 + 1` of the first coordinate. -/
theorem radixSize_succ {n : Nat} (d : Fin (n + 1) → Nat) :
    radixSize d = (d 0 + 1) * radixSize fun j : Fin n => d j.succ := by
  unfold radixSize
  rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
  have h : ∀ (l : List (Fin n)) (c : Nat),
      l.foldl (fun size i => size * (d i.succ + 1)) c =
        c * l.foldl (fun size i => size * (d i.succ + 1)) 1 := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
        intro c
        simp only [List.foldl_cons]
        rw [ih (c * _), ih (1 * _), Nat.one_mul, Nat.mul_assoc]
  rw [h, Nat.one_mul]

/-- A sum fold with initial value `c` is `c` plus the fold from `0`. -/
private theorem foldl_add_nat {α : Type} (g : α → Nat) (l : List α) (c : Nat) :
    l.foldl (fun acc t => acc + g t) c = c + l.foldl (fun acc t => acc + g t) 0 := by
  induction l generalizing c with
  | nil => simp
  | cons t l ih =>
      simp only [List.foldl_cons]
      rw [ih (c + g t), ih (0 + g t)]
      omega

/-- A constant factor pulls out of a sum fold. -/
private theorem foldl_add_nat_mul {α : Type} (g : α → Nat) (l : List α) (c : Nat) :
    l.foldl (fun acc t => acc + c * g t) 0 = c * l.foldl (fun acc t => acc + g t) 0 := by
  induction l with
  | nil => simp
  | cons t l ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_nat _ l (c * g t), foldl_add_nat _ l (g t), ih,
        Nat.mul_add]

/-- The Kronecker exponent of `m` is its first coordinate plus `d 0 + 1` times the exponent
of the remaining coordinates, the usual mixed-radix (Horner) recursion. -/
theorem kronExponent_succ {n : Nat} (d : Fin (n + 1) → Nat) (m : Mono (n + 1)) :
    kronExponentWith (radixWeights d) m =
      m[(0 : Fin (n + 1))] + (d 0 + 1) *
        kronExponentWith (radixWeights fun j : Fin n => d j.succ) (Mono.dropHead m) := by
  unfold kronExponentWith
  rw [List.finRange_succ, List.foldl_cons, List.foldl_map, foldl_add_nat,
    ← foldl_add_nat_mul]
  simp only [Mono.degreeOf, radixWeights_zero, radixWeights_succ,
    Mono.getElem_dropHead]
  congr 1
  · simp
  · apply List.foldl_congr
    intro acc i _
    rw [Nat.mul_left_comm]

/-- On the degree box, digit `i` of the Kronecker exponent in mixed radix `d + 1` recovers
the exponent `m[i]`. -/
theorem kronExponent_decode : ∀ {n : Nat} (d : Fin n → Nat) (m : Mono n),
    InBox d m → ∀ i : Fin n,
      kronExponentWith (radixWeights d) m / (radixWeights d)[i] % (d i + 1) = m[i]
  | 0, _, _, _, i => Fin.elim0 i
  | n + 1, d, m, hm, i => by
      rw [kronExponent_succ]
      have h0 : m[(0 : Fin (n + 1))] < d 0 + 1 := Nat.lt_succ_of_le (hm 0)
      refine Fin.cases ?_ ?_ i
      · rw [radixWeights_zero, Nat.div_one, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt h0]
      · intro j
        rw [radixWeights_succ, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h0, Nat.zero_add]
        have htail : InBox (fun j : Fin n => d j.succ) (Mono.dropHead m) := by
          intro k
          rw [Mono.getElem_dropHead]
          exact hm k.succ
        have := kronExponent_decode (fun j : Fin n => d j.succ) _ htail j
        rw [Mono.getElem_dropHead] at this
        exact this

/-- The Kronecker exponent of a monomial in the degree box is less than the box size, so
the image of a box-supported polynomial has degree below `radixSize d`. -/
theorem kronExponent_lt : ∀ {n : Nat} (d : Fin n → Nat) (m : Mono n),
    InBox d m → kronExponentWith (radixWeights d) m < radixSize d
  | 0, _, _, _ => by simp [kronExponentWith, radixSize]
  | n + 1, d, m, hm => by
      rw [kronExponent_succ, radixSize_succ]
      have htail : InBox (fun j : Fin n => d j.succ) (Mono.dropHead m) := by
        intro k
        rw [Mono.getElem_dropHead]
        exact hm k.succ
      have ih := kronExponent_lt _ _ htail
      have h0 := hm 0
      have : (d 0 + 1) * (kronExponentWith (radixWeights fun j : Fin n => d j.succ)
          (Mono.dropHead m) + 1) ≤ (d 0 + 1) * radixSize fun j : Fin n => d j.succ :=
        Nat.mul_le_mul_left _ ih
      rw [Nat.mul_add] at this
      omega

/-- Decoding the Kronecker exponent of a monomial in the degree box returns that monomial. -/
theorem decode_kronExponent {n : Nat} (d : Fin n → Nat) (m : Mono n)
    (hm : InBox d m) :
    decodeExponentWith? d (radixWeights d) (radixSize d)
      (kronExponentWith (radixWeights d) m) = some m := by
  unfold decodeExponentWith?
  simp only [kronExponent_lt d m hm, ite_true]
  congr 1
  apply Vector.ext
  intro i hi
  simp only [Hex.Vector.ofFn'_eq_ofFn, Vector.getElem_ofFn]
  exact kronExponent_decode d m hm ⟨i, hi⟩

/-- The Kronecker exponent map is injective on the degree box, so distinct monomials of a
box-supported polynomial do not collide in its image. -/
theorem kronExponent_inj {n : Nat} (d : Fin n → Nat) {a b : Mono n}
    (ha : InBox d a) (hb : InBox d b)
    (h : kronExponentWith (radixWeights d) a = kronExponentWith (radixWeights d) b) :
    a = b := by
  have := decode_kronExponent d a ha
  rw [h, decode_kronExponent d b hb] at this
  exact (Option.some.inj this).symm

/-! # Kronecker substitution as evaluation -/

section Subst

variable {n : Nat} {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]

/-- The substituted variables `x_i = z ^ w_i`. -/
def kronPoint (w : Vector Nat n) : Fin n → ZPoly :=
  fun i => DensePoly.monomial w[i] 1

/-- A constant dense polynomial is the degree-zero monomial with that coefficient. -/
theorem denseC_eq_monomial (c : Int) : DensePoly.C c = DensePoly.monomial 0 c := by
  apply DensePoly.ext_coeff
  intro k
  rw [DensePoly.coeff_C, DensePoly.coeff_monomial]

/-- Scaling the monic monomial `z ^ e` by `c` gives the monomial `c * z ^ e`. -/
theorem denseC_mul_monomial (c : Int) (e : Nat) :
    DensePoly.C c * DensePoly.monomial e 1 = DensePoly.monomial e c := by
  rw [denseC_eq_monomial, DensePoly.monomial_mul_monomial, Nat.zero_add, Int.mul_one]

/-- The constant embedding `Int → ZPoly` is multiplicative. -/
theorem denseC_mul (a b : Int) :
    DensePoly.C (a * b) = DensePoly.C a * DensePoly.C b := by
  rw [denseC_eq_monomial, denseC_eq_monomial, denseC_eq_monomial, DensePoly.monomial_mul_monomial]

/-- The constant embedding `Int → ZPoly` is additive. -/
theorem denseC_add (a b : Int) :
    DensePoly.C (a + b) = DensePoly.C a + DensePoly.C b := by
  apply DensePoly.ext_coeff
  intro k
  rw [DensePoly.coeff_add_semiring, DensePoly.coeff_C, DensePoly.coeff_C,
    DensePoly.coeff_C]
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ite_false]
    rfl

/-- The constant embedding sends `0` to the zero polynomial. -/
theorem denseC_zero : DensePoly.C (0 : Int) = 0 := by
  apply DensePoly.ext_coeff
  intro k
  rw [DensePoly.coeff_C, DensePoly.coeff_zero]
  by_cases hk : k = 0 <;> simp [hk] <;> rfl

/-- The polynomial `1` is the degree-zero monomial with coefficient `1`. -/
theorem one_eq_monomial : (1 : ZPoly) = DensePoly.monomial 0 1 := by
  rw [← denseC_eq_monomial]
  rfl

/-- Powers of the monic monomial `z ^ e` are `z ^ (k * e)`. -/
private theorem pow_monomial (e k : Nat) :
    (DensePoly.monomial e (1 : Int)) ^ k = DensePoly.monomial (k * e) 1 := by
  induction k with
  | zero => rw [Lean.Grind.Semiring.pow_zero, Nat.zero_mul, one_eq_monomial]
  | succ k ih =>
      rw [Lean.Grind.Semiring.pow_succ, ih, DensePoly.monomial_mul_monomial,
        Nat.succ_mul, Int.mul_one]

/-- Evaluating a monomial at the substitution `x_i = z ^ w_i` gives `z` raised to its
Kronecker exponent. -/
theorem prod_kronPoint (w : Vector Nat n) (m : Mono n) :
    Mono.prod (kronPoint w) m = DensePoly.monomial (kronExponentWith w m) 1 := by
  unfold Mono.prod kronExponentWith
  have h : ∀ (l : List (Fin n)) (s : Nat),
      l.foldl (fun acc i => acc * Mono.powBySq (kronPoint w i) m[i])
          (DensePoly.monomial s 1) =
        DensePoly.monomial
          (l.foldl (fun e i => e + Mono.degreeOf i m * w[i]) s) 1 := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons i l ih =>
        intro s
        simp only [List.foldl_cons]
        rw [Mono.powBySq_eq_pow, kronPoint, pow_monomial,
          DensePoly.monomial_mul_monomial, Int.mul_one, ih]
        rfl
  rw [one_eq_monomial, h]

/-- Kronecker substitution is evaluation at the substituted variables. -/
theorem kronWith_eq_eval₂ (w : Vector Nat n) (p : MvPoly n Int cmp) :
    kronWith w p = MvPoly.eval₂ DensePoly.C (kronPoint w) p := by
  unfold kronWith MvPoly.eval₂
  congr
  funext acc m c
  rw [prod_kronPoint, denseC_mul_monomial]

/-- A sum over all pairs of a product is the product of the two sums. -/
private theorem foldl_add_pairs {α β : Type} (xs : List α) (ys : List β)
    (g : α → ZPoly) (h : β → ZPoly) :
    (xs.flatMap fun x => ys.map fun y => (x, y)).foldl
        (fun acc t => acc + g t.1 * h t.2) 0 =
      xs.foldl (fun acc x => acc + g x) 0 *
        ys.foldl (fun acc y => acc + h y) 0 := by
  induction xs with
  | nil =>
      simp only [List.flatMap_nil, List.foldl_nil]
      exact (Lean.Grind.Semiring.zero_mul _).symm
  | cons x xs ih =>
      rw [List.flatMap_cons, List.foldl_append, List.foldl_add_eq_add_foldl _ _
        (List.foldl _ 0 _), ih, List.foldl_map]
      dsimp only
      rw [List.foldl_add_mul_left_zero, List.foldl_cons,
        List.foldl_add_eq_add_foldl _ _ (0 + g x)]
      grind

/-- Kronecker substitution is multiplicative, so factorizations of `p` map to
factorizations of its image. -/
theorem kronWith_mul (w : Vector Nat n) (p q : MvPoly n Int cmp) :
    kronWith w (p * q) = kronWith w p * kronWith w q := by
  rw [kronWith_eq_eval₂, kronWith_eq_eval₂, kronWith_eq_eval₂]
  let pairs := p.termsList.flatMap fun pt => q.termsList.map fun qt => (pt, qt)
  have hmul : p * q = MvPoly.ofTerms (pairs.map fun t =>
      (Mono.mul t.1.1 t.2.1, t.1.2 * t.2.2)) := by
    change MvPoly.mul p q = _
    rw [MvPoly.mul_eq_ofTerms]
    simp only [DenseMul.products, pairs, List.map_flatMap, List.map_map]
    rfl
  rw [hmul, MvPoly.eval₂_ofTerms DensePoly.C (kronPoint w) denseC_zero denseC_add,
    MvPoly.eval₂_eq, MvPoly.eval₂_eq, List.foldl_map]
  have hcongr :
      pairs.foldl (fun acc t =>
          acc + DensePoly.C (t.1.2 * t.2.2) *
            Mono.prod (kronPoint w) (Mono.mul t.1.1 t.2.1)) 0 =
        pairs.foldl (fun acc t =>
          acc + (DensePoly.C t.1.2 * Mono.prod (kronPoint w) t.1.1) *
            (DensePoly.C t.2.2 * Mono.prod (kronPoint w) t.2.1)) 0 := by
    apply List.foldl_congr
    intro acc t _
    rw [Mono.prod_mul, denseC_mul]
    grind
  rw [hcongr]
  exact foldl_add_pairs p.termsList q.termsList
    (fun pt => DensePoly.C pt.2 * Mono.prod (kronPoint w) pt.1)
    (fun qt => DensePoly.C qt.2 * Mono.prod (kronPoint w) qt.1)

/-- Kronecker substitution sends a constant to the same constant. -/
theorem kronWith_C (w : Vector Nat n) (c : Int) :
    kronWith w (MvPoly.C c : MvPoly n Int cmp) = DensePoly.C c := by
  rw [kronWith_eq_eval₂, MvPoly.eval₂_eq, MvPoly.termsList_C]
  by_cases hc : c = 0
  · rw [ite_eq_left hc, hc, denseC_zero]
    rfl
  · rw [ite_eq_right hc]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [prod_kronPoint]
    have : kronExponentWith w (Mono.zero : Mono n) = 0 := by
      unfold kronExponentWith
      apply List.foldl_add_eq_self
      intro i _
      have hz := Mono.getElem_zero (n := n) i
      simp only [Fin.getElem_fin] at hz
      simp [Mono.degreeOf, hz]
    rw [this, ← one_eq_monomial]
    grind

/-- Taking coefficient `e` commutes with a sum fold. -/
private theorem coeff_foldl {α : Type} (l : List α) (F : α → ZPoly) (z : ZPoly)
    (e : Nat) :
    (l.foldl (fun acc t => acc + F t) z).coeff e =
      l.foldl (fun acc t => acc + (F t).coeff e) (z.coeff e) := by
  induction l generalizing z with
  | nil => rfl
  | cons t l ih =>
      rw [List.foldl_cons, List.foldl_cons, ih, DensePoly.coeff_add_semiring]

/-- Kronecker substitution as a sum of monomials over the support. -/
theorem coeff_kronWith (w : Vector Nat n) (p : MvPoly n Int cmp) (e : Nat) :
    (kronWith w p).coeff e =
      p.monomials.foldl (fun acc m =>
        acc + if e = kronExponentWith w m then MvPoly.coeff m p else 0) 0 := by
  rw [kronWith_eq_eval₂, MvPoly.eval₂_eq_foldl_monomials, coeff_foldl]
  apply List.foldl_congr
  intro acc m _
  rw [prod_kronPoint, denseC_mul_monomial, DensePoly.coeff_monomial]
  rfl

/-- Every supported monomial lies in the degree box. -/
def BoxSupp (d : Fin n → Nat) (p : MvPoly n Int cmp) : Prop :=
  ∀ m ∈ p.monomials, InBox d m

/-- For a box-supported polynomial, the coefficient of the image at the Kronecker exponent
of a box monomial `m` is the coefficient of `m`; no other monomial contributes. -/
theorem coeff_kron_box (d : Fin n → Nat) {p : MvPoly n Int cmp}
    (hp : BoxSupp d p) {m : Mono n} (hm : InBox d m) :
    (kronWith (radixWeights d) p).coeff (kronExponentWith (radixWeights d) m) =
      MvPoly.coeff m p := by
  rw [coeff_kronWith]
  have hcongr : ∀ m' ∈ p.monomials,
      (if kronExponentWith (radixWeights d) m = kronExponentWith (radixWeights d) m'
        then MvPoly.coeff m' p else 0) =
      (if m' = m then MvPoly.coeff m' p else 0) := by
    intro m' hm'
    by_cases hmm : m' = m
    · subst hmm
      simp
    · rw [ite_eq_right hmm, ite_eq_right]
      intro he
      exact hmm (kronExponent_inj d (hp m' hm') hm he.symm)
  rw [List.foldl_add_congr _ _ _ 0 hcongr]
  by_cases hmem : m ∈ p.monomials
  · rw [List.foldl_add_single _ 0 m _ hmem (MvPoly.monomials_nodup p)]
    exact Lean.Grind.AddCommMonoid.zero_add _
  · rw [List.foldl_add_eq_self, MvPoly.coeff_eq_zero_of_not_mem m p hmem]
    intro m' hm'
    rw [ite_eq_right]
    intro h
    subst h
    exact hmem hm'

/-- A coefficient of the Kronecker image vanishes at any exponent that is the Kronecker
exponent of no supported monomial. -/
theorem coeff_kron_off (w : Vector Nat n) (p : MvPoly n Int cmp) {e : Nat}
    (he : ∀ m ∈ p.monomials, kronExponentWith w m ≠ e) :
    (kronWith w p).coeff e = 0 := by
  rw [coeff_kronWith]
  apply List.foldl_add_eq_self
  intro m hm
  rw [ite_eq_right (fun h => he m hm h.symm)]

end Subst

/-! # Decoding a Kronecker image -/

section Decode

variable {n : Nat} {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]

/-- Dense polynomial with coefficient list `cs` shifted to start at `e`. -/
def shiftSum : Nat → List Int → ZPoly
  | _, [] => 0
  | e, c :: cs => DensePoly.monomial e c + shiftSum (e + 1) cs

/-- Coefficient `j` of `shiftSum e cs` is `cs[j - e]` for `j ≥ e` and zero below `e`. -/
theorem coeff_shiftSum : ∀ (e : Nat) (cs : List Int) (j : Nat),
    (shiftSum e cs).coeff j = if e ≤ j then cs.getD (j - e) 0 else 0
  | e, [], j => by
      rw [shiftSum, DensePoly.coeff_zero]
      split <;> simp <;> rfl
  | e, c :: cs, j => by
      rw [shiftSum, DensePoly.coeff_add_semiring, coeff_shiftSum,
        DensePoly.coeff_monomial]
      by_cases hje : j = e
      · subst hje
        rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (Nat.le_refl _),
          Nat.sub_self, List.getD_cons_zero]
        exact Lean.Grind.AddCommMonoid.add_zero _
      · rw [ite_eq_right hje]
        by_cases hej : e + 1 ≤ j
        · rw [ite_eq_left hej, ite_eq_left (by omega)]
          have : j - e = (j - (e + 1)) + 1 := by omega
          rw [this, List.getD_cons_succ]
          exact Lean.Grind.AddCommMonoid.zero_add _
        · rw [ite_eq_right hej, ite_eq_right (by omega)]
          rfl

/-- A dense polynomial is the shifted sum of its own coefficient list starting at `0`. -/
theorem shiftSum_toList (P : ZPoly) : shiftSum 0 P.toArray.toList = P := by
  apply DensePoly.ext_coeff
  intro j
  rw [coeff_shiftSum, ite_eq_left (Nat.zero_le _), Nat.sub_zero,
    ← DensePoly.toList_getD_eq_coeff]
  rfl

/-- The Kronecker image of a polynomial built from a term list is the sum of the monomials
`c * z ^ e`, where `e` is the Kronecker exponent of each term's monomial. -/
theorem kronWith_ofTerms (w : Vector Nat n) (L : List (Mono n × Int)) :
    kronWith w (MvPoly.ofTerms L : MvPoly n Int cmp) =
      L.foldl (fun acc t => acc + DensePoly.monomial (kronExponentWith w t.1) t.2) 0 := by
  rw [kronWith_eq_eval₂, MvPoly.eval₂_ofTerms DensePoly.C (kronPoint w) denseC_zero denseC_add]
  apply List.foldl_congr
  intro acc t _
  rw [prod_kronPoint, denseC_mul_monomial]

/-- The initial value pulls out of the monomial sum that builds a Kronecker image. -/
private theorem foldl_monomial_init {n : Nat} (w : Vector Nat n)
    (L : List (Mono n × Int)) (z : ZPoly) :
    L.foldl (fun acc t => acc + DensePoly.monomial (kronExponentWith w t.1) t.2) z =
      z + L.foldl (fun acc t => acc + DensePoly.monomial (kronExponentWith w t.1) t.2) 0 :=
  List.foldl_add_eq_add_foldl _ _ _

/-- Correctness of the decoding loop: if every nonzero coefficient sits at the Kronecker
exponent of some box monomial, decoding succeeds and the decoded terms lie in the box and
re-encode to the shifted coefficient list. -/
theorem unKronAux_spec (d : Fin n → Nat) :
    ∀ (cs : List Int) (e : Nat) (terms : List (Mono n × Int)),
      (∀ k (hk : k < cs.length), cs[k] ≠ 0 →
        ∃ m, InBox d m ∧ kronExponentWith (radixWeights d) m = e + k) →
      ∃ L : List (Mono n × Int),
        unKronAux (cmp := cmp) d (radixWeights d) (radixSize d) e cs terms =
          some (MvPoly.ofTerms (terms.reverse ++ L)) ∧
        (∀ t ∈ L, InBox d t.1) ∧
        L.foldl (fun acc t =>
          acc + DensePoly.monomial (kronExponentWith (radixWeights d) t.1) t.2) 0 =
          shiftSum e cs
  | [], e, terms, _ => ⟨[], by simp [unKronAux], by simp, rfl⟩
  | c :: cs, e, terms, h => by
      have htail : ∀ k (hk : k < cs.length), cs[k] ≠ 0 →
          ∃ m, InBox d m ∧ kronExponentWith (radixWeights d) m = (e + 1) + k := by
        intro k hk hck
        obtain ⟨m, hm, hme⟩ := h (k + 1) (by simp; omega) (by simpa using hck)
        exact ⟨m, hm, by omega⟩
      by_cases hc : c = 0
      · obtain ⟨L, hL, hbox, hsum⟩ := unKronAux_spec d cs (e + 1) terms htail
        refine ⟨L, ?_, hbox, ?_⟩
        · rw [unKronAux, ite_eq_left hc]
          exact hL
        · rw [hsum, shiftSum, hc, DensePoly.monomial_zero]
          exact (Lean.Grind.AddCommMonoid.zero_add _).symm
      · obtain ⟨m, hm, hme⟩ := h 0 (by simp) (by simpa using hc)
        obtain ⟨L, hL, hbox, hsum⟩ :=
          unKronAux_spec d cs (e + 1) ((m, c) :: terms) htail
        refine ⟨(m, c) :: L, ?_, ?_, ?_⟩
        · rw [unKronAux, ite_eq_right hc]
          rw [Nat.add_zero] at hme
          rw [← hme, decode_kronExponent d m hm]
          simp only
          rw [hme, hL]
          simp
        · intro t ht
          rcases List.mem_cons.mp ht with ht | ht
          · subst ht
            exact hm
          · exact hbox t ht
        · rw [List.foldl_cons, foldl_monomial_init, hsum, shiftSum]
          rw [Nat.add_zero] at hme
          rw [hme]
          exact congrArg (· + shiftSum (e + 1) cs)
            (Lean.Grind.AddCommMonoid.zero_add _)

/-- Polynomials supported in the degree box are recovered from their
Kronecker image. -/
theorem unKron_kron (d : Fin n → Nat) {p : MvPoly n Int cmp} (hp : BoxSupp d p) :
    unKronWith? (cmp := cmp) d (radixWeights d) (radixSize d)
      (kronWith (radixWeights d) p) = some p := by
  have hsupp : ∀ k (hk : k < (kronWith (radixWeights d) p).toArray.toList.length),
      (kronWith (radixWeights d) p).toArray.toList[k] ≠ 0 →
        ∃ m, InBox d m ∧ kronExponentWith (radixWeights d) m = 0 + k := by
    intro k hk hck
    apply Classical.byContradiction
    intro hno
    apply hck
    have hcoeff : (kronWith (radixWeights d) p).coeff k = 0 := by
      apply coeff_kron_off
      intro m hm he
      exact hno ⟨m, hp m hm, by omega⟩
    rw [← hcoeff, ← DensePoly.toList_getD_eq_coeff]
    simp [DensePoly.toList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  obtain ⟨L, hL, hbox, hsum⟩ := unKronAux_spec (cmp := cmp) d _ 0 [] hsupp
  rw [shiftSum_toList] at hsum
  simp only [List.reverse_nil, List.nil_append] at hL
  have hboxL : BoxSupp d (MvPoly.ofTerms L : MvPoly n Int cmp) := by
    intro m hm
    rw [MvPoly.mem_monomials_iff, MvPoly.coeff_ofTerms] at hm
    apply Classical.byContradiction
    intro hnot
    apply hm
    apply List.foldl_add_eq_self
    · intro t ht
      rw [List.mem_filter] at ht
      exfalso
      have := hbox t ht.1
      rw [decide_eq_true_eq.mp ht.2] at this
      exact hnot this
  have hk : kronWith (radixWeights d) (MvPoly.ofTerms L : MvPoly n Int cmp) =
      kronWith (radixWeights d) p := by
    rw [kronWith_ofTerms, hsum]
  have heq : (MvPoly.ofTerms L : MvPoly n Int cmp) = p := by
    apply MvPoly.ext
    intro m
    by_cases hm : InBox d m
    · rw [← coeff_kron_box d hboxL hm, hk, coeff_kron_box d hp hm]
    · rw [MvPoly.coeff_eq_zero_of_not_mem m _ (fun h => hm (hboxL m h)),
        MvPoly.coeff_eq_zero_of_not_mem m _ (fun h => hm (hp m h))]
  unfold unKronWith?
  rw [hL]
  simp only
  rw [heq]
  simp

end Decode

/-! # Factorization through irreducible integer polynomials -/

section Factor

/-- The product selected by an exponent vector. -/
def kronProd : List (ZPoly × Nat) → List Nat → ZPoly
  | entry :: entries, k :: ks => zPow entry.1 k * kronProd entries ks
  | _, _ => 1

/-- On exponent vectors of the right length, the executable `candidateProduct?` computes
`kronProd`. -/
theorem candidateProduct?_eq : ∀ (uni : List (ZPoly × Nat)) (ks : List Nat),
    ks.length = uni.length → candidateProduct? uni ks = some (kronProd uni ks)
  | [], [], _ => rfl
  | _ :: entries, _ :: ks, h => by
      rw [candidateProduct?, candidateProduct?_eq entries ks (by simpa using h)]
      rfl

/-- Every enumerated exponent vector has one entry per univariate factor. -/
theorem length_of_mem_exponentVectors : ∀ {uni : List (ZPoly × Nat)}
    {ks : List Nat}, ks ∈ exponentVectors uni → ks.length = uni.length
  | [], ks, h => by
      simp [exponentVectors] at h
      subst h
      rfl
  | _ :: entries, ks, h => by
      simp only [exponentVectors, List.mem_flatMap, List.mem_map] at h
      obtain ⟨_, _, rest, hrest, rfl⟩ := h
      simp [length_of_mem_exponentVectors hrest]

/-- The product of a univariate factorization is its scalar times `kronProd` at the full
multiplicities. -/
theorem uniProduct_eq (scalar : Int) (uni : List (ZPoly × Nat)) :
    uniProduct scalar uni =
      DensePoly.C scalar * kronProd uni (uni.map Prod.snd) := by
  unfold uniProduct
  have h : ∀ (l : List (ZPoly × Nat)) (acc : ZPoly),
      l.foldl (fun product entry => product * zPow entry.1 entry.2) acc =
        acc * kronProd l (l.map Prod.snd) := by
    intro l
    induction l with
    | nil => intro acc; exact (Lean.Grind.Semiring.mul_one acc).symm
    | cons entry l ih =>
        intro acc
        rw [List.foldl_cons, ih, List.map_cons, kronProd]
        grind
  exact h uni _

/-- The left factor of a nonzero product is nonzero. -/
private theorem zpoly_ne_zero_of_mul {A B : ZPoly} (h : A * B ≠ 0) : A ≠ 0 := by
  intro hA
  apply h
  rw [hA, DensePoly.zero_mul]

/-- Cancellation of a nonzero left factor in `ZPoly`, which has no zero divisors. -/
theorem zpoly_cancel {F A B : ZPoly} (hF : F ≠ 0) (h : F * A = F * B) :
    A = B := by
  have h0 : F * (A - B) = 0 := by grind
  rcases GcdDomainLaws.no_zero_div F (A - B) h0 with h1 | h1
  · exact absurd h1 hF
  · grind

/-- An irreducible integer polynomial is nonzero. -/
theorem irred_ne_zero {F : ZPoly} (h : MvHensel.Irred F) : F ≠ 0 := by
  intro hF
  apply h.2 0 0 (by rw [hF, DensePoly.zero_mul]) |>.elim
  · rintro ⟨u, hu⟩
    rw [DensePoly.zero_mul] at hu
    exact h.1 ⟨0, by rw [hF, DensePoly.zero_mul]; exact hu⟩
  · rintro ⟨u, hu⟩
    rw [DensePoly.zero_mul] at hu
    exact h.1 ⟨0, by rw [hF, DensePoly.zero_mul]; exact hu⟩

/-- Irreducible integer polynomials are prime. -/
theorem prime_of_irred {F X Y : ZPoly} (hF : MvHensel.Irred F)
    (h : ∃ R, X * Y = F * R) : (∃ X', X = F * X') ∨ (∃ Y', Y = F * Y') := by
  obtain ⟨g, hgF, hgX, hmax⟩ := GcdDomainLaws.gcd_exists F X
  obtain ⟨t, ht⟩ := (GcdDomainLaws.dvd_iff g F).mp hgF
  rcases hF.2 g t ht with ⟨u, hu⟩ | ⟨u, hu⟩
  · right
    have hcop : ∀ e : ZPoly, e ∣ F → e ∣ X → ∃ v, e * v = 1 := by
      intro e heF heX
      obtain ⟨v, hv⟩ := (GcdDomainLaws.dvd_iff e g).mp (hmax e heF heX)
      exact ⟨v * u, by rw [← hu, hv]; grind⟩
    have hdvd : F ∣ Y := by
      apply CoprimeCancelLaws.cancel_coprime Y F X F hcop
      · exact (GcdDomainLaws.dvd_iff _ _).mpr ⟨Y, by grind⟩
      · obtain ⟨R, hR⟩ := h
        exact (GcdDomainLaws.dvd_iff _ _).mpr ⟨R, by grind⟩
    exact (GcdDomainLaws.dvd_iff F Y).mp hdvd
  · left
    obtain ⟨v, hv⟩ := (GcdDomainLaws.dvd_iff g X).mp hgX
    exact ⟨u * v, by rw [hv]; have : g = F * u := by rw [ht]; grind
                     rw [this]; grind⟩

/-- Splitting a product with a power of one prime. -/
theorem split_pow {F : ZPoly} (hF : MvHensel.Irred F) :
    ∀ (e : Nat) (X Y R : ZPoly), X * Y = zPow F e * R →
      ∃ i, i ≤ e ∧ ∃ X' Y', X = zPow F i * X' ∧ Y = zPow F (e - i) * Y' ∧
        X' * Y' = R
  | 0, X, Y, R, h => ⟨0, Nat.le_refl _, X, Y, by
      refine ⟨?_, ?_, ?_⟩
      · exact (Lean.Grind.Semiring.one_mul X).symm
      · exact (Lean.Grind.Semiring.one_mul Y).symm
      · rw [h]; exact Lean.Grind.Semiring.one_mul R⟩
  | e + 1, X, Y, R, h => by
      have hF0 := irred_ne_zero hF
      have hz : zPow F (e + 1) = zPow F e * F := rfl
      rcases prime_of_irred hF ⟨zPow F e * R, by rw [h, hz]; grind⟩ with
        ⟨X1, hX1⟩ | ⟨Y1, hY1⟩
      · have h1 : X1 * Y = zPow F e * R := by
          apply zpoly_cancel hF0
          rw [← Lean.Grind.Semiring.mul_assoc, ← hX1, h, hz]
          grind
        obtain ⟨i, hi, X', Y', hX', hY', hR⟩ := split_pow hF e X1 Y R h1
        refine ⟨i + 1, by omega, X', Y', ?_, ?_, hR⟩
        · rw [hX1, hX', show zPow F (i + 1) = zPow F i * F from rfl]
          grind
        · rw [hY', show e + 1 - (i + 1) = e - i by omega]
      · have h1 : X * Y1 = zPow F e * R := by
          apply zpoly_cancel hF0
          have : F * (X * Y1) = X * Y := by rw [hY1]; grind
          rw [this, h, hz]
          grind
        obtain ⟨i, hi, X', Y', hX', hY', hR⟩ := split_pow hF e X Y1 R h1
        refine ⟨i, by omega, X', Y', hX', ?_, hR⟩
        rw [hY1, hY', show e + 1 - i = (e - i) + 1 by omega,
          show zPow F ((e - i) + 1) = zPow F (e - i) * F from rfl]
        grind

/-- A factor of a nonzero constant integer polynomial is itself constant. -/
theorem eq_C_of_mul_eq_C {X Y : ZPoly} {s : Int} (h : X * Y = DensePoly.C s)
    (hnz : X * Y ≠ 0) : X = DensePoly.C (X.coeff 0) := by
  apply MvHensel.eq_C_of_natDegree_zero
  have hX := zpoly_ne_zero_of_mul hnz
  have hY : Y ≠ 0 := by
    intro hY
    apply hnz
    rw [hY, DensePoly.mul_comm_poly X 0, DensePoly.zero_mul]
  have hsize := ZPoly.mul_size_eq_top_succ_of_nonzero X Y
    (ZPoly.size_pos_of_ne_zero X hX) (ZPoly.size_pos_of_ne_zero Y hY)
  have hC : (X * Y).natDegree = 0 := by rw [h]; exact DensePoly.natDegree_C s
  rw [DensePoly.natDegree_eq_size_sub_one] at hC ⊢
  have := ZPoly.size_pos_of_ne_zero Y hY
  omega

/-- A divisor of a product of irreducible powers is a constant times a
sub-product. -/
theorem factor_kronProd : ∀ (uni : List (ZPoly × Nat)),
    (∀ entry ∈ uni, MvHensel.Irred entry.1) →
    ∀ (X Y : ZPoly) (s : Int),
      X * Y = DensePoly.C s * kronProd uni (uni.map Prod.snd) → X * Y ≠ 0 →
      ∃ ks ∈ exponentVectors uni, ∃ c : Int,
        X = DensePoly.C c * kronProd uni ks
  | [], _, X, Y, s, h, hnz => by
      have hk : kronProd [] [] = 1 := rfl
      refine ⟨[], by simp [exponentVectors], X.coeff 0, ?_⟩
      rw [hk, Lean.Grind.Semiring.mul_one]
      apply eq_C_of_mul_eq_C (Y := Y) (s := s) _ hnz
      rw [h, List.map_nil, hk, Lean.Grind.Semiring.mul_one]
  | entry :: entries, hirr, X, Y, s, h, hnz => by
      have hF := hirr entry (List.mem_cons_self ..)
      have h' : X * Y = zPow entry.1 entry.2 *
          (DensePoly.C s * kronProd entries (entries.map Prod.snd)) := by
        rw [h, List.map_cons, kronProd]
        grind
      obtain ⟨i, hi, X', Y', hX', hY', hR⟩ := split_pow hF entry.2 X Y _ h'
      have hnz' : X' * Y' ≠ 0 := by
        intro h0
        apply hnz
        rw [hX', hY']
        have : zPow entry.1 i * X' * (zPow entry.1 (entry.2 - i) * Y') =
            zPow entry.1 i * zPow entry.1 (entry.2 - i) * (X' * Y') := by grind
        rw [this, h0]
        grind
      obtain ⟨ks, hks, c, hc⟩ := factor_kronProd entries
        (fun e he => hirr e (List.mem_cons_of_mem _ he)) X' Y' s hR hnz'
      refine ⟨i :: ks, ?_, c, ?_⟩
      · simp only [exponentVectors, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨i, by omega, ks, hks, rfl⟩
      · rw [hX', hc, kronProd]
        grind

end Factor

end Hex.MvFactor
