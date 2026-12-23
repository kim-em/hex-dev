/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Chain
public import HexMvGcd.Instances
public import HexMvPolyTheory.Kernel
public import HexPolyTheory.PolynomialEquivalence
public import HexResultant.PseudoDivMod
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Soundness of subresultant-chain certificates (`Hex.Coverings.Chain.check`).

`check_sound`: a certificate accepted for the coefficient lists of `v` and `w` returns their
resultant, `Poly.psc v w v.natDegree w.natDegree 0`.

* `den`: a packed polynomial denotes an integer polynomial in the Kronecker variable, and the
  packed operations denote ring operations (`den_add`, `den_mul`, `den_neg`).
* `den_pack`: packing a kernel list is the Kronecker substitution `kronP` of its denotation.
  `kronP_inj`: the substitution is injective on polynomials of degree below `base = 2^width` in
  every variable (`Bd`), through the base-`2^width` digits of packed exponents.
* `map_premWith` and `P_premR`: `premWith` commutes with coefficient homomorphisms, and its ring
  instance satisfies the pseudo-division identity `lc(b)^r · a = Q · b + premWith b r a`;
  `bound_premWith` bounds the degrees it reaches.
* `stepOK_sound`: an accepted step is Brown's pseudo-remainder equal to `D · next` in
  `ℤ[x₀, …, x_{k-1}]`, by `pseudoDivMod_unique`.
* `walk_run`: an accepted packed `walk` establishes the `Run` it lists, for valid inputs with
  nonempty last entries and `Lc` shorter than `Lp`. `run_sound`: the value a `Run` returns is
  the one Brown's run `subresultantAux` reads off, using exact division to identify each listed
  scale and polynomial. `start_sound`: the initial step, concluding with
  `resultantOrdered_eq_coeffMinor`.
-/

namespace Hex.Coverings.Chain

open Polynomial

/-! # Packed denotation -/

/-- The integer polynomial in the Kronecker variable denoted by a packed list. -/
noncomputable def den : Packed → ℤ[X]
  | [] => 0
  | t :: ts => C t.2 * X ^ t.1 + den ts

/-- The empty packed list denotes the zero polynomial. -/
@[simp] theorem den_nil : den [] = 0 := rfl
/-- A packed term `(e, c)` in front of `ts` contributes the monomial `c · X^e` to the
denotation. -/
@[simp] theorem den_cons (t : Nat × Int) (ts : Packed) :
    den (t :: ts) = C t.2 * X ^ t.1 + den ts := rfl

/-- Concatenating packed lists adds their denotations. -/
theorem den_append (p q : Packed) : den (p ++ q) = den p + den q := by
  induction p with
  | nil => simp
  | cons t ts ih => simp [ih, add_assoc]

/-- `Int.add a b` is `a + b`. The executable writes integer addition as `Int.add`; this rewrite
turns it back into ring notation in proofs. -/
theorem iadd (a b : Int) : Int.add a b = a + b := rfl
/-- `Int.mul a b` is `a * b`, for rewriting the coefficient products of the executable. -/
theorem imul (a b : Int) : Int.mul a b = a * b := rfl
/-- `Int.neg a` is `-a`, for rewriting the negated coefficients `neg` produces. -/
theorem ineg (a : Int) : Int.neg a = -a := rfl
/-- `Nat.add a b` is `a + b`, for rewriting the exponent sums of packed products and of
`packExp`. -/
theorem nadd (a b : Nat) : Nat.add a b = a + b := rfl

/-- For every fuel value, `mergeImpl` denotes the sum of its two inputs. While fuel remains it
combines terms of equal exponent at the heads of the lists and drops zero sums; at zero fuel it
appends the remaining terms. -/
theorem den_mergeImpl : ∀ (fuel : Nat) (p q : Packed),
    den (mergeImpl fuel p q) = den p + den q
  | _, [], q => by simp [mergeImpl]
  | _, t :: ts, [] => by simp [mergeImpl]
  | 0, t :: ts, u :: us => by simp only [mergeImpl, den_append]
  | n + 1, t :: ts, u :: us => by
    simp only [mergeImpl]
    by_cases h1 : Nat.blt u.1 t.1
    · simp only [h1, ite_true, den_cons, den_mergeImpl n ts (u :: us)]; ring
    · by_cases h2 : Nat.blt t.1 u.1
      · simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true, den_cons,
          den_mergeImpl n (t :: ts) us]; ring
      · have ht : t.1 = u.1 := by
          simp only [Nat.blt_eq, not_lt] at h1 h2; omega
        simp only [h1, h2, ite_false, Bool.false_eq_true, iadd]
        by_cases hc : t.2 + u.2 = 0
        · have hd : (Int.decEq (t.2 + u.2) 0).decide = true := by simp [hc]
          simp only [hd, ite_true]
          rw [den_mergeImpl n ts us, den_cons, den_cons, ht]
          have : C t.2 * X ^ u.1 + C u.2 * X ^ u.1 = (0 : ℤ[X]) := by
            rw [← add_mul, ← C_add, hc, C_0, zero_mul]
          linear_combination (-1 : ℤ[X]) * this
        · have hd : (Int.decEq (t.2 + u.2) 0).decide = false := by simp [hc]
          simp only [hd, Bool.false_eq_true, ite_false]
          rw [den_cons, den_mergeImpl n ts us, den_cons, den_cons, ht, C_add]
          ring

/-- Merging two packed lists denotes the sum of their denotations. -/
theorem den_merge (fuel : Nat) (p q : Packed) : den (merge fuel p q) = den p + den q := by
  rw [merge_eq_impl, den_mergeImpl]

/-- Packed addition denotes polynomial addition in the Kronecker variable. -/
theorem den_add (p q : Packed) : den (add p q) = den p + den q := den_merge _ _ _

/-- Packed negation denotes polynomial negation. -/
theorem den_neg (p : Packed) : den (neg p) = -den p := by
  rw [neg_eq_impl]
  induction p with
  | nil => simp [negImpl]
  | cons t ts ih => simp only [negImpl, den_cons, ih, ineg, C_neg]; ring

/-- Multiplying a packed list by the term `(e, c)` denotes multiplication by the monomial
`c · X^e`; the products of coefficients that vanish are dropped, which does not change the value. -/
theorem den_mulTerm (t : Nat × Int) (p : Packed) :
    den (mulTerm t p) = C t.2 * X ^ t.1 * den p := by
  rw [mulTerm_eq_impl]
  induction p with
  | nil => simp [mulTermImpl]
  | cons u us ih =>
    simp only [mulTermImpl, imul, nadd]
    by_cases hc : t.2 * u.2 = 0
    · have hd : (Int.decEq (t.2 * u.2) 0).decide = true := by simp [hc]
      simp only [hd, ite_true]
      rw [ih, den_cons]
      have : C t.2 * C u.2 = (0 : ℤ[X]) := by rw [← C_mul, hc, C_0]
      linear_combination (-(X ^ t.1 * X ^ u.1)) * this
    · have hd : (Int.decEq (t.2 * u.2) 0).decide = false := by simp [hc]
      simp only [hd, Bool.false_eq_true, ite_false]
      rw [ den_cons, den_cons, ih, C_mul, pow_add]
      ring

/-- The sum of a list of packed polynomials. -/
private noncomputable def sumDen (ps : List Packed) : ℤ[X] := (ps.map den).sum

private theorem sumDen_mergeRoundImpl (ps : List Packed) :
    sumDen (mergeRoundImpl ps) = sumDen ps := by
  induction ps using mergeRoundImpl.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 p q ps ih =>
    simp only [mergeRoundImpl, sumDen, List.map_cons, List.sum_cons] at ih ⊢
    rw [den_add, ih]; ring

private theorem den_foldr_add (ps : List Packed) : den (ps.foldr add []) = sumDen ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldr_cons, den_add, ih, sumDen, List.map_cons, List.sum_cons]

private theorem den_mergeRowsImpl (fuel : Nat) (ps : List Packed) :
    den (mergeRowsImpl fuel ps) = sumDen ps := by
  induction fuel generalizing ps with
  | zero =>
    rcases ps with _ | ⟨p, _ | ⟨q, ps⟩⟩
    · rfl
    · simp [mergeRowsImpl, sumDen]
    · exact den_foldr_add _
  | succ n ih =>
    rcases ps with _ | ⟨p, _ | ⟨q, ps⟩⟩
    · rfl
    · simp [mergeRowsImpl, sumDen]
    · show den (mergeRowsImpl n (mergeRoundImpl (p :: q :: ps))) = _
      rw [ih, sumDen_mergeRoundImpl]

/-- Packed multiplication denotes polynomial multiplication: the rows `t · q`, one for each term
`t` of `p`, sum to `p · q`. -/
theorem den_mul (p q : Packed) : den (mul p q) = den p * den q := by
  unfold mul
  rw [mergeRows_eq_impl, den_mergeRowsImpl, rows_eq_impl]
  induction p with
  | nil => simp [rowsImpl, sumDen]
  | cons t ts ih =>
    simp only [rowsImpl, sumDen, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, den_mulTerm, den_cons]; ring

/-- The packed constant `one` denotes `1`. -/
theorem den_one : den one = 1 := by simp [one]

/-- Packed powering denotes the polynomial power. -/
theorem den_pow (p : Packed) : ∀ n, den (pow p n) = den p ^ n
  | 0 => by simp [pow, den_one]
  | 1 => by simp [pow]
  | n + 2 => by
    show den (mul p (pow p (n + 1))) = _
    rw [den_mul, den_pow p (n + 1), pow_succ _ (n + 1), mul_comm]

/-- The packed equality test is sound: `beq p q = true` only when `p` and `q` are the same list. -/
theorem eq_of_beq {p q : Packed} (h : beq p q = true) : p = q := by
  rw [beq_eq_impl] at h
  induction p generalizing q with
  | nil => cases q <;> simp_all [beqImpl]
  | cons t ts ih =>
    cases q with
    | nil => simp [beqImpl] at h
    | cons u us =>
      simp only [beqImpl, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rw [ih h3, Prod.ext h1 h2]

/-- The packed sign `sign n` denotes `(-1)^n`. -/
theorem den_sign (n : Nat) : den (sign n) = (-1) ^ n := by
  unfold sign
  split
  · next h =>
    rw [den_one]
    have : n % 2 = 0 := by simpa using h
    rw [(Nat.even_iff.mpr this).neg_one_pow]
  · next h =>
    have : n % 2 = 1 := by simp at h; omega
    rw [(Nat.odd_iff.mpr this).neg_one_pow]
    simp

/-! # Polynomials in the main variable -/

section Generic

variable {α β : Type}

/-- Taking the last entry, with a default, commutes with `map` when the default is mapped too. -/
theorem getLastD_map (f : α → β) (l : List α) (d : α) :
    (l.map f).getLastD (f d) = f (l.getLastD d) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simpa [List.getLastD_cons] using ih

private theorem map_addWith (f : α → β) {add : α → α → α} {add' : β → β → β}
    (h : ∀ x y, f (add x y) = add' (f x) (f y)) :
    ∀ a b : List α, (addWith add a b).map f = addWith add' (a.map f) (b.map f)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp [addWith, h, map_addWith f h xs ys]

private theorem length_addWith (add : α → α → α) :
    ∀ a b : List α, (addWith add a b).length = max a.length b.length
  | [], b => by simp [addWith]
  | _ :: _, [] => by simp [addWith]
  | x :: xs, y :: ys => by simp [addWith, length_addWith add xs ys, Nat.succ_max_succ]

private theorem mem_addWith {add : α → α → α} (Q : α → Prop) (h : ∀ x y, Q x → Q y → Q (add x y)) :
    ∀ a b : List α, (∀ x ∈ a, Q x) → (∀ y ∈ b, Q y) → ∀ z ∈ addWith add a b, Q z
  | [], _, _, hb => hb
  | _ :: _, [], ha, _ => ha
  | x :: xs, y :: ys, ha, hb => by
    intro z hz
    simp only [addWith, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact h x y (ha x (by simp)) (hb y (by simp))
    · exact mem_addWith Q h xs ys (fun x hx => ha x (by simp [hx]))
        (fun y hy => hb y (by simp [hy])) z hz

/-- `premWith` commutes with any map carrying one set of coefficient operations to another. -/
theorem map_premWith (f : α → β) {z : α} {z' : β} {add : α → α → α} {add' : β → β → β}
    {mul : α → α → α} {mul' : β → β → β} {neg : α → α} {neg' : β → β} (hz : f z = z')
    (hadd : ∀ x y, f (add x y) = add' (f x) (f y)) (hmul : ∀ x y, f (mul x y) = mul' (f x) (f y))
    (hneg : ∀ x, f (neg x) = neg' (f x)) (b : List α) (lb : α) :
    ∀ (r : Nat) (a : List α), (premWith z add mul neg b lb r a).map f =
      premWith z' add' mul' neg' (b.map f) (f lb) r (a.map f)
  | 0, _ => rfl
  | r + 1, a => by
    simp only [premWith]
    rw [map_premWith f hz hadd hmul hneg b lb r, List.map_dropLast, map_addWith f hadd,
      List.map_map, List.map_map, List.map_append, List.map_replicate, List.length_map,
      List.length_map, ← hz, getLastD_map]
    congr 3
    · simp [Function.comp_def, hmul]
    · simp [Function.comp_def, hmul, hneg]

/-- Coefficient bounds are preserved by `premWith`: `r` rounds by `b` add `r` times the bound of
`b` to the bound of `a`. -/
theorem bound_premWith {z : α} {add mul : α → α → α} {neg : α → α} (Bd : Nat → α → Prop)
    (h0 : ∀ n, Bd n z) (hadd : ∀ n x y, Bd n x → Bd n y → Bd n (add x y))
    (hmul : ∀ m n x y, Bd m x → Bd n y → Bd (m + n) (mul x y))
    (hneg : ∀ n x, Bd n x → Bd n (neg x)) (b : List α) (lb : α) (db : Nat)
    (hb : ∀ x ∈ b, Bd db x) (hlb : Bd db lb) :
    ∀ (r : Nat) (a : List α) (da : Nat), (∀ x ∈ a, Bd da x) →
      ∀ x ∈ premWith z add mul neg b lb r a, Bd (da + r * db) x
  | 0, a, da, ha => by simpa [premWith] using ha
  | r + 1, a, da, ha => by
    simp only [premWith]
    have ht : Bd da (a.getLastD z) := by
      rw [List.getLastD_eq_getLast?]
      cases hl : a.getLast? with
      | none => exact h0 da
      | some t => exact ha t (List.mem_of_getLast? hl)
    have key := bound_premWith Bd h0 hadd hmul hneg b lb db hb hlb r _ (da + db) (by
      intro x hx
      refine mem_addWith (Bd (da + db)) (hadd _) (a.map (mul lb))
        ((List.replicate (a.length - b.length) z ++ b).map (mul (neg (a.getLastD z)))) ?_ ?_ x
        (List.dropLast_subset _ hx)
      · intro y hy
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
        rw [Nat.add_comm]; exact hmul _ _ _ _ hlb (ha u hu)
      · intro y hy
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
        refine hmul _ _ _ _ (hneg _ _ ht) ?_
        rcases List.mem_append.mp hu with hu | hu
        · rw [(List.mem_replicate.mp hu).2]; exact h0 db
        · exact hb u hu)
    intro x hx
    rw [show da + (r + 1) * db = da + db + r * db by rw [Nat.add_mul]; omega]
    exact key x hx

end Generic

section Ring

open Polynomial

variable {A : Type} [CommRing A]

/-- A coefficient list, constant first, as a polynomial. -/
noncomputable def P : List A → A[X]
  | [] => 0
  | x :: xs => C x + X * P xs

/-- The empty coefficient list is the zero polynomial. -/
@[simp] theorem P_nil : P ([] : List A) = 0 := rfl
/-- Prepending `x` gives the constant term `C x` and shifts every coefficient of `P xs` up one
degree. -/
@[simp] theorem P_cons (x : A) (xs : List A) : P (x :: xs) = C x + X * P xs := rfl

/-- The `n`-th coefficient of `P l` is the `n`-th entry of `l`, and `0` past its end. -/
theorem coeff_P (l : List A) (n : Nat) : (P l).coeff n = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n => simp [ih]

private theorem P_addWith : ∀ a b : List A, P (addWith (· + ·) a b) = P a + P b
  | [], b => by simp [addWith]
  | _ :: _, [] => by simp [addWith]
  | x :: xs, y :: ys => by simp [addWith, P_addWith xs ys]; ring

private theorem P_map_mul (c : A) (a : List A) : P (a.map (c * ·)) = C c * P a := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

private theorem P_replicate_append (m : Nat) (b : List A) :
    P (List.replicate m 0 ++ b) = X ^ m * P b := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]; ring

/-- `P l` and `P l.dropLast` differ by the monomial of degree `l.length - 1` with coefficient
`l.getLastD 0`, which may be zero; for the empty list both sides are `0`. -/
private theorem P_dropLast (l : List A) :
    P l = P l.dropLast + C (l.getLastD 0) * X ^ (l.length - 1) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [List.dropLast_cons_cons, P_cons, ih, P_cons]
      simp only [List.getLastD_cons, List.length_cons, Nat.add_sub_cancel]
      rw [pow_succ]; ring

private theorem getD_addWith : ∀ (a b : List A) (n : Nat),
    (addWith (· + ·) a b).getD n 0 = a.getD n 0 + b.getD n 0
  | [], b, n => by simp [addWith]
  | _ :: _, [], n => by simp [addWith]
  | x :: xs, y :: ys, 0 => by simp [addWith]
  | x :: xs, y :: ys, n + 1 => by
    simp only [addWith, List.getD_cons_succ]; exact getD_addWith xs ys n

private theorem getLastD_eq_getD (l : List A) : l.getLastD 0 = l.getD (l.length - 1) 0 := by
  rcases List.eq_nil_or_concat l with rfl | ⟨L, x, rfl⟩
  · rfl
  · simp [List.getD_eq_getElem?_getD]

/-- The ring instance of `premWith`. -/
abbrev premR (b : List A) (lb : A) (r : Nat) (a : List A) : List A :=
  premWith 0 (· + ·) (· * ·) (fun x => -x) b lb r a

/-- **Reconstruction.** `r` rounds of `premWith` by `b`, with `lb` the last entry of `b`,
satisfy `lb^r · a = Q · b + premWith b lb r a`, and shorten `a` by `r`. -/
theorem P_premR (b : List A) (hb : b ≠ []) :
    ∀ (r : Nat) (a : List A), b.length + r ≤ a.length + 1 →
      (∃ Q, C (b.getLastD 0 ^ r) * P a = Q * P b + P (premR b (b.getLastD 0) r a)) ∧
        (premR b (b.getLastD 0) r a).length = a.length - r
  | 0, a, _ => ⟨⟨0, by simp [premR, premWith]⟩, by simp [premR, premWith]⟩
  | r + 1, a, hr => by
    have hbpos : 0 < b.length := List.length_pos_of_ne_nil hb
    set lb := b.getLastD 0
    set t := a.getLastD 0
    set sb := List.replicate (a.length - b.length) (0 : A) ++ b
    set l := addWith (· + ·) (a.map (lb * ·)) (sb.map (-t * ·))
    have hsb : sb.length = a.length := by simp [sb]; omega
    have hl : l.length = a.length := by simp [l, length_addWith, hsb]
    have hlast : l.getLastD 0 = 0 := by
      rw [getLastD_eq_getD, getD_addWith, hl]
      have h1 : (a.map (lb * ·)).getD (a.length - 1) 0 = lb * t := by
        rw [show t = a.getD (a.length - 1) 0 from getLastD_eq_getD a]
        simp [List.getD_eq_getElem?_getD]
        rcases a.eq_nil_or_concat with rfl | ⟨L, x, rfl⟩ <;> simp
      have h2 : (sb.map (-t * ·)).getD (a.length - 1) 0 = -t * lb := by
        rw [show lb = b.getD (b.length - 1) 0 from getLastD_eq_getD b]
        simp only [sb, List.getD_eq_getElem?_getD, List.getElem?_map]
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_replicate]
        rw [show a.length - 1 - (a.length - b.length) = b.length - 1 by omega]
        cases b[b.length - 1]? <;> simp
      rw [h1, h2]; ring
    have hPl : P l.dropLast = C lb * P a + C (-t) * X ^ (a.length - b.length) * P b := by
      have := P_dropLast l
      rw [hlast, map_zero, zero_mul, add_zero] at this
      rw [← this, P_addWith, P_map_mul, P_map_mul, P_replicate_append]; ring
    obtain ⟨⟨Q, hQ⟩, hlen⟩ := P_premR b hb r l.dropLast (by
      rw [List.length_dropLast, hl]; omega)
    refine ⟨⟨Q + C (lb ^ r * t) * X ^ (a.length - b.length), ?_⟩, ?_⟩
    · show C (lb ^ (r + 1)) * P a = _ + P (premR b lb r l.dropLast)
      have hQ' : C (lb ^ r) * (C lb * P a + C (-t) * X ^ (a.length - b.length) * P b) =
          Q * P b + P (premR b lb r l.dropLast) := by rw [← hPl]; exact hQ
      simp only [map_pow, map_mul, map_neg] at hQ' ⊢
      linear_combination hQ'
    · show (premR b lb r l.dropLast).length = _
      rw [hlen, List.length_dropLast, hl]; omega

end Ring

/-! # Kronecker substitution -/

section Kron

open Polynomial

/-- The digit base `2^width` of packed exponents. -/
abbrev base : Nat := 2 ^ width

private theorem one_lt_base : 1 < base := Nat.one_lt_two_pow (by simp [width, digitBits])

/-- For `l = [e₀, …, e_{m-1}]`, `packExp acc l = acc · base^m + ∑ᵢ eᵢ · base^(m-1-i)`. No entry
needs to be below `base`; when all are, they are the `m` lowest base-`base` digits of the result. -/
theorem packExp_eq (acc : Nat) (l : List Nat) :
    packExp acc l = acc * base ^ l.length + Nat.ofDigits base l.reverse := by
  induction l generalizing acc with
  | nil => simp [packExp]
  | cons e es ih =>
    simp only [packExp, ih, nadd, List.reverse_cons, Nat.ofDigits_append,
      List.length_cons, List.length_reverse, Nat.ofDigits_singleton]
    rw [show Nat.shiftLeft acc width = acc * 2 ^ width from Nat.shiftLeft_eq acc width]
    ring

private theorem ofDigits_reverse (l : List Nat) :
    Nat.ofDigits base l.reverse =
      ∑ i ∈ Finset.range l.length, base ^ (l.length - 1 - i) * l.getD i 0 := by
  induction l with
  | nil => simp
  | cons e es ih =>
    rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, ih, List.length_cons,
      Finset.sum_range_succ', List.length_reverse]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show es.length - 1 - i = es.length - (i + 1) by omega]

/-- The packed exponent of a monomial in `k` variables. -/
private noncomputable def expo {k : Nat} (d : Fin k →₀ ℕ) : Nat :=
  packExp 0 (List.ofFn fun i => d i)

/-- The packed exponent of `d` is the weighted sum `∑ᵢ dᵢ · base^(k-1-i)`, the largest weight going
to the exponent of `x₀`. -/
private theorem expo_eq {k : Nat} (d : Fin k →₀ ℕ) :
    expo d = ∑ i : Fin k, base ^ (k - 1 - i) * d i := by
  rw [expo, packExp_eq, zero_mul, zero_add, ofDigits_reverse, List.length_ofFn,
    ← Fin.sum_univ_eq_sum_range (fun (i : Nat) => base ^ (k - 1 - i) * (List.ofFn fun i => d i).getD i 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [List.getD_eq_getElem?_getD]

/-- Exponent vectors with every entry below `base` are determined by their packed exponents, by
uniqueness of base-`base` digits. -/
private theorem expo_inj {k : Nat} {d e : Fin k →₀ ℕ} (hd : ∀ i, d i < base) (he : ∀ i, e i < base)
    (h : expo d = expo e) : d = e := by
  simp only [expo, packExp_eq, zero_mul, zero_add] at h
  have h1 := Nat.ofDigits_inj_of_len_eq one_lt_base (by simp)
    (by simp only [List.mem_reverse, List.mem_ofFn]; rintro _ ⟨i, rfl⟩; exact hd i)
    (by simp only [List.mem_reverse, List.mem_ofFn]; rintro _ ⟨i, rfl⟩; exact he i) h
  have h2 := List.ofFn_inj.mp (List.reverse_inj.mp h1)
  ext i
  exact congrFun h2 i

/-- The Kronecker substitution `xᵢ ↦ X^(base^(k-1-i))`. -/
noncomputable def kron (k : Nat) : MvPolynomial (Fin k) ℤ →+* ℤ[X] :=
  MvPolynomial.eval₂Hom C fun i : Fin k => X ^ (base ^ (k - 1 - i))

/-- `kron` sends the monomial `a · x^d` to `a · X^(expo d)`. -/
private theorem kron_monomial {k : Nat} (d : Fin k →₀ ℕ) (a : ℤ) :
    kron k (MvPolynomial.monomial d a) = C a * X ^ expo d := by
  rw [kron, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, expo_eq]
  simp only [base, ← pow_mul]

/-- A polynomial of degree below `base` in every variable whose Kronecker substitution vanishes is
zero: its monomials go to distinct powers of `X`, so no two of them cancel. -/
theorem kron_eq_zero {k : Nat} {p : MvPolynomial (Fin k) ℤ} (hp : ∀ i, p.degreeOf i < base)
    (h : kron k p = 0) : p = 0 := by
  by_contra hne
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hne
  have hb : ∀ e ∈ p.support, ∀ i, e i < base := fun e he i =>
    lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf i he) (hp i)
  have hdm : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hd
  have hsum : kron k p = ∑ e ∈ p.support, C (p.coeff e) * X ^ expo e := by
    conv_lhs => rw [p.as_sum, map_sum]
    simp only [kron_monomial]
  have hc := congrArg (fun q : ℤ[X] => q.coeff (expo d)) h
  simp only [hsum, _root_.Polynomial.finsetSum_coeff, _root_.Polynomial.coeff_C_mul_X_pow,
    _root_.Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single d (fun e he hne' => by
      rw [ite_eq_right_iff]; intro heq; exact absurd (expo_inj (hb d hdm) (hb e he) heq) hne'.symm)
    (fun hnot => absurd hdm hnot), ite_eq_left rfl] at hc
  exact hd hc

end Kron

/-! # Coefficients in `ℤ[x₀, …, x_{k-1}]` -/

section Coeffs

open Polynomial

variable {k : Nat}

/-- The Kronecker substitution on `RealFormula.Poly k`. -/
noncomputable def kronP (k : Nat) : RealFormula.Poly k →+* ℤ[X] :=
  (kron k).comp (HexMvPolyTheory.equiv (n := k) (R := ℤ) (cmp := Mono.lex)).toRingHom

/-- Every variable has degree at most `n`. -/
def Bd (n : Nat) (x : RealFormula.Poly k) : Prop :=
  ∀ i, (HexMvPolyTheory.equiv (n := k) (R := ℤ) (cmp := Mono.lex) x).degreeOf i ≤ n

private theorem bd_zero (n : Nat) : Bd n (0 : RealFormula.Poly k) := by
  intro i; rw [map_zero, MvPolynomial.degreeOf_zero]; exact Nat.zero_le _

private theorem bd_add {n : Nat} {x y : RealFormula.Poly k} (hx : Bd n x) (hy : Bd n y) :
    Bd n (x + y) := by
  intro i; rw [map_add]
  exact (MvPolynomial.degreeOf_add_le i _ _).trans (max_le (hx i) (hy i))

private theorem bd_mul {m n : Nat} {x y : RealFormula.Poly k} (hx : Bd m x) (hy : Bd n y) :
    Bd (m + n) (x * y) := by
  intro i; rw [map_mul]
  exact (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add (hx i) (hy i))

private theorem bd_neg {n : Nat} {x : RealFormula.Poly k} (hx : Bd n x) : Bd n (-x) := by
  intro i; rw [map_neg, MvPolynomial.degreeOf_neg]; exact hx i

private theorem bd_mono {m n : Nat} {x : RealFormula.Poly k} (h : m ≤ n) (hx : Bd m x) : Bd n x :=
  fun i => (hx i).trans h

private theorem bd_pow {n : Nat} {x : RealFormula.Poly k} (hx : Bd n x) (m : Nat) :
    Bd (m * n) (x ^ m) := by
  intro i; rw [map_pow]
  exact (MvPolynomial.degreeOf_pow_le i _ m).trans (Nat.mul_le_mul_left m (hx i))

/-- **Injectivity of the Kronecker substitution.** Two polynomials of degree at most `M < base` in
every variable with the same image under `kronP` are equal. -/
theorem kronP_inj {M : Nat} {x y : RealFormula.Poly k} (hx : Bd M x) (hy : Bd M y)
    (hM : M < base) (h : kronP k x = kronP k y) : x = y := by
  apply (HexMvPolyTheory.equiv (n := k) (R := ℤ) (cmp := Mono.lex)).injective
  rw [← sub_eq_zero]
  refine kron_eq_zero (fun i => ?_) ?_
  · exact lt_of_le_of_lt ((MvPolynomial.degreeOf_sub_le i _ _).trans (max_le (hx i) (hy i))) hM
  · rw [map_sub, sub_eq_zero]; exact h

/-- Entries of exponent lists accepted by `digitsOK`. -/
theorem digitsOK_iff (c : KPoly) :
    digitsOK c = true ↔ ∀ t ∈ c, ∀ e ∈ t.1, e < 2 ^ digitBits := by
  induction c with
  | nil => simp [digitsOK]
  | cons t ts ih =>
    simp only [digitsOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, ih, List.mem_cons,
      forall_eq_or_imp, Nat.pow_eq]

/-- The kernel list `t :: ts` denotes the monomial with coefficient `t.2` and exponent vector
`MvPoly.Kernel.mono k t.1`, the first `k` entries of `t.1` with missing entries read as zero,
plus the polynomial `ts` denotes. -/
theorem denote_cons (t : List Nat × Int) (ts : KPoly) :
    (MvPoly.Kernel.denote (t :: ts) : RealFormula.Poly k) =
      MvPoly.monomial (MvPoly.Kernel.mono k t.1) t.2 + MvPoly.Kernel.denote ts := rfl

/-- A kernel list whose exponent entries are all below `2^digitBits` denotes a polynomial of degree
at most `2^digitBits - 1` in every variable. -/
private theorem bd_denote {c : KPoly} (hc : ∀ t ∈ c, ∀ e ∈ t.1, e < 2 ^ digitBits) :
    Bd (2 ^ digitBits - 1) (MvPoly.Kernel.denote c : RealFormula.Poly k) := by
  induction c with
  | nil => exact bd_zero _
  | cons t ts ih =>
    rw [denote_cons]
    refine bd_add ?_ (ih fun u hu => hc u (by simp [hu]))
    intro i
    rw [HexMvPolyTheory.equiv_apply, HexMvPolyTheory.toMvPolynomial_monomial,
      MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun m hm => ?_
    rw [Finset.mem_coe.mp (MvPolynomial.support_monomial_subset hm) |> Finset.mem_singleton.mp,
      HexMvPolyTheory.monoEquiv_apply, MvPoly.Kernel.get_mono]
    have : t.1.getD i.val 0 < 2 ^ digitBits := by
      rw [List.getD_eq_getElem?_getD]
      cases h : t.1[i.val]? with
      | none => simp
      | some e => exact hc t (by simp) e (List.mem_of_getElem? h)
    omega

/-- **Packing is Kronecker substitution.** For a kernel list whose exponent vectors all have length
`k`, the packed list denotes `kronP k` of the polynomial the kernel list denotes. -/
theorem den_pack {c : KPoly} (hc : ∀ t ∈ c, t.1.length = k) :
    den (pack c) = kronP k (MvPoly.Kernel.denote c) := by
  induction c with
  | nil => exact (map_zero (kronP k)).symm
  | cons t ts ih =>
    rw [pack, den_cons, ih fun u hu => hc u (by simp [hu]), denote_cons, map_add]
    congr 1
    change _ = kron k (HexMvPolyTheory.equiv (n := k) (R := ℤ) (cmp := Mono.lex)
      (MvPoly.monomial (MvPoly.Kernel.mono k t.1) t.2))
    rw [HexMvPolyTheory.equiv_apply, HexMvPolyTheory.toMvPolynomial_monomial, kron_monomial]
    congr 2
    rw [expo]
    show packExp 0 t.1 = _
    congr 1
    apply List.ext_getElem (by simp [hc t (by simp)])
    intro n h1 h2
    have hn : n < k := by simpa using h2
    have hm := MvPoly.Kernel.get_mono k t.1 ⟨n, hn⟩
    simp only [Fin.getElem_fin] at hm
    simp [HexMvPolyTheory.monoEquiv_apply, hm, List.getD_eq_getElem?_getD, h1]

end Coeffs

/-! # Polynomials in the main variable over `ℤ[x₀, …, x_{k-1}]` -/

section Dense

open Polynomial

variable {k : Nat}

/-- The bound `2^digitBits - 1` on every exponent entry of a valid kernel list. -/
abbrev B0 : Nat := 2 ^ digitBits - 1

/-- An accepted `valid k c` means `c` is a canonical kernel list in `k` variables whose exponent
entries are all below `2^digitBits`, so each fits one digit of a packed exponent. -/
theorem valid_spec {c : KPoly} (h : valid k c = true) :
    MvPoly.Kernel.Canonical k c ∧ ∀ t ∈ c, ∀ e ∈ t.1, e < 2 ^ digitBits := by
  simp only [valid, Bool.and_eq_true] at h
  exact ⟨MvPoly.Kernel.isCanonical_iff.mp h.1, (digitsOK_iff c).mp h.2⟩

/-- If the checker's test `valid k c` accepts the term list `c`, packing it gives the Kronecker
substitution of its denotation: `den (pack c) = kronP k (denote c)`. -/
private theorem den_pack_of_valid {c : KPoly} (h : valid k c = true) :
    den (pack c) = kronP k (MvPoly.Kernel.denote c) :=
  den_pack (valid_spec h).1.1

/-- If the checker's test `valid k c` accepts the term list `c`, its denotation has degree at
most `B0 = 2^digitBits - 1` in every variable (`Bd B0`), since every exponent entry of `c` fits
one digit of a packed exponent. -/
private theorem bd_of_valid {c : KPoly} (h : valid k c = true) :
    Bd B0 (MvPoly.Kernel.denote c : RealFormula.Poly k) :=
  bd_denote (valid_spec h).2

/-- A nonempty canonical kernel list denotes a nonzero polynomial. -/
private theorem denote_ne_zero {c : KPoly} (hc : MvPoly.Kernel.Canonical k c)
    (h : c.isEmpty = false) :
    (MvPoly.Kernel.denote c : RealFormula.Poly k) ≠ 0 := by
  intro h0
  have := (MvPoly.Kernel.isZero_iff (cmp := Mono.lex) hc).mpr h0
  cases c <;> simp_all [MvPoly.Kernel.isZero]

/-- If `valid k` accepts every term list of `L`, packing the entries of `L` and taking their
denotations gives the Kronecker substitutions `kronP k` of the denoted coefficients `dl L`. -/
private theorem map_pack_den {L : List KPoly} (hL : ∀ x ∈ L, valid k x = true) :
    (L.map pack).map den = (dl L : List (RealFormula.Poly k)).map (kronP k) := by
  simp only [dl, List.map_map]
  exact List.map_congr_left fun x hx => den_pack_of_valid (hL x hx)

/-- The last entry of the denoted coefficient list `dl L` is the polynomial `L.getLastD []`
denotes, which is `0` when `L` is empty. -/
theorem getLastD_dl (L : List KPoly) :
    (dl L : List (RealFormula.Poly k)).getLastD 0 = MvPoly.Kernel.denote (L.getLastD []) :=
  getLastD_map _ L []

/-- Under `toPolynomial`, `DensePoly.ofList l` is `P l = ∑ᵢ C lᵢ · X^i`, indices from `0`; trailing
zero entries of `l` make no difference. -/
theorem toPolynomial_ofList (l : List (RealFormula.Poly k)) :
    HexPolyTheory.toPolynomial (DensePoly.ofList l) = P l := by
  ext n
  rw [HexPolyTheory.coeff_toPolynomial, DensePoly.coeff_ofList, coeff_P]
  rfl

/-- If every entry of `L` is canonical and the last one is nonempty, `Fp L` has exactly
`L.length` coefficients, so its degree is `L.length - 1`. -/
theorem size_Fp {L : List KPoly} (hL : ∀ x ∈ L, MvPoly.Kernel.Canonical k x)
    (htop : (L.getLastD []).isEmpty = false) :
    (Fp L : DensePoly (RealFormula.Poly k)).size = L.length := by
  have hne : L ≠ [] := by rintro rfl; simp at htop
  have hlast : (dl L : List (RealFormula.Poly k)).getD (L.length - 1) 0 =
      MvPoly.Kernel.denote (L.getLastD []) := by
    rw [← getLastD_dl, getLastD_eq_getD]; simp [dl]
  have hmem : L.getLastD [] ∈ L := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; exact List.getLast_mem hne
  apply le_antisymm
  · simpa [Fp, dl] using DensePoly.size_ofList_le (dl L : List (RealFormula.Poly k))
  · by_contra hlt
    have h0 := DensePoly.coeff_eq_zero_of_size_le (Fp L : DensePoly (RealFormula.Poly k))
      (i := L.length - 1) (by omega)
    rw [Fp, DensePoly.coeff_ofList] at h0
    have h0' : (dl L : List (RealFormula.Poly k)).getD (L.length - 1) 0 = 0 := h0
    rw [hlast] at h0'
    exact denote_ne_zero (hL _ hmem) htop h0'

/-- If every entry of `L` is canonical and the last one is nonempty, the leading coefficient of
`Fp L` is the polynomial the last kernel list denotes. -/
theorem leadingCoeff_Fp {L : List KPoly} (hL : ∀ x ∈ L, MvPoly.Kernel.Canonical k x)
    (htop : (L.getLastD []).isEmpty = false) :
    (Fp L : DensePoly (RealFormula.Poly k)).leadingCoeff = MvPoly.Kernel.denote (L.getLastD []) := by
  have hs := size_Fp hL htop
  have hne : L ≠ [] := by rintro rfl; simp at htop
  rw [DensePoly.leadingCoeff_eq_coeff_last _ (by rw [hs]; exact List.length_pos_of_ne_nil hne),
    hs, Fp, DensePoly.coeff_ofList, ← getLastD_dl, getLastD_eq_getD]
  simp [dl]
  rfl

/-- `getD` commutes with `map` when the default is mapped too. -/
theorem getD_map' {α β : Type} (f : α → β) (l : List α) (n : Nat) (d : α) :
    (l.map f).getD n (f d) = f (l.getD n d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> rfl

private theorem getD_of_all_isEmpty {l : List Packed} (h : l.all List.isEmpty = true) (n : Nat) :
    l.getD n [] = [] := by
  induction l generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, List.isEmpty_iff] at h
    cases n with
    | zero => simp [h.1]
    | succ n => simpa using ih h.2 n

/-- If `eqL a b` accepts, `a` and `b` have equal packed lists at every index, a missing entry read
as `[]`. -/
theorem getD_of_eqL : ∀ {a b : List Packed}, eqL a b = true → ∀ n, a.getD n [] = b.getD n []
  | [], b, h, n => by
    simp only [eqL] at h; rw [getD_of_all_isEmpty h]; simp
  | x :: xs, [], h, n => by
    simp only [eqL, Bool.and_eq_true, List.isEmpty_iff] at h
    rw [getD_of_all_isEmpty (l := x :: xs) (by simp [h.1, h.2])]; simp
  | x :: xs, y :: ys, h, n => by
    simp only [eqL, Bool.and_eq_true] at h
    cases n with
    | zero => simpa using eq_of_beq h.1
    | succ n => simpa using getD_of_eqL h.2 n

/-- Scaling every packed polynomial of a list by `c` multiplies each denotation by that of `c`. -/
theorem map_den_scaleL (c : Packed) (a : List Packed) :
    (scaleL c a).map den = a.map fun x => den c * den x := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [scaleL, ih, den_mul]

private theorem bd_getD {M : Nat} {l : List (RealFormula.Poly k)} (h : ∀ x ∈ l, Bd M x) (n : Nat) :
    Bd M (l.getD n 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases hn : l[n]? with
  | none => exact bd_zero M
  | some x => exact h x (List.mem_of_getElem? hn)

/-- If the last kernel list of `L` is nonempty, `L` is nonempty, so `L.getLastD []` is a member of
`L` rather than the default. -/
theorem mem_getLastD {L : List KPoly} (htop : (L.getLastD []).isEmpty = false) :
    L.getLastD [] ∈ L := by
  have hne : L ≠ [] := by rintro rfl; simp at htop
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; exact List.getLast_mem hne

/-- `toPolynomial` is injective on dense polynomials over `RealFormula.Poly k`, since
`ofPolynomial` is a left inverse. -/
theorem toPolynomial_injective :
    Function.Injective (HexPolyTheory.toPolynomial (R := RealFormula.Poly k)) := fun a b h => by
  rw [← HexPolyTheory.ofPolynomial_toPolynomial a, h, HexPolyTheory.ofPolynomial_toPolynomial]

/-- A list of canonical kernel lists with nonempty last entry denotes a nonzero dense polynomial. -/
theorem Fp_ne_zero {L : List KPoly} (hL : ∀ x ∈ L, MvPoly.Kernel.Canonical k x)
    (htop : (L.getLastD []).isEmpty = false) : (Fp L : DensePoly (RealFormula.Poly k)) ≠ 0 := by
  intro h0
  have hs := size_Fp hL htop
  rw [h0, DensePoly.size_zero] at hs
  have hL0 : L = [] := List.length_eq_zero_iff.mp hs.symm
  subst hL0
  simp at htop

/-- **Pseudo-remainder from coefficients.** If the coefficients `premWith` computes from the
coefficient lists of `Lp` and `Lc` are `D` times those of `next`, Brown's pseudo-remainder of
`Fp Lp` by `Fp Lc` is `D · Fp next`, by `pseudoDivMod_unique`. -/
theorem rem_of_coeffs {Lp Lc next : List KPoly} {D : RealFormula.Poly k}
    (hpC : ∀ x ∈ Lp, MvPoly.Kernel.Canonical k x) (hcC : ∀ x ∈ Lc, MvPoly.Kernel.Canonical k x)
    (hptop : (Lp.getLastD []).isEmpty = false) (hctop : (Lc.getLastD []).isEmpty = false)
    (hlen : Lc.length ≤ Lp.length)
    (hcoef : ∀ n, (premR (dl Lc) ((dl Lc).getLastD 0) (Lp.length - Lc.length + 1) (dl Lp)).getD n 0 =
      ((dl next).map (D * ·)).getD n 0) :
    (DensePoly.pseudoDivMod (Fp Lp) (Fp Lc)).2 = DensePoly.scale D (Fp next) := by
  have hcm := mem_getLastD hctop
  have hLc : dl Lc ≠ ([] : List (RealFormula.Poly k)) := by
    intro h0; simp [dl] at h0; simp [h0] at hcm
  set PS := premR (dl Lc) ((dl Lc).getLastD 0) (Lp.length - Lc.length + 1) (dl Lp) with hPS
  obtain ⟨⟨Q, hQ⟩, hPSlen⟩ := P_premR (dl Lc) hLc (Lp.length - Lc.length + 1) (dl Lp)
    (by simp [dl]; omega)
  have hsp := size_Fp hpC hptop
  have hsc := size_Fp hcC hctop
  have hrem := DensePoly.pseudoDivMod_unique (Fp Lp) (Fp Lc) (HexPolyTheory.ofPolynomial Q)
    (DensePoly.ofList PS) (Fp_ne_zero hcC hctop) (by rw [hsp, hsc]; exact hlen) (by
      rw [leadingCoeff_Fp hcC hctop, hsp, hsc]
      apply toPolynomial_injective
      rw [HexPolyTheory.toPolynomial_scale, HexPolyTheory.toPolynomial_add,
        HexPolyTheory.toPolynomial_mul, HexPolyTheory.toPolynomial_ofPolynomial, Fp, Fp,
        toPolynomial_ofList, toPolynomial_ofList, toPolynomial_ofList, ← getLastD_dl]
      exact hQ) (by
      refine lt_of_le_of_lt (DensePoly.size_ofList_le PS) ?_
      have hdl : (dl Lp : List (RealFormula.Poly k)).length = Lp.length := by simp [dl]
      have hLcpos : 0 < Lc.length := List.length_pos_of_mem hcm
      rw [hPSlen]; omega)
  rw [hrem]
  apply DensePoly.ext_coeff
  intro n
  rw [DensePoly.coeff_ofList, DensePoly.coeff_scale_semiring, Fp, DensePoly.coeff_ofList]
  change PS.getD n 0 = D * (dl next).getD n 0
  rw [hcoef n, ← getD_map' (D * ·) _ n 0, mul_zero]

/-- **One step.** An accepted `stepOK` identifies Brown's pseudo-remainder with
`D · next`, where `D` is the divisor the packed `divisor` denotes. -/
theorem stepOK_sound {Lp Lc next : List KPoly} {divisor : Packed} {D : RealFormula.Poly k}
    (hp : ∀ x ∈ Lp, valid k x = true) (hc : ∀ x ∈ Lc, valid k x = true)
    (hptop : (Lp.getLastD []).isEmpty = false) (hctop : (Lc.getLastD []).isEmpty = false)
    (hlen : Lc.length ≤ Lp.length) (hδ : Lp.length - Lc.length < 2 ^ (digitBits - 1))
    (hD : den divisor = kronP k D) (hDb : Bd ((Lp.length - Lc.length + 1) * B0) D)
    (h : stepOK k (Lp.map pack) (Lc.map pack) divisor next = true) :
    (DensePoly.pseudoDivMod (Fp Lp) (Fp Lc)).2 = DensePoly.scale D (Fp next) ∧
      next.length < Lc.length ∧ (∀ x ∈ next, valid k x = true) ∧
      (next.isEmpty || !(next.getLastD []).isEmpty) = true := by
  simp only [stepOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨hnv, hnl⟩, htop⟩, heq⟩ := h
  refine ⟨?_, by simpa using hnl, hnv, htop⟩
  have hcm := mem_getLastD hctop
  set δ := Lp.length - Lc.length with hδdef
  set lc : RealFormula.Poly k := (dl Lc).getLastD 0 with hlc
  set PS := premR (dl Lc) lc (δ + 1) (dl Lp) with hPS
  have hlast : (Lc.map pack).getLastD [] = pack (Lc.getLastD []) := getLastD_map pack Lc []
  have hprem : (prem (Lp.map pack) (Lc.map pack)).map den = PS.map (kronP k) := by
    unfold prem
    rw [map_premWith den (z' := 0) (add' := (· + ·)) (mul' := (· * ·)) (neg' := fun x => -x)
      rfl den_add den_mul den_neg, map_pack_den hp, map_pack_den hc, hlast,
      den_pack_of_valid (hc _ hcm), ← getLastD_dl, List.length_map, List.length_map, hPS,
      map_premWith (kronP k) (map_zero _) (map_add _) (map_mul _) (map_neg _)]
  have hscale : (scaleL divisor (next.map pack)).map den =
      ((dl next).map (D * ·)).map (kronP k) := by
    rw [map_den_scaleL, List.map_map, List.map_map, hD, dl, List.map_map]
    exact List.map_congr_left fun x hx => by
      simp [den_pack_of_valid (hnv x hx), map_mul]
  have hBc : ∀ x ∈ (dl Lc : List (RealFormula.Poly k)), Bd B0 x := by
    intro x hx; obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hx; exact bd_of_valid (hc c hc')
  have hBp : ∀ x ∈ (dl Lp : List (RealFormula.Poly k)), Bd B0 x := by
    intro x hx; obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hx; exact bd_of_valid (hp c hc')
  have hBlc : Bd B0 lc := by rw [hlc, getLastD_dl]; exact bd_of_valid (hc _ hcm)
  have hM : (δ + 2) * B0 < base := by
    have : δ < 2 ^ 15 := hδ
    simp only [B0, base, width, digitBits]
    omega
  have hcoef : ∀ n, PS.getD n 0 = ((dl next).map (D * ·)).getD n 0 := by
    intro n
    have h1 := congrArg den (getD_of_eqL heq n)
    rw [← getD_map' den, ← getD_map' den, hprem, hscale, den_nil, ← map_zero (kronP k),
      getD_map', getD_map'] at h1
    refine kronP_inj (M := (δ + 2) * B0) ?_ ?_ hM h1
    · refine bd_getD (fun x hx => ?_) n
      have := bound_premWith (Bd (k := k)) bd_zero (fun _ _ _ => bd_add) (fun _ _ _ _ => bd_mul)
        (fun _ _ => bd_neg) (dl Lc) lc B0 hBc hBlc (δ + 1) (dl Lp) B0 hBp x hx
      exact bd_mono (by simp only [Nat.add_mul, Nat.one_mul]; omega) this
    · refine bd_getD (fun x hx => ?_) n
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hy
      exact bd_mono (by simp only [Nat.add_mul, Nat.one_mul]; omega) (bd_mul hDb (bd_of_valid (hnv c hc')))
  exact rem_of_coeffs (fun x hx => (valid_spec (hp x hx)).1) (fun x hx => (valid_spec (hc x hx)).1)
    hptop hctop hlen hcoef

/-! # Brown's run -/

/-- The value `resultantOrdered` reads off a Brown run. -/
def resOf (run : PRSResult (RealFormula.Poly k)) : RealFormula.Poly k :=
  if (run.chain.getD (run.chain.size - 1) 0).size = 1 then run.scale else 0

private theorem one_ne_zero' : (1 : RealFormula.Poly k) ≠ 0 := by
  intro h
  have := congrArg (HexMvPolyTheory.equiv (n := k) (R := ℤ) (cmp := Mono.lex)) h
  rw [map_one, map_zero] at this
  exact one_ne_zero this

private theorem kronP_negOnePow (n : Nat) :
    kronP k (DensePoly.negOnePow (R := RealFormula.Poly k) n) = (-1) ^ n := by
  rw [DensePoly.negOnePow_eq_sign]
  unfold SubresultantMinor.sign
  split
  · next h => rw [(Nat.even_iff.mpr h).neg_one_pow]; exact map_one _
  · next h =>
    rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow]
    change kronP k (0 - 1) = -1
    rw [map_sub, map_zero, map_one, zero_sub]

private theorem bd_negOnePow (n : Nat) :
    Bd 0 (DensePoly.negOnePow (R := RealFormula.Poly k) n) := by
  rw [DensePoly.negOnePow_eq_sign]
  unfold SubresultantMinor.sign
  have h1 : Bd 0 (1 : RealFormula.Poly k) := by
    intro i; rw [map_one, ← MvPolynomial.C_1, MvPolynomial.degreeOf_C]
  split
  · exact h1
  · change Bd 0 ((0 : RealFormula.Poly k) - 1)
    intro i
    rw [map_sub, map_zero, zero_sub, MvPolynomial.degreeOf_neg]
    exact h1 i

private theorem getD_push_last (chain : Array (DensePoly (RealFormula.Poly k))) (x : DensePoly _) :
    (chain.push x).getD ((chain.push x).size - 1) 0 = x := by
  simp [Array.getD_eq_getD_getElem?]

/-- Brown's later steps from the state `(Lp, Lc, hv)` as `steps` lists them, read as identities
in `ℤ[x₀, …, x_{k-1}]`: each scale `h` satisfies `h · hv^(δ-1) = lc(Lc)^δ`, and unless `Lc` is
constant, Brown's pseudo-remainder is `(-1)^(δ+1) · lc(Lp) · hv^δ` times the next polynomial.
`r` is the value the run reads off. Both representations of the checker (`walk_run`, and the
Kronecker checker) establish it; `run_sound` follows Brown's run. -/
def Run : List KPoly → List KPoly → KPoly → List Step → KPoly → Prop
  | _, _, _, [], _ => False
  | Lp, Lc, hv, s :: rest, r =>
    MvPoly.Kernel.Canonical k s.h ∧
    (MvPoly.Kernel.denote s.h : RealFormula.Poly k) *
        MvPoly.Kernel.denote hv ^ (Lp.length - Lc.length - 1) =
      MvPoly.Kernel.denote (Lc.getLastD []) ^ (Lp.length - Lc.length) ∧
    if Lc.length = 1 then r = s.h else
      (DensePoly.pseudoDivMod (Fp (k := k) Lp) (Fp Lc)).2 =
        DensePoly.scale (DensePoly.negOnePow (Lp.length - Lc.length + 1) *
          MvPoly.Kernel.denote (Lp.getLastD []) *
          MvPoly.Kernel.denote hv ^ (Lp.length - Lc.length)) (Fp s.next) ∧
      s.next.length < Lc.length ∧ (∀ x ∈ s.next, MvPoly.Kernel.Canonical k x) ∧
      if s.next = [] then r = [] else
        (s.next.getLastD []).isEmpty = false ∧ Run Lc s.next s.h rest r

/-- If the steps satisfy the chain identities of `Run` with result `r`, then `r` is a canonical
kernel list. -/
private theorem run_canonical : ∀ {steps : List Step} {Lp Lc : List KPoly} {hv r : KPoly},
    Run (k := k) Lp Lc hv steps r → MvPoly.Kernel.Canonical k r
  | [], _, _, _, _, h => by simp [Run] at h
  | s :: rest, Lp, Lc, hv, r, h => by
    obtain ⟨hs, -, h⟩ := h
    split at h
    · exact h ▸ hs
    obtain ⟨-, -, -, h⟩ := h
    split at h
    · exact h ▸ (by simp [MvPoly.Kernel.Canonical])
    · exact run_canonical h.2

/-- **The later steps.** A run from Brown's state `(prev, curr, hPrev)` returns the value Brown's
run reads off. -/
theorem run_sound : ∀ (steps : List Step) (Lp Lc : List KPoly) (hv r : KPoly)
    (chain : Array (DensePoly (RealFormula.Poly k))) (fuel : Nat),
    (∀ x ∈ Lp, MvPoly.Kernel.Canonical k x) → (∀ x ∈ Lc, MvPoly.Kernel.Canonical k x) →
    (Lp.getLastD []).isEmpty = false → (Lc.getLastD []).isEmpty = false →
    Lc.length < Lp.length → (MvPoly.Kernel.denote hv : RealFormula.Poly k) ≠ 0 →
    chain.getD (chain.size - 1) 0 = Fp (k := k) Lc → steps.length ≤ fuel →
    Run (k := k) Lp Lc hv steps r →
    resOf (DensePoly.subresultantAux (Fp (k := k) Lp) (Fp (k := k) Lc) (MvPoly.Kernel.denote hv) chain fuel) =
      (MvPoly.Kernel.denote r : RealFormula.Poly k)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [Run] at h
  | s :: rest, Lp, Lc, hv, r, chain, fuel, hp, hc, hptop, hctop, hlen, hhv0, hlast,
      hfuel, h => by
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    have hsp := size_Fp hp hptop
    have hsc := size_Fp hc hctop
    have hlcp := leadingCoeff_Fp hp hptop
    have hlcc := leadingCoeff_Fp hc hctop
    have hcm := mem_getLastD hctop
    have hpm := mem_getLastD hptop
    obtain ⟨hsv, hHid, h⟩ := h
    set δ := Lp.length - Lc.length with hδ
    set lc : RealFormula.Poly k := MvPoly.Kernel.denote (Lc.getLastD [])
    set lp : RealFormula.Poly k := MvPoly.Kernel.denote (Lp.getLastD [])
    set H : RealFormula.Poly k := MvPoly.Kernel.denote s.h
    set hS : RealFormula.Poly k := MvPoly.Kernel.denote hv
    have hlc0 : lc ≠ 0 := denote_ne_zero (hc _ hcm) hctop
    have hlp0 : lp ≠ 0 := denote_ne_zero (hp _ hpm) hptop
    have hpow0 : hS ^ (δ - 1) ≠ 0 := pow_ne_zero one_ne_zero' hhv0 _
    have hH0 : H ≠ 0 := by
      intro h0; rw [h0, Lean.Grind.Semiring.zero_mul] at hHid
      exact pow_ne_zero one_ne_zero' hlc0 δ hHid.symm
    have hCurr : divExp (Fp (k := k) Lc : DensePoly (RealFormula.Poly k)).leadingCoeff hS
        ((Fp (k := k) Lp : DensePoly (RealFormula.Poly k)).size - (Fp (k := k) Lc : DensePoly (RealFormula.Poly k)).size) = H := by
      rw [hlcc, hsp, hsc, divExp, powNat_eq_pow, powNat_eq_pow, exactDiv,
        ite_eq_right hpow0, ← hHid, ExactDivLaws.mul_div_cancel_right _ _ hpow0]
    have hg0 := Fp_ne_zero hc hctop
    split at h
    · -- `curr` is constant: the pseudo-remainder vanishes
      next hone' =>
      have hpz : (DensePoly.pseudoDivMod (Fp (k := k) Lp) (Fp (k := k) Lc)).2.isZero = true := by
        rw [DensePoly.isZero_eq_true_iff]
        have := DensePoly.pseudoDivMod_remainder_lt (Fp (k := k) Lp) (Fp (k := k) Lc) hg0
        omega
      have hCurr1 := hCurr
      rw [hsc, hone'] at hCurr1
      simp only [DensePoly.subresultantAux_succ, hpz, ↓reduceIte, resOf, hlast, hsc, hone', h]
      exact hCurr1
    next hone' =>
    set D : RealFormula.Poly k := DensePoly.negOnePow (δ + 1) * lp * hS ^ δ with hD
    have hD0 : D ≠ 0 := ExactDivLaws.mul_ne_zero
      (ExactDivLaws.mul_ne_zero (DensePoly.negOnePow_ne_zero one_ne_zero' _) hlp0)
      (pow_ne_zero one_ne_zero' hhv0 δ)
    obtain ⟨hrem, hnlen, hnv, h⟩ := h
    have hdelta : (Fp (k := k) Lp).size - (Fp (k := k) Lc).size = δ := by rw [hsp, hsc]
    have hCurrδ : divExp (Fp (k := k) Lc).leadingCoeff hS δ = H := by rw [← hdelta]; exact hCurr
    split at h
    · -- the pseudo-remainder vanishes
      next hnext =>
      have hpz : (DensePoly.pseudoDivMod (Fp (k := k) Lp) (Fp (k := k) Lc)).2.isZero = true := by
        rw [hrem, hnext]
        show (DensePoly.scale D (DensePoly.ofList [])).isZero = true
        rw [DensePoly.ofList_nil, DensePoly.scale_zero_right]; rfl
      simp only [DensePoly.subresultantAux_succ, hpz, ↓reduceIte, resOf, hlast, hsc, hone', h]
      rfl
    next hnext =>
    obtain ⟨hntop', h⟩ := h
    have hN0 := Fp_ne_zero hnv hntop'
    have hp0 : (DensePoly.pseudoDivMod (Fp (k := k) Lp) (Fp (k := k) Lc)).2.isZero = false := by
      rw [hrem]
      cases hz : (DensePoly.scale D (Fp (k := k) s.next)).isZero with
      | false => rfl
      | true =>
        exact absurd ((DensePoly.size_eq_zero_iff _).mp ((DensePoly.isZero_eq_true_iff _).mp hz))
          (DensePoly.scale_ne_zero hD0 hN0)
    have hdiv : DensePoly.divScalarImpl (DensePoly.pseudoDivMod (Fp (k := k) Lp) (Fp (k := k) Lc)).2
        (DensePoly.negOnePow (δ + 1) * (Fp (k := k) Lp).leadingCoeff * powNat hS δ) =
          Fp (k := k) s.next := by
      rw [← DensePoly.divScalar_eq_divScalarImpl, hrem, hlcp, powNat_eq_pow]
      exact DensePoly.divScalar_scale _ hD0
    have hn0 : (Fp (k := k) s.next : DensePoly (RealFormula.Poly k)).isZero = false := by
      cases hz : (Fp (k := k) s.next : DensePoly (RealFormula.Poly k)).isZero with
      | false => rfl
      | true =>
        exact absurd ((DensePoly.size_eq_zero_iff _).mp ((DensePoly.isZero_eq_true_iff _).mp hz))
          hN0
    have hstep' : DensePoly.subresultantAux (Fp (k := k) Lp) (Fp (k := k) Lc) hS chain (fuel + 1) =
        DensePoly.subresultantAux (Fp (k := k) Lc) (Fp (k := k) s.next) H (chain.push (Fp (k := k) s.next)) fuel := by
      simp only [DensePoly.subresultantAux_succ, hp0, Bool.false_eq_true, ↓reduceIte, hdelta, hdiv,
        hn0, hCurrδ]
    rw [hstep']
    exact run_sound rest Lc s.next s.h r (chain.push (Fp (k := k) s.next)) fuel hc hnv hctop hntop'
      hnlen hH0 (getD_push_last _ _) (by simp at hfuel; omega) h

/-- An accepted packed `walk` establishes the run it lists. -/
theorem walk_run : ∀ (steps : List Step) (Lp Lc : List KPoly) (hv r : KPoly),
    (∀ x ∈ Lp, valid k x = true) → (∀ x ∈ Lc, valid k x = true) →
    (Lp.getLastD []).isEmpty = false → (Lc.getLastD []).isEmpty = false →
    Lc.length < Lp.length → valid k hv = true →
    walk k (Lp.map pack) (Lc.map pack) (pack hv) steps = some r →
    Run (k := k) Lp Lc hv steps r
  | [], _, _, _, _, _, _, _, _, _, _, h => by simp [walk] at h
  | s :: rest, Lp, Lc, hv, r, hp, hc, hptop, hctop, hlen, hhv, h => by
    have hcm := mem_getLastD hctop
    have hpm := mem_getLastD hptop
    have hlastc : (Lc.map pack).getLastD [] = pack (Lc.getLastD []) := getLastD_map pack Lc []
    have hlastp : (Lp.map pack).getLastD [] = pack (Lp.getLastD []) := getLastD_map pack Lp []
    unfold Run
    set δ := Lp.length - Lc.length with hδ
    set lc : RealFormula.Poly k := MvPoly.Kernel.denote (Lc.getLastD [])
    set lp : RealFormula.Poly k := MvPoly.Kernel.denote (Lp.getLastD [])
    set H : RealFormula.Poly k := MvPoly.Kernel.denote s.h
    set hS : RealFormula.Poly k := MvPoly.Kernel.denote hv
    unfold walk at h
    simp only [List.length_map] at h
    split at h
    · exact absurd h (by simp)
    next hcond =>
    simp at hcond
    simp only [← hδ] at hcond
    obtain ⟨⟨⟨hsv, hδpos⟩, hδb⟩, hbeq⟩ := hcond
    -- the scale identity
    have hHid : H * hS ^ (δ - 1) = lc ^ δ := by
      have e := congrArg den (eq_of_beq hbeq)
      rw [den_mul, den_pow, den_pow, den_pack_of_valid hsv, den_pack_of_valid hhv, lead,
        hlastc, den_pack_of_valid (hc _ hcm), ← map_pow, ← map_pow,
        ← map_mul] at e
      have hM : δ * B0 < base := by
        have : δ < 2 ^ 15 := hδb
        simp only [B0, base, width, digitBits]; omega
      refine kronP_inj (M := δ * B0) ?_ ?_ hM e
      · refine bd_mono ?_ (bd_mul (bd_of_valid hsv) (bd_pow (bd_of_valid hhv) (δ - 1)))
        calc B0 + (δ - 1) * B0 = (1 + (δ - 1)) * B0 := by ring
          _ ≤ δ * B0 := Nat.mul_le_mul_right _ (by omega)
      · exact bd_pow (bd_of_valid (hc _ hcm)) δ
    refine ⟨(valid_spec hsv).1, hHid, ?_⟩
    split at h
    · next hone =>
      have hone' : Lc.length = 1 := by simpa using hone
      rw [ite_eq_left hone']
      split at h
      · exact (Option.some.inj h).symm
      · exact absurd h (by simp)
    next hone =>
    have hone' : Lc.length ≠ 1 := by simpa using hone
    rw [ite_eq_right hone']
    set D : RealFormula.Poly k := DensePoly.negOnePow (δ + 1) * lp * hS ^ δ with hD
    have hDden : den (mul (sign (δ + 1)) (mul (lead (Lp.map pack)) (pow (pack hv) δ))) =
        kronP k D := by
      rw [den_mul, den_mul, den_pow, den_sign, lead, hlastp,
        den_pack_of_valid (hp _ hpm), den_pack_of_valid hhv, hD, map_mul, map_mul, map_pow,
        kronP_negOnePow]
      ring
    have hDb : Bd ((Lp.length - Lc.length + 1) * B0) D := by
      refine bd_mono ?_ (bd_mul (bd_mul (bd_negOnePow (δ + 1)) (bd_of_valid (hp _ hpm)))
        (bd_pow (bd_of_valid hhv) δ))
      rw [Nat.add_mul, Nat.one_mul, Nat.zero_add, Nat.add_comm]
    split at h
    · exact absurd h (by simp)
    next hstep =>
    simp at hstep
    simp only [← hδ] at hstep
    obtain ⟨hrem, hnlen, hnv, hntop⟩ := stepOK_sound hp hc hptop hctop hlen.le hδb hDden hDb
      hstep
    refine ⟨hrem, hnlen, fun x hx => (valid_spec (hnv x hx)).1, ?_⟩
    split at h
    · next hne =>
      rw [ite_eq_left (List.isEmpty_iff.mp hne)]
      split at h
      · exact (Option.some.inj h).symm
      · exact absurd h (by simp)
    next hne =>
    have hne' : s.next ≠ [] := by simpa using hne
    rw [ite_eq_right hne']
    have hntop' : (s.next.getLastD []).isEmpty = false := by simpa [hne] using hntop
    exact ⟨hntop', walk_run rest Lc s.next s.h r hc hnv hctop hntop' (by simpa using hnlen)
      hsv h⟩

private theorem negOnePow_mul_self (n : Nat) :
    DensePoly.negOnePow (R := RealFormula.Poly k) n * DensePoly.negOnePow n = 1 := by
  rw [DensePoly.negOnePow_eq_sign]
  unfold SubresultantMinor.sign
  split
  · exact mul_one _
  · change ((0 : RealFormula.Poly k) - 1) * (0 - 1) = 1
    ring

private theorem scale_one' (p : DensePoly (RealFormula.Poly k)) : DensePoly.scale 1 p = p :=
  DensePoly.ext_coeff fun n => by rw [DensePoly.coeff_scale_semiring]; exact one_mul _

/-- A certificate for `Res(f, g)` as identities in `ℤ[x₀, …, x_{k-1}]`: the inputs are canonical
with nonzero leading coefficients and `deg f ≥ deg g ≥ 1`, `h₂ = lc(g)^δ`, Brown's first
pseudo-remainder is `(-1)^(δ+1) · g₃`, and either `g₃` is zero and `r = []`, or `g₃` has a
nonzero leading coefficient and the later steps are a `Run` returning `r`. -/
def Start (f g : List KPoly) (c : Cert) (r : KPoly) : Prop :=
  (∀ x ∈ f, MvPoly.Kernel.Canonical k x) ∧ (∀ x ∈ g, MvPoly.Kernel.Canonical k x) ∧
  MvPoly.Kernel.Canonical k c.h₂ ∧ 1 < g.length ∧ g.length ≤ f.length ∧
  (f.getLastD []).isEmpty = false ∧ (g.getLastD []).isEmpty = false ∧
  (MvPoly.Kernel.denote c.h₂ : RealFormula.Poly k) =
    MvPoly.Kernel.denote (g.getLastD []) ^ (f.length - g.length) ∧
  (DensePoly.pseudoDivMod (Fp (k := k) f) (Fp g)).2 =
    DensePoly.scale (DensePoly.negOnePow (f.length - g.length + 1)) (Fp c.g₃) ∧
  c.g₃.length < g.length ∧ (∀ x ∈ c.g₃, MvPoly.Kernel.Canonical k x) ∧
  if c.g₃ = [] then r = [] else
    (c.g₃.getLastD []).isEmpty = false ∧ Run (k := k) g c.g₃ c.h₂ c.steps r

/-- If a certificate satisfies the initial and later chain identities of `Start` with result `r`,
then `r` is a canonical kernel list. -/
theorem start_canonical {f g : List KPoly} {c : Cert} {r : KPoly} (h : Start (k := k) f g c r) :
    MvPoly.Kernel.Canonical k r := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := h
  split at h
  · exact h ▸ (by simp [MvPoly.Kernel.Canonical])
  · exact run_canonical h.2

/-- **Brown's run.** A `Start` returns the zeroth subresultant coefficient of the polynomials the
inputs denote. -/
theorem start_sound {f g : List KPoly} {c : Cert} {r : KPoly} (h : Start (k := k) f g c r) :
    DensePoly.Subresultant.coeffMinor 0 0 (Fp (k := k) f) (Fp g) =
      (MvPoly.Kernel.denote r : RealFormula.Poly k) := by
  obtain ⟨hfv', hgv', hh₂v, hg1, hgf, hftop', hgtop', hh₂, hrem, hnlen, hnv, h⟩ := h
  have hsf := size_Fp hfv' hftop'
  have hsg := size_Fp hgv' hgtop'
  have hf0 := Fp_ne_zero hfv' hftop'
  have hg0 := Fp_ne_zero hgv' hgtop'
  have hgfs : (Fp (k := k) g).size ≤ (Fp (k := k) f).size := by rw [hsf, hsg]; exact hgf
  rw [← DensePoly.resultantOrdered_eq_coeffMinor _ _ hf0 hg0 hgfs]
  set δ := f.length - g.length with hδ
  have hgm := mem_getLastD hgtop'
  set lg : RealFormula.Poly k := MvPoly.Kernel.denote (g.getLastD [])
  have hlg0 : lg ≠ 0 := denote_ne_zero (hgv' _ hgm) hgtop'
  have hlcg := leadingCoeff_Fp hgv' hgtop'
  have hh₂0 : (MvPoly.Kernel.denote c.h₂ : RealFormula.Poly k) ≠ 0 := by
    rw [hh₂]; exact pow_ne_zero one_ne_zero' hlg0 δ
  set sg : RealFormula.Poly k := DensePoly.negOnePow (δ + 1)
  have hsg0 : sg ≠ 0 := DensePoly.negOnePow_ne_zero one_ne_zero' _
  have hδ' : (Fp (k := k) f).size - (Fp (k := k) g).size = δ := by rw [hsf, hsg]
  have hh₂' : powNat (Fp (k := k) g).leadingCoeff δ = MvPoly.Kernel.denote c.h₂ := by
    rw [powNat_eq_pow, hlcg, hh₂]
  change resOf (DensePoly.subresultantOrdered (Fp (k := k) f) (Fp g)) = _
  rw [← DensePoly.subresultantOrderedFuel_eq _ _ hg0 c.steps.length]
  split at h
  · -- the first pseudo-remainder vanishes
    next hne =>
    have hpz : (DensePoly.pseudoDivMod (Fp (k := k) f) (Fp g)).2.isZero = true := by
      rw [hrem, hne]
      show (DensePoly.scale sg (DensePoly.ofList [])).isZero = true
      rw [DensePoly.ofList_nil, DensePoly.scale_zero_right]; rfl
    have hg1' : (Fp (k := k) g).size ≠ 1 := by rw [hsg]; omega
    simp only [DensePoly.subresultantOrderedFuel, hpz, ↓reduceIte, resOf, h]
    rw [ite_eq_right (by simpa using hg1')]
    rfl
  next hne =>
  obtain ⟨hntop', h⟩ := h
  have hN0 := Fp_ne_zero hnv hntop'
  have hp0 : (DensePoly.pseudoDivMod (Fp (k := k) f) (Fp g)).2.isZero = false := by
    rw [hrem]
    cases hz : (DensePoly.scale sg (Fp c.g₃)).isZero with
    | false => rfl
    | true =>
      exact absurd ((DensePoly.size_eq_zero_iff _).mp ((DensePoly.isZero_eq_true_iff _).mp hz))
        (DensePoly.scale_ne_zero hsg0 hN0)
  have hg₃ : DensePoly.scaleImpl (DensePoly.negOnePow (R := RealFormula.Poly k) (δ + 1))
      (DensePoly.pseudoDivMod (Fp (k := k) f) (Fp g)).2 =
      Fp c.g₃ := by
    rw [← DensePoly.scale_eq_scaleImpl, hrem, DensePoly.scale_scale, negOnePow_mul_self,
      scale_one']
  have hn0 : (Fp (k := k) c.g₃).isZero = false := by
    cases hz : (Fp (k := k) c.g₃).isZero with
    | false => rfl
    | true =>
      exact absurd ((DensePoly.size_eq_zero_iff _).mp ((DensePoly.isZero_eq_true_iff _).mp hz))
        hN0
  simp only [DensePoly.subresultantOrderedFuel, hp0, Bool.false_eq_true, ↓reduceIte, hδ', hg₃,
    hn0, hh₂']
  exact run_sound c.steps g c.g₃ c.h₂ r _ _ hgv' hnv hgtop' hntop' hnlen hh₂0 rfl (by omega) h

/-- If the packed `check k f g c` accepts with result `r`, then `Start f g c r` holds: the inputs
are canonical with nonzero leading coefficients and `deg f ≥ deg g ≥ 1`, `c.h₂` denotes `lc(g)^δ`
with `δ = deg f - deg g`, the first pseudo-remainder of `f` by `g` is `(-1)^(δ+1) · c.g₃`, and
either `c.g₃` is zero and `r = []`, or the later steps are a `Run` returning `r`. By `start_sound`,
`r` then denotes the principal subresultant coefficient of index `0` of the polynomials `f` and `g`
denote, that is, their resultant. -/
theorem check_start {f g : List KPoly} {c : Cert} {r : KPoly}
    (h : check k f g c = some r) : Start (k := k) f g c r := by
  unfold check at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  next hcond =>
  simp at hcond
  obtain ⟨⟨⟨⟨⟨⟨⟨hfv, hgv⟩, hh₂v⟩, hg1⟩, hgf⟩, hftop⟩, hgtop⟩, hδb⟩ := hcond
  have hfv' : ∀ x ∈ f, valid k x = true := hfv
  have hgv' : ∀ x ∈ g, valid k x = true := hgv
  have hftop' : (f.getLastD []).isEmpty = false := by simpa using hftop
  have hgtop' : (g.getLastD []).isEmpty = false := by simpa using hgtop
  set δ := f.length - g.length with hδ
  have hgm := mem_getLastD hgtop'
  set lg : RealFormula.Poly k := MvPoly.Kernel.denote (g.getLastD [])
  have hlastg : (g.map pack).getLastD [] = pack (g.getLastD []) := getLastD_map pack g []
  split at h
  · exact absurd h (by simp)
  next hcond2 =>
  simp at hcond2
  obtain ⟨hbeq, hstep⟩ := hcond2
  have hh₂ : (MvPoly.Kernel.denote c.h₂ : RealFormula.Poly k) = lg ^ δ := by
    have e := congrArg den (eq_of_beq hbeq)
    rw [den_pow, den_pack_of_valid hh₂v, lead, hlastg, den_pack_of_valid (hgv' _ hgm),
      ← map_pow] at e
    have hM : (δ + 1) * B0 < base := by
      have : δ < 2 ^ 15 := hδb
      simp only [B0, base, width, digitBits]; omega
    refine kronP_inj (M := (δ + 1) * B0) (bd_mono ?_ (bd_of_valid hh₂v))
      (bd_mono ?_ (bd_pow (bd_of_valid (hgv' _ hgm)) δ)) hM e
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · rw [Nat.add_mul, Nat.one_mul]; omega
  obtain ⟨hrem, hnlen, hnv, hntop⟩ := stepOK_sound
    (D := DensePoly.negOnePow (R := RealFormula.Poly k) (δ + 1)) hfv' hgv' hftop' hgtop' hgf hδb
    (by rw [den_sign, kronP_negOnePow]) (bd_mono (Nat.zero_le _) (bd_negOnePow _)) hstep
  refine ⟨fun x hx => (valid_spec (hfv' x hx)).1, fun x hx => (valid_spec (hgv' x hx)).1,
    (valid_spec hh₂v).1, hg1, hgf, hftop', hgtop', hh₂, hrem, hnlen,
    fun x hx => (valid_spec (hnv x hx)).1, ?_⟩
  split at h
  · next hne =>
    rw [ite_eq_left (List.isEmpty_iff.mp hne)]
    split at h
    · exact (Option.some.inj h).symm
    · exact absurd h (by simp)
  next hne =>
  have hne' : c.g₃ ≠ [] := by simpa using hne
  rw [ite_eq_right hne']
  have hntop' : (c.g₃.getLastD []).isEmpty = false := by simpa [hne] using hntop
  have hgc : ∀ x ∈ c.g₃, valid k x = true := hnv
  exact ⟨hntop', walk_run c.steps g c.g₃ c.h₂ r hgv' hgc hgtop' hntop' (by simpa using hnlen)
    hh₂v h⟩

/-- Denoting the coefficient lists of `v` recovers `v`. -/
theorem Fp_coeffLists (v : DensePoly (RealFormula.Poly k)) : Fp (coeffLists v) = v := by
  have : dl (coeffLists v) = v.toList := by
    simp only [dl, coeffLists, List.map_map]
    have hid : (MvPoly.Kernel.denote ∘ MvPoly.Kernel.toList :
        RealFormula.Poly k → RealFormula.Poly k) = id :=
      funext fun x => MvPoly.Kernel.denote_toList (cmp := Mono.lex) x
    rw [hid, List.map_id]; rfl
  rw [Fp, this, DensePoly.ofList_toList]

/-- The `Start` of a certificate for the lists `f` and `g` returns the resultant of the
polynomials they denote (`Fp`). -/
theorem start_psc' {f g : List KPoly} {c : Cert} {r : KPoly} (h : Start (k := k) f g c r) :
    (MvPoly.Kernel.denote r : RealFormula.Poly k) =
      Poly.psc (Fp f) (Fp g) (Fp (k := k) f).natDegree (Fp (k := k) g).natDegree 0 := by
  rw [← start_sound h, Poly.psc, DensePoly.Subresultant.pscWith,
    DensePoly.natDegree_eq_size_sub_one, DensePoly.natDegree_eq_size_sub_one]
  rfl

/-- **Soundness.** The `Start` of a certificate for the coefficient lists of `v` and `w` returns
their resultant, the principal subresultant coefficient `Poly.psc v w` at index `0`. -/
theorem start_psc {v w : DensePoly (RealFormula.Poly k)} {c : Cert} {r : KPoly}
    (h : Start (k := k) (coeffLists v) (coeffLists w) c r) :
    (MvPoly.Kernel.denote r : RealFormula.Poly k) = Poly.psc v w v.natDegree w.natDegree 0 := by
  rw [start_psc' h, Fp_coeffLists, Fp_coeffLists]

/-- **Soundness of `check`.** If `check` accepts a certificate for the coefficient lists of `v`
and `w` with result `r`, then the polynomial that `r` denotes equals the principal subresultant
coefficient of index `0`, `Poly.psc v w v.natDegree w.natDegree 0`, the resultant of `v` and
`w`. -/
theorem check_sound {v w : DensePoly (RealFormula.Poly k)} {c : Cert} {r : KPoly}
    (h : check k (coeffLists v) (coeffLists w) c = some r) :
    (MvPoly.Kernel.denote r : RealFormula.Poly k) = Poly.psc v w v.natDegree w.natDegree 0 :=
  start_psc (check_start h)

end Dense

end Hex.Coverings.Chain
