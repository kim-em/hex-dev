/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHensel.Lift
public import HexMvGcd.Gcd
public import HexPolyZ
import all HexMvHensel.Seed

@[expose] public section

/-!
Rational coprimality of the univariate images and the exact uniqueness of
compatible factor tuples.

The partial-fraction witness is a congruence modulo a power of the residue
prime, so it says nothing directly over `ℚ`.  A common rational factor of two
images is cleared to a primitive integer divisor by Gauss's lemma; that
divisor divides every complementary product and hence the witness
combination, which is `1` modulo the prime.  Its leading coefficient is a
unit modulo the prime, so the reduction of the divisor keeps positive degree
and cannot divide `1`.
-/

namespace Hex.MvHensel

open Hex
open Hex.MvPoly

variable {n : Nat}
  {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  {cmp' : Mono n → Mono n → Ordering}
  [IsMonomialOrder cmp] [IsMonomialOrder cmp']

/-! # A unit leading coefficient blocks inverses modulo a prime -/

/-- Reading an entry of a mapped array, with default `0`, applies a zero-preserving map to the
entry read from the original array. -/
private theorem arrayMap_getD' {R S : Type} [Zero R] [Zero S]
    (f : R → S) (hzero : f 0 = 0) (a : Array R) (k : Nat) :
    (a.map f).getD k 0 = f (a.getD k 0) := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_map]
  cases h : a[k]? <;> simp [hzero]

/-- Integer Euclid's lemma for the project-local prime predicate. -/
theorem int_prime_dvd_mul {p : Nat} (hp : Hex.Nat.Prime p) {a b : Int}
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at h
  rcases (Hex.Nat.Prime.dvd_mul hp).mp h with ha | hb
  · exact Or.inl (Int.ofNat_dvd_left.mpr ha)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hb)

/-- Coefficientwise residues in `[0, p)`. -/
private def residues (p : Nat) (f : ZPoly) : ZPoly :=
  DensePoly.ofCoeffs (f.toArray.map fun c => c % (p : Int))

/-- Each coefficient of `residues p f` is the corresponding coefficient of `f` reduced modulo
`p`. -/
private theorem residues_coeff (p : Nat) (f : ZPoly) (t : Nat) :
    (residues p f).coeff t = f.coeff t % (p : Int) := by
  unfold residues
  rw [DensePoly.coeff_ofCoeffs]
  calc
    _ = (f.toArray.getD t 0) % (p : Int) :=
      arrayMap_getD' (fun c => c % (p : Int)) (Int.zero_emod _) _ _
    _ = _ := congrArg (· % (p : Int)) (DensePoly.toArray_getD f t)

/-- A polynomial whose leading coefficient is prime to `p` and whose degree
is positive has no inverse modulo `p`. -/
theorem no_inverse_mod_prime {p : Nat} (hp : Hex.Nat.Prime p) {G H : ZPoly}
    (hG : 2 ≤ G.size) (hlc : ¬ (p : Int) ∣ G.leadingCoeff)
    (h : ZPoly.congr (G * H) 1 p) : False := by
  let H₀ := residues p H
  have hp2 : 2 ≤ p := hp.two_le
  have hHH : ZPoly.congr H H₀ p := by
    intro t
    unfold H₀
    rw [residues_coeff]
    apply Int.emod_eq_zero_of_dvd
    exact ⟨H.coeff t / (p : Int), by rw [Int.emod_def]; omega⟩
  have hmul : ZPoly.congr (G * H₀) 1 p :=
    ZPoly.congr_trans _ _ _ p
      (ZPoly.congr_symm _ _ p
        (ZPoly.congr_mul G H G H₀ p (ZPoly.congr_refl G p) hHH)) h
  by_cases hH₀ : H₀ = 0
  · have h0 := hmul 0
    rw [hH₀, DensePoly.mul_comm_poly, DensePoly.zero_mul] at h0
    change ((0 : ZPoly).coeff 0 - (DensePoly.C (1 : Int)).coeff 0) % (p : Int) = 0 at h0
    rw [DensePoly.coeff_C] at h0
    rw [ite_eq_left rfl] at h0
    change (0 - 1 : Int) % (p : Int) = 0 at h0
    have hdvd := Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    simp at hle
    omega
  · have hGpos : 0 < G.size := by omega
    have hHpos : 0 < H₀.size := ZPoly.size_pos_of_ne_zero H₀ hH₀
    have htop := ZPoly.coeff_mul_top G H₀ hGpos hHpos
    have hc := hmul (G.size - 1 + (H₀.size - 1))
    rw [htop] at hc
    change (_ - (DensePoly.C (1 : Int)).coeff _) % (p : Int) = 0 at hc
    rw [DensePoly.coeff_C, ite_eq_right (by omega)] at hc
    change (G.coeff (G.size - 1) * H₀.coeff (H₀.size - 1) - 0) % (p : Int) = 0 at hc
    rw [Int.sub_zero] at hc
    rcases int_prime_dvd_mul hp (Int.dvd_of_emod_eq_zero hc) with hg | hh
    · apply hlc
      rw [DensePoly.leadingCoeff_eq_coeff_last G hGpos]
      exact hg
    · have hlast := DensePoly.coeff_last_ne_zero_of_pos_size H₀ hHpos
      have hval : H₀.coeff (H₀.size - 1) = H.coeff (H₀.size - 1) % (p : Int) :=
        residues_coeff p H _
      have hlt : H.coeff (H₀.size - 1) % (p : Int) < (p : Int) :=
        Int.emod_lt_of_pos _ (by omega)
      have hge : 0 ≤ H.coeff (H₀.size - 1) % (p : Int) :=
        Int.emod_nonneg _ (by omega)
      rcases hh with ⟨c, hcv⟩
      apply hlast
      change H₀.coeff (H₀.size - 1) = 0
      rw [hval] at hcv ⊢
      have : c = 0 := by
        rcases Int.lt_trichotomy c 0 with hc0 | hc0 | hc0
        · have : (p : Int) * c < 0 := Int.mul_neg_of_pos_of_neg (by omega) hc0
          omega
        · exact hc0
        · have : (p : Int) * 1 ≤ (p : Int) * c :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
      rw [hcv, this, Int.mul_zero]

/-! # Common divisors of the complementary products -/

/-- The executable addition `zAdd` is ring addition. -/
private theorem zAdd_eq (f g : ZPoly) : zAdd f g = f + g :=
  (DensePoly.add_eq_addImpl f g).symm

/-- The executable subtraction `zSub` is ring subtraction. -/
private theorem zSub_eq (f g : ZPoly) : zSub f g = f - g :=
  (DensePoly.sub_eq_subImpl f g).symm

/-- A divisor of `a` divides `a * b`. -/
private theorem dvd_mul_of_left {d a : ZPoly} (b : ZPoly) (h : d ∣ a) :
    d ∣ a * b := by
  rw [DensePoly.mul_comm_poly]
  exact DensePoly.dvd_mul_left_poly b h

/-- A polynomial dividing the start or some element of `l` divides the left fold of `zMul`. -/
private theorem dvd_foldl_mul {d : ZPoly} :
    ∀ (l : List ZPoly) (init : ZPoly), (d ∣ init ∨ ∃ x ∈ l, d ∣ x) →
      d ∣ l.foldl zMul init
  | [], _, h => by
      rcases h with h | ⟨x, hx, _⟩
      · exact h
      · cases hx
  | y :: l, init, h => by
      rw [List.foldl_cons]
      apply dvd_foldl_mul l
      rcases h with h | ⟨x, hx, hdx⟩
      · exact Or.inl (by rw [zMul_eq]; exact dvd_mul_of_left y h)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl (by rw [zMul_eq]; exact DensePoly.dvd_mul_left_poly init hdx)
        · exact Or.inr ⟨x, hx, hdx⟩

/-- A polynomial dividing the start or some element of `l` divides the left fold that multiplies
each element on the left. -/
private theorem dvd_foldl_mul_rev {d : ZPoly} :
    ∀ (l : List ZPoly) (init : ZPoly), (d ∣ init ∨ ∃ x ∈ l, d ∣ x) →
      d ∣ l.foldl (fun s x => zMul x s) init
  | [], _, h => by
      rcases h with h | ⟨x, hx, _⟩
      · exact h
      · cases hx
  | y :: l, init, h => by
      rw [List.foldl_cons]
      apply dvd_foldl_mul_rev l
      rcases h with h | ⟨x, hx, hdx⟩
      · exact Or.inl (by rw [zMul_eq]; exact DensePoly.dvd_mul_left_poly y h)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl (by rw [zMul_eq]; exact dvd_mul_of_left init hdx)
        · exact Or.inr ⟨x, hx, hdx⟩

/-- A polynomial dividing two distinct entries divides every complementary
product: each product omits only one entry. -/
theorem dvd_complements {d : ZPoly} {xs : List ZPoly} {j k : Nat}
    (hj : j < xs.length) (hk : k < xs.length) (hjk : j ≠ k)
    (hdj : d ∣ xs[j]) (hdk : d ∣ xs[k]) :
    ∀ b ∈ complements xs, d ∣ b := by
  intro b hb
  unfold complements complementProducts at hb
  dsimp only at hb
  rcases List.mem_iff_getElem.mp hb with ⟨m, hm, rfl⟩
  rw [List.getElem_zipWith]
  simp only [List.length_zipWith, List.length_scanl, List.length_drop,
    List.length_reverse] at hm
  have hmr : m < xs.length := by omega
  have hsplit : ∃ w, ∃ hw : w < xs.length, w ≠ m ∧ d ∣ xs[w] := by
    by_cases hjm : j = m
    · exact ⟨k, hk, by omega, hdk⟩
    · exact ⟨j, hj, hjm, hdj⟩
  rcases hsplit with ⟨w, hw, hwm, hdw⟩
  rw [zMul_eq]
  by_cases hlt : w < m
  · apply dvd_mul_of_left
    rw [List.getElem_scanl]
    apply dvd_foldl_mul
    refine Or.inr ⟨xs[w], ?_, hdw⟩
    rw [List.mem_iff_getElem]
    exact ⟨w, by simp; omega, by simp⟩
  · apply DensePoly.dvd_mul_left_poly
    rw [List.getElem_drop, List.getElem_reverse, List.getElem_scanl]
    apply dvd_foldl_mul_rev
    refine Or.inr ⟨xs[w], ?_, hdw⟩
    rw [List.take_reverse, List.mem_reverse, List.length_scanl,
      List.length_reverse]
    have hc : xs.length - (xs.length + 1 - 1 - (1 + m)) = m + 1 := by omega
    rw [hc]
    have hidx : w - (m + 1) < (xs.drop (m + 1)).length := by
      rw [List.length_drop]; omega
    have hget : (xs.drop (m + 1))[w - (m + 1)]'hidx = xs[w] := by
      rw [List.getElem_drop]
      congr 1
      omega
    rw [← hget]
    exact List.getElem_mem hidx

/-- A common divisor of all bases divides every partial-fraction combination of them. -/
private theorem dvd_uniCombination {d : ZPoly} (coeffs bases : List ZPoly)
    (h : ∀ b ∈ bases, d ∣ b) : d ∣ uniCombination coeffs bases := by
  unfold uniCombination
  have hgo : ∀ (l : List (ZPoly × ZPoly)) (acc : ZPoly), d ∣ acc →
      (∀ pair ∈ l, d ∣ pair.2) →
      d ∣ l.foldl (fun acc pair => zAdd acc (zMul pair.1 pair.2)) acc := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons pair l ih =>
        intro acc hacc hl
        rw [List.foldl_cons]
        apply ih
        · rw [zAdd_eq, zMul_eq]
          exact DensePoly.dvd_add_poly hacc
            (DensePoly.dvd_mul_left_poly pair.1 (hl pair (by simp)))
        · intro q hq
          exact hl q (List.mem_cons_of_mem pair hq)
  apply hgo _ 0 (DensePoly.dvd_zero_poly d)
  intro pair hpair
  exact h pair.2 (List.of_mem_zip hpair).2

/-! # Unpacking the valid input contract -/

/-- The facts recorded by a successful `valid` check, in the order of
`failure?`. -/
theorem valid_facts {inp : Input n cmp cmp'} (h : valid inp = true) :
    inp.images.length = inp.leading.length ∧
      inp.images.length = inp.witness.length ∧
      inp.images ≠ [] ∧ inp.setup.exponent ≠ 0 ∧
      imagesPositive inp.images = true ∧
      firstLeadingImage? inp.setup.point 0 inp.images inp.leading = none ∧
      firstPrimeDivisor? inp.setup.prime.m 0 inp.images = none ∧
      coeffsDivisible inp.setup.modulus
        (zSub (uniCombination inp.witness (complements inp.images)) 1) =
          true := by
  unfold valid failure? at h
  dsimp only at h
  split at h
  · simp at h
  rename_i h1
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hlead
  split at h
  · simp at h
  rename_i hprime
  split at h
  · simp at h
  rename_i hcop
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    List.isEmpty_iff, Bool.not_eq_true', not_or, Bool.not_eq_false] at h1 hcop
  refine ⟨?_, ?_, ?_, ?_, ?_, hlead, hprime, ?_⟩
  · exact Classical.byContradiction h1.1.1.1.1.1
  · exact Classical.byContradiction h1.1.1.1.1.2
  · exact h1.1.1.1.2
  · exact h1.1.1.2
  · exact h1.2
  · exact hcop

/-- If `imagesPositive` accepts the list of univariate images, every image has positive
degree, i.e. size at least `2`. -/
theorem imagesPositive_size :
    ∀ {Fs : List ZPoly}, imagesPositive Fs = true → ∀ F ∈ Fs, 2 ≤ F.size
  | [], _, F, hF => by cases hF
  | G :: Gs, h, F, hF => by
      simp only [imagesPositive, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hF with rfl | hF
      · have h1 := h.1
        by_cases hs : F.size = 0
        · simp [DensePoly.degree?, hs] at h1
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hs
          simp [DensePoly.degree?, hm] at h1
          omega
      · exact imagesPositive_size h.2 F hF

/-- If `firstPrimeDivisor?` finds no index, no image has leading coefficient divisible by
the prime `p`. -/
theorem firstPrimeDivisor_none {p : Nat} :
    ∀ {j : Nat} {Fs : List ZPoly}, firstPrimeDivisor? p j Fs = none →
      ∀ F ∈ Fs, ¬ F.leadingCoeff % (p : Int) = 0
  | _, [], _, F, hF => by cases hF
  | j, G :: Gs, h, F, hF => by
      unfold firstPrimeDivisor? at h
      split at h
      · cases h
      · rename_i hG
        rcases List.mem_cons.mp hF with rfl | hF
        · exact hG
        · exact firstPrimeDivisor_none h F hF

/-- If `coeffsDivisible q f` holds, every coefficient of `f` is divisible by `q`. -/
theorem coeffsDivisible_coeff {q : Nat} {f : ZPoly}
    (h : coeffsDivisible q f = true) (t : Nat) : f.coeff t % (q : Int) = 0 := by
  unfold coeffsDivisible at h
  rw [Array.all_eq_true] at h
  by_cases ht : t < f.size
  · have ht' : t < f.toArray.size := ht
    have := h t ht'
    simp only [decide_eq_true_eq] at this
    have hc : f.coeff t = f.toArray[t] :=
      (DensePoly.toArray_getD f t).symm.trans (Array.getElem_eq_getD _).symm
    rw [hc]
    exact this
  · rw [DensePoly.coeff_eq_zero_of_size_le f (Nat.le_of_not_gt ht)]
    exact Int.zero_emod _

/-! # Gauss descent and rational coprimality -/

/-- The rational image of a nonzero integer polynomial is nonzero. -/
private theorem toRatPoly_ne_zero {F : ZPoly} (hF : F ≠ 0) :
    ZPoly.toRatPoly F ≠ 0 :=
  ZPoly.toRatPoly_ne_zero_of_ne_zero F hF

/-- The content of a nonzero integer polynomial is nonzero. -/
private theorem content_ne_zero {G : ZPoly} (hG : G ≠ 0) :
    ZPoly.content G ≠ 0 := by
  intro h0
  apply hG
  have h := ZPoly.content_mul_primitivePart G
  rw [h0] at h
  rw [← h]
  apply DensePoly.ext_coeff
  intro t
  rw [DensePoly.coeff_scale_semiring, Int.zero_mul]
  rfl

/-- A nonzero rational divisor of an integer polynomial has a primitive
integer associate of the same size dividing it over `ℤ`. -/
theorem primitive_of_rat_dvd {d : DensePoly Rat} (hd : d ≠ 0)
    {F₁ F₂ : ZPoly} (h₁ : d ∣ ZPoly.toRatPoly F₁) (h₂ : d ∣ ZPoly.toRatPoly F₂) :
    ∃ G : ZPoly, G.size = d.size ∧ G ∣ F₁ ∧ G ∣ F₂ := by
  rcases ZPoly.ratPolyPrimitivePart_rational_associate d with ⟨u, hu⟩
  let G := ZPoly.ratPolyPrimitivePart d
  have hG0 : G ≠ 0 := by
    intro h0
    apply hd
    rw [hu]
    change DensePoly.scale u (ZPoly.toRatPoly G) = 0
    rw [h0, ZPoly.toRatPoly_zero]
    apply DensePoly.ext_coeff
    intro t
    rw [DensePoly.coeff_scale_semiring]
    change u * (0 : DensePoly Rat).coeff t = (0 : DensePoly Rat).coeff t
    rw [DensePoly.coeff_zero]
    exact Rat.mul_zero u
  have hu0 : u ≠ 0 := by
    intro h0
    apply hd
    rw [hu, h0]
    apply DensePoly.ext_coeff
    intro t
    rw [DensePoly.coeff_scale_semiring]
    change (0 : Rat) * _ = (0 : DensePoly Rat).coeff t
    rw [DensePoly.coeff_zero]
    exact Rat.zero_mul _
  have hprim : ZPoly.Primitive G :=
    ZPoly.ratPolyPrimitivePart_primitive d (content_ne_zero hG0)
  have hdvd : ∀ F : ZPoly, d ∣ ZPoly.toRatPoly F → G ∣ F := by
    intro F hF
    apply ZPoly.dvd_of_toRatPoly_dvd_of_primitive hprim
    rcases hF with ⟨r, hr⟩
    refine ⟨DensePoly.scale u r, ?_⟩
    rw [hr, hu]
    change DensePoly.scale u (ZPoly.toRatPoly G) * r =
      ZPoly.toRatPoly G * DensePoly.scale u r
    rw [← DensePoly.scale_mul, DensePoly.mul_comm_poly, DensePoly.scale_mul,
      DensePoly.mul_comm_poly]
  refine ⟨G, ?_, hdvd F₁ h₁, hdvd F₂ h₂⟩
  rw [hu, ZPoly.rat_size_scale hu0, ZPoly.size_toRatPoly]

/-- A nonzero constant rational polynomial scaled by the inverse of its leading coefficient is
`1`. -/
private theorem scale_inv_const {g : DensePoly Rat} (hg : g.size = 1) :
    DensePoly.scale g.leadingCoeff⁻¹ g = 1 := by
  have hlc : g.leadingCoeff = g.coeff 0 := by
    rw [DensePoly.leadingCoeff_eq_coeff_last g (by omega), hg]
  have hne : g.coeff 0 ≠ 0 := by
    have := DensePoly.coeff_last_ne_zero_of_pos_size g (by omega)
    rw [hg] at this
    exact this
  apply DensePoly.ext_coeff
  intro t
  rw [DensePoly.coeff_scale_semiring]
  change _ = (DensePoly.C (1 : Rat)).coeff t
  rw [DensePoly.coeff_C, hlc]
  cases t with
  | zero =>
      rw [ite_eq_left rfl]
      exact Rat.inv_mul_cancel _ hne
  | succ t =>
      rw [ite_eq_right (Nat.succ_ne_zero t),
        DensePoly.coeff_eq_zero_of_size_le g (i := t + 1) (by omega)]
      exact Rat.mul_zero _

/-- The modular partial-fraction witness forces pairwise coprimality of the
images over `ℚ`. -/
theorem images_coprime {inp : Input n cmp cmp'}
    (h : valid inp = true) (j k : Nat)
    (hj : j < inp.images.length) (hk : k < inp.images.length)
    (hjk : j ≠ k) :
    ∃ u v : DensePoly Rat,
      u * ZPoly.toRatPoly (inp.images.getD j 0) +
        v * ZPoly.toRatPoly (inp.images.getD k 0) = 1 := by
  obtain ⟨-, -, -, hexp, hpos, -, hprime, hcop⟩ := valid_facts h
  have hgetj : inp.images.getD j 0 = inp.images[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have hgetk : inp.images.getD k 0 = inp.images[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  rw [hgetj, hgetk]
  let Fj := inp.images[j]
  let Fk := inp.images[k]
  have hFjmem : Fj ∈ inp.images := List.getElem_mem hj
  have hFkmem : Fk ∈ inp.images := List.getElem_mem hk
  have hFj2 : 2 ≤ Fj.size := imagesPositive_size hpos Fj hFjmem
  have hFk2 : 2 ≤ Fk.size := imagesPositive_size hpos Fk hFkmem
  have hFk0 : Fk ≠ 0 := by
    intro h0; rw [h0] at hFk2; simp at hFk2
  have hFj0 : Fj ≠ 0 := by
    intro h0; rw [h0] at hFj2; simp at hFj2
  let A := ZPoly.toRatPoly Fj
  let B := ZPoly.toRatPoly Fk
  let g := DensePoly.gcd A B
  have hg0 : g ≠ 0 := DensePoly.gcd_ne_zero_right A B (toRatPoly_ne_zero hFk0)
  have hgsize : g.size = 1 := by
    have hpos : 0 < g.size := by
      rcases Nat.eq_zero_or_pos g.size with h0 | h0
      · exact False.elim (hg0 ((DensePoly.size_eq_zero_iff g).mp h0))
      · exact h0
    apply Classical.byContradiction
    intro hne
    have hg2 : 2 ≤ g.size := by omega
    obtain ⟨G, hGsize, hGj, hGk⟩ := primitive_of_rat_dvd hg0
      (DensePoly.gcd_dvd_left A B) (DensePoly.gcd_dvd_right A B)
    have hall : ∀ b ∈ complements inp.images, G ∣ b :=
      dvd_complements hj hk hjk hGj hGk
    obtain ⟨H, hH⟩ := dvd_uniCombination inp.witness _ hall
    let p := inp.setup.prime.m
    have hp : Hex.Nat.Prime p := inp.setup.prime.prime
    have hpq : (p : Int) ∣ (inp.setup.modulus : Int) := by
      apply Int.natCast_dvd_natCast.mpr
      unfold Setup.modulus
      have := Nat.pow_dvd_pow p (Nat.pos_of_ne_zero hexp)
      rwa [Nat.pow_one] at this
    have hcongr : ZPoly.congr (G * H) 1 p := by
      intro t
      have := coeffsDivisible_coeff hcop t
      rw [zSub_eq, DensePoly.coeff_sub_ring, hH] at this
      exact Int.emod_eq_zero_of_dvd
        (Int.dvd_trans hpq (Int.dvd_of_emod_eq_zero this))
    obtain ⟨K, hK⟩ := hGj
    have hG0 : G ≠ 0 := by
      intro h0; rw [h0] at hGsize; rw [← hGsize] at hg2; simp at hg2
    have hK0 : K ≠ 0 := by
      intro h0
      apply hFj0
      change Fj = 0
      rw [hK, h0, DensePoly.mul_comm_poly, DensePoly.zero_mul]
    have hlc := ZPoly.leadingCoeff_mul_of_nonzero G K hG0 hK0
    rw [← hK] at hlc
    apply no_inverse_mod_prime hp (by omega) _ hcongr
    intro hdvd
    apply firstPrimeDivisor_none hprime Fj hFjmem
    rw [hlc]
    exact Int.emod_eq_zero_of_dvd (Int.dvd_mul_of_dvd_left hdvd)
  rcases DensePoly.bezout_monicize_gcd A B with ⟨s, t, hst⟩
  refine ⟨s, t, ?_⟩
  rw [hst, DensePoly.monicize_eq_scale]
  exact scale_inv_const hgsize

/-! # Coefficient levels in the non-main variables -/

/-- Every coefficient below non-main level `K` vanishes. -/
def Vanish (i : Fin (n + 1)) (K : Nat) (p : MvPoly (n + 1) Int cmp) : Prop :=
  ∀ u, MvPoly.coeff u p ≠ 0 → K ≤ nonMainDegree i u

/-- Every nonzero coefficient lies at non-main level at most `K`. -/
def Within (i : Fin (n + 1)) (K : Nat) (p : MvPoly (n + 1) Int cmp) : Prop :=
  ∀ u, MvPoly.coeff u p ≠ 0 → nonMainDegree i u ≤ K

/-- A sum fold of `f + g` from `a + b` is the sum of the folds of `f` from `a` and of `g` from
`b`. -/
private theorem foldl_add_split {α : Type} (f g : α → Nat) :
    ∀ (l : List α) (a b : Nat),
      l.foldl (fun s j => s + (f j + g j)) (a + b) =
        l.foldl (fun s j => s + f j) a + l.foldl (fun s j => s + g j) b
  | [], _, _ => rfl
  | x :: l, a, b => by
      simp only [List.foldl_cons]
      rw [show a + b + (f x + g x) = (a + f x) + (b + g x) by omega]
      exact foldl_add_split f g l _ _

/-- The total degree in the non-main variables is additive under monomial multiplication. -/
theorem nonMainDegree_mul (i : Fin (n + 1)) (a b : Mono (n + 1)) :
    nonMainDegree i (Mono.mul a b) = nonMainDegree i a + nonMainDegree i b := by
  unfold nonMainDegree
  have h := foldl_add_split (fun j => Mono.degreeOf (remainingVar i j) a)
    (fun j => Mono.degreeOf (remainingVar i j) b) (List.finRange n) 0 0
  rw [← h]
  congr
  funext s j
  congr 1
  unfold Mono.degreeOf
  exact Mono.getElem_mul a b _

/-- A left fold adding `f ab` over a list on which `f` vanishes returns its starting value. -/
private theorem foldl_coeff_zero {l : List (Mono (n + 1) × Mono (n + 1))}
    {f : Mono (n + 1) × Mono (n + 1) → Int} (h : ∀ ab ∈ l, f ab = 0) :
    ∀ acc, l.foldl (fun acc ab => acc + f ab) acc = acc := by
  induction l with
  | nil => intro acc; rfl
  | cons ab l ih =>
      intro acc
      rw [List.foldl_cons, h ab (by simp), Int.add_zero]
      exact ih (fun x hx => h x (List.mem_cons_of_mem ab hx)) acc

/-- Products of polynomials vanishing below non-main levels `K` and `L` vanish below level
`K + L`. -/
theorem vanish_mul {i : Fin (n + 1)} {K L : Nat}
    {A B : MvPoly (n + 1) Int cmp} (hA : Vanish i K A) (hB : Vanish i L B) :
    Vanish i (K + L) (A * B) := by
  intro u hu
  apply Classical.byContradiction
  intro hlt
  apply hu
  rw [MvPoly.coeff_mul]
  apply foldl_coeff_zero _ 0
  intro ab hab
  have hmul := (Mono.splits_mem_iff u ab.1 ab.2).mp hab
  have hsum := nonMainDegree_mul i ab.1 ab.2
  rw [hmul] at hsum
  by_cases ha : MvPoly.coeff ab.1 A = 0
  · rw [ha, Int.zero_mul]
  · by_cases hb : MvPoly.coeff ab.2 B = 0
    · rw [hb, Int.mul_zero]
    · have := hA _ ha
      have := hB _ hb
      omega

/-- Products of polynomials of non-main total degree at most `K` and `L` have non-main
total degree at most `K + L`. -/
theorem within_mul {i : Fin (n + 1)} {K L : Nat}
    {A B : MvPoly (n + 1) Int cmp} (hA : Within i K A) (hB : Within i L B) :
    Within i (K + L) (A * B) := by
  intro u hu
  apply Classical.byContradiction
  intro hlt
  apply hu
  rw [MvPoly.coeff_mul]
  apply foldl_coeff_zero _ 0
  intro ab hab
  have hmul := (Mono.splits_mem_iff u ab.1 ab.2).mp hab
  have hsum := nonMainDegree_mul i ab.1 ab.2
  rw [hmul] at hsum
  by_cases ha : MvPoly.coeff ab.1 A = 0
  · rw [ha, Int.zero_mul]
  · by_cases hb : MvPoly.coeff ab.2 B = 0
    · rw [hb, Int.mul_zero]
    · have := hA _ ha
      have := hB _ hb
      omega

/-- Every polynomial vanishes below non-main level `0`. -/
theorem vanish_zero (i : Fin (n + 1)) (A : MvPoly (n + 1) Int cmp) :
    Vanish i 0 A := fun _ _ => Nat.zero_le _

/-- Vanishing below a non-main level is preserved by multiplying on the right by any
polynomial. -/
theorem vanish_mul_left {i : Fin (n + 1)} {K : Nat}
    {A : MvPoly (n + 1) Int cmp} (B : MvPoly (n + 1) Int cmp)
    (hA : Vanish i K A) : Vanish i K (A * B) := by
  simpa using vanish_mul hA (vanish_zero i B)

/-- Vanishing below a non-main level is preserved by multiplying on the left by any
polynomial. -/
theorem vanish_mul_right {i : Fin (n + 1)} {K : Nat}
    (A : MvPoly (n + 1) Int cmp) {B : MvPoly (n + 1) Int cmp}
    (hB : Vanish i K B) : Vanish i K (A * B) := by
  simpa using vanish_mul (vanish_zero i A) hB

/-- Vanishing below non-main level `K` is closed under addition. -/
theorem vanish_add {i : Fin (n + 1)} {K : Nat}
    {A B : MvPoly (n + 1) Int cmp} (hA : Vanish i K A) (hB : Vanish i K B) :
    Vanish i K (A + B) := by
  intro u hu
  rw [MvPoly.coeff_add] at hu
  by_cases ha : MvPoly.coeff u A = 0
  · rw [ha, Int.zero_add] at hu
    exact hB u hu
  · exact hA u ha

/-- Vanishing below non-main level `K` is closed under negation. -/
theorem vanish_neg {i : Fin (n + 1)} {K : Nat}
    {A : MvPoly (n + 1) Int cmp} (hA : Vanish i K A) : Vanish i K (-A) := by
  intro u hu
  rw [MvPoly.coeff_neg] at hu
  exact hA u (by omega)

/-- Vanishing below non-main level `K` is closed under subtraction. -/
theorem vanish_sub {i : Fin (n + 1)} {K : Nat}
    {A B : MvPoly (n + 1) Int cmp} (hA : Vanish i K A) (hB : Vanish i K B) :
    Vanish i K (A - B) := by
  intro u hu
  rw [MvPoly.coeff_sub] at hu
  by_cases ha : MvPoly.coeff u A = 0
  · rw [ha] at hu
    exact hB u (by omega)
  · exact hA u ha

/-- Vanishing below non-main level `K` implies vanishing below every lower level `L ≤ K`. -/
theorem vanish_mono {i : Fin (n + 1)} {K L : Nat} (hKL : L ≤ K)
    {A : MvPoly (n + 1) Int cmp} (hA : Vanish i K A) : Vanish i L A :=
  fun u hu => Nat.le_trans hKL (hA u hu)

/-- A polynomial vanishing above its own level bound is zero. -/
theorem eq_zero_of_vanish_within {i : Fin (n + 1)} {K : Nat}
    {A : MvPoly (n + 1) Int cmp} (hv : Vanish i (K + 1) A)
    (hw : Within i K A) : A = 0 := by
  apply MvPoly.ext
  intro u
  rw [MvPoly.coeff_zero]
  apply Classical.byContradiction
  intro hu
  have := hv u hu
  have := hw u hu
  omega

/-! # Products of tuples -/

/-- The product of a cons list is the head times the product of the tail. -/
theorem mvProduct_cons (x : MvPoly (n + 1) Int cmp)
    (l : List (MvPoly (n + 1) Int cmp)) :
    mvProduct (x :: l) = x * mvProduct l := by
  unfold mvProduct
  rw [List.foldl_cons, MvPoly.one_mul]
  exact Frame.foldl_mul_eq l x

/-- The product of a list factors as its `j`-th entry times the product of the remaining
entries. -/
theorem mvProduct_eraseIdx :
    ∀ (l : List (MvPoly (n + 1) Int cmp)) (j : Nat) (hj : j < l.length),
      mvProduct l = l[j] * mvProduct (l.eraseIdx j)
  | [], _, hj => by simp at hj
  | x :: l, 0, _ => by
      rw [mvProduct_cons]
      rfl
  | x :: l, j + 1, hj => by
      have hj' : j < l.length := by simpa using hj
      rw [mvProduct_cons, List.eraseIdx_cons_succ, mvProduct_cons,
        mvProduct_eraseIdx l j hj']
      change x * (l[j] * _) = l[j] * (x * _)
      rw [← MvPoly.mul_assoc, ← MvPoly.mul_assoc, MvPoly.mul_comm x]

/-- Products of tuples agreeing below level `K` agree below level `K`. -/
theorem vanish_mvProduct {i : Fin (n + 1)} {K : Nat} :
    ∀ (Q P : List (MvPoly (n + 1) Int cmp)), Q.length = P.length →
      (∀ m (hq : m < Q.length) (hp : m < P.length), Vanish i K (Q[m] - P[m])) →
      Vanish i K (mvProduct Q - mvProduct P)
  | [], [], _, _ => by
      intro u hu
      exfalso
      apply hu
      rw [MvPoly.coeff_sub, Int.sub_self]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | q :: Q, p :: P, hlen, h => by
      rw [mvProduct_cons, mvProduct_cons]
      have hlen' : Q.length = P.length := by simpa using hlen
      have hrest := vanish_mvProduct Q P hlen' (fun m hq hp =>
        h (m + 1) (by simpa using hq) (by simpa using hp))
      have hhead := h 0 (by simp) (by simp)
      have hid : q * mvProduct Q - p * mvProduct P =
          (q - p) * mvProduct Q + p * (mvProduct Q - mvProduct P) := by
        grind
      rw [hid]
      exact vanish_add (vanish_mul_left _ hhead) (vanish_mul_right _ hrest)

/-! # Embedding images in the main variable -/

/-- Embed an integer polynomial in the main variable. -/
def emb (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (F : ZPoly) : MvPoly (n + 1) Int cmp :=
  MvPoly.ofUnivariate (cmp := cmp) i cmp'
    (denseMapCoeffs (fun c : Int => (MvPoly.C c : MvPoly n Int cmp')) F)

/-- The constant `0` is the zero polynomial. -/
private theorem C_zero' : (MvPoly.C (0 : Int) : MvPoly n Int cmp') = 0 :=
  MvPoly.C_zero

/-- The constant embedding is additive. -/
private theorem C_add' (a b : Int) :
    (MvPoly.C (a + b) : MvPoly n Int cmp') = MvPoly.C a + MvPoly.C b := by
  apply MvPoly.ext
  intro m
  rw [MvPoly.coeff_add, MvPoly.coeff_C, MvPoly.coeff_C, MvPoly.coeff_C]
  split <;> simp

/-- The constant embedding is multiplicative. -/
private theorem C_mul' (a b : Int) :
    (MvPoly.C (a * b) : MvPoly n Int cmp') = MvPoly.C a * MvPoly.C b := by
  apply MvPoly.ext
  intro m
  rw [MvPoly.coeff_C_mul, MvPoly.coeff_C, MvPoly.coeff_C]
  split <;> simp

/-- The recursive view in the main variable of `emb i cmp' F` is `F` with every coefficient
embedded as a constant. -/
theorem toUnivariate_emb (F : ZPoly) :
    MvPoly.toUnivariate i cmp' (emb (cmp := cmp) i cmp' F) =
      denseMapCoeffs (fun c : Int => (MvPoly.C c : MvPoly n Int cmp')) F :=
  MvPoly.toUnivariate_ofUnivariate i _

/-- Embedding a univariate integer polynomial in the main variable is multiplicative. -/
theorem emb_mul (F G : ZPoly) :
    emb (cmp := cmp) i cmp' (F * G) = emb i cmp' F * emb i cmp' G := by
  have h := MvPoly.toUnivariate_mul (cmp := cmp) (cmp' := cmp') i
    (emb i cmp' F) (emb i cmp' G)
  rw [toUnivariate_emb, toUnivariate_emb] at h
  rw [← MvPoly.ofUnivariate_toUnivariate (cmp := cmp) i (cmp' := cmp')
    (emb i cmp' F * emb i cmp' G), h]
  unfold emb
  rw [denseMapCoeffs_mul _ C_zero' C_add' C_mul']

/-- Embedding a univariate integer polynomial in the main variable is additive. -/
theorem emb_add (F G : ZPoly) :
    emb (cmp := cmp) i cmp' (F + G) = emb i cmp' F + emb i cmp' G := by
  have h := MvPoly.toUnivariate_add (cmp := cmp) (cmp' := cmp') i
    (emb i cmp' F) (emb i cmp' G)
  rw [toUnivariate_emb, toUnivariate_emb] at h
  rw [← MvPoly.ofUnivariate_toUnivariate (cmp := cmp) i (cmp' := cmp')
    (emb i cmp' F + emb i cmp' G), h]
  unfold emb
  congr 1
  apply DensePoly.ext_coeff
  intro t
  rw [coeff_denseMapCoeffs _ C_zero', DensePoly.coeff_add F G t (by rfl), C_add',
    DensePoly.coeff_add _ _ t (MvPoly.add_zero _),
    coeff_denseMapCoeffs _ C_zero', coeff_denseMapCoeffs _ C_zero']

/-- The coefficient of `emb i cmp' F` at `u` is the coefficient of `F` at the `i`-exponent of
`u` when `u` involves only the main variable, and `0` otherwise. -/
theorem coeff_emb (F : ZPoly) (u : Mono (n + 1)) :
    MvPoly.coeff u (emb (cmp := cmp) i cmp' F) =
      if MvPoly.removeVar i u = Mono.zero then F.coeff (Mono.degreeOf i u)
      else 0 := by
  have h := MvPoly.ofUnivariate_coeff (cmp := cmp) i
    (denseMapCoeffs (fun c : Int => (MvPoly.C c : MvPoly n Int cmp')) F)
    (Mono.degreeOf i u) (MvPoly.removeVar i u)
  rw [MvPoly.insertVar_removeVar] at h
  unfold emb
  rw [h, coeff_denseMapCoeffs _ C_zero', MvPoly.coeff_C]

/-- The `j`-th exponent of a monomial with `x_i` removed is the exponent of the `j`-th remaining
variable. -/
private theorem removeVar_getElem (i : Fin (n + 1)) (u : Mono (n + 1))
    (j : Fin n) : (MvPoly.removeVar i u)[j] = u[remainingVar i j] := by
  unfold MvPoly.removeVar remainingVar
  by_cases hlt : j.val < i.val
  · simp [hlt, Hex.Vector.ofFn']
  · simp [hlt, Hex.Vector.ofFn']

/-- A natural-number sum fold vanishes only if its start and every summand vanish. -/
private theorem foldl_sum_eq_zero {α : Type} (f : α → Nat) :
    ∀ (l : List α) (a : Nat), l.foldl (fun s j => s + f j) a = 0 →
      a = 0 ∧ ∀ j ∈ l, f j = 0
  | [], a, h => ⟨h, fun _ hj => by cases hj⟩
  | x :: l, a, h => by
      rw [List.foldl_cons] at h
      obtain ⟨h1, h2⟩ := foldl_sum_eq_zero f l _ h
      refine ⟨by omega, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · exact h2 j hj

/-- A natural-number sum fold from `0` of vanishing summands is `0`. -/
private theorem foldl_sum_zero {α : Type} (f : α → Nat) :
    ∀ (l : List α), (∀ j ∈ l, f j = 0) → l.foldl (fun s j => s + f j) 0 = 0
  | [], _ => rfl
  | x :: l, h => by
      rw [List.foldl_cons, h x (by simp), Nat.add_zero]
      exact foldl_sum_zero f l (fun j hj => h j (List.mem_cons_of_mem x hj))

/-- A monomial has non-main total degree `0` exactly when it involves only the main
variable. -/
theorem nonMainDegree_eq_zero_iff (i : Fin (n + 1)) (u : Mono (n + 1)) :
    nonMainDegree i u = 0 ↔ MvPoly.removeVar i u = Mono.zero := by
  constructor
  · intro h
    obtain ⟨-, hall⟩ := foldl_sum_eq_zero _ _ _ h
    apply Vector.ext
    intro j hj
    have := hall ⟨j, hj⟩ (List.mem_finRange _)
    change (MvPoly.removeVar i u)[(⟨j, hj⟩ : Fin n)] = (Mono.zero : Mono n)[(⟨j, hj⟩ : Fin n)]
    rw [removeVar_getElem, Mono.getElem_zero]
    exact this
  · intro h
    apply foldl_sum_zero
    intro j _
    have := congrArg (fun m : Mono n => m[j]) h
    simp only [removeVar_getElem, Mono.getElem_zero] at this
    exact this

/-- An embedded univariate polynomial has non-main total degree `0`. -/
theorem within_emb (F : ZPoly) : Within i 0 (emb (cmp := cmp) i cmp' F) := by
  intro u hu
  rw [coeff_emb] at hu
  split at hu
  · rename_i h
    exact Nat.le_of_eq ((nonMainDegree_eq_zero_iff i u).mpr h)
  · exact False.elim (hu rfl)

/-! # Images at the origin -/

/-- A nonconstant monomial evaluates to `0` at the origin. -/
private theorem prod_origin_of_ne {m : Mono n} (hm : m ≠ Mono.zero) :
    Mono.prod (fun _ => (0 : Int)) m = 0 := by
  have hj : ∃ j : Fin n, m[j] ≠ 0 := by
    apply Classical.byContradiction
    intro hno
    apply hm
    apply Vector.ext
    intro j hj
    have := Classical.not_not.mp (fun h => hno ⟨⟨j, hj⟩, h⟩)
    change m[(⟨j, hj⟩ : Fin n)] = (Mono.zero : Mono n)[(⟨j, hj⟩ : Fin n)]
    rw [Mono.getElem_zero]
    exact this
  rcases hj with ⟨j, hj⟩
  unfold Mono.prod
  apply Frame.foldl_mul_zero_of_mem
  refine ⟨j, List.mem_finRange j, ?_⟩
  rw [Mono.powBySq_eq_pow]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [hk, Lean.Grind.Semiring.pow_succ, Int.mul_zero]

/-- Evaluating at the origin a term list with no constant term adds nothing to the starting
value: each term `c * x ^ m` with `m ≠ 0` evaluates to `0`. -/
private theorem foldl_origin_off {L : List (Mono n × Int)}
    (h : ∀ t ∈ L, t.1 ≠ Mono.zero) :
    ∀ acc : Int, L.foldl
      (fun acc term => acc + term.2 * Mono.prod (fun _ => (0 : Int)) term.1) acc =
        acc := by
  induction L with
  | nil => intro acc; rfl
  | cons t L ih =>
      intro acc
      rw [List.foldl_cons, prod_origin_of_ne (h t (by simp)), Int.mul_zero,
        Int.add_zero]
      exact ih (fun x hx => h x (List.mem_cons_of_mem t hx)) acc

/-- Evaluating at the origin a term list with distinct monomials adds exactly the coefficient of
its constant term `t₀` to the starting value. -/
private theorem foldl_origin_on {L : List (Mono n × Int)}
    (hnd : (L.map Prod.fst).Nodup) {t₀ : Mono n × Int} (ht₀ : t₀ ∈ L)
    (hzero : t₀.1 = Mono.zero) :
    ∀ acc : Int, L.foldl
      (fun acc term => acc + term.2 * Mono.prod (fun _ => (0 : Int)) term.1) acc =
        acc + t₀.2 := by
  induction L with
  | nil => cases ht₀
  | cons t L ih =>
      intro acc
      rw [List.map_cons, List.nodup_cons] at hnd
      rw [List.foldl_cons]
      rcases List.mem_cons.mp ht₀ with rfl | hmem
      · rw [hzero, Mono.prod_zero, Int.mul_one]
        apply foldl_origin_off
        intro x hx hx0
        apply hnd.1
        rw [List.mem_map]
        exact ⟨x, hx, hx0.trans hzero.symm⟩
      · have hne : t.1 ≠ Mono.zero := by
          intro ht
          apply hnd.1
          rw [List.mem_map]
          exact ⟨t₀, hmem, hzero.trans ht.symm⟩
        rw [prod_origin_of_ne hne, Int.mul_zero, Int.add_zero]
        exact ih hnd.2 hmem acc

/-- Evaluation at the origin reads the constant coefficient. -/
theorem evalHorner_origin (c : MvPoly n Int cmp') :
    MvPoly.evalHorner (fun _ => (0 : Int)) c = MvPoly.coeff Mono.zero c := by
  rw [MvPoly.evalHorner_eq, MvPoly.eval_eq]
  by_cases hmem : Mono.zero ∈ c.monomials
  · unfold MvPoly.monomials at hmem
    rcases List.mem_map.mp hmem with ⟨t₀, ht₀, hz⟩
    have hnd := MvPoly.monomials_nodup c
    unfold MvPoly.monomials at hnd
    rw [foldl_origin_on hnd ht₀ hz 0, Int.zero_add]
    have := MvPoly.coeff_eq_of_mem_terms c (m := t₀.1) (c := t₀.2) ht₀
    rw [← hz, this]
  · rw [MvPoly.coeff_eq_zero_of_not_mem _ _ hmem]
    apply foldl_origin_off
    intro t ht hz
    apply hmem
    unfold MvPoly.monomials
    exact List.mem_map.mpr ⟨t, ht, hz⟩

/-- A polynomial agrees with the embedding of its image at the origin on every
monomial free of the non-main variables. -/
theorem vanish_sub_emb (P : MvPoly (n + 1) Int cmp) :
    Vanish i 1 (P - emb i cmp' (imageAt i cmp' (fun _ => 0) P)) := by
  intro u hu
  apply Classical.byContradiction
  intro hlt
  have h0 : nonMainDegree i u = 0 := by omega
  have hrem := (nonMainDegree_eq_zero_iff i u).mp h0
  apply hu
  rw [MvPoly.coeff_sub, coeff_emb, ite_eq_left hrem, imageAt_coeff,
    evalHorner_origin, ← hrem, MvPoly.toUnivariate_coeff,
    MvPoly.insertVar_removeVar, Int.sub_self]

/-! # Main-variable degrees -/

/-- The `i`-exponent of any monomial in the support of `P` is at most the degree of `P` in
`x_i`. -/
theorem degreeOf_mono_le {P : MvPoly (n + 1) Int cmp} {u : Mono (n + 1)}
    (hu : MvPoly.coeff u P ≠ 0) : Mono.degreeOf i u ≤ MvPoly.degreeOf i P := by
  have hmono : u ∈ P.monomials := (MvPoly.mem_monomials_iff u P).mpr hu
  unfold MvPoly.monomials at hmono
  rcases List.mem_map.mp hmono with ⟨entry, hentry, hfirst⟩
  have hle := List.le_foldl_max_of_mem P.termsList
    (fun term => Mono.degreeOf i term.1) (init := 0) hentry
  rw [hfirst] at hle
  rw [MvPoly.degreeOf_eq]
  rw [MvPoly.foldTerms_eq_foldl_termsList]
  exact hle

/-- Two polynomials with the same main-variable degree and leading
coefficient agree at every monomial of at least that main degree. -/
theorem coeff_eq_of_top {P Q : MvPoly (n + 1) Int cmp} {d : Nat}
    (hP : MvPoly.degreeOf i P = d) (hQ : MvPoly.degreeOf i Q = d)
    (hlc : lcIn i cmp' P = lcIn i cmp' Q) (u : Mono (n + 1))
    (hu : d ≤ Mono.degreeOf i u) : MvPoly.coeff u P = MvPoly.coeff u Q := by
  rcases Nat.lt_or_eq_of_le hu with hlt | heq
  · have hp : MvPoly.coeff u P = 0 := Classical.byContradiction fun h => by
      have := degreeOf_mono_le (i := i) h; omega
    have hq : MvPoly.coeff u Q = 0 := Classical.byContradiction fun h => by
      have := degreeOf_mono_le (i := i) h; omega
    rw [hp, hq]
  · have key : ∀ R : MvPoly (n + 1) Int cmp, MvPoly.degreeOf i R = d →
        MvPoly.coeff u R = MvPoly.coeff (MvPoly.removeVar i u) (lcIn i cmp' R) := by
      intro R hR
      have h := MvPoly.toUnivariate_coeff (cmp' := cmp') i R
        (Mono.degreeOf i u) (MvPoly.removeVar i u)
      rw [MvPoly.insertVar_removeVar] at h
      rw [← h, ← heq, ← hR, toUnivariate_coeff_degree]
      rfl
    rw [key P hP, key Q hQ, hlc]


/-! # Main-degree cancellation -/

/-- A dense polynomial with a nonzero coefficient at `s` and only zero coefficients above `s` has
size `s + 1`. -/
private theorem size_eq_succ {S : Type} [Zero S] [DecidableEq S]
    {p : DensePoly S} {s : Nat} (hs : p.coeff s ≠ 0)
    (habove : ∀ k, s < k → p.coeff k = 0) : p.size = s + 1 := by
  rcases Nat.lt_or_ge s p.size with hlt | hle
  · apply Classical.byContradiction
    intro hne
    have hpos : 0 < p.size := by omega
    exact DensePoly.coeff_last_ne_zero_of_pos_size p hpos
      (habove (p.size - 1) (by omega))
  · exact absurd (DensePoly.coeff_eq_zero_of_size_le p hle) hs

/-- The constant of a nonzero integer is nonzero. -/
private theorem C_ne_zero {c : Int} (hc : c ≠ 0) :
    (MvPoly.C c : MvPoly n Int cmp') ≠ 0 := by
  intro h
  have := congrArg (MvPoly.coeff Mono.zero) h
  rw [MvPoly.coeff_C, MvPoly.coeff_zero] at this
  exact hc (by simpa using this)

/-- A nonzero polynomial has a nonzero coefficient. -/
private theorem exists_coeff_ne {c : MvPoly n Int cmp'} (hc : c ≠ 0) :
    ∃ m, MvPoly.coeff m c ≠ 0 := by
  apply Classical.byContradiction
  intro hno
  apply hc
  apply MvPoly.ext
  intro m
  rw [MvPoly.coeff_zero]
  exact Classical.byContradiction fun h => hno ⟨m, h⟩

/-- Multiplying by the embedding of a nonzero image raises the main degree by
that image's degree, so the product cannot vanish from that degree upward
unless the cofactor is zero. -/
theorem eq_zero_of_top {F : ZPoly} (hF : 0 < F.size) {Y : MvPoly (n + 1) Int cmp}
    (h : ∀ u, F.size - 1 ≤ Mono.degreeOf i u →
      MvPoly.coeff u (emb i cmp' F * Y) = 0) : Y = 0 := by
  apply Classical.byContradiction
  intro hY
  let A := denseMapCoeffs (fun c : Int => (MvPoly.C c : MvPoly n Int cmp')) F
  let B := MvPoly.toUnivariate i cmp' Y
  have hlc : F.coeff (F.size - 1) ≠ 0 :=
    DensePoly.coeff_last_ne_zero_of_pos_size F hF
  have hA : A.size = F.size := by
    have := size_eq_succ (p := A) (s := F.size - 1)
      (by
        change (denseMapCoeffs _ F).coeff _ ≠ _
        rw [coeff_denseMapCoeffs _ C_zero']
        exact C_ne_zero hlc)
      (by
        intro k hk
        change (denseMapCoeffs _ F).coeff _ = _
        rw [coeff_denseMapCoeffs _ C_zero',
          DensePoly.coeff_eq_zero_of_size_le F (by omega)]
        exact C_zero')
    omega
  have hB : 0 < B.size := by
    apply Classical.byContradiction
    intro hB
    apply hY
    apply MvPoly.ext
    intro u
    have hu := MvPoly.toUnivariate_coeff (cmp' := cmp') i Y
      (Mono.degreeOf i u) (MvPoly.removeVar i u)
    rw [MvPoly.insertVar_removeVar] at hu
    rw [MvPoly.coeff_zero, ← hu]
    change MvPoly.coeff _ (B.coeff _) = 0
    rw [DensePoly.coeff_eq_zero_of_size_le B (by omega)]
    exact MvPoly.coeff_zero _
  have hBlc : B.coeff (B.size - 1) ≠ 0 :=
    DensePoly.coeff_last_ne_zero_of_pos_size B hB
  obtain ⟨m, hm⟩ := exists_coeff_ne hBlc
  have htop := DensePoly.coeff_mul_top A B (by omega) hB
  have hmul : MvPoly.toUnivariate i cmp' (emb (cmp := cmp) i cmp' F * Y) = A * B := by
    rw [MvPoly.toUnivariate_mul, toUnivariate_emb]
  let t := A.size - 1 + (B.size - 1)
  have hu := MvPoly.toUnivariate_coeff (cmp' := cmp') i
    (emb (cmp := cmp) i cmp' F * Y) t m
  rw [hmul, htop, h _ (by rw [MvPoly.degreeOf_insertVar]; omega)] at hu
  change MvPoly.coeff m ((denseMapCoeffs _ F).coeff _ * B.coeff _) = 0 at hu
  rw [coeff_denseMapCoeffs _ C_zero', MvPoly.coeff_C_mul, hA] at hu
  rcases Int.mul_eq_zero.mp hu with h1 | h1
  · exact hlc h1
  · exact hm h1

/-- Removing a variable from the zero monomial gives the zero monomial. -/
private theorem removeVar_zero (i : Fin (n + 1)) :
    MvPoly.removeVar i (Mono.zero : Mono (n + 1)) = Mono.zero := by
  apply Vector.ext
  intro j hj
  change (MvPoly.removeVar i Mono.zero)[(⟨j, hj⟩ : Fin n)] =
    (Mono.zero : Mono n)[(⟨j, hj⟩ : Fin n)]
  rw [removeVar_getElem, Mono.getElem_zero, Mono.getElem_zero]

/-- Every exponent of the zero monomial is `0`. -/
private theorem degreeOf_mono_zero (i : Fin (n + 1)) :
    Mono.degreeOf i (Mono.zero : Mono (n + 1)) = 0 := by
  unfold Mono.degreeOf
  exact Mono.getElem_zero i

/-- Embedding a constant univariate polynomial gives the same multivariate constant. -/
theorem emb_C (N : Int) :
    emb (cmp := cmp) i cmp' (DensePoly.C N) = MvPoly.C N := by
  apply MvPoly.ext
  intro u
  rw [coeff_emb, MvPoly.coeff_C, DensePoly.coeff_C]
  by_cases hu : u = Mono.zero
  · subst hu
    rw [ite_eq_left (removeVar_zero i), degreeOf_mono_zero, ite_eq_left rfl,
      ite_eq_left rfl]
  · rw [ite_eq_right hu]
    by_cases h1 : MvPoly.removeVar i u = Mono.zero
    · rw [ite_eq_left h1]
      have h2 : Mono.degreeOf i u ≠ 0 := by
        intro h2
        apply hu
        rw [← MvPoly.insertVar_removeVar i u, h1, h2,
          ← removeVar_zero i, ← degreeOf_mono_zero i, MvPoly.insertVar_removeVar]
      rw [ite_eq_right h2]
      rfl
    · rw [ite_eq_right h1]

/-! # Integer Bezout relations between images -/

/-- The rational image of integer polynomials is additive. -/
private theorem toRatPoly_add (F G : ZPoly) :
    ZPoly.toRatPoly (F + G) = ZPoly.toRatPoly F + ZPoly.toRatPoly G := by
  apply DensePoly.ext_coeff
  intro t
  rw [ZPoly.coeff_toRatPoly, DensePoly.coeff_add_semiring,
    DensePoly.coeff_add_semiring, ZPoly.coeff_toRatPoly, ZPoly.coeff_toRatPoly]
  simp

/-- The rational image of integer polynomials is injective. -/
private theorem toRatPoly_inj {F G : ZPoly}
    (h : ZPoly.toRatPoly F = ZPoly.toRatPoly G) : F = G := by
  apply DensePoly.ext_coeff
  intro t
  have := congrArg (fun r : DensePoly Rat => r.coeff t) h
  simp only [ZPoly.coeff_toRatPoly] at this
  exact_mod_cast this

/-- A rational Bezout relation clears to an integer one with a nonzero
constant on the right. -/
theorem int_bezout {F G : ZPoly}
    (h : ∃ u v : DensePoly Rat,
      u * ZPoly.toRatPoly F + v * ZPoly.toRatPoly G = 1) :
    ∃ U V : ZPoly, ∃ N : Int, N ≠ 0 ∧ U * F + V * G = DensePoly.C N := by
  obtain ⟨u, v, huv⟩ := h
  let a := (ZPoly.clearDenominators u).1
  let b := (ZPoly.clearDenominators v).1
  have ha : 0 < a := ZPoly.clearDenominators_pos u
  have hb : 0 < b := ZPoly.clearDenominators_pos v
  refine ⟨DensePoly.C (b : Int) * (ZPoly.clearDenominators u).2,
    DensePoly.C (a : Int) * (ZPoly.clearDenominators v).2, (a : Int) * (b : Int),
    Int.mul_ne_zero (by omega) (by omega), ?_⟩
  apply toRatPoly_inj
  rw [toRatPoly_add, ZPoly.toRatPoly_mul, ZPoly.toRatPoly_mul, ZPoly.toRatPoly_mul,
    ZPoly.toRatPoly_mul, ZPoly.toRatPoly_C, ZPoly.toRatPoly_C, ZPoly.toRatPoly_C,
    ZPoly.toRatPoly_clearDenominators, ZPoly.toRatPoly_clearDenominators,
    DensePoly.scale_eq_C_mul, DensePoly.scale_eq_C_mul]
  have hab : (((a : Int) * (b : Int) : Int) : Rat) = ((a : Int) : Rat) * ((b : Int) : Rat) := by
    simp
  rw [hab, ← DensePoly.C_mul_C]
  have hna : ((a : Int) : Rat) = (a : Rat) := rfl
  have hnb : ((b : Int) : Rat) = (b : Rat) := rfl
  rw [hna, hnb]
  calc _ = DensePoly.C (a : Rat) * DensePoly.C (b : Rat) *
        (u * ZPoly.toRatPoly F + v * ZPoly.toRatPoly G) := by grind
    _ = _ := by rw [huv]; grind

/-- The constant `1` is the polynomial `1`. -/
private theorem C_one' : (MvPoly.C (1 : Int) : MvPoly n Int cmp') = 1 := by
  apply MvPoly.ext
  intro m
  rw [MvPoly.coeff_C, MvPoly.coeff_one]

/-- `X` is coprime to `E` up to a nonzero integer constant. -/
def Bez (E X : MvPoly (n + 1) Int cmp) : Prop :=
  ∃ U V : MvPoly (n + 1) Int cmp, ∃ N : Int, N ≠ 0 ∧ U * E + V * X = MvPoly.C N

/-- If every entry of `l` is coprime to `E` up to a nonzero integer constant, so is their
product. -/
theorem bez_mvProduct {E : MvPoly (n + 1) Int cmp} :
    ∀ l : List (MvPoly (n + 1) Int cmp), (∀ X ∈ l, Bez E X) → Bez E (mvProduct l)
  | [], _ => ⟨0, 1, 1, by decide, by
      rw [C_one']
      have : mvProduct ([] : List (MvPoly (n + 1) Int cmp)) = 1 := rfl
      rw [this]
      grind⟩
  | X :: l, h => by
      obtain ⟨U₁, V₁, N₁, hN₁, h₁⟩ := h X (by simp)
      obtain ⟨U₂, V₂, N₂, hN₂, h₂⟩ :=
        bez_mvProduct l (fun Y hY => h Y (List.mem_cons_of_mem X hY))
      refine ⟨U₁ * U₂ * E + U₁ * V₂ * mvProduct l + V₁ * X * U₂, V₁ * V₂,
        N₁ * N₂, Int.mul_ne_zero hN₁ hN₂, ?_⟩
      rw [mvProduct_cons, C_mul', ← h₁, ← h₂]
      grind

/-- A Bézout identity over `ℚ` for two integer univariate polynomials yields, after
clearing denominators and embedding in the main variable, coprimality of the
embeddings up to a nonzero integer constant. -/
theorem bez_emb {F G : ZPoly}
    (h : ∃ u v : DensePoly Rat,
      u * ZPoly.toRatPoly F + v * ZPoly.toRatPoly G = 1) :
    Bez (emb (cmp := cmp) i cmp' F) (emb i cmp' G) := by
  obtain ⟨U, V, N, hN, hUV⟩ := int_bezout h
  refine ⟨emb i cmp' U, emb i cmp' V, N, hN, ?_⟩
  rw [← emb_mul, ← emb_mul, ← emb_add, hUV, emb_C]


/-! # Uniqueness of compatible lifts -/

/-- Having non-main total degree at most `K` is closed under addition. -/
theorem within_add {i : Fin (n + 1)} {K : Nat}
    {A B : MvPoly (n + 1) Int cmp} (hA : Within i K A) (hB : Within i K B) :
    Within i K (A + B) := by
  intro u hu
  rw [MvPoly.coeff_add] at hu
  by_cases ha : MvPoly.coeff u A = 0
  · exact hB u (by omega)
  · exact hA u ha

/-- The identity behind one level of the uniqueness induction: with the scalar Bezout relation
`U * E + V * Cj = N` and `Q * RQ = P * RP`, `N * (Q - P) + E * (V * (RQ - RP) - U * (Q - P))`
equals `-(V * ((Q - P) * (RQ - Cj) + (P - E) * (RQ - RP)))`. -/
private theorem step_identity {Q P RQ RP Cj E U V : MvPoly (n + 1) Int cmp}
    {N : Int} (hB : U * E + V * Cj = MvPoly.C N) (h0 : Q * RQ = P * RP) :
    MvPoly.C N * (Q - P) + E * (V * (RQ - RP) - U * (Q - P)) =
      -(V * ((Q - P) * (RQ - Cj) + (P - E) * (RQ - RP))) := by
  rw [← hB]
  grind

/-- One level of the uniqueness induction: agreement of every factor to
non-main level `K + 1` forces agreement of factor `Q` to level `K + 2`. -/
private theorem step {K : Nat} {Q P RQ RP Cj U V : MvPoly (n + 1) Int cmp}
    {N : Int} {F : ZPoly} (hF : 0 < F.size) (hN : N ≠ 0)
    (hB : U * emb i cmp' F + V * Cj = MvPoly.C N) (h0 : Q * RQ = P * RP)
    (hD : Vanish i (K + 1) (Q - P)) (hW : Vanish i (K + 1) (RQ - RP))
    (hRC : Vanish i 1 (RQ - Cj)) (hPE : Vanish i 1 (P - emb i cmp' F))
    (htop : ∀ u, F.size - 1 ≤ Mono.degreeOf i u → MvPoly.coeff u (Q - P) = 0) :
    Vanish i (K + 2) (Q - P) := by
  have hR := vanish_neg (vanish_mul_right V (vanish_add (vanish_mul hD hRC)
    (vanish_mono (K := 1 + (K + 1)) (by omega) (vanish_mul hPE hW))))
  rw [← step_identity hB h0] at hR
  let keep : Mono (n + 1) → Bool := fun u => decide (nonMainDegree i u ≤ K + 1)
  have hcT : ∀ (Y : MvPoly (n + 1) Int cmp) u, MvPoly.coeff u (Y.restrictBy keep) =
      if nonMainDegree i u ≤ K + 1 then MvPoly.coeff u Y else 0 := by
    intro Y u
    rw [MvPoly.coeff_restrictBy]
    simp [keep]
  have hhi : ∀ Y : MvPoly (n + 1) Int cmp, Vanish i (K + 2) (Y - Y.restrictBy keep) := by
    intro Y u hu
    rw [MvPoly.coeff_sub, hcT] at hu
    split at hu
    · omega
    · omega
  have hlo : ∀ Y : MvPoly (n + 1) Int cmp, Within i (K + 1) (Y.restrictBy keep) := by
    intro Y u hu
    rw [hcT] at hu
    split at hu
    · assumption
    · omega
  have hC : Within i 0 (MvPoly.C N : MvPoly (n + 1) Int cmp) := by
    rw [← emb_C (i := i) (cmp' := cmp')]
    exact within_emb _
  let X := V * (RQ - RP) - U * (Q - P)
  let D' := (Q - P).restrictBy keep
  let X' := X.restrictBy keep
  have hZv : Vanish i (K + 2) (MvPoly.C N * D' + emb i cmp' F * X') := by
    have h := vanish_sub hR (vanish_add (vanish_mul_right (MvPoly.C N) (hhi (Q - P)))
      (vanish_mul_right (emb i cmp' F) (hhi X)))
    have heq : MvPoly.C N * D' + emb i cmp' F * X' =
        (MvPoly.C N * (Q - P) + emb i cmp' F * X) -
          (MvPoly.C N * (Q - P - D') + emb i cmp' F * (X - X')) := by grind
    rw [heq]
    exact h
  have hZw : Within i (K + 1) (MvPoly.C N * D' + emb i cmp' F * X') := by
    have h1 := within_mul hC (hlo (Q - P))
    have h2 := within_mul (within_emb (cmp := cmp) (i := i) (cmp' := cmp') F) (hlo X)
    rw [Nat.zero_add] at h1 h2
    exact within_add h1 h2
  have hZ := eq_zero_of_vanish_within hZv hZw
  have hX' : X' = 0 := by
    apply eq_zero_of_top (i := i) (cmp' := cmp') hF
    intro u hu
    have hc := congrArg (MvPoly.coeff u) hZ
    rw [MvPoly.coeff_add, MvPoly.coeff_zero, MvPoly.coeff_C_mul, hcT] at hc
    split at hc
    · rw [htop u hu] at hc
      omega
    · omega
  have hD' : ∀ u, MvPoly.coeff u D' = 0 := by
    intro u
    have hc := congrArg (MvPoly.coeff u) hZ
    rw [hX', MvPoly.mul_zero, MvPoly.add_zero, MvPoly.coeff_C_mul,
      MvPoly.coeff_zero] at hc
    rcases Int.mul_eq_zero.mp hc with h | h
    · exact absurd h hN
    · exact h
  intro u hu
  apply Classical.byContradiction
  intro hlt
  have := hD' u
  rw [hcT, ite_eq_left (by omega)] at this
  exact hu this

/-- A relation holding between corresponding entries of two lists still holds between the
corresponding entries after erasing the same index from both. -/
private theorem eraseIdx_pair {α : Type} {Q P : List α} (j : Nat)
    (R : α → α → Prop)
    (h : ∀ m (hq : m < Q.length) (hp : m < P.length), R Q[m] P[m]) :
    ∀ m (hq : m < (Q.eraseIdx j).length) (hp : m < (P.eraseIdx j).length),
      R (Q.eraseIdx j)[m] (P.eraseIdx j)[m] := by
  intro m hq hp
  rw [List.length_eraseIdx] at hq hp
  rw [List.getElem_eraseIdx, List.getElem_eraseIdx]
  split
  · exact h _ _ _
  · exact h _ _ _

/-- Exact factor tuples with the same embedded images at the origin, the same
main-degree tops, and the same product, coincide once the images are
pairwise coprime. -/
theorem eq_of_lifts {Fs : List ZPoly} {P Q : List (MvPoly (n + 1) Int cmp)}
    (hP : P.length = Fs.length) (hQ : Q.length = Fs.length)
    (hpos : ∀ m (hm : m < Fs.length), 0 < Fs[m].size)
    (hprod : mvProduct P = mvProduct Q)
    (hPE : ∀ m (hp : m < P.length) (hm : m < Fs.length),
      Vanish i 1 (P[m] - emb i cmp' Fs[m]))
    (hQE : ∀ m (hq : m < Q.length) (hm : m < Fs.length),
      Vanish i 1 (Q[m] - emb i cmp' Fs[m]))
    (htop : ∀ m (hq : m < Q.length) (hp : m < P.length) (hm : m < Fs.length) u,
      Fs[m].size - 1 ≤ Mono.degreeOf i u → MvPoly.coeff u (Q[m] - P[m]) = 0)
    (hbez : ∀ j (hj : j < Fs.length), Bez (emb i cmp' Fs[j])
      (mvProduct ((Fs.map (emb (cmp := cmp) i cmp')).eraseIdx j))) :
    P = Q := by
  have level : ∀ K m (hq : m < Q.length) (hp : m < P.length),
      Vanish i (K + 1) (Q[m] - P[m]) := by
    intro K
    induction K with
    | zero =>
        intro m hq hp
        have hm : m < Fs.length := by omega
        have h := vanish_sub (hQE m hq hm) (hPE m hp hm)
        have heq : Q[m] - P[m] =
            (Q[m] - emb i cmp' Fs[m]) - (P[m] - emb i cmp' Fs[m]) := by grind
        rw [heq]
        exact h
    | succ K ih =>
        intro j hq hp
        have hj : j < Fs.length := by omega
        obtain ⟨U, V, N, hN, hB⟩ := hbez j hj
        have hW := vanish_mvProduct (i := i) (K := K + 1) (Q.eraseIdx j) (P.eraseIdx j)
          (by rw [List.length_eraseIdx, List.length_eraseIdx]; split <;> (try split) <;> omega)
          (eraseIdx_pair j (fun a b => Vanish i (K + 1) (a - b)) ih)
        have hRC := vanish_mvProduct (i := i) (K := 1) (Q.eraseIdx j)
          ((Fs.map (emb (cmp := cmp) i cmp')).eraseIdx j)
          (by
            rw [List.length_eraseIdx, List.length_eraseIdx, List.length_map]
            split <;> (try split) <;> omega)
          (eraseIdx_pair j (fun a b => Vanish i 1 (a - b)) (by
            intro m hq he
            rw [List.getElem_map]
            exact hQE m hq (by simpa using he)))
        have h0 : Q[j] * mvProduct (Q.eraseIdx j) = P[j] * mvProduct (P.eraseIdx j) := by
          rw [← mvProduct_eraseIdx Q j hq, ← mvProduct_eraseIdx P j hp, hprod]
        exact step (hpos j hj) hN hB h0 (ih j hq hp) hW hRC (hPE j hp hj)
          (htop j hq hp hj)
  apply List.ext_getElem (by omega)
  intro m hp hq
  apply MvPoly.ext
  intro u
  apply Classical.byContradiction
  intro hne
  have := level (nonMainDegree i u) m hq hp u (by rw [MvPoly.coeff_sub]; omega)
  omega


/-! # The lift input pins down the tuple -/

/-- An in-range `getD` is indexing. -/
private theorem getD_eq {α : Type} {l : List α} {m : Nat} (d : α) (hm : m < l.length) :
    l.getD m d = l[m] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
  rfl

/-- If `firstLeadingImage?` finds no index, each supplied leading coefficient evaluates at
`a` to the leading coefficient of the matching univariate image. -/
theorem firstLeadingImage_none {a : Fin n → Int} :
    ∀ {j : Nat} {Fs : List ZPoly} {Ls : List (MvPoly n Int cmp')},
      firstLeadingImage? a j Fs Ls = none →
      ∀ m (hF : m < Fs.length) (hL : m < Ls.length),
        MvPoly.eval a Ls[m] = Fs[m].leadingCoeff
  | _, [], [], _, m, hF, _ => by simp at hF
  | _, [], _ :: _, h, _, _, _ => by simp [firstLeadingImage?] at h
  | _, _ :: _, [], h, _, _, _ => by simp [firstLeadingImage?] at h
  | j, F :: Fs, L :: Ls, h, m, hF, hL => by
      unfold firstLeadingImage? at h
      split at h
      · cases h
      rename_i hne
      cases m with
      | zero => simpa using hne
      | succ m =>
          exact firstLeadingImage_none h m (by simpa using hF) (by simpa using hL)

/-- Horner evaluation of `0` is `0`. -/
private theorem evalHorner_zero' (a : Fin n → Int) :
    MvPoly.evalHorner a (0 : MvPoly n Int cmp') = 0 := by
  rw [MvPoly.evalHorner_eq, MvPoly.eval_eq]
  rfl

/-- The main degree of a factor is the degree of its image when the
leading coefficient survives evaluation. -/
theorem degreeOf_eq_of_image {f : MvPoly (n + 1) Int cmp} {F : ZPoly}
    {a : Fin n → Int} (himg : imageAt i cmp' a f = F)
    (hlc : MvPoly.eval a (lcIn i cmp' f) = F.leadingCoeff) (hF : 0 < F.size) :
    MvPoly.degreeOf i f = F.size - 1 := by
  have hne : F.leadingCoeff ≠ 0 := DensePoly.leadingCoeff_ne_zero_of_pos_size F hF
  have hs := size_eq_succ (p := F) (s := MvPoly.degreeOf i f)
    (by
      have hcD : F.coeff (MvPoly.degreeOf i f) = MvPoly.eval a (lcIn i cmp' f) := by
        rw [← himg, imageAt_coeff, toUnivariate_coeff_degree, MvPoly.evalHorner_eq]
        rfl
      rw [hcD, hlc]
      exact hne)
    (by
      intro k hk
      rw [← himg, imageAt_coeff,
        DensePoly.coeff_eq_zero_of_size_le _
          (Nat.le_trans (toUnivariate_size_le_degree i cmp' f) hk)]
      exact evalHorner_zero' a)
  omega

/-- Shifting the non-main variables fixes `1`. -/
theorem shift_one (i : Fin (n + 1)) (a : Fin n → Int) :
    shift i a (1 : MvPoly (n + 1) Int cmp) = 1 := by
  have h := shift_mul i a (1 : MvPoly (n + 1) Int cmp) (unshift i a 1)
  rw [MvPoly.one_mul, unshift_shift] at h
  calc shift i a 1 = shift i a 1 * 1 := (MvPoly.mul_one _).symm
    _ = 1 := h.symm

/-- Shifting the non-main variables commutes with taking the product of a list. -/
theorem mvProduct_map_shift (i : Fin (n + 1)) (a : Fin n → Int) :
    ∀ l : List (MvPoly (n + 1) Int cmp),
      mvProduct (l.map (shift i a)) = shift i a (mvProduct l)
  | [] => (shift_one i a).symm
  | x :: l => by
      rw [List.map_cons, mvProduct_cons, mvProduct_cons, shift_mul,
        mvProduct_map_shift i a l]

/-- At most one exact factor tuple is compatible with a valid lift input. -/
theorem lifts_eq {inp : Input n cmp cmp'} {fs gs : List (MvPoly (n + 1) Int cmp)}
    (h : valid inp = true) (h1 : IsLiftOf inp fs) (h2 : IsLiftOf inp gs) :
    fs = gs := by
  obtain ⟨hlen, -, -, -, hpos, hlead, -, -⟩ := valid_facts h
  obtain ⟨hf1, hf2, hf3, hf4⟩ := h1
  obtain ⟨hg1, hg2, hg3, hg4⟩ := h2
  have hsize : ∀ m (hm : m < inp.images.length), 2 ≤ inp.images[m].size :=
    fun m hm => imagesPositive_size hpos _ (List.getElem_mem hm)
  have hdeg : ∀ (f : MvPoly (n + 1) Int cmp) m (hm : m < inp.images.length),
      imageAt inp.setup.main cmp' inp.setup.point f = inp.images[m] →
      lcIn inp.setup.main cmp' f = inp.leading.getD m 0 →
      MvPoly.degreeOf inp.setup.main f = inp.images[m].size - 1 := by
    intro f m hm hfi hfl
    refine degreeOf_eq_of_image hfi ?_ (by have := hsize m hm; omega)
    rw [hfl, getD_eq 0 (by omega)]
    exact firstLeadingImage_none hlead m hm (by omega)
  have himg : ∀ (fs : List (MvPoly (n + 1) Int cmp)), fs.length = inp.images.length →
      (∀ j, j < inp.images.length →
        imageAt inp.setup.main cmp' inp.setup.point (fs.getD j 0) =
          inp.images.getD j 0) →
      ∀ m (hf : m < fs.length) (hm : m < inp.images.length),
        imageAt inp.setup.main cmp' inp.setup.point fs[m] = inp.images[m] := by
    intro fs _ h3 m hf hm
    have := h3 m hm
    rwa [getD_eq 0 hf, getD_eq 0 hm] at this
  have hlc : ∀ (fs : List (MvPoly (n + 1) Int cmp)),
      (∀ j, j < inp.images.length →
        lcIn inp.setup.main cmp' (fs.getD j 0) = inp.leading.getD j 0) →
      ∀ m (hf : m < fs.length) (hm : m < inp.images.length),
        lcIn inp.setup.main cmp' fs[m] = inp.leading.getD m 0 := by
    intro fs h4 m hf hm
    have := h4 m hm
    rwa [getD_eq 0 hf] at this
  have hPQ : fs.map (shift inp.setup.main inp.setup.point) =
      gs.map (shift inp.setup.main inp.setup.point) := by
    apply eq_of_lifts (i := inp.setup.main) (cmp' := cmp') (Fs := inp.images)
    · simp [hf1]
    · simp [hg1]
    · intro m hm
      have := hsize m hm
      omega
    · rw [mvProduct_map_shift, mvProduct_map_shift, hf2, hg2]
    · intro m hp hm
      have := vanish_sub_emb (i := inp.setup.main) (cmp' := cmp')
        ((fs.map (shift inp.setup.main inp.setup.point))[m])
      rw [List.getElem_map]
      rwa [List.getElem_map, imageAt_shift,
        himg fs hf1 hf3 m (by simpa using hp) hm] at this
    · intro m hq hm
      have := vanish_sub_emb (i := inp.setup.main) (cmp' := cmp')
        ((gs.map (shift inp.setup.main inp.setup.point))[m])
      rw [List.getElem_map]
      rwa [List.getElem_map, imageAt_shift,
        himg gs hg1 hg3 m (by simpa using hq) hm] at this
    · intro m hq hp hm u hu
      have hfm : m < fs.length := by simpa using hp
      have hgm : m < gs.length := by simpa using hq
      rw [MvPoly.coeff_sub, List.getElem_map, List.getElem_map,
        coeff_eq_of_top (i := inp.setup.main) (cmp' := cmp')
          (P := shift inp.setup.main inp.setup.point gs[m])
          (Q := shift inp.setup.main inp.setup.point fs[m])
          (d := inp.images[m].size - 1)
          (by rw [degreeOf_shift]
              exact hdeg _ m hm (himg gs hg1 hg3 m hgm hm) (hlc gs hg4 m hgm hm))
          (by rw [degreeOf_shift]
              exact hdeg _ m hm (himg fs hf1 hf3 m hfm hm) (hlc fs hf4 m hfm hm))
          (by rw [lcIn_shift, lcIn_shift, hlc gs hg4 m hgm hm, hlc fs hf4 m hfm hm])
          u hu, Int.sub_self]
    · intro j hj
      apply bez_mvProduct
      intro X hX
      obtain ⟨k, hk, hkj, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hX
      have hk' : k < inp.images.length := by simpa using hk
      rw [List.getElem_map]
      have hc := images_coprime h j k hj hk' (Ne.symm hkj)
      rw [getD_eq 0 hj, getD_eq 0 hk'] at hc
      exact bez_emb hc
  have := congrArg (List.map (unshift inp.setup.main inp.setup.point)) hPQ
  simpa [List.map_map, Function.comp_def] using this

end Hex.MvHensel
