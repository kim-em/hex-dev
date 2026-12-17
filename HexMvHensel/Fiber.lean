/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHensel.Unique

@[expose] public section

/-!
Uniqueness of factor tuples modulo `q` inside a truncation box.

For a fixed non-main monomial `m`, the coefficients of `x_i^e m` form a
univariate polynomial in the main variable: the fibre of `p` over `m`.
Two tuples with the same univariate images, the same coefficients from the
image degrees upward, and congruent products in the box differ by a tuple
whose fibres over every box monomial of non-main degree `K` satisfy the
homogeneous univariate partial-fraction equation modulo `q`, once the
fibres of lower non-main degree are known to vanish.  The univariate
uniqueness theorem then makes those fibres vanish too.
-/

namespace Hex.MvHensel

open Hex
open Hex.MvPoly

variable {n : Nat}
  {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  {cmp' : Mono n → Mono n → Ordering}
  [IsMonomialOrder cmp] [IsMonomialOrder cmp']

/-! # Fibres over non-main monomials -/

/-- The coefficient of the non-main monomial `m`, as a polynomial in the main
variable. -/
def fiber (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (m : Mono n) (p : MvPoly (n + 1) Int cmp) : ZPoly :=
  denseMapCoeffs (MvPoly.coeff m) (MvPoly.toUnivariate i cmp' p)

/-- The `e`-th coefficient of the fibre of `p` over `m` is the coefficient of
`x_i^e · m` in `p`. -/
theorem coeff_fiber (i : Fin (n + 1)) (m : Mono n) (p : MvPoly (n + 1) Int cmp) (e : Nat) :
    (fiber i cmp' m p).coeff e = MvPoly.coeff (MvPoly.insertVar i e m) p := by
  unfold fiber
  rw [coeff_denseMapCoeffs _ (MvPoly.coeff_zero m), MvPoly.toUnivariate_coeff]

/-- Taking the fibre over a non-main monomial is additive. -/
theorem fiber_add (i : Fin (n + 1)) (m : Mono n) (A B : MvPoly (n + 1) Int cmp) :
    fiber i cmp' m (A + B) = fiber i cmp' m A + fiber i cmp' m B := by
  apply DensePoly.ext_coeff
  intro e
  rw [coeff_fiber, DensePoly.coeff_add _ _ e (by rfl), coeff_fiber, coeff_fiber,
    MvPoly.coeff_add]

/-- Every fibre of the zero polynomial is zero. -/
theorem fiber_zero (i : Fin (n + 1)) (m : Mono n) :
    fiber i cmp' m (0 : MvPoly (n + 1) Int cmp) = 0 := by
  apply DensePoly.ext_coeff
  intro e
  rw [coeff_fiber, MvPoly.coeff_zero, DensePoly.coeff_zero]

/-- Multiplying by an embedded univariate polynomial multiplies every fibre
by it. -/
theorem fiber_mul_emb (i : Fin (n + 1)) (m : Mono n) (A : MvPoly (n + 1) Int cmp)
    (G : ZPoly) :
    fiber i cmp' m (A * emb i cmp' G) = fiber i cmp' m A * G := by
  unfold fiber
  rw [MvPoly.toUnivariate_mul, toUnivariate_emb]
  have hC0 : (MvPoly.C (0 : Int) : MvPoly n Int cmp') = 0 := MvPoly.C_zero
  have hz : MvPoly.coeff m (0 : MvPoly n Int cmp') = 0 := MvPoly.coeff_zero m
  apply DensePoly.ext_coeff
  intro k
  rw [coeff_denseMapCoeffs _ hz, DensePoly.coeff_mul, DensePoly.mulCoeffSum_eq_diagonal,
    DensePoly.diagonalSum_eq_degree_bound, DensePoly.coeff_mul,
    DensePoly.mulCoeffSum_eq_diagonal, DensePoly.diagonalSum_eq_degree_bound]
  have hfold : ∀ (xs : List Nat) (acc : MvPoly n Int cmp'),
      MvPoly.coeff m (xs.foldl (fun z t => z + DensePoly.diagonalMulCoeffTerm
          (MvPoly.toUnivariate i cmp' A)
          (denseMapCoeffs (fun c : Int => (MvPoly.C c : MvPoly n Int cmp')) G) k t) acc) =
        xs.foldl (fun z t => z + DensePoly.diagonalMulCoeffTerm
          (denseMapCoeffs (MvPoly.coeff m) (MvPoly.toUnivariate i cmp' A)) G k t)
          (MvPoly.coeff m acc) := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons t ts ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih, MvPoly.coeff_add]
        congr 1
        unfold DensePoly.diagonalMulCoeffTerm
        by_cases hkt : k < t
        · rw [ite_eq_left hkt, ite_eq_left hkt, hz]
        · rw [ite_eq_right hkt, ite_eq_right hkt, coeff_denseMapCoeffs _ hC0,
            coeff_denseMapCoeffs _ hz, MvPoly.mul_comm, MvPoly.coeff_C_mul, Int.mul_comm]
  have h := hfold (List.range (k + 1)) 0
  rw [hz] at h
  exact h

/-- The fibre over `m` of `Σ_j D_j · emb C_j` is `Σ_j fiber D_j · C_j`, so a
multivariate combination with univariate cofactors reduces fibrewise to a univariate
combination. -/
theorem fiber_dot (i : Fin (n + 1)) (m : Mono n) :
    ∀ (Ds : List (MvPoly (n + 1) Int cmp)) (Cs : List ZPoly),
      fiber i cmp' m (Frame.dot Ds (Cs.map (emb i cmp'))) =
        Frame.dot (Ds.map (fiber i cmp' m)) Cs
  | D :: Ds, C :: Cs => by
      rw [List.map_cons, List.map_cons, Frame.dot_cons, Frame.dot_cons, fiber_add,
        fiber_mul_emb, fiber_dot i m Ds Cs]
  | [], _ => by
      show fiber i cmp' m 0 = 0
      exact fiber_zero i m
  | _ :: _, [] => by
      show fiber i cmp' m 0 = 0
      exact fiber_zero i m

/-! # Divisibility of product coefficients -/

/-- If `q` divides the coefficient of `A` at every monomial `a` that pairs with a
nonzero coefficient of `B` to give `w`, then `q` divides the coefficient of `A * B` at `w`. -/
theorem dvd_coeff_mul {q : Nat} {A B : MvPoly (n + 1) Int cmp} {w : Mono (n + 1)}
    (h : ∀ a b, Mono.mul a b = w → MvPoly.coeff b B ≠ 0 → (q : Int) ∣ MvPoly.coeff a A) :
    (q : Int) ∣ MvPoly.coeff w (A * B) := by
  rw [MvPoly.coeff_mul]
  have key : ∀ (l : List (Mono (n + 1) × Mono (n + 1))) (acc : Int), (q : Int) ∣ acc →
      (∀ ab ∈ l, Mono.mul ab.1 ab.2 = w) →
      (q : Int) ∣ l.foldl
        (fun acc ab => acc + MvPoly.coeff ab.1 A * MvPoly.coeff ab.2 B) acc := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons ab l ih =>
        intro acc hacc hl
        rw [List.foldl_cons]
        apply ih _ _ (fun x hx => hl x (List.mem_cons_of_mem ab hx))
        apply Int.dvd_add hacc
        by_cases hb : MvPoly.coeff ab.2 B = 0
        · rw [hb, Int.mul_zero]
          exact Int.dvd_zero _
        · exact Int.dvd_trans (h ab.1 ab.2 (hl ab (by simp)) hb) (Int.dvd_mul_right _ _)
  exact key _ 0 (Int.dvd_zero _) (fun ab hab => (Mono.splits_mem_iff w ab.1 ab.2).mp hab)

/-- Agreement modulo `q` at every box monomial below non-main level `K`. -/
def Below (i : Fin (n + 1)) (d : Fin n → Nat) (q K : Nat) (D : MvPoly (n + 1) Int cmp) :
    Prop :=
  ∀ u, (∀ z, Mono.degreeOf (remainingVar i z) u ≤ d z) → nonMainDegree i u < K →
    (q : Int) ∣ MvPoly.coeff u D

/-- If `D` is divisible by `q` below non-main level `K` in the box and `R` has no
terms of non-main degree `0`, then `q` divides the coefficient of `D * R` at every box
monomial of non-main degree at most `K`. -/
theorem dvd_coeff_mul_vanish {i : Fin (n + 1)} {d : Fin n → Nat} {q K : Nat}
    {D R : MvPoly (n + 1) Int cmp} (hD : Below i d q K D) (hR : Vanish i 1 R)
    {w : Mono (n + 1)} (hw : ∀ z, Mono.degreeOf (remainingVar i z) w ≤ d z)
    (hK : nonMainDegree i w ≤ K) :
    (q : Int) ∣ MvPoly.coeff w (D * R) := by
  apply dvd_coeff_mul
  intro a b hab hb
  have h1 := hR b hb
  have hsum := nonMainDegree_mul i a b
  rw [hab] at hsum
  apply hD a _ (by omega)
  intro z
  have h := congrArg (Mono.degreeOf (remainingVar i z)) hab
  rw [degreeOf_monoMul] at h
  have := hw z
  omega

/-- Two monomials with the same exponents in every non-main variable have the same
non-main total degree. -/
theorem nonMainDegree_congr (i : Fin (n + 1)) {a b : Mono (n + 1)}
    (h : ∀ z, Mono.degreeOf (remainingVar i z) a = Mono.degreeOf (remainingVar i z) b) :
    nonMainDegree i a = nonMainDegree i b := by
  unfold nonMainDegree
  congr 1
  funext s z
  rw [h z]

/-- Replacing each right factor by the embedding of its image changes a
dot product only by multiples of `q` at box monomials of level `K`. -/
theorem dvd_dot_sub {i : Fin (n + 1)} {d : Fin n → Nat} {q K : Nat}
    {w : Mono (n + 1)} (hw : ∀ z, Mono.degreeOf (remainingVar i z) w ≤ d z)
    (hK : nonMainDegree i w ≤ K) :
    ∀ (Ds Ts : List (MvPoly (n + 1) Int cmp)), (∀ D ∈ Ds, Below i d q K D) →
      (q : Int) ∣ MvPoly.coeff w (Frame.dot Ds Ts) -
        MvPoly.coeff w (Frame.dot Ds
          (Ts.map fun T => emb i cmp' (imageAt i cmp' (fun _ => 0) T)))
  | D :: Ds, T :: Ts, hDs => by
      rw [List.map_cons, Frame.dot_cons, Frame.dot_cons, MvPoly.coeff_add, MvPoly.coeff_add]
      have h1 := dvd_coeff_mul_vanish (hDs D (by simp)) (vanish_sub_emb (cmp' := cmp') T) hw hK
      have h2 := dvd_dot_sub hw hK Ds Ts (fun D' hD' => hDs D' (List.mem_cons_of_mem D hD'))
      have heq : D * (T - emb i cmp' (imageAt i cmp' (fun _ => 0) T)) =
          D * T - D * emb i cmp' (imageAt i cmp' (fun _ => 0) T) := by grind
      rw [heq, MvPoly.coeff_sub] at h1
      have h3 := Int.dvd_add h1 h2
      have hr : MvPoly.coeff w (D * T) + MvPoly.coeff w (Frame.dot Ds Ts) -
          (MvPoly.coeff w (D * emb i cmp' (imageAt i cmp' (fun _ => 0) T)) +
            MvPoly.coeff w (Frame.dot Ds
              (Ts.map fun T => emb i cmp' (imageAt i cmp' (fun _ => 0) T)))) =
          MvPoly.coeff w (D * T) -
              MvPoly.coeff w (D * emb i cmp' (imageAt i cmp' (fun _ => 0) T)) +
            (MvPoly.coeff w (Frame.dot Ds Ts) -
              MvPoly.coeff w (Frame.dot Ds
                (Ts.map fun T => emb i cmp' (imageAt i cmp' (fun _ => 0) T)))) := by
        omega
      rw [hr]
      exact h3
  | [], _, _ => by
      show (q : Int) ∣ MvPoly.coeff w 0 - MvPoly.coeff w 0
      rw [Int.sub_self]
      exact Int.dvd_zero _
  | _ :: _, [], _ => by
      show (q : Int) ∣ MvPoly.coeff w 0 - MvPoly.coeff w 0
      rw [Int.sub_self]
      exact Int.dvd_zero _

/-- The executable univariate combination `uniCombination` agrees with the pairing
`Frame.dot`. -/
theorem uniCombination_eq_dot (as bs : List ZPoly) :
    uniCombination as bs = Frame.dot as bs := by
  have key : ∀ (as bs : List ZPoly) (acc : ZPoly),
      (as.zip bs).foldl (fun acc pair => zAdd acc (zMul pair.1 pair.2)) acc =
        acc + Frame.dot as bs := by
    intro as
    induction as with
    | nil =>
        intro bs acc
        show acc = acc + 0
        grind
    | cons a as ih =>
        intro bs acc
        cases bs with
        | nil =>
            show acc = acc + 0
            grind
        | cons b bs =>
            rw [List.zip_cons_cons, List.foldl_cons, ih, Frame.dot_cons,
              show zAdd acc (zMul a b) = acc + a * b from by
                rw [zMul_eq]; exact (DensePoly.add_eq_addImpl _ _).symm]
            grind
  unfold uniCombination
  rw [key]
  grind

/-! # Uniqueness modulo `q` -/

/-- Two tuples with the same images at the origin, the same coefficients from
the image degrees upward, and congruent products inside the box are
congruent factor by factor inside the box. -/
theorem boxCongr_of_lifts {q : Nat} {i : Fin (n + 1)} {d : Fin n → Nat}
    {images witness : List ZPoly} (huni : UniValid q images witness)
    {P Q : List (MvPoly (n + 1) Int cmp)}
    (hP : P.length = images.length) (hQ : Q.length = images.length)
    (himP : ∀ j, j < images.length →
      imageAt i cmp' (fun _ => 0) (P.getD j 0) = images.getD j 0)
    (himQ : ∀ j, j < images.length →
      imageAt i cmp' (fun _ => 0) (Q.getD j 0) = images.getD j 0)
    (htop : ∀ j, j < images.length → ∀ u,
      (images.getD j 0).natDegree ≤ Mono.degreeOf i u →
        MvPoly.coeff u (P.getD j 0) = MvPoly.coeff u (Q.getD j 0))
    (hprod : BoxCongr i d q (mvProduct P) (mvProduct Q)) :
    ∀ j, j < images.length → BoxCongr i d q (P.getD j 0) (Q.getD j 0) := by
  let Ds := List.zipWith (· - ·) P Q
  have hDlen : Ds.length = images.length := by
    simp only [Ds, List.length_zipWith, hP, hQ, Nat.min_self]
  have hDget : ∀ j, j < images.length → Ds.getD j 0 = P.getD j 0 - Q.getD j 0 :=
    fun j hj => getD_zipWith _ P Q j (by omega) (by omega)
  let T := Frame.tele P Q
  have hTlen : T.length = images.length := by
    rw [Frame.length_tele P Q (by omega), hP]
  have hPmap : P.map (imageAt i cmp' (fun _ => 0)) = images := by
    apply list_ext_getD (by rw [List.length_map, hP])
    intro j hj
    rw [List.length_map] at hj
    rw [getD_map_of_lt _ _ _ hj, himP j (by omega)]
  have hQmap : Q.map (imageAt i cmp' (fun _ => 0)) = images := by
    apply list_ext_getD (by rw [List.length_map, hQ])
    intro j hj
    rw [List.length_map] at hj
    rw [getD_map_of_lt _ _ _ hj, himQ j (by omega)]
  have hTimg : T.map (imageAt i cmp' (fun _ => 0)) = complements images := by
    rw [Frame.complements_eq]
    exact Frame.tele_map _ (Frame.imageAt0_mul i) (Frame.imageAt0_one i) P Q images hPmap hQmap
  have hdiff : mvProduct P - mvProduct Q = Frame.dot Ds T :=
    Frame.prod_sub_prod P Q (by omega)
  have hsize : ∀ j, j < images.length → 0 < (images.getD j 0).natDegree :=
    huni.positiveDegree
  -- level induction
  have level : ∀ K, ∀ D ∈ Ds, Below i d q K D := by
    intro K
    induction K with
    | zero => intro D _ u _ hu; omega
    | succ K ih =>
        intro D hD u hu hlt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
        · exact ih D hD u hu hlt'
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hD
        have hj' : j < images.length := by omega
        have hDj : Ds[j] = P.getD j 0 - Q.getD j 0 := by
          rw [← hDget j hj', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
            Option.getD_some]
        let m := MvPoly.removeVar i u
        have hrem : ∀ e z, Mono.degreeOf (remainingVar i z) (MvPoly.insertVar i e m) =
            Mono.degreeOf (remainingVar i z) u := by
          intro e z
          rw [Frame.degreeOf_insertVar_remaining, degreeOf_removeVar]
        let tau := Ds.map (fiber i cmp' m)
        have htlen : tau.length = images.length := by rw [List.length_map, hDlen]
        have htau : ∀ j, j < images.length →
            tau.getD j 0 = fiber i cmp' m (P.getD j 0 - Q.getD j 0) := by
          intro j hj
          rw [getD_map_of_lt _ _ _ (by omega), hDget j hj]
        have hdeg : ∀ j, j < images.length →
            (tau.getD j 0).natDegree < (images.getD j 0).natDegree := by
          intro j hj
          have hs : (tau.getD j 0).size ≤ (images.getD j 0).natDegree := by
            apply size_le_of_coeff
            intro e he
            rw [htau j hj, coeff_fiber, MvPoly.coeff_sub,
              htop j hj _ (by rw [MvPoly.degreeOf_insertVar]; exact he), Int.sub_self]
          have := hsize j hj
          rw [DensePoly.natDegree_eq_size_sub_one]
          omega
        have hsum : UniCongr q (uniCombination tau (complements images)) 0 := by
          intro e
          rw [DensePoly.coeff_zero, Int.sub_zero, uniCombination_eq_dot, ← hTimg]
          have hfd := fiber_dot (cmp := cmp) (cmp' := cmp') i m Ds
            (T.map (imageAt i cmp' (fun _ => 0)))
          simp only [List.map_map, Function.comp_def] at hfd
          rw [← hfd, coeff_fiber]
          have hw : ∀ z, Mono.degreeOf (remainingVar i z) (MvPoly.insertVar i e m) ≤ d z :=
            fun z => by rw [hrem]; exact hu z
          have hK : nonMainDegree i (MvPoly.insertVar i e m) ≤ K := by
            rw [nonMainDegree_congr i (hrem e)]
            omega
          have h1 := dvd_dot_sub (cmp' := cmp') hw hK Ds T ih
          have h2 : (q : Int) ∣ MvPoly.coeff (MvPoly.insertVar i e m) (Frame.dot Ds T) := by
            rw [← hdiff, MvPoly.coeff_sub]
            exact Int.dvd_of_emod_eq_zero (hprod _ hw)
          have h3 := Int.dvd_sub h2 h1
          rw [Int.sub_sub_self] at h3
          exact Int.emod_eq_zero_of_dvd h3
        have hu' := solveUni_unique huni.modulus huni.lengths huni.positiveDegree
          huni.unitLeading huni.identity htlen hdeg hsum j hj' (Mono.degreeOf i u)
        have hzero : (solveUni q images witness 0).getD j 0 = 0 := by
          unfold solveUni
          rw [List.getD_eq_getElem?_getD]
          cases hget : (solveUniGo q 0 images witness)[j]? with
          | none => rfl
          | some F => exact Frame.solveUniGo_zero q images witness F (List.mem_of_getElem? hget)
        rw [hzero, DensePoly.coeff_zero, Int.sub_zero, htau j hj', coeff_fiber,
          MvPoly.insertVar_removeVar] at hu'
        rw [hDj]
        exact Int.dvd_of_emod_eq_zero hu'
  intro j hj u hu
  have hmem : Ds.getD j 0 ∈ Ds := getD_mem (by omega)
  have h := level (nonMainDegree i u + 1) _ hmem u hu (Nat.lt_succ_self _)
  rw [hDget j hj, MvPoly.coeff_sub] at h
  exact Int.emod_eq_zero_of_dvd h

end Hex.MvHensel
