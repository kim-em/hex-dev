/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHensel.Box

@[expose] public section

/-!
The stagewise EEZ lift.  Computation takes place after shifting the evaluation
point to zero.  Every stage first installs the prescribed leading coefficient
through the new variable, then corrects each power of that variable using the
multivariate diophantine solver at the fixed coefficient modulus.
-/

namespace Hex.MvHensel

open Hex
open Hex.MvPoly

variable {n : Nat}
  {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  {cmp' : Mono n → Mono n → Ordering}
  [IsMonomialOrder cmp] [IsMonomialOrder cmp']

/-! # Stage helpers -/

/-- Multivariate complementary products, in tuple order. -/
def mvComplements {k : Nat} {order : Mono k → Mono k → Ordering}
    [IsMonomialOrder order] :
    List (MvPoly k Int order) → List (MvPoly k Int order) :=
  complementProducts (· * ·) 1

/-- Install one prefix of the prescribed shifted leading coefficients. -/
def installLeading? (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (count : Nat) :
    List (MvPoly (n + 1) Int cmp) → List (MvPoly n Int cmp') →
      Option (List (MvPoly (n + 1) Int cmp))
  | [], [] => some []
  | f :: fs, L :: Ls => do
      let tail ← installLeading? i cmp' count fs Ls
      some (setLc i cmp' (prefixVars count L) f :: tail)
  | _, _ => none

/-- Add one reduced, box-truncated correction at a selected variable power. -/
def applyCorrections? (q : Nat) (i : Fin (n + 1))
    (d : Fin n → Nat) (selected : Fin (n + 1)) (power : Nat) :
    List (MvPoly (n + 1) Int cmp) →
      List (MvPoly (n + 1) Int cmp) →
        Option (List (MvPoly (n + 1) Int cmp))
  | [], [] => some []
  | f :: fs, delta :: deltas => do
      let tail ← applyCorrections? q i d selected power fs deltas
      let correction := embedPower selected power
        (reduceMod q (truncate i d delta))
      some ((f + correction) :: tail)
  | _, _ => none

/-- Two shifted factors have the same image, selected-variable leading
coefficient, and selected-variable degree. -/
def SameFrame (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (f g : MvPoly (n + 1) Int cmp) : Prop :=
  imageAt i cmp' (fun _ => 0) g = imageAt i cmp' (fun _ => 0) f ∧
  lcIn i cmp' g = lcIn i cmp' f ∧
  MvPoly.degreeOf i g = MvPoly.degreeOf i f

open Frame in
/-- A correction below the main degree and divisible by a non-main variable
leaves the shifted image, leading coefficient, and main degree unchanged. -/
theorem sameFrame_add {i : Fin (n + 1)} {y : Fin n}
    {f c : MvPoly (n + 1) Int cmp}
    (hc : Supp (fun u => Mono.degreeOf i u < MvPoly.degreeOf i f ∧
      0 < Mono.degreeOf (remainingVar i y) u) c) :
    SameFrame i cmp' f (f + c) := by
  have htop : ∀ u, MvPoly.degreeOf i f ≤ Mono.degreeOf i u →
      MvPoly.coeff u c = 0 := by
    intro u hu
    apply Classical.byContradiction
    intro hne
    have := (hc u hne).1
    omega
  have hlow : ∀ u, Mono.degreeOf (remainingVar i y) u = 0 →
      MvPoly.coeff u c = 0 := by
    intro u hu
    apply Classical.byContradiction
    intro hne
    have := (hc u hne).2
    omega
  have hdeg : MvPoly.degreeOf i (f + c) = MvPoly.degreeOf i f := by
    apply Nat.le_antisymm
    · apply degreeOf_le
      intro u hu
      rw [MvPoly.coeff_add] at hu
      by_cases hf : MvPoly.coeff u f = 0
      · rw [hf, Int.zero_add] at hu
        exact Nat.le_of_lt (hc u hu).1
      · exact le_degreeOf i hf
    · by_cases hf0 : f = 0
      · rw [hf0]
        simp
      · obtain ⟨u, hu, hud⟩ := exists_degreeOf i hf0
        rw [← hud]
        apply le_degreeOf i
        rw [MvPoly.coeff_add, htop u (Nat.le_of_eq hud.symm), Int.add_zero]
        exact hu
  refine ⟨?_, ?_, hdeg⟩
  · apply DensePoly.ext_coeff
    intro e
    rw [imageAt0_coeff, imageAt0_coeff, MvPoly.coeff_add]
    rw [hlow _ (by rw [degreeOf_insertVar_remaining, degreeOf_zero]), Int.add_zero]
  · apply MvPoly.ext
    intro m
    rw [lcIn_coeff, lcIn_coeff, hdeg, MvPoly.coeff_add,
      htop _ (by rw [MvPoly.degreeOf_insertVar]; exact Nat.le_refl _), Int.add_zero]

open Frame in
/-- The support of one applied correction. -/
theorem supp_correction (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat)
    (selected : Fin (n + 1)) (power : Nat) (delta : MvPoly (n + 1) Int cmp) :
    Supp (fun u => Mono.degreeOf i u ≤ MvPoly.degreeOf i delta + Mono.degreeOf i
        (Mono.scale power (Mono.unit selected)) ∧
      power ≤ Mono.degreeOf selected u)
      (embedPower selected power (reduceMod q (truncate i d delta))) := by
  have h := supp_embedPower selected power
    (supp_reduceMod q (supp_truncate i d (supp_degreeOf i delta)))
  refine supp_mono h ?_
  rintro u ⟨a, ha, rfl⟩
  rw [degreeOf_monoMul, degreeOf_monoMul, degreeOf_scale_unit selected selected, ite_eq_left rfl]
  exact ⟨Nat.add_le_add_right ha _, Nat.le_add_left _ _⟩

open Frame in
/-- A positive power in a non-main variable and a lower-main-degree
correction preserve every factor's shifted image, leading coefficient, and
main-variable degree. This is the exact preservation fact used by the stage
loop after truncation and symmetric reduction. -/
theorem applyCorrections_frame {q : Nat} {i : Fin (n + 1)}
    {d : Fin n → Nat} {selected : Fin (n + 1)} {power : Nat}
    {factors deltas updated : List (MvPoly (n + 1) Int cmp)}
    (hselected : ∃ y : Fin n, selected = remainingVar i y)
    (hpower : 0 < power)
    (hlength : factors.length = deltas.length)
    (hdegree : ∀ j, j < factors.length →
      MvPoly.degreeOf i (deltas.getD j 0) <
        MvPoly.degreeOf i (factors.getD j 0))
    (happly : applyCorrections? q i d selected power factors deltas =
      some updated) :
    updated.length = factors.length ∧
      ∀ j, j < factors.length →
        SameFrame i cmp' (factors.getD j 0) (updated.getD j 0) := by
  obtain ⟨y, rfl⟩ := hselected
  induction factors generalizing deltas updated with
  | nil =>
      cases deltas with
      | nil =>
          simp only [applyCorrections?, Option.some.injEq] at happly
          subst happly
          exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      | cons _ _ => simp at hlength
  | cons f fs ih =>
      cases deltas with
      | nil => simp at hlength
      | cons delta deltas =>
          simp only [applyCorrections?] at happly
          cases htail : applyCorrections? q i d (remainingVar i y) power fs deltas with
          | none => simp [htail] at happly
          | some tail =>
              simp only [htail, Option.bind_eq_bind, Option.bind_some,
                Option.some.injEq] at happly
              subst happly
              have hlen' : fs.length = deltas.length := by
                simpa using hlength
              have hdeg' : ∀ j, j < fs.length →
                  MvPoly.degreeOf i (deltas.getD j 0) <
                    MvPoly.degreeOf i (fs.getD j 0) := by
                intro j hj
                simpa using hdegree (j + 1) (by simpa using hj)
              obtain ⟨htlen, htframe⟩ := ih hlen' hdeg' htail
              refine ⟨by simp [htlen], ?_⟩
              intro j hj
              cases j with
              | zero =>
                  simp only [List.getD_cons_zero]
                  apply sameFrame_add (y := y)
                  have h0 := hdegree 0 (by simp)
                  simp only [List.getD_cons_zero] at h0
                  refine supp_mono
                    (supp_correction q i d (remainingVar i y) power delta) ?_
                  rintro u ⟨hu, hp⟩
                  rw [degreeOf_scale_unit, ite_eq_right (remainingVar_ne i y).symm] at hu
                  exact ⟨by omega, by omega⟩
              | succ j =>
                  simp only [List.getD_cons_succ]
                  exact htframe j (by simpa using hj)

/-- Lift through every power of one non-main variable. -/
def liftStage (q : Nat) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (d : Fin n → Nat) (images witness : List ZPoly)
    (shiftedTarget : MvPoly (n + 1) Int cmp)
    (shiftedLeading : List (MvPoly n Int cmp'))
    (y : Fin n) (factors : List (MvPoly (n + 1) Int cmp)) :
    Option (List (MvPoly (n + 1) Int cmp)) := do
  let installed ← installLeading? i cmp' (y.val + 1) factors shiftedLeading
  let selected := remainingVar i y
  let bases := mvComplements (installed.map (sliceVar selected 0))
  let stageTarget := prefixNonMain i (y.val + 1) shiftedTarget
  (List.range (d y)).foldlM
    (fun current k => do
      let error := reduceMod q
        (truncate i d (stageTarget - mvProduct current))
      let rhs := sliceVar selected (k + 1) error
      let deltas ←
        diophantinePrefix q i cmp' y.val d bases images witness rhs
      applyCorrections? q i d selected (k + 1) current deltas)
    installed

/-- Run all non-main-variable stages in coordinate order. -/
def liftStages (q : Nat) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (d : Fin n → Nat) (images witness : List ZPoly)
    (shiftedTarget : MvPoly (n + 1) Int cmp)
    (shiftedLeading : List (MvPoly n Int cmp'))
    (initial : List (MvPoly (n + 1) Int cmp)) :
    Option (List (MvPoly (n + 1) Int cmp)) :=
  (List.finRange n).foldlM
    (fun factors y =>
      liftStage q i cmp' d images witness shiftedTarget shiftedLeading y factors)
    initial

/-- Build the shifted factors through full box precision. -/
def liftShifted? (inp : Input n cmp cmp') :
    Option (List (MvPoly (n + 1) Int cmp)) := do
  let i := inp.setup.main
  let point := inp.setup.point
  let shiftedTarget := shift i point inp.target
  let shiftedLeading := inp.leading.map (shiftAll point)
  let initial ← seedTuple? i cmp' inp.images shiftedLeading
  let d : Fin n → Nat := fun j =>
    MvPoly.degreeOf (remainingVar i j) shiftedTarget
  liftStages inp.setup.modulus i cmp' d inp.images inp.witness
    shiftedTarget shiftedLeading initial

/-! # Stage invariant -/

/-- The state carried between EEZ stages. It records exactly the facts used
at the next `diophantinePrefix` call: fixed image and main degree, installed
leading prefix, absence of future variables, and the product equation through
the completed prefix. -/
def IsStage (inp : Input n cmp cmp') (count : Nat)
    (factors : List (MvPoly (n + 1) Int cmp)) : Prop :=
  let i := inp.setup.main
  let shiftedTarget := shift i inp.setup.point inp.target
  let shiftedLeading := inp.leading.map (shiftAll inp.setup.point)
  let d : Fin n → Nat := fun j =>
    MvPoly.degreeOf (remainingVar i j) shiftedTarget
  factors.length = inp.images.length ∧
  (∀ j, j < inp.images.length →
    imageAt i cmp' (fun _ => 0) (factors.getD j 0) =
      inp.images.getD j 0) ∧
  (∀ j, j < inp.images.length →
    lcIn i cmp' (factors.getD j 0) =
      prefixVars count (shiftedLeading.getD j 0)) ∧
  (∀ j, j < inp.images.length →
    MvPoly.degreeOf i (factors.getD j 0) =
      (inp.images.getD j 0).natDegree) ∧
  (∀ j, j < inp.images.length →
    prefixNonMain i count (factors.getD j 0) = factors.getD j 0) ∧
  BoxCongr i d inp.setup.modulus (mvProduct factors)
    (prefixNonMain i count shiftedTarget)

/-! # The input contract, coefficientwise -/

/-- The V1--V6 facts in the form consumed by the stage proofs. -/
structure Valid (inp : Input n cmp cmp') : Prop where
  /-- V1: there is one prescribed leading coefficient per image. -/
  leadLen : inp.images.length = inp.leading.length
  /-- V1: there is one witness component per image. -/
  witLen : inp.images.length = inp.witness.length
  /-- V1: there is at least one image. -/
  nonempty : inp.images.isEmpty = false
  /-- V1: the exponent `l` of the working modulus `q = p ^ l` is positive. -/
  exponent : inp.setup.exponent ≠ 0
  /-- V1: the target has positive degree in the main variable. -/
  mainDeg : MvPoly.degreeOf inp.setup.main inp.target ≠ 0
  /-- V1: every image has positive degree. -/
  positive : imagesPositive inp.images = true
  /-- V2: evaluation at the point does not lower the main-variable degree of
  the target. -/
  degree : (imageAt inp.setup.main cmp' inp.setup.point inp.target).natDegree =
    MvPoly.degreeOf inp.setup.main inp.target
  /-- V3: the images multiply to the univariate image of the target. -/
  product : uniProduct inp.images = imageAt inp.setup.main cmp' inp.setup.point inp.target
  /-- V4: the prescribed leading coefficients multiply to the leading
  coefficient of the target in the main variable. -/
  leadProduct : mvProduct inp.leading = lcIn inp.setup.main cmp' inp.target
  /-- V4: each prescribed leading coefficient `L_j` evaluates at the point to
  the leading coefficient of `F_j`. -/
  leadImage : firstLeadingImage? inp.setup.point 0 inp.images inp.leading = none
  /-- V5: the prime divides no leading coefficient of an image, so each is a
  unit modulo `q`. -/
  primeLc : firstPrimeDivisor? inp.setup.prime.m 0 inp.images = none
  /-- V6: every coefficient of `Σ_j σ_j b_j - 1` is divisible by `q`. -/
  coprime : coeffsDivisible inp.setup.modulus
    (zSub (uniCombination inp.witness (complements inp.images)) 1) = true
  /-- V6: each witness component satisfies `deg σ_j < deg F_j`. -/
  witDeg : firstWitnessDegree? 0 inp.images inp.witness = none

/-- The Boolean check `valid` implies the propositional contract `Valid`,
which is the form the stage proofs consume. -/
theorem valid_spec {inp : Input n cmp cmp'} (h : valid inp = true) : Valid inp := by
  unfold valid failure? at h
  simp only at h
  split at h
  · simp at h
  rename_i h1
  split at h
  · simp at h
  rename_i h2
  split at h
  · simp at h
  rename_i h3
  split at h
  · simp at h
  rename_i h4
  split at h
  · simp at h
  rename_i h5
  split at h
  · simp at h
  rename_i h6
  split at h
  · simp at h
  rename_i h7
  split at h
  · simp at h
  rename_i h8
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or,
    Bool.not_eq_true, Classical.not_not] at h1 h2 h3 h4 h7
  exact ⟨h1.1.1.1.1.1, h1.1.1.1.1.2, by simpa using h1.1.1.1.2, h1.1.1.2, h1.1.2,
    by simpa using h1.2, h2, h3, h4, h5, h6, by simpa using h7, h8⟩

/-- If `firstLeadingImage?` reports no failing index, then every `L_j`
evaluates at the point to the leading coefficient of `F_j`. -/
theorem leadImage_spec (point : Fin n → Int) :
    ∀ (s : Nat) (Fs : List ZPoly) (Ls : List (MvPoly n Int cmp')),
      firstLeadingImage? point s Fs Ls = none →
        ∀ j, j < Fs.length →
          MvPoly.eval point (Ls.getD j 0) = (Fs.getD j 0).leadingCoeff
  | _, [], [], _ => fun j hj => absurd hj (Nat.not_lt_zero j)
  | s, F :: Fs, L :: Ls, h => by
      unfold firstLeadingImage? at h
      split at h
      · simp at h
      rename_i hne
      intro j hj
      cases j with
      | zero =>
          simp only [bne_iff_ne, ne_eq, Classical.not_not] at hne
          simpa using hne
      | succ j =>
          simpa using leadImage_spec point (s + 1) Fs Ls h j (by simpa using hj)
  | _, [], _ :: _, h => by simp [firstLeadingImage?] at h
  | _, _ :: _, [], h => by simp [firstLeadingImage?] at h

/-- If `imagesPositive` holds, then every image is nonzero and has positive
degree. -/
theorem positive_spec :
    ∀ (Fs : List ZPoly), imagesPositive Fs = true →
      ∀ j, j < Fs.length → 0 < (Fs.getD j 0).natDegree ∧ (Fs.getD j 0).size ≠ 0
  | [], _ => fun j hj => absurd hj (Nat.not_lt_zero j)
  | F :: Fs, h => by
      unfold imagesPositive at h
      rw [Bool.and_eq_true] at h
      intro j hj
      cases j with
      | zero =>
          simp only [List.getD_cons_zero]
          have h1 := h.1
          rw [DensePoly.natDegree_eq_size_sub_one]
          cases hdeg : DensePoly.degree? F with
          | none => rw [hdeg] at h1; simp at h1
          | some d =>
              rw [hdeg] at h1
              simp only [decide_eq_true_eq] at h1
              unfold DensePoly.degree? at hdeg
              by_cases hsize : F.size = 0
              · rw [dite_eq_left hsize] at hdeg
                simp at hdeg
              · rw [dite_eq_right hsize] at hdeg
                simp only [Option.some.injEq] at hdeg
                exact ⟨by omega, hsize⟩
      | succ j =>
          simpa using positive_spec Fs h.2 j (by simpa using hj)

/-- If `firstPrimeDivisor? p` reports no failing index, then `p` divides no
leading coefficient of an image. -/
theorem primeLc_spec (p : Nat) :
    ∀ (s : Nat) (Fs : List ZPoly), firstPrimeDivisor? p s Fs = none →
      ∀ j, j < Fs.length → (Fs.getD j 0).leadingCoeff % (p : Int) ≠ 0
  | _, [], _ => fun j hj => absurd hj (Nat.not_lt_zero j)
  | s, F :: Fs, h => by
      unfold firstPrimeDivisor? at h
      split at h
      · simp at h
      rename_i hne
      intro j hj
      cases j with
      | zero => simpa using hne
      | succ j => simpa using primeLc_spec p (s + 1) Fs h j (by simpa using hj)

/-- If `firstWitnessDegree?` reports no failing index and every image has
positive degree, then there is one witness component per image and `deg σ_j <
deg F_j`. -/
theorem witDeg_spec :
    ∀ (s : Nat) (Fs sigmas : List ZPoly), firstWitnessDegree? s Fs sigmas = none →
      (∀ j, j < Fs.length → 0 < (Fs.getD j 0).natDegree) →
      Fs.length = sigmas.length ∧
      ∀ j, j < Fs.length → (sigmas.getD j 0).natDegree < (Fs.getD j 0).natDegree
  | _, [], [], _, _ => ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | s, F :: Fs, sigma :: sigmas, h, hpos => by
      have hF := hpos 0 (by simp)
      simp only [List.getD_cons_zero] at hF
      rw [DensePoly.natDegree_eq_size_sub_one] at hF
      have hFsize : F.size ≠ 0 := by omega
      have hFdeg : F.degree? = some (F.size - 1) := by
        unfold DensePoly.degree?
        rw [dite_eq_right hFsize]
      have hgood : sigma.natDegree < F.natDegree ∧
          firstWitnessDegree? (s + 1) Fs sigmas = none := by
        unfold firstWitnessDegree? at h
        rw [hFdeg] at h
        rw [DensePoly.natDegree_eq_size_sub_one, DensePoly.natDegree_eq_size_sub_one]
        by_cases hs : sigma.size = 0
        · have hsdeg : sigma.degree? = none := by
            unfold DensePoly.degree?
            rw [dite_eq_left hs]
          rw [hsdeg] at h
          simp only [Bool.false_eq_true, ite_false] at h
          exact ⟨by omega, h⟩
        · have hsdeg : sigma.degree? = some (sigma.size - 1) := by
            unfold DensePoly.degree?
            rw [dite_eq_right hs]
          rw [hsdeg] at h
          simp only at h
          by_cases hle : F.size - 1 ≤ sigma.size - 1
          · simp [hle] at h
          · simp only [hle, decide_false, Bool.false_eq_true, ite_false] at h
            exact ⟨by omega, h⟩
      have htail := witDeg_spec (s + 1) Fs sigmas hgood.2 (fun j hj => by
        simpa using hpos (j + 1) (by simpa using hj))
      refine ⟨by simp [htail.1], ?_⟩
      intro j hj
      cases j with
      | zero => simpa using hgood.1
      | succ j => simpa using htail.2 j (by simpa using hj)
  | _, [], _ :: _, h, _ => by simp [firstWitnessDegree?] at h
  | _, _ :: _, [], h, _ => by simp [firstWitnessDegree?] at h

/-- On lists of equal length `seedTuple?` succeeds with one starting factor
per image: the `j`-th is `F_j` embedded in the main variable with its leading
coefficient replaced by the constant term `prefixVars 0 L_j`. -/
theorem seedTuple_spec (i : Fin (n + 1)) :
    ∀ (Fs : List ZPoly) (Ls : List (MvPoly n Int cmp')), Fs.length = Ls.length →
      ∃ initial, seedTuple? (cmp := cmp) i cmp' Fs Ls = some initial ∧
        initial.length = Fs.length ∧
        ∀ j, j < Fs.length →
          initial.getD j 0 = seed i cmp' (prefixVars 0 (Ls.getD j 0)) (Fs.getD j 0)
  | [], [], _ => ⟨[], rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | F :: Fs, L :: Ls, hlen => by
      obtain ⟨tail, htail, htlen, htget⟩ := seedTuple_spec i Fs Ls (by simpa using hlen)
      refine ⟨seed i cmp' (prefixVars 0 L) F :: tail, ?_, by simp [htlen], ?_⟩
      · simp [seedTuple?, htail]
      · intro j hj
        cases j with
        | zero => rfl
        | succ j => simpa using htget j (by simpa using hj)
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

open Frame in
/-- Valid seeds establish the stage-zero invariant. -/
theorem seedTuple_stage {inp : Input n cmp cmp'} (h : valid inp = true) :
    ∃ initial,
      seedTuple? inp.setup.main cmp' inp.images
          (inp.leading.map (shiftAll inp.setup.point)) = some initial ∧
        IsStage inp 0 initial := by
  have hv := valid_spec h
  have hlead := leadImage_spec inp.setup.point 0 inp.images inp.leading hv.leadImage
  have hpos := positive_spec inp.images hv.positive
  have hlen : inp.images.length = (inp.leading.map (shiftAll inp.setup.point)).length := by
    rw [List.length_map]
    exact hv.leadLen
  obtain ⟨initial, hinit, hilen, higet⟩ :=
    seedTuple_spec (cmp := cmp) inp.setup.main inp.images _ hlen
  -- Each shifted leading coefficient has the image leading coefficient as
  -- its constant term.
  have hL0 : ∀ j, j < inp.images.length →
      prefixVars 0 ((inp.leading.map (shiftAll inp.setup.point)).getD j 0) =
        MvPoly.C (inp.images.getD j 0).leadingCoeff := by
    intro j hj
    rw [getD_map_of_lt _ _ _ (by rw [← hv.leadLen]; exact hj), prefixVars_zero,
      coeff_zero_shiftAll, hlead j hj]
  have hC : ∀ j, j < inp.images.length →
      (MvPoly.C (inp.images.getD j 0).leadingCoeff : MvPoly n Int cmp') ≠ 0 := by
    intro j hj hzero
    apply leadingCoeff_ne_zero_of_size (hpos j hj).2
    have := congrArg (MvPoly.coeff Mono.zero) hzero
    rw [MvPoly.coeff_C, ite_eq_left rfl, MvPoly.coeff_zero] at this
    exact this
  have hemb : ∀ j, j < inp.images.length →
      initial.getD j 0 = embedUni (cmp := cmp) inp.setup.main cmp' (inp.images.getD j 0) := by
    intro j hj
    rw [higet j hj, hL0 j hj, seed_eq_embedUni _ _ (hpos j hj).2]
  have hlist : initial = inp.images.map (embedUni (cmp := cmp) inp.setup.main cmp') := by
    apply list_ext_getD (by rw [hilen, List.length_map])
    intro j hj
    rw [hilen] at hj
    rw [hemb j hj, getD_map_of_lt _ _ _ hj]
  refine ⟨initial, hinit, hilen, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hemb j hj, imageAt0_embedUni]
  · intro j hj
    rw [higet j hj, hL0 j hj, lcIn_seed _ _ _ _ (hpos j hj).2 (hC j hj)]
  · intro j hj
    rw [higet j hj, hL0 j hj, degreeOf_seed _ _ _ _ (hC j hj)]
  · intro j hj
    rw [hemb j hj, prefixNonMain_zero (cmp' := cmp'), imageAt0_embedUni]
  · rw [hlist, mvProduct_map_embedUni, hv.product, prefixNonMain_zero (cmp' := cmp'),
      imageAt_shift]
    exact boxCongr_refl _ _ _ _

/-! # Stage helpers, coefficientwise -/

section StageProof

open Frame

/-- Invariant principle for an `Option`-valued `foldlM` over `List.range N`:
if `Inv 0 x` holds and every step from a state satisfying `Inv k` succeeds
with a state satisfying `Inv (k + 1)`, then the fold succeeds with a result
satisfying any `Q` implied by `Inv N`. -/
theorem foldlM_range {α : Type} {f : α → Nat → Option α} (Inv : Nat → α → Prop)
    {Q : α → Prop} {N : Nat} {x : α} (h0 : Inv 0 x)
    (hstep : ∀ k x, k < N → Inv k x → ∃ x', f x k = some x' ∧ Inv (k + 1) x')
    (hQ : ∀ x, Inv N x → Q x) :
    ∃ x', (List.range N).foldlM f x = some x' ∧ Q x' := by
  have key : ∀ m a x, a + m = N → Inv a x →
      ∃ x', (List.range' a m).foldlM f x = some x' ∧ Inv N x' := by
    intro m
    induction m with
    | zero =>
        intro a x ha hx
        have haN : a = N := by omega
        subst haN
        exact ⟨x, rfl, hx⟩
    | succ m ih =>
        intro a x ha hx
        obtain ⟨x', hx', hinv⟩ := hstep a x (by omega) hx
        obtain ⟨x'', hx'', hinv'⟩ := ih (a + 1) x' (by omega) hinv
        refine ⟨x'', ?_, hinv'⟩
        rw [List.range'_succ, List.foldlM_cons, hx']
        simpa using hx''
  obtain ⟨x', hx', hinv⟩ := key N 0 x (by omega) h0
  exact ⟨x', by rw [List.range_eq_range']; exact hx', hQ x' hinv⟩

/-- On lists of equal length `installLeading?` succeeds, replacing the
main-variable leading coefficient of each factor by the prefix `prefixVars
count L_j` of its prescribed leading coefficient. -/
theorem installLeading_spec (i : Fin (n + 1)) (count : Nat) :
    ∀ (fs : List (MvPoly (n + 1) Int cmp)) (Ls : List (MvPoly n Int cmp')),
      fs.length = Ls.length →
        ∃ out, installLeading? i cmp' count fs Ls = some out ∧ out.length = fs.length ∧
          ∀ j, j < fs.length →
            out.getD j 0 = setLc i cmp' (prefixVars count (Ls.getD j 0)) (fs.getD j 0)
  | [], [], _ => ⟨[], rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | f :: fs, L :: Ls, hlen => by
      obtain ⟨tail, htail, htlen, htget⟩ := installLeading_spec i count fs Ls (by simpa using hlen)
      refine ⟨setLc i cmp' (prefixVars count L) f :: tail, ?_, by simp [htlen], ?_⟩
      · simp [installLeading?, htail]
      · intro j hj
        cases j with
        | zero => rfl
        | succ j => simpa using htget j (by simpa using hj)
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

/-- On lists of equal length `applyCorrections?` succeeds and adds to each
factor its symmetrically reduced, box-truncated correction times `x_selected ^
power`. -/
theorem applyCorrections_eq (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat)
    (selected : Fin (n + 1)) (power : Nat) :
    ∀ (fs deltas : List (MvPoly (n + 1) Int cmp)), fs.length = deltas.length →
      applyCorrections? q i d selected power fs deltas =
        some (List.zipWith (fun c r => c + r * MvPoly.X selected ^ power) fs
          (deltas.map fun delta => reduceMod q (truncate i d delta)))
  | [], [], _ => rfl
  | f :: fs, delta :: deltas, hlen => by
      simp [applyCorrections?, applyCorrections_eq q i d selected power fs deltas
        (by simpa using hlen), embedPower]
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

/-- Within the bounds of both lists, entry `j` of `List.zipWith f as bs` is
`f` applied to the entries `j` of `as` and `bs`. -/
theorem getD_zipWith {α β γ : Type} [Zero α] [Zero β] [Zero γ] (f : α → β → γ) :
    ∀ (as : List α) (bs : List β) (j : Nat), j < as.length → j < bs.length →
      (List.zipWith f as bs).getD j 0 = f (as.getD j 0) (bs.getD j 0)
  | [], _, j, hj, _ => absurd hj (Nat.not_lt_zero j)
  | _ :: _, [], j, _, hj => absurd hj (Nat.not_lt_zero j)
  | a :: as, b :: bs, 0, _, _ => rfl
  | a :: as, b :: bs, j + 1, hj, hj' => by
      simp only [List.zipWith_cons_cons, List.getD_cons_succ]
      exact getD_zipWith f as bs j (by simpa using hj) (by simpa using hj')

/-- A predicate that holds at every index of a list, reading with default `0`,
holds for every member. -/
theorem forall_mem_of_getD {α : Type} [Zero α] {P : α → Prop} {xs : List α}
    (h : ∀ j, j < xs.length → P (xs.getD j 0)) : ∀ x ∈ xs, P x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have := h j hj
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this

/-- A polynomial fixed by `prefixNonMain i c` involves no remaining variable
of index at least `c`. -/
theorem supp_of_prefixNonMain {i : Fin (n + 1)} {c : Nat} {p : MvPoly (n + 1) Int cmp}
    (h : prefixNonMain i c p = p) : Supp (FreeOf i (fun z => c ≤ z.val)) p := by
  intro u hu
  rw [← h, coeff_prefixNonMain] at hu
  by_cases hc : ∀ y : Fin n, c ≤ y.val → Mono.degreeOf (remainingVar i y) u = 0
  · exact hc
  · rw [ite_eq_right hc] at hu
    exact absurd rfl hu

/-- `prefixNonMain i c p` involves no remaining variable of index at least
`c`. -/
theorem supp_prefixNonMain (i : Fin (n + 1)) (c : Nat) (p : MvPoly (n + 1) Int cmp) :
    Supp (FreeOf i (fun z => c ≤ z.val)) (prefixNonMain i c p) := by
  intro u hu
  rw [coeff_prefixNonMain] at hu
  by_cases hc : ∀ y : Fin n, c ≤ y.val → Mono.degreeOf (remainingVar i y) u = 0
  · exact hc
  · rw [ite_eq_right hc] at hu
    exact absurd rfl hu

/-- A polynomial involving no remaining variable of index at least `c` is
fixed by `prefixNonMain i c`. -/
theorem prefixNonMain_of_supp {i : Fin (n + 1)} {c : Nat} {p : MvPoly (n + 1) Int cmp}
    (h : Supp (FreeOf i (fun z => c ≤ z.val)) p) : prefixNonMain i c p = p := by
  unfold prefixNonMain
  exact restrictBy_eq_self (fun u hu => decide_eq_true (h u hu))

/-- At monomials free of `x_y`, the next prefix condition is the current one. -/
theorem prefix_succ_iff {y : Fin n} {m : Mono n} (hm : Mono.degreeOf y m = 0) :
    (∀ j : Fin n, y.val + 1 ≤ j.val → Mono.degreeOf j m = 0) ↔
      (∀ j : Fin n, y.val ≤ j.val → Mono.degreeOf j m = 0) := by
  constructor
  · intro h j hj
    by_cases hjy : j = y
    · subst j
      exact hm
    · exact h j (by have : j.val ≠ y.val := fun h' => hjy (Fin.ext h'); omega)
  · intro h j hj
    exact h j (by omega)

/-- At a monomial free of `x_y`, keeping the first `y + 1` variables gives the
same coefficient as keeping the first `y`. -/
theorem coeff_prefixVars_succ {y : Fin n} {L : MvPoly n Int cmp'} {m : Mono n}
    (hm : Mono.degreeOf y m = 0) :
    MvPoly.coeff m (prefixVars (y.val + 1) L) = MvPoly.coeff m (prefixVars y.val L) := by
  unfold prefixVars
  rw [MvPoly.coeff_restrictBy, MvPoly.coeff_restrictBy]
  by_cases hc : ∀ j : Fin n, y.val ≤ j.val → Mono.degreeOf j m = 0
  · rw [ite_eq_left (decide_eq_true ((prefix_succ_iff hm).mpr hc)),
      ite_eq_left (decide_eq_true hc)]
  · rw [ite_eq_right (fun h => hc ((prefix_succ_iff hm).mp (of_decide_eq_true h))),
      ite_eq_right (fun h => hc (of_decide_eq_true h))]

/-- At a monomial free of the remaining variable `y`, keeping the first `y +
1` remaining variables gives the same coefficient as keeping the first `y`. -/
theorem coeff_prefixNonMain_succ {i : Fin (n + 1)} {y : Fin n} {p : MvPoly (n + 1) Int cmp}
    {u : Mono (n + 1)} (hu : Mono.degreeOf (remainingVar i y) u = 0) :
    MvPoly.coeff u (prefixNonMain i (y.val + 1) p) =
      MvPoly.coeff u (prefixNonMain i y.val p) := by
  rw [coeff_prefixNonMain, coeff_prefixNonMain]
  have hm : Mono.degreeOf y (MvPoly.removeVar i u) = 0 := by rw [degreeOf_removeVar]; exact hu
  have hiff := prefix_succ_iff hm
  simp only [degreeOf_removeVar] at hiff
  by_cases hc : ∀ j : Fin n, y.val ≤ j.val → Mono.degreeOf (remainingVar i j) u = 0
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]

/-- If `f` has leading coefficient `prefixVars y L`, then installing the
longer prefix `prefixVars (y + 1) L` changes no coefficient free of the
remaining variable `y`, so it does not disturb the congruence established by
earlier stages. -/
theorem coeff_setLc_prefix {i : Fin (n + 1)} {y : Fin n} {L : MvPoly n Int cmp'}
    {f : MvPoly (n + 1) Int cmp} (hlc : lcIn i cmp' f = prefixVars y.val L)
    {u : Mono (n + 1)} (hu : Mono.degreeOf (remainingVar i y) u = 0) :
    MvPoly.coeff u (setLc i cmp' (prefixVars (y.val + 1) L) f) = MvPoly.coeff u f := by
  rw [coeff_setLc]
  by_cases hd : Mono.degreeOf i u = MvPoly.degreeOf i f
  · rw [ite_eq_left hd, coeff_prefixVars_succ (by rw [degreeOf_removeVar]; exact hu), ← hlc,
      lcIn_coeff, ← hd, MvPoly.insertVar_removeVar]
  · rw [ite_eq_right hd]

/-- Installing the leading-coefficient prefix `prefixVars (y + 1) L` at the
start of stage `y` keeps the image at the origin and the main-variable degree,
sets the leading coefficient to that prefix, keeps the factor free of later
remaining variables, and changes no coefficient free of the remaining variable
`y`. It needs the constant term of `L` to be nonzero. -/
theorem installed_facts {i : Fin (n + 1)} {y : Fin n} {L : MvPoly n Int cmp'}
    {f : MvPoly (n + 1) Int cmp} {F : ZPoly}
    (himg : imageAt i cmp' (fun _ => 0) f = F) (hlc : lcIn i cmp' f = prefixVars y.val L)
    (hdeg : MvPoly.degreeOf i f = F.natDegree)
    (hfree : Supp (FreeOf i (fun z => y.val ≤ z.val)) f)
    (hL : MvPoly.coeff Mono.zero L ≠ 0) :
    imageAt i cmp' (fun _ => 0) (setLc i cmp' (prefixVars (y.val + 1) L) f) = F ∧
      lcIn i cmp' (setLc i cmp' (prefixVars (y.val + 1) L) f) = prefixVars (y.val + 1) L ∧
      MvPoly.degreeOf i (setLc i cmp' (prefixVars (y.val + 1) L) f) = F.natDegree ∧
      Supp (FreeOf i (fun z => y.val + 1 ≤ z.val)) (setLc i cmp' (prefixVars (y.val + 1) L) f) ∧
      ∀ u, Mono.degreeOf (remainingVar i y) u = 0 →
        MvPoly.coeff u (setLc i cmp' (prefixVars (y.val + 1) L) f) = MvPoly.coeff u f := by
  have hL' : prefixVars (y.val + 1) L ≠ 0 := by
    intro h
    apply hL
    rw [← coeff_zero_prefixVars (y.val + 1), h, MvPoly.coeff_zero]
  refine ⟨?_, lcIn_setLc _ _ _ _ hL', by rw [degreeOf_setLc _ _ _ _ hL', hdeg], ?_,
    fun u hu => coeff_setLc_prefix hlc hu⟩
  · rw [← himg]
    apply DensePoly.ext_coeff
    intro e
    rw [imageAt0_coeff, imageAt0_coeff]
    exact coeff_setLc_prefix hlc (by rw [degreeOf_insertVar_remaining, degreeOf_zero])
  · intro u hu z hz
    rw [coeff_setLc] at hu
    by_cases hd : Mono.degreeOf i u = MvPoly.degreeOf i f
    · rw [ite_eq_left hd] at hu
      unfold prefixVars at hu
      rw [MvPoly.coeff_restrictBy] at hu
      by_cases hc : ∀ j : Fin n, y.val + 1 ≤ j.val →
          Mono.degreeOf j (MvPoly.removeVar i u) = 0
      · rw [← degreeOf_removeVar]
        exact hc z hz
      · rw [ite_eq_right (fun h => hc (of_decide_eq_true h))] at hu
        exact absurd rfl hu
    · rw [ite_eq_right hd] at hu
      exact hfree u hu z (by omega)

/-- A polynomial agreeing with a slice-free one on the slice restricts to it. -/
theorem restrict_eq_of_agree {s : Fin (n + 1)} {f g : MvPoly (n + 1) Int cmp}
    (hf : ∀ u, MvPoly.coeff u f ≠ 0 → Mono.degreeOf s u = 0)
    (hfg : ∀ u, Mono.degreeOf s u = 0 → MvPoly.coeff u g = MvPoly.coeff u f) :
    MvPoly.restrictBy (keepZero s) g = f := by
  apply MvPoly.ext
  intro u
  rw [MvPoly.coeff_restrictBy]
  unfold keepZero
  by_cases hu : Mono.degreeOf s u = 0
  · rw [ite_eq_left (decide_eq_true hu), hfg u hu]
  · rw [ite_eq_right (fun h => hu (of_decide_eq_true h))]
    by_cases hc : MvPoly.coeff u f = 0
    · exact hc.symm
    · exact absurd (hf u hc) hu

/-- Restriction to the monomials free of `x_s` commutes with list products. -/
theorem restrictBy_prod (s : Fin (n + 1)) (xs : List (MvPoly (n + 1) Int cmp)) :
    MvPoly.restrictBy (keepZero s) (prod xs) = prod (xs.map (MvPoly.restrictBy (keepZero s))) :=
  prod_map _ (restrictBy_mul _ (keepZero_mul s)) (restrictBy_one _ (keepZero_zero s)) xs

/-- Every restriction of the zero polynomial is zero. -/
theorem restrictBy_zero' (keep : Mono (n + 1) → Bool) :
    MvPoly.restrictBy keep (0 : MvPoly (n + 1) Int cmp) = 0 := by
  apply MvPoly.ext
  intro u
  rw [MvPoly.coeff_restrictBy, MvPoly.coeff_zero]
  split <;> rfl

/-- When the box `d` has extent zero at `y`, agreement of `W` and `W'` on the
monomials free of the remaining variable `y` gives `BoxCongr i d q W W'`. -/
theorem boxCongr_of_restrict {i : Fin (n + 1)} {q : Nat} {d : Fin n → Nat} {y : Fin n}
    (hd : d y = 0) {W W' : MvPoly (n + 1) Int cmp}
    (h : MvPoly.restrictBy (keepZero (remainingVar i y)) W =
      MvPoly.restrictBy (keepZero (remainingVar i y)) W') :
    BoxCongr i d q W W' := by
  intro u hu
  have hu0 : Mono.degreeOf (remainingVar i y) u = 0 := by have := hu y; omega
  have hc := congrArg (MvPoly.coeff u) h
  rw [MvPoly.coeff_restrictBy, MvPoly.coeff_restrictBy] at hc
  unfold keepZero at hc
  rw [ite_eq_left (decide_eq_true hu0), ite_eq_left (decide_eq_true hu0)] at hc
  rw [hc, Int.sub_self, Int.zero_emod]

/-- The non-main box with the coordinate at `y` replaced by `k`. -/
def boxAt (d : Fin n → Nat) (y : Fin n) (k : Nat) : Fin n → Nat :=
  fun j => if j = y then k else d j

/-- Replacing coordinate `y` of a box by its own value returns the box. -/
theorem boxAt_self (d : Fin n → Nat) (y : Fin n) : boxAt d y (d y) = d := by
  funext j
  unfold boxAt
  by_cases h : j = y
  · subst j
    rw [ite_eq_left rfl]
  · rw [ite_eq_right h]

/-- If the main-variable degrees of the current factors add up to `D = deg_i
T0` and their leading coefficients are the prefixes `prefixVars c` of a
distribution `Ls` of `lc_i T0`, then the stage target `prefixNonMain i c T0`
and the product of the factors agree in main-variable degree `D`. The
prescribed leading coefficients thus remove the top coefficient from every
error. -/
theorem coeff_top_eq {i : Fin (n + 1)} {c D : Nat} {T0 : MvPoly (n + 1) Int cmp}
    {Ls : List (MvPoly n Int cmp')} {cur : List (MvPoly (n + 1) Int cmp)}
    (hT0 : MvPoly.degreeOf i T0 = D) (hT0lc : lcIn i cmp' T0 = prod Ls)
    (hsum : (cur.map (MvPoly.degreeOf i)).sum = D)
    (hlc : cur.map (lcIn i cmp') = Ls.map (prefixVars c)) (m : Mono n) :
    MvPoly.coeff (MvPoly.insertVar i D m) (prefixNonMain i c T0) =
      MvPoly.coeff (MvPoly.insertVar i D m) (prod cur) := by
  subst hsum
  rw [← coeff_topAt (cmp' := cmp') i _ (prod cur), topAt_prod, hlc, ← prefixVars_prod,
    coeff_prefixNonMain]
  unfold prefixVars
  rw [MvPoly.coeff_restrictBy, ← hT0lc, lcIn_eq_topAt, hT0, coeff_topAt]
  simp only [degreeOf_insertVar_remaining]
  by_cases hc : ∀ j : Fin n, c ≤ j.val → Mono.degreeOf j m = 0
  · rw [ite_eq_left hc, ite_eq_left (decide_eq_true hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (of_decide_eq_true h))]

/-- The multivariate contract `Valid` supplies the univariate hypotheses
`UniValid` of the diophantine solver at the working modulus. -/
theorem uniValid_of {inp : Input n cmp cmp'} (hv : Valid inp) :
    UniValid inp.setup.modulus inp.images inp.witness where
  modulus := Nat.one_lt_pow hv.exponent inp.setup.prime.prime.one_lt
  lengths := hv.witLen.symm
  positiveDegree := fun j hj => (positive_spec _ hv.positive j hj).1
  unitLeading := by
    intro j hj
    have hlc := primeLc_spec _ 0 _ hv.primeLc j hj
    have hp := inp.setup.prime.prime
    have hndvd : ¬ inp.setup.prime.m ∣ (inp.images.getD j 0).leadingCoeff.natAbs := by
      intro hd
      apply hlc
      exact Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr hd)
    have hcop := (Hex.Nat.Prime.coprime_of_not_dvd hp hndvd).symm.pow_right inp.setup.exponent
    unfold Setup.modulus
    unfold Int.gcd
    rw [Int.natAbs_natCast]
    exact hcop
  identity := by
    intro e
    have hdiv := hv.coprime
    unfold coeffsDivisible at hdiv
    have hsub : zSub (uniCombination inp.witness (complements inp.images)) 1 =
        uniCombination inp.witness (complements inp.images) - 1 := by
      unfold zSub
      rw [← DensePoly.sub_eq_subImpl]
      rfl
    rw [hsub] at hdiv
    rw [← DensePoly.coeff_sub _ _ _ (by decide)]
    generalize uniCombination inp.witness (complements inp.images) - 1 = g at hdiv
    by_cases he : e < g.size
    · have := (Array.all_eq_true.mp hdiv) e (by simpa using he)
      rw [← DensePoly.toArray_getD, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by simpa using he), Option.getD_some]
      simpa using this
    · rw [DensePoly.coeff_eq_zero_of_size_le g (by omega)]
      rfl
  witnessDegree := fun j hj => (witDeg_spec 0 _ _ hv.witDeg
    (fun j hj => (positive_spec _ hv.positive j hj).1)).2 j hj

end StageProof

open Frame in
/-- `mvProduct` is by definition the ordered list product `Frame.prod`. -/
theorem mvProduct_eq_prod {k : Nat} {order : Mono k → Mono k → Ordering} [IsMonomialOrder order]
    (xs : List (MvPoly k Int order)) : mvProduct xs = Frame.prod xs := rfl

/-- Within bounds, `xs.getD j 0` is a member of `xs`. -/
theorem getD_mem {α : Type} [Zero α] {xs : List α} {j : Nat} (hj : j < xs.length) :
    xs.getD j 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

/-- The stage invariant with its data made explicit. -/
def StageAt (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat) (images : List ZPoly)
    (T0 : MvPoly (n + 1) Int cmp) (Ls : List (MvPoly n Int cmp')) (count : Nat)
    (factors : List (MvPoly (n + 1) Int cmp)) : Prop :=
  factors.length = images.length ∧
  (∀ j, j < images.length →
    imageAt i cmp' (fun _ => 0) (factors.getD j 0) = images.getD j 0) ∧
  (∀ j, j < images.length →
    lcIn i cmp' (factors.getD j 0) = prefixVars count (Ls.getD j 0)) ∧
  (∀ j, j < images.length →
    MvPoly.degreeOf i (factors.getD j 0) = (images.getD j 0).natDegree) ∧
  (∀ j, j < images.length →
    prefixNonMain i count (factors.getD j 0) = factors.getD j 0) ∧
  BoxCongr i d q (mvProduct factors) (prefixNonMain i count T0)

open Frame in
/-- One EEZ stage: install the next leading-coefficient prefix, then correct
each power of the new variable. -/
theorem stage_step {q : Nat} {i : Fin (n + 1)} {d : Fin n → Nat} {images witness : List ZPoly}
    {T0 : MvPoly (n + 1) Int cmp} {Ls : List (MvPoly n Int cmp')} (y : Fin n)
    {factors : List (MvPoly (n + 1) Int cmp)}
    (huni : UniValid q images witness) (hne : images ≠ [])
    (hsize : ∀ j, j < images.length → (images.getD j 0).size ≠ 0)
    (hLlen : Ls.length = images.length)
    (hL0 : ∀ j, j < images.length →
      MvPoly.coeff Mono.zero (Ls.getD j 0) = (images.getD j 0).leadingCoeff)
    (hD : MvPoly.degreeOf i T0 = (uniProduct images).natDegree)
    (hT0lc : lcIn i cmp' T0 = prod Ls)
    (hstage : StageAt q i d images T0 Ls y.val factors) :
    ∃ next, liftStage q i cmp' d images witness T0 Ls y factors = some next ∧
      StageAt q i d images T0 Ls (y.val + 1) next := by
  obtain ⟨hlen, himg, hlc, hdeg, hfree0, hbox⟩ := hstage
  rw [mvProduct_eq_prod] at hbox
  have hfree : ∀ j, j < images.length →
      Supp (FreeOf i (fun z => y.val ≤ z.val)) (factors.getD j 0) :=
    fun j hj => supp_of_prefixNonMain (hfree0 j hj)
  have hsdeg : ∀ j, j < images.length → ∀ u, MvPoly.coeff u (factors.getD j 0) ≠ 0 →
      Mono.degreeOf (remainingVar i y) u = 0 :=
    fun j hj u hu => hfree j hj u hu y (Nat.le_refl _)
  have hDsum : (uniProduct images).natDegree = (images.map DensePoly.natDegree).sum := by
    rw [show uniProduct images = prod images by unfold uniProduct prod; rw [zMul_fun]]
    exact natDegree_prod images (forall_mem_of_getD hsize)
  have hDpos : 0 < (uniProduct images).natDegree := by
    rw [hDsum]
    cases images with
    | nil => exact absurd rfl hne
    | cons F Fs =>
        have := huni.positiveDegree 0 (by simp)
        simp only [List.getD_cons_zero] at this
        rw [List.map_cons, List.sum_cons]
        omega
  have hfacdeg : factors.map (MvPoly.degreeOf i) = images.map DensePoly.natDegree := by
    apply list_ext_getD (by rw [List.length_map, List.length_map, hlen])
    intro j hj
    rw [List.length_map] at hj
    rw [getD_map_of_lt _ _ _ hj, getD_map_of_lt _ _ _ (by rw [← hlen]; exact hj),
      hdeg j (by rw [← hlen]; exact hj)]
  obtain ⟨installed, hinst, hilen, higet⟩ :=
    installLeading_spec (cmp' := cmp') i (y.val + 1) factors Ls (by rw [hlen, hLlen])
  rw [hlen] at hilen higet
  have hI : ∀ j, j < images.length →
      imageAt i cmp' (fun _ => 0) (installed.getD j 0) = images.getD j 0 ∧
      lcIn i cmp' (installed.getD j 0) = prefixVars (y.val + 1) (Ls.getD j 0) ∧
      MvPoly.degreeOf i (installed.getD j 0) = (images.getD j 0).natDegree ∧
      Supp (FreeOf i (fun z => y.val + 1 ≤ z.val)) (installed.getD j 0) ∧
      ∀ u, Mono.degreeOf (remainingVar i y) u = 0 →
        MvPoly.coeff u (installed.getD j 0) = MvPoly.coeff u (factors.getD j 0) := by
    intro j hj
    rw [higet j hj]
    exact installed_facts (himg j hj) (hlc j hj) (hdeg j hj) (hfree j hj)
      (by rw [hL0 j hj]; exact leadingCoeff_ne_zero_of_size (hsize j hj))
  have hrestrict : ∀ (cur : List (MvPoly (n + 1) Int cmp)), cur.length = images.length →
      (∀ j, j < images.length → ∀ u, Mono.degreeOf (remainingVar i y) u = 0 →
        MvPoly.coeff u (cur.getD j 0) = MvPoly.coeff u (factors.getD j 0)) →
      cur.map (MvPoly.restrictBy (keepZero (remainingVar i y))) = factors := by
    intro cur hclen hagree
    apply list_ext_getD (by rw [List.length_map, hclen, hlen])
    intro j hj
    rw [List.length_map, hclen] at hj
    rw [getD_map_of_lt _ _ _ (by rw [hclen]; exact hj)]
    exact restrict_eq_of_agree (hsdeg j hj) (hagree j hj)
  have hrbF : factors.map (MvPoly.restrictBy (keepZero (remainingVar i y))) = factors :=
    hrestrict factors hlen (fun _ _ _ _ => rfl)
  have hslice : installed.map (sliceVar (remainingVar i y) 0) = factors := by
    rw [← hrestrict installed hilen (fun j hj => (hI j hj).2.2.2.2)]
    apply List.map_congr_left
    intro x _
    exact sliceVar_zero_eq_restrictBy _ x
  have hB : mvComplements factors = complementProducts (· * ·) 1 factors := rfl
  have hBlen : (mvComplements factors).length = images.length := by
    rw [hB, length_complementProducts, hlen]
  have hBfree : ∀ b ∈ mvComplements factors, Supp (FreeOf i (fun z => y.val ≤ z.val)) b :=
    supp_complementProducts factors
      (forall_mem_of_getD (fun j hj => hfree j (by rw [← hlen]; exact hj)))
  have hBimg : ∀ j, j < (mvComplements factors).length →
      imageAt i cmp' (fun _ => 0) ((mvComplements factors).getD j 0) =
        (complements images).getD j 0 := by
    have hfimg : factors.map (imageAt i cmp' (fun _ => 0)) = images := by
      apply list_ext_getD (by rw [List.length_map, hlen])
      intro j hj
      rw [List.length_map] at hj
      rw [getD_map_of_lt _ _ _ hj]
      exact himg j (by rw [← hlen]; exact hj)
    have hmap : (mvComplements factors).map (imageAt i cmp' (fun _ => 0)) =
        complements images := by
      rw [hB, complementProducts_map _ (fun a b => imageAt0_mul (cmp' := cmp') i a b)
        (imageAt0_one (cmp' := cmp') i), hfimg, complements_eq]
    intro j hj
    rw [← hmap, getD_map_of_lt _ _ _ hj]
  have hBdeg : ∀ j, j < (mvComplements factors).length →
      MvPoly.degreeOf i ((mvComplements factors).getD j 0) + (images.getD j 0).natDegree ≤
        (uniProduct images).natDegree := by
    intro j hj
    rw [hBlen] at hj
    have := comp_degree i factors j (by rw [hlen]; exact hj)
    rw [hfacdeg, ← hDsum, hdeg j hj] at this
    exact this
  unfold liftStage
  rw [hinst]
  simp only [Option.bind_eq_bind, Option.bind_some, hslice, mvProduct_eq_prod]
  refine foldlM_range (fun k cur =>
      cur.length = images.length ∧
      (∀ j, j < images.length → ∀ u, Mono.degreeOf (remainingVar i y) u = 0 →
        MvPoly.coeff u (cur.getD j 0) = MvPoly.coeff u (factors.getD j 0)) ∧
      (∀ j, j < images.length →
        imageAt i cmp' (fun _ => 0) (cur.getD j 0) = images.getD j 0 ∧
        lcIn i cmp' (cur.getD j 0) = prefixVars (y.val + 1) (Ls.getD j 0) ∧
        MvPoly.degreeOf i (cur.getD j 0) = (images.getD j 0).natDegree) ∧
      (∀ j, j < images.length →
        Supp (FreeOf i (fun z => y.val + 1 ≤ z.val)) (cur.getD j 0)) ∧
      BoxCongr i (boxAt d y k) q (prod cur) (prefixNonMain i (y.val + 1) T0)) ?_ ?_ ?_
  · refine ⟨hilen, fun j hj => (hI j hj).2.2.2.2,
      fun j hj => ⟨(hI j hj).1, (hI j hj).2.1, (hI j hj).2.2.1⟩,
      fun j hj => (hI j hj).2.2.2.1, ?_⟩
    intro u hu
    have hu0 : Mono.degreeOf (remainingVar i y) u = 0 := by
      have := hu y
      unfold boxAt at this
      rw [ite_eq_left rfl] at this
      omega
    have hud : ∀ j, Mono.degreeOf (remainingVar i j) u ≤ d j := by
      intro j
      have := hu j
      unfold boxAt at this
      by_cases hj : j = y
      · subst j
        rw [hu0]
        exact Nat.zero_le _
      · rw [ite_eq_right hj] at this
        exact this
    have hP : MvPoly.coeff u (prod installed) = MvPoly.coeff u (prod factors) := by
      have h1 := congrArg (MvPoly.coeff u) (restrictBy_prod (remainingVar i y) installed)
      rw [hrestrict installed hilen (fun j hj => (hI j hj).2.2.2.2), MvPoly.coeff_restrictBy] at h1
      unfold keepZero at h1
      rw [ite_eq_left (decide_eq_true hu0)] at h1
      exact h1
    rw [hP, coeff_prefixNonMain_succ hu0]
    exact hbox u hud
  · rintro k cur hk ⟨hclen, hcagree, hcframe, hcfree, hcbox⟩
    have hcurdeg : (cur.map (MvPoly.degreeOf i)).sum = (uniProduct images).natDegree := by
      rw [hDsum]
      congr 1
      apply list_ext_getD (by rw [List.length_map, List.length_map, hclen])
      intro j hj
      rw [List.length_map] at hj
      rw [getD_map_of_lt _ _ _ hj, getD_map_of_lt _ _ _ (by rw [← hclen]; exact hj)]
      exact (hcframe j (by rw [← hclen]; exact hj)).2.2
    have hcurlc : cur.map (lcIn i cmp') = Ls.map (prefixVars (y.val + 1)) := by
      apply list_ext_getD (by rw [List.length_map, List.length_map, hclen, hLlen])
      intro j hj
      rw [List.length_map] at hj
      rw [getD_map_of_lt _ _ _ hj, getD_map_of_lt _ _ _ (by rw [hLlen, ← hclen]; exact hj)]
      exact (hcframe j (by rw [← hclen]; exact hj)).2.1
    have hTPdeg : ∀ w, MvPoly.coeff w (prefixNonMain i (y.val + 1) T0 - prod cur) ≠ 0 →
        Mono.degreeOf i w < (uniProduct images).natDegree := by
      intro w hw
      rw [MvPoly.coeff_sub] at hw
      have hle : Mono.degreeOf i w ≤ (uniProduct images).natDegree := by
        by_cases hT : MvPoly.coeff w (prefixNonMain i (y.val + 1) T0) = 0
        · have hPw : MvPoly.coeff w (prod cur) ≠ 0 := by
            intro h0
            apply hw
            rw [hT, h0]
            rfl
          exact Nat.le_trans (le_degreeOf i hPw)
            (Nat.le_trans (degreeOf_prod_le i cur) (Nat.le_of_eq hcurdeg))
        · rw [coeff_prefixNonMain] at hT
          by_cases hc : ∀ z : Fin n, y.val + 1 ≤ z.val →
              Mono.degreeOf (remainingVar i z) w = 0
          · rw [ite_eq_left hc] at hT
            rw [← hD]
            exact le_degreeOf i hT
          · rw [ite_eq_right hc] at hT
            exact absurd rfl hT
      refine Nat.lt_of_le_of_ne hle ?_
      intro heq
      apply hw
      have hw' : w = MvPoly.insertVar i (uniProduct images).natDegree (MvPoly.removeVar i w) := by
        rw [← heq, MvPoly.insertVar_removeVar]
      rw [hw', coeff_top_eq hD hT0lc hcurdeg hcurlc, Int.sub_self]
    have hTPfree : Supp (FreeOf i (fun z => y.val + 1 ≤ z.val))
        (prefixNonMain i (y.val + 1) T0 - prod cur) :=
      supp_sub (supp_prefixNonMain i _ T0)
        (supp_prod cur (forall_mem_of_getD (fun j hj => hcfree j (by rw [← hclen]; exact hj))))
    have hrhsS : Supp (fun u => Mono.degreeOf (remainingVar i y) u = 0 ∧
        MvPoly.coeff (MvPoly.insertVar (remainingVar i y) (k + 1)
          (MvPoly.removeVar (remainingVar i y) u))
          (prefixNonMain i (y.val + 1) T0 - prod cur) ≠ 0)
        (sliceVar (remainingVar i y) (k + 1)
          (reduceMod q (truncate i d (prefixNonMain i (y.val + 1) T0 - prod cur)))) := by
      refine supp_mono (supp_sliceVar _ (k + 1) _) ?_
      rintro u ⟨hu, hc⟩
      exact ⟨hu, supp_reduceMod
        (S := fun w => MvPoly.coeff w (prefixNonMain i (y.val + 1) T0 - prod cur) ≠ 0) q
        (supp_truncate i d (fun w hw => hw)) _ hc⟩
    have hrhsFree : Supp (FreeOf i (fun z => y.val ≤ z.val))
        (sliceVar (remainingVar i y) (k + 1)
          (reduceMod q (truncate i d (prefixNonMain i (y.val + 1) T0 - prod cur)))) := by
      refine supp_mono hrhsS ?_
      rintro u ⟨hu, hc⟩ z hz
      by_cases hzy : z = y
      · subst z
        exact hu
      · have hne : remainingVar i z ≠ remainingVar i y := fun h' => hzy (remainingVar_inj h')
        have := hTPfree _ hc z (by have : z.val ≠ y.val := fun h' => hzy (Fin.ext h'); omega)
        rw [degreeOf_setVar, ite_eq_right hne] at this
        exact this
    have hrhsDeg : MvPoly.degreeOf i (sliceVar (remainingVar i y) (k + 1)
          (reduceMod q (truncate i d (prefixNonMain i (y.val + 1) T0 - prod cur)))) <
        (uniProduct images).natDegree := by
      have hle : MvPoly.degreeOf i (sliceVar (remainingVar i y) (k + 1)
          (reduceMod q (truncate i d (prefixNonMain i (y.val + 1) T0 - prod cur)))) ≤
          (uniProduct images).natDegree - 1 := by
        apply degreeOf_le
        intro u hu
        obtain ⟨_, hc⟩ := hrhsS u hu
        have := hTPdeg _ hc
        rw [degreeOf_setVar, ite_eq_right (remainingVar_ne i y).symm] at this
        omega
      omega
    have hpre := diophantinePrefix_eq (cmp' := cmp') (q := q) (d := d) (images := images)
      (witness := witness) y.val hBfree hrhsFree
    obtain ⟨Δ, sum, hdio, hsum, hboxsum, hΔdeg⟩ :=
      diophantine_spec (d := d) huni hBlen hrhsDeg hBimg hBdeg
    have hΔfree := diophantinePrefix_supp (hpre.trans hdio)
    have hΔlen : Δ.length = images.length := by rw [mvCombination_length hsum, hBlen]
    rw [hpre, hdio]
    simp only [Option.bind_some]
    have happ := applyCorrections_eq q i d (remainingVar i y) (k + 1) cur Δ
      (by rw [hclen, hΔlen])
    rw [happ]
    refine ⟨_, rfl, ?_⟩
    have hRlen : (Δ.map fun delta => reduceMod q (truncate i d delta)).length =
        images.length := by rw [List.length_map, hΔlen]
    have hnget : ∀ j, j < images.length →
        (List.zipWith (fun c r => c + r * MvPoly.X (remainingVar i y) ^ (k + 1)) cur
          (Δ.map fun delta => reduceMod q (truncate i d delta))).getD j 0 =
          cur.getD j 0 + reduceMod q (truncate i d (Δ.getD j 0)) *
            MvPoly.X (remainingVar i y) ^ (k + 1) := by
      intro j hj
      rw [getD_zipWith _ _ _ j (by rw [hclen]; exact hj) (by rw [hRlen]; exact hj),
        getD_map_of_lt _ _ _ (by rw [hΔlen]; exact hj)]
    have hframe := applyCorrections_frame (cmp' := cmp') (hselected := ⟨y, rfl⟩)
      (Nat.succ_pos k) (by rw [hclen, hΔlen])
      (fun j hj => by
        rw [hclen] at hj
        rw [(hcframe j hj).2.2]
        exact hΔdeg j hj) happ
    refine ⟨by rw [List.length_zipWith, hclen, hRlen, Nat.min_self], ?_, ?_, ?_, ?_⟩
    · intro j hj u hu
      rw [hnget j hj, MvPoly.coeff_add, X_pow, coeff_mul_monomial_of_not, Int.add_zero]
      · exact hcagree j hj u hu
      · intro a ha
        have := congrArg (Mono.degreeOf (remainingVar i y)) ha
        rw [degreeOf_monoMul, degreeOf_scale_unit, ite_eq_left rfl, hu] at this
        omega
    · intro j hj
      obtain ⟨h1, h2, h3⟩ := hframe.2 j (by rw [hclen]; exact hj)
      obtain ⟨c1, c2, c3⟩ := hcframe j hj
      exact ⟨h1.trans c1, h2.trans c2, h3.trans c3⟩
    · intro j hj
      rw [hnget j hj]
      refine supp_add (hcfree j hj) (supp_mul_freeOf ?_ ?_)
      · exact supp_reduceMod q (supp_truncate i d (supp_mono
          (hΔfree _ (getD_mem (by rw [hΔlen]; exact hj))) (fun u hu z hz => hu z (by omega))))
      · refine supp_mono (supp_X_pow _ (k + 1)) ?_
        rintro u rfl z hz
        have hne : remainingVar i z ≠ remainingVar i y := fun h' => by
          have := remainingVar_inj h'
          rw [this] at hz
          omega
        rw [degreeOf_scale_unit, ite_eq_right hne]
    · have hZ : ∀ W : MvPoly (n + 1) Int cmp, BoxCongr i (boxAt d y (k + 1)) q
          (W * MvPoly.X (remainingVar i y) ^ (k + 1) * MvPoly.X (remainingVar i y) ^ (k + 1)) 0 :=
        fun W => boxCongr_mul_pow_sq y (k + 1)
          (by unfold boxAt; rw [ite_eq_left rfl]; omega) W
      have ha := prod_expand _ hZ cur (Δ.map fun delta => reduceMod q (truncate i d delta))
        (by rw [hclen, hRlen])
      have hm := restrictBy_mul (order := cmp) _ (keepZero_mul (remainingVar i y))
      have hadd := restrictBy_add (order := cmp) (keepZero (remainingVar i y))
      have h1 := restrictBy_one (order := cmp) _ (keepZero_zero (remainingVar i y))
      have hrb : MvPoly.restrictBy (keepZero (remainingVar i y))
            (dot (Δ.map fun delta => reduceMod q (truncate i d delta))
              (complementProducts (· * ·) 1 cur)) =
          MvPoly.restrictBy (keepZero (remainingVar i y))
            (dot (Δ.map fun delta => reduceMod q (truncate i d delta))
              (mvComplements factors)) := by
        rw [dot_map _ hadd hm (restrictBy_zero' _), dot_map _ hadd hm (restrictBy_zero' _),
          complementProducts_map _ hm h1, hB, complementProducts_map _ hm h1,
          hrestrict cur hclen hcagree, hrbF]
      have hb := boxCongr_mul_pow (q := q) y (k + 1) (d := boxAt d y 0)
        (d' := boxAt d y (k + 1))
        (fun j hj => by unfold boxAt; rw [ite_eq_right hj, ite_eq_right hj]; exact Nat.le_refl _)
        (by unfold boxAt; rw [ite_eq_left rfl, ite_eq_left rfl]; omega)
        (boxCongr_of_restrict (by unfold boxAt; rw [ite_eq_left rfl]) hrb)
      have hRΔ : BoxCongr i d q
          (dot (Δ.map fun delta => reduceMod q (truncate i d delta)) (mvComplements factors))
          sum := by
        rw [mvCombination_some hsum]
        apply boxCongr_dot _ _ _ (by rw [hRlen, hΔlen])
        intro j hj
        rw [hRlen] at hj
        rw [getD_map_of_lt _ _ _ (by rw [hΔlen]; exact hj)]
        exact boxCongr_trans (boxCongr_reduceMod _ _ _ _) (boxCongr_truncate _ _ _ _)
      have hc := boxCongr_mul_pow (q := q) y (k + 1) (d := d) (d' := boxAt d y (k + 1))
        (fun j hj => by unfold boxAt; rw [ite_eq_right hj]; exact Nat.le_refl _)
        (by unfold boxAt; rw [ite_eq_left rfl]; omega) (boxCongr_trans hRΔ hboxsum)
      have he : BoxCongr i (boxAt d y (k + 1)) q
          (prod cur + sliceVar (remainingVar i y) (k + 1)
              (reduceMod q (truncate i d (prefixNonMain i (y.val + 1) T0 - prod cur))) *
            MvPoly.X (remainingVar i y) ^ (k + 1))
          (prefixNonMain i (y.val + 1) T0) := by
        intro u hu
        have huy : Mono.degreeOf (remainingVar i y) u ≤ k + 1 := by
          have := hu y
          unfold boxAt at this
          rw [ite_eq_left rfl] at this
          exact this
        have hoff : ∀ j, j ≠ y → Mono.degreeOf (remainingVar i j) u ≤ d j := by
          intro j hj
          have := hu j
          unfold boxAt at this
          rw [ite_eq_right hj] at this
          exact this
        have hud : ∀ j, Mono.degreeOf (remainingVar i j) u ≤ d j := by
          intro j
          by_cases hj : j = y
          · subst j
            omega
          · exact hoff j hj
        rw [MvPoly.coeff_add]
        by_cases hle : Mono.degreeOf (remainingVar i y) u ≤ k
        · rw [X_pow, coeff_mul_monomial_of_not, Int.add_zero]
          · apply hcbox u
            intro j
            unfold boxAt
            by_cases hj : j = y
            · subst j
              rw [ite_eq_left rfl]
              exact hle
            · rw [ite_eq_right hj]
              exact hoff j hj
          · intro a ha
            have := congrArg (Mono.degreeOf (remainingVar i y)) ha
            rw [degreeOf_monoMul, degreeOf_scale_unit, ite_eq_left rfl] at this
            omega
        · have hk1 : Mono.degreeOf (remainingVar i y) u = k + 1 := by omega
          have hau : Mono.mul (MvPoly.insertVar (remainingVar i y) 0
                (MvPoly.removeVar (remainingVar i y) u))
              (Mono.scale (k + 1) (Mono.unit (remainingVar i y))) = u := by
            apply mono_ext
            intro l
            rw [degreeOf_monoMul, degreeOf_setVar, degreeOf_scale_unit]
            by_cases hl : l = remainingVar i y
            · rw [ite_eq_left hl, ite_eq_left hl, hl, hk1]
              omega
            · rw [ite_eq_right hl, ite_eq_right hl]
              omega
          have hcz : MvPoly.coeff u (sliceVar (remainingVar i y) (k + 1)
                (reduceMod q (truncate i d (prefixNonMain i (y.val + 1) T0 - prod cur))) *
              MvPoly.X (remainingVar i y) ^ (k + 1)) =
              MvPoly.coeff u (reduceMod q
                (truncate i d (prefixNonMain i (y.val + 1) T0 - prod cur))) := by
            rw [X_pow]
            conv => lhs; rw [← hau]
            rw [coeff_mul_monomial, coeff_sliceVar, setDeg,
              ite_eq_left (MvPoly.degreeOf_insertVar _ _ _), MvPoly.removeVar_insertVar, ← hk1,
              MvPoly.insertVar_removeVar]
          rw [hcz]
          have h1 := boxCongr_reduceMod i d q
            (truncate i d (prefixNonMain i (y.val + 1) T0 - prod cur)) u hud
          have h2 := boxCongr_truncate i d q
            (prefixNonMain i (y.val + 1) T0 - prod cur) u hud
          rw [MvPoly.coeff_sub] at h2
          apply Int.emod_eq_zero_of_dvd
          have hsum2 := Int.dvd_add (Int.dvd_of_emod_eq_zero h1) (Int.dvd_of_emod_eq_zero h2)
          have heq : ∀ a b e t : Int, b + e - a = (e - t) + (t - (a - b)) := by
            intro a b e t
            omega
          rw [heq _ _ _ (MvPoly.coeff u
            (truncate i d (prefixNonMain i (y.val + 1) T0 - prod cur)))]
          exact hsum2
      exact boxCongr_trans ha (boxCongr_trans (boxCongr_add (boxCongr_refl _ _ _ _) hb)
        (boxCongr_trans (boxCongr_add (boxCongr_refl _ _ _ _) hc) he))
  · rintro next ⟨hnlen, _, hnframe, hnfree, hnbox⟩
    rw [boxAt_self] at hnbox
    exact ⟨hnlen, fun j hj => (hnframe j hj).1, fun j hj => (hnframe j hj).2.1,
      fun j hj => (hnframe j hj).2.2, fun j hj => prefixNonMain_of_supp (hnfree j hj), hnbox⟩

/-- The stage invariant makes every internal diophantine solve reachable and
is preserved while one more non-main variable is introduced. -/
theorem liftStage_spec {inp : Input n cmp cmp'} (h : valid inp = true)
    (y : Fin n) {factors : List (MvPoly (n + 1) Int cmp)}
    (hstage : IsStage inp y.val factors) :
    let i := inp.setup.main
    let shiftedTarget := shift i inp.setup.point inp.target
    let shiftedLeading := inp.leading.map (shiftAll inp.setup.point)
    let d : Fin n → Nat := fun j =>
      MvPoly.degreeOf (remainingVar i j) shiftedTarget
    ∃ next,
      liftStage inp.setup.modulus i cmp' d inp.images inp.witness
          shiftedTarget shiftedLeading y factors = some next ∧
        IsStage inp (y.val + 1) next := by
  intro i T0 Ls d
  have hv := valid_spec h
  have hpos := positive_spec inp.images hv.positive
  have hlead := leadImage_spec inp.setup.point 0 inp.images inp.leading hv.leadImage
  have hLlen : Ls.length = inp.images.length := by
    show (inp.leading.map (shiftAll inp.setup.point)).length = _
    rw [List.length_map]
    exact hv.leadLen.symm
  have hne : inp.images ≠ [] := by
    intro h'
    have := hv.nonempty
    rw [h'] at this
    simp at this
  have hleadne : inp.leading ≠ [] := by
    intro h'
    apply hne
    have := hv.leadLen
    rw [h'] at this
    exact List.eq_nil_of_length_eq_zero this
  have hD : MvPoly.degreeOf i T0 = (uniProduct inp.images).natDegree := by
    show MvPoly.degreeOf inp.setup.main (shift inp.setup.main inp.setup.point inp.target) = _
    rw [degreeOf_shift, hv.product, hv.degree]
  have hT0lc : lcIn i cmp' T0 = Frame.prod Ls := by
    show lcIn inp.setup.main cmp' (shift inp.setup.main inp.setup.point inp.target) =
      Frame.prod (inp.leading.map (shiftAll inp.setup.point))
    rw [lcIn_shift, ← hv.leadProduct]
    cases hl : inp.leading with
    | nil => exact absurd hl hleadne
    | cons L Ls' => exact Frame.shiftAll_prod _ L Ls'
  exact stage_step y (uniValid_of hv) hne (fun j hj => (hpos j hj).2) hLlen
    (fun j hj => by
      show MvPoly.coeff Mono.zero ((inp.leading.map (shiftAll inp.setup.point)).getD j 0) = _
      rw [getD_map_of_lt _ _ _ (by rw [← hv.leadLen]; exact hj), Frame.coeff_zero_shiftAll,
        hlead j hj])
    hD hT0lc hstage

/-- Folding `liftStage` over the variables `count, count + 1, ...` from a stage at `count`
succeeds and yields a stage at `count + ys.length`. -/
private theorem liftStages_list {inp : Input n cmp cmp'} (h : valid inp = true)
    (ys : List (Fin n)) (count : Nat)
    (hys : ys.map Fin.val = List.range' count ys.length)
    {factors : List (MvPoly (n + 1) Int cmp)}
    (hstage : IsStage inp count factors) :
    let i := inp.setup.main
    let shiftedTarget := shift i inp.setup.point inp.target
    let shiftedLeading := inp.leading.map (shiftAll inp.setup.point)
    let d : Fin n → Nat := fun j =>
      MvPoly.degreeOf (remainingVar i j) shiftedTarget
    ∃ next,
      ys.foldlM
          (fun current y =>
            liftStage inp.setup.modulus i cmp' d inp.images inp.witness
              shiftedTarget shiftedLeading y current)
          factors = some next ∧
        IsStage inp (count + ys.length) next := by
  induction ys generalizing count factors with
  | nil =>
      refine ⟨factors, ?_, ?_⟩
      · simp
      · simpa using hstage
  | cons y ys ih =>
      have hys' : y.val = count ∧
          ys.map Fin.val = List.range' (count + 1) ys.length := by
        simpa [List.range'_succ] using hys
      obtain ⟨next, hnext, hnextStage⟩ := liftStage_spec h y
        (hys'.1 ▸ hstage)
      rw [hys'.1] at hnextStage
      obtain ⟨final, hfinal, hfinalStage⟩ :=
        ih (count + 1) hys'.2 hnextStage
      refine ⟨final, ?_, ?_⟩
      · simp only [List.foldlM_cons, hnext]
        exact hfinal
      · have hcount : count + 1 + ys.length =
            count + (y :: ys).length := by
          rw [List.length_cons]
          calc
            count + 1 + ys.length = count + (1 + ys.length) :=
              Nat.add_assoc count 1 ys.length
            _ = count + (ys.length + 1) := by rw [Nat.add_comm 1 ys.length]
        rw [← hcount]
        exact hfinalStage

/-- Consequently a valid input cannot take the partial `none` branch while
building shifted factors. -/
theorem liftShifted_some {inp : Input n cmp cmp'} (h : valid inp = true) :
    ∃ shifted, liftShifted? inp = some shifted ∧ IsStage inp n shifted := by
  obtain ⟨initial, hinitial, hinitialStage⟩ := seedTuple_stage h
  have hys : (List.finRange n).map Fin.val =
      List.range' 0 (List.finRange n).length := by
    have hmap : ∀ m, (List.finRange m).map Fin.val = List.range m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [List.finRange_succ, List.map_cons, List.map_map,
            List.range_succ_eq_map]
          congr 1
          simpa [List.map_map, Function.comp_def] using
            congrArg (List.map Nat.succ) ih
    simpa only [List.length_finRange] using
      (hmap n).trans (List.range_eq_range' (n := n))
  obtain ⟨shifted, hshifted, hshiftedStage⟩ :=
    liftStages_list h (List.finRange n) 0 hys hinitialStage
  refine ⟨shifted, ?_, ?_⟩
  · simp only [liftShifted?, hinitial, liftStages]
    exact hshifted
  · simpa using hshiftedStage

/-! # Stopping a stage early

A stage corrects every power of its variable up to the target's degree,
although the factors usually reach the target's box image sooner.  Once the
box error is zero, each later step solves a zero equation, and when that
solve's corrections reduce to zero the remaining steps are the identity.
`liftStageFast` stops there, after checking that at run time, and
`liftShifted?` runs it through `@[csimp]`.  FLINT's `fmpz_mpoly_hlift` stops
on the same zero-error test. -/

/-- The zero equation's corrections reduce to zero, for a tuple of this
length. -/
def stageSettled (q : Nat) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (d : Fin n → Nat) (images witness : List ZPoly)
    (bases : List (MvPoly (n + 1) Int cmp)) (y : Fin n)
    (current : List (MvPoly (n + 1) Int cmp)) : Bool :=
  match diophantinePrefix q i cmp' y.val d bases images witness 0 with
  | some deltas => deltas.length == current.length &&
      deltas.all fun delta => reduceMod q (truncate i d delta) == 0
  | none => false

/-- Adding `r * p` with every `r` zero leaves the factor tuple unchanged; this
justifies stopping a stage early once the corrections vanish. -/
theorem zipWith_add_zero (p : MvPoly (n + 1) Int cmp) :
    ∀ (cs rs : List (MvPoly (n + 1) Int cmp)), cs.length = rs.length →
      (∀ r ∈ rs, r = 0) → List.zipWith (fun c r => c + r * p) cs rs = cs
  | [], [], _, _ => rfl
  | c :: cs, r :: rs, hlen, hr => by
      rw [List.zipWith_cons_cons, hr r (List.mem_cons_self ..), MvPoly.zero_mul,
        Lean.Grind.AddCommMonoid.add_zero,
        zipWith_add_zero p cs rs (by simpa using hlen)
          (fun x hx => hr x (List.mem_cons_of_mem _ hx))]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-- `liftStage`, stopping once the box error is zero and settled. -/
def liftStageFast (q : Nat) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (d : Fin n → Nat) (images witness : List ZPoly)
    (shiftedTarget : MvPoly (n + 1) Int cmp)
    (shiftedLeading : List (MvPoly n Int cmp'))
    (y : Fin n) (factors : List (MvPoly (n + 1) Int cmp)) :
    Option (List (MvPoly (n + 1) Int cmp)) := do
  let installed ← installLeading? i cmp' (y.val + 1) factors shiftedLeading
  let selected := remainingVar i y
  let bases := mvComplements (installed.map (sliceVar selected 0))
  let stageTarget := prefixNonMain i (y.val + 1) shiftedTarget
  Frame.foldlMUntil
    (fun current => reduceMod q (truncate i d (stageTarget - mvProduct current)))
    (fun current error =>
      error == 0 && stageSettled q i cmp' d images witness bases y current)
    (fun current error k => do
      let rhs := sliceVar selected (k + 1) error
      let deltas ←
        diophantinePrefix q i cmp' y.val d bases images witness rhs
      applyCorrections? q i d selected (k + 1) current deltas)
    (List.range (d y)) installed

/-- `liftStage` agrees with the early-stopping `liftStageFast`: once the box
error is zero and the zero right-hand side is settled, every remaining step
adds zero corrections. -/
theorem liftStage_eq_fast (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat)
    (images witness : List ZPoly) (shiftedTarget : MvPoly (n + 1) Int cmp)
    (shiftedLeading : List (MvPoly n Int cmp')) (y : Fin n)
    (factors : List (MvPoly (n + 1) Int cmp)) :
    liftStage q i cmp' d images witness shiftedTarget shiftedLeading y factors =
      liftStageFast q i cmp' d images witness shiftedTarget shiftedLeading y
        factors := by
  unfold liftStage liftStageFast
  congr 1
  funext installed
  rw [Frame.foldlMUntil_eq]
  intro current hstop k
  simp only [Bool.and_eq_true, beq_iff_eq] at hstop
  obtain ⟨hzero, hsettled⟩ := hstop
  unfold stageSettled at hsettled
  split at hsettled
  · rename_i deltas hdeltas
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsettled
    obtain ⟨hlen, hall⟩ := hsettled
    simp only [hzero, sliceVar_zero, hdeltas, Option.bind_eq_bind,
      Option.bind_some]
    rw [applyCorrections_eq q i d _ _ current deltas hlen.symm]
    congr 1
    apply zipWith_add_zero
    · rw [List.length_map, hlen]
    · intro r hr
      obtain ⟨delta, hdelta, rfl⟩ := List.mem_map.mp hr
      exact hall delta hdelta
  · simp at hsettled

/-! # Carrying the stage error

Each step of a stage forms the box error `reduceMod q (truncate i d (T - ∏ f_j))`
from the full product of the current factors, although a correction changes
each factor by one slice. For two factors `liftStageInc` carries the error
instead and subtracts the product's change
`(f + a)(g + b) - fg = a·g + (f + a)·b`, which multiplies slices by factors
and never forms the product or the difference from the target; longer
tuples recompute the error. FLINT's `fmpz_mpoly_hlift` updates its error the
same way. `liftStageFast_eq_inc` makes it the compiled stage. -/

/-- Integers congruent modulo `m` have the same symmetric residue. -/
theorem symMod_congr {a b : Int} {m : Nat} (h : a % (m : Int) = b % (m : Int)) :
    Hex.Modular.symMod a m = Hex.Modular.symMod b m := by
  unfold Hex.Modular.symMod
  split
  · rename_i hm
    subst hm
    simpa using h
  · simp only [h]

/-- Reducing and truncating `x` before subtracting `y` gives the same reduced,
truncated difference as subtracting first. -/
theorem reduceMod_truncate_sub (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat)
    (x y : MvPoly (n + 1) Int cmp) :
    reduceMod q (truncate i d (reduceMod q (truncate i d x) - y)) =
      reduceMod q (truncate i d (x - y)) := by
  apply MvPoly.ext
  intro u
  unfold reduceMod
  rw [MvPoly.coeff_mapCoeffs (symMod_zero q), MvPoly.coeff_mapCoeffs (symMod_zero q),
    coeff_truncate, coeff_truncate]
  split
  · rw [MvPoly.coeff_sub, MvPoly.coeff_sub, MvPoly.coeff_mapCoeffs (symMod_zero q),
      coeff_truncate, ite_eq_left (by assumption)]
    cases q with
    | zero => simp [Hex.Modular.symMod]
    | succ q =>
        apply symMod_congr
        rw [Int.sub_emod, Hex.Modular.symMod_emod (by omega), ← Int.sub_emod]
  · rfl

/-- The box error of `next`, given the box error `error` of `current`. -/
def errorUpdate (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat)
    (target : MvPoly (n + 1) Int cmp)
    (current next : List (MvPoly (n + 1) Int cmp)) (error : MvPoly (n + 1) Int cmp) :
    MvPoly (n + 1) Int cmp :=
  match current, next with
  | [f, g], [f', g'] =>
      reduceMod q (truncate i d (error - ((f' - f) * g + f' * (g' - g))))
  | _, _ => reduceMod q (truncate i d (target - mvProduct next))

/-- Given the box error of `current`, `errorUpdate` returns the box error of
`next`. -/
theorem errorUpdate_eq (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat)
    (target : MvPoly (n + 1) Int cmp) (current next : List (MvPoly (n + 1) Int cmp)) :
    errorUpdate q i d target current next
        (reduceMod q (truncate i d (target - mvProduct current))) =
      reduceMod q (truncate i d (target - mvProduct next)) := by
  unfold errorUpdate
  split
  · rw [reduceMod_truncate_sub]
    congr 2
    simp only [mvProduct, List.foldl_cons, List.foldl_nil]
    grind
  · rfl

/-- A fold whose state also carries `g x`, with the same `pre`, stopping test and
update on the first component, agrees with the plain fold. -/
theorem foldlMUntil_map {α β γ δ : Type} (g : α → δ)
    (pre : α → γ) (halt : α → γ → Bool) (next : α → γ → β → Option α)
    (pre' : α × δ → γ) (halt' : α × δ → γ → Bool)
    (next' : α × δ → γ → β → Option (α × δ))
    (hpre : ∀ x, pre' (x, g x) = pre x)
    (hhalt : ∀ x e, halt' (x, g x) e = halt x e)
    (hnext : ∀ x e b, next' (x, g x) e b = (next x e b).map fun y => (y, g y)) :
    ∀ (l : List β) (x : α),
      Frame.foldlMUntil pre' halt' next' l (x, g x) =
        (Frame.foldlMUntil pre halt next l x).map fun y => (y, g y)
  | [], _ => rfl
  | b :: l, x => by
      simp only [Frame.foldlMUntil, hpre, hhalt]
      split
      · rfl
      · rw [hnext]
        cases next x (pre x) b with
        | none => rfl
        | some y =>
            simp only [Option.map_some, Option.bind_some]
            exact foldlMUntil_map g pre halt next pre' halt' next' hpre hhalt hnext l y

/-- Pairing the value of an option with `g` of it and projecting back to the
first component returns the original option. -/
theorem bind_map_fst {α δ : Type} (o : Option α) (g : α → δ) :
    ((o.map fun y => (y, g y)) >>= fun final => pure final.1) = o := by
  cases o <;> rfl

/-- `liftStageFast`, carrying the box error of the current factors. -/
def liftStageInc (q : Nat) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (d : Fin n → Nat) (images witness : List ZPoly)
    (shiftedTarget : MvPoly (n + 1) Int cmp)
    (shiftedLeading : List (MvPoly n Int cmp'))
    (y : Fin n) (factors : List (MvPoly (n + 1) Int cmp)) :
    Option (List (MvPoly (n + 1) Int cmp)) := do
  let installed ← installLeading? i cmp' (y.val + 1) factors shiftedLeading
  let selected := remainingVar i y
  let bases := mvComplements (installed.map (sliceVar selected 0))
  let stageTarget := prefixNonMain i (y.val + 1) shiftedTarget
  let final ← Frame.foldlMUntil
    (fun (state : List (MvPoly (n + 1) Int cmp) × MvPoly (n + 1) Int cmp) => state.2)
    (fun state error =>
      error == 0 && stageSettled q i cmp' d images witness bases y state.1)
    (fun state error k => do
      let rhs := sliceVar selected (k + 1) error
      let deltas ←
        diophantinePrefix q i cmp' y.val d bases images witness rhs
      let next ← applyCorrections? q i d selected (k + 1) state.1 deltas
      pure (next, errorUpdate q i d stageTarget state.1 next state.2))
    (List.range (d y))
    (installed, reduceMod q (truncate i d (stageTarget - mvProduct installed)))
  pure final.1

/-- `liftStageFast` equals `liftStageInc`, which carries the product of the
current factors instead of recomputing it; the `csimp` attribute makes
compiled code use `liftStageInc`. -/
@[csimp] theorem liftStageFast_eq_inc :
    @liftStageFast = @liftStageInc := by
  funext n cmp _ q i cmp' _ d images witness shiftedTarget shiftedLeading y factors
  unfold liftStageFast liftStageInc
  congr 1
  funext installed
  dsimp only
  rw [foldlMUntil_map (fun current => reduceMod q (truncate i d
      (prefixNonMain i (y.val + 1) shiftedTarget - mvProduct current)))
    (fun current => reduceMod q (truncate i d
      (prefixNonMain i (y.val + 1) shiftedTarget - mvProduct current)))
    (fun current error => error == 0 && stageSettled q i cmp' d images witness
      (mvComplements (installed.map (sliceVar (remainingVar i y) 0))) y current)
    (fun current error k => do
      let deltas ← diophantinePrefix q i cmp' y.val d
        (mvComplements (installed.map (sliceVar (remainingVar i y) 0))) images witness
        (sliceVar (remainingVar i y) (k + 1) error)
      applyCorrections? q i d (remainingVar i y) (k + 1) current deltas)]
  · exact (bind_map_fst _ _).symm
  · intro x
    rfl
  · intro x e
    rfl
  · intro x e b
    dsimp only
    cases diophantinePrefix q i cmp' y.val d
        (mvComplements (installed.map (sliceVar (remainingVar i y) 0))) images witness
        (sliceVar (remainingVar i y) (b + 1) e) with
    | none => rfl
    | some deltas =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases applyCorrections? q i d (remainingVar i y) (b + 1) x deltas with
        | none => rfl
        | some next =>
            simp only [Option.bind_some, Option.map_some, errorUpdate_eq]
            rfl

/-- `liftShifted?` with the early-stopping stages. -/
def liftShiftedFast? (inp : Input n cmp cmp') :
    Option (List (MvPoly (n + 1) Int cmp)) := do
  let i := inp.setup.main
  let point := inp.setup.point
  let shiftedTarget := shift i point inp.target
  let shiftedLeading := inp.leading.map (shiftAll point)
  let initial ← seedTuple? i cmp' inp.images shiftedLeading
  let bounds := Vector.ofFn fun j => MvPoly.degreeOf (remainingVar i j) shiftedTarget
  let d : Fin n → Nat := fun j => bounds[j]
  (List.finRange n).foldlM
    (fun factors y =>
      liftStageFast inp.setup.modulus i cmp' d inp.images inp.witness
        shiftedTarget shiftedLeading y factors)
    initial

/-- `liftShifted?` equals `liftShiftedFast?`, which runs the early-stopping
stages; the `csimp` attribute makes compiled code use `liftShiftedFast?`. -/
@[csimp] theorem liftShifted_eq_fast :
    @liftShifted? = @liftShiftedFast? := by
  funext n cmp cmp' _ _ inp
  simp only [liftShifted?, liftShiftedFast?, liftStages, liftStage_eq_fast,
    Fin.getElem_fin, Vector.getElem_ofFn]

/-- Return from shifted coordinates to the caller's coordinates. -/
def reconstruct (i : Fin (n + 1)) (point : Fin n → Int)
    (fs : List (MvPoly (n + 1) Int cmp)) :
    List (MvPoly (n + 1) Int cmp) :=
  fs.map (unshift i point)

/-! # Public lift and retries -/

/-- Perform one checked lift at the exponent stored in `inp.setup`. -/
def lift (inp : Input n cmp cmp') : Except Failure (Cert n cmp) :=
  match failure? inp with
  | some failure => .error failure
  | none =>
      match liftShifted? inp with
      | none => .error (.reconstruct inp.setup.modulus)
      | some shifted =>
          let cert : Cert n cmp :=
            { factors := reconstruct inp.setup.main inp.setup.point shifted }
          if check inp cert then .ok cert
          else .error (.reconstruct inp.setup.modulus)

/-- Rebuild an input at a new exponent and derive the corresponding witness. -/
def raiseExponent? (inp : Input n cmp cmp') : Option (Input n cmp cmp') := do
  let setup : Setup n :=
    { main := inp.setup.main
      point := inp.setup.point
      prime := inp.setup.prime
      exponent := 2 * inp.setup.exponent }
  let witness ← witnessOf? setup inp.images
  some
    { setup := setup
      target := inp.target
      images := inp.images
      leading := inp.leading
      witness := witness }

/-- Retry reconstruction by repeatedly doubling the exponent. -/
def liftWithAux : Nat → Input n cmp cmp' → Except Failure (Cert n cmp)
  | 0, inp => lift inp
  | fuel + 1, inp =>
      match lift inp with
      | .ok cert => .ok cert
      | .error failure@(.reconstruct _) =>
          match raiseExponent? inp with
          | none => .error failure
          | some next => liftWithAux fuel next
      | .error failure => .error failure

/-- Lift with the configured number of exponent doublings. -/
def liftWith (cfg : Config) (inp : Input n cmp cmp') :
    Except Failure (Cert n cmp) :=
  liftWithAux cfg.doublings inp

/-! # Correctness of `lift` -/

/-- Every certificate returned by `lift` passes the independent checker. -/
theorem lift_checks {inp : Input n cmp cmp'} {cert : Cert n cmp}
    (h : lift inp = .ok cert) : check inp cert = true := by
  unfold lift at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · dsimp only at h
      split at h
      · cases h
        assumption
      · contradiction

/-- `lift` succeeds only on a valid input. -/
theorem lift_valid {inp : Input n cmp cmp'} {cert : Cert n cmp}
    (h : lift inp = .ok cert) : valid inp = true := by
  unfold lift at h
  cases hfailure : failure? inp with
  | some failure => simp [hfailure] at h
  | none => simp [valid, hfailure]

/-- Once V1--V6 hold, reconstruction is the only possible failure. -/
theorem lift_progress {inp : Input n cmp cmp'} (h : valid inp = true) :
    (∃ cert, lift inp = .ok cert) ∨
      (∃ modulus, lift inp = .error (.reconstruct modulus)) := by
  cases hfailure : failure? inp with
  | some failure =>
      simp [valid, hfailure] at h
  | none =>
      cases hshift : liftShifted? inp with
      | none =>
          exact Or.inr ⟨inp.setup.modulus, by
            simp [lift, hfailure, hshift]⟩
      | some shifted =>
          let cert : Cert n cmp :=
            { factors := reconstruct inp.setup.main inp.setup.point shifted }
          by_cases hc : check inp cert = true
          · exact Or.inl ⟨cert, by
              simp [lift, hfailure, hshift, cert, hc]⟩
          · exact Or.inr ⟨inp.setup.modulus, by
              simp [lift, hfailure, hshift, cert, hc]⟩

/-! # Ticked twins

The lift with a caller-supplied `tick` run before each correction step and each
variable stage, so a caller in `CoreM` can raise the heartbeat error inside one lift.
The twins are not proved equal to their pure counterparts. `liftM` returns a
certificate only after the same `check` as `lift`. `HexMvFactor` calls
`liftShiftedFastM`; its checked factorization entry points replay the assembled
decomposition with `checkDecomp`. -/

/-- The correction loop of `liftStageIncM` from power `k + 1` on: the steps of
`liftStageInc`'s early-stopping fold, running `tick` before each step and solving
each correction, and the zero equation of `stageSettled`, through
`Frame.diophantinePrefixM`. -/
def correctStageM {m : Type → Type} [Monad m] (tick : m PUnit) (q : Nat) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (d : Fin n → Nat) (images witness : List ZPoly) (y : Fin n)
    (bases : List (MvPoly (n + 1) Int cmp)) (stageTarget : MvPoly (n + 1) Int cmp) :
    List Nat → List (MvPoly (n + 1) Int cmp) × MvPoly (n + 1) Int cmp →
      OptionT m (List (MvPoly (n + 1) Int cmp) × MvPoly (n + 1) Int cmp)
  | [], state => pure state
  | k :: ks, state => do
      tick
      let settled ← if state.2 == 0 then do
          let deltas? ← OptionT.lift
            (Frame.diophantinePrefixM tick q i cmp' y.val d bases images witness 0).run
          pure <| match deltas? with
            | some deltas => deltas.length == state.1.length &&
                deltas.all fun delta => reduceMod q (truncate i d delta) == 0
            | none => false
        else pure false
      if settled then
        pure state
      else
        let selected := remainingVar i y
        let rhs := sliceVar selected (k + 1) state.2
        let deltas ← Frame.diophantinePrefixM tick q i cmp' y.val d bases images witness rhs
        let some next := applyCorrections? q i d selected (k + 1) state.1 deltas | failure
        correctStageM tick q i cmp' d images witness y bases stageTarget ks
          (next, errorUpdate q i d stageTarget state.1 next state.2)

/-- Ticked twin of `liftStageInc`, running `tick` before each correction step and
each carry step of its diophantine solves. -/
def liftStageIncM {m : Type → Type} [Monad m] (tick : m PUnit) (q : Nat) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (d : Fin n → Nat) (images witness : List ZPoly)
    (shiftedTarget : MvPoly (n + 1) Int cmp)
    (shiftedLeading : List (MvPoly n Int cmp'))
    (y : Fin n) (factors : List (MvPoly (n + 1) Int cmp)) :
    OptionT m (List (MvPoly (n + 1) Int cmp)) := do
  let some installed := installLeading? i cmp' (y.val + 1) factors shiftedLeading | failure
  let selected := remainingVar i y
  let bases := mvComplements (installed.map (sliceVar selected 0))
  let stageTarget := prefixNonMain i (y.val + 1) shiftedTarget
  let final ← correctStageM tick q i cmp' d images witness y bases stageTarget
    (List.range (d y))
    (installed, reduceMod q (truncate i d (stageTarget - mvProduct installed)))
  pure final.1

/-- Ticked twin of `liftShiftedFast?`, running `tick` before each variable stage. -/
def liftShiftedFastM {m : Type → Type} [Monad m] (tick : m PUnit) (inp : Input n cmp cmp') :
    OptionT m (List (MvPoly (n + 1) Int cmp)) := do
  let i := inp.setup.main
  let point := inp.setup.point
  let shiftedTarget := shift i point inp.target
  let shiftedLeading := inp.leading.map (shiftAll point)
  let some initial := seedTuple? i cmp' inp.images shiftedLeading | failure
  let bounds := Vector.ofFn fun j => MvPoly.degreeOf (remainingVar i j) shiftedTarget
  let d : Fin n → Nat := fun j => bounds[j]
  (List.finRange n).foldlM
    (fun factors y => do
      tick
      liftStageIncM tick inp.setup.modulus i cmp' d inp.images inp.witness
        shiftedTarget shiftedLeading y factors)
    initial

/-- `liftShiftedFastM`, which reads its degree bounds from a table built once
per lift, is the same lift with the bounds queried by `degreeOf` on the shifted
target at every use. -/
theorem liftShiftedFastM_eq {m : Type → Type} [Monad m] (tick : m PUnit)
    (inp : Input n cmp cmp') :
    liftShiftedFastM tick inp = (do
      let i := inp.setup.main
      let point := inp.setup.point
      let shiftedTarget := shift i point inp.target
      let shiftedLeading := inp.leading.map (shiftAll point)
      let some initial := seedTuple? i cmp' inp.images shiftedLeading | failure
      let d : Fin n → Nat := fun j =>
        MvPoly.degreeOf (remainingVar i j) shiftedTarget
      (List.finRange n).foldlM
        (fun factors y => do
          tick
          liftStageIncM tick inp.setup.modulus i cmp' d inp.images inp.witness
            shiftedTarget shiftedLeading y factors)
        initial : OptionT m (List (MvPoly (n + 1) Int cmp))) := by
  simp only [liftShiftedFastM, Fin.getElem_fin, Vector.getElem_ofFn]

/-- Ticked twin of `lift`: the same failure test and the same `check` gate. -/
def liftM {m : Type → Type} [Monad m] (tick : m PUnit) (inp : Input n cmp cmp') :
    m (Except Failure (Cert n cmp)) := do
  match failure? inp with
  | some failure => pure (.error failure)
  | none =>
      match ← (liftShiftedFastM tick inp).run with
      | none => pure (.error (.reconstruct inp.setup.modulus))
      | some shifted =>
          let cert : Cert n cmp :=
            { factors := reconstruct inp.setup.main inp.setup.point shifted }
          tick
          pure (if check inp cert then .ok cert
            else .error (.reconstruct inp.setup.modulus))

end Hex.MvHensel
