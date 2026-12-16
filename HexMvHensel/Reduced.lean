/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHensel.Lift

@[expose] public section

/-!
Coefficient sizes of the computed shifted factors.

Off the main-variable axis and away from the top main-degree row, every
coefficient of a computed factor is written exactly once, by a single EEZ
correction, as a symmetric residue modulo `q` at a monomial inside the
truncation box.  Coefficients on the axis come from the univariate image and
those on the top row from the installed leading coefficient.
-/

namespace Hex.MvHensel

open Hex
open Hex.MvPoly

variable {n : Nat}
  {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  {cmp' : Mono n → Mono n → Ordering}
  [IsMonomialOrder cmp] [IsMonomialOrder cmp']

/-- A coefficient is zero, or a symmetric residue modulo `q` at a box monomial
of main degree below `N`. -/
def Residue (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat) (N : Nat)
    (u : Mono (n + 1)) (c : Int) : Prop :=
  c = 0 ∨ ((∀ z, Mono.degreeOf (remainingVar i z) u ≤ d z) ∧ Mono.degreeOf i u < N ∧
    -(q : Int) < 2 * c ∧ 2 * c ≤ (q : Int))

/-- Every coefficient off the main axis and off the top main-degree row is a
`Residue`. -/
def Reduced (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat) (images : List ZPoly)
    (fs : List (MvPoly (n + 1) Int cmp)) : Prop :=
  ∀ j, j < images.length → ∀ u, MvPoly.removeVar i u ≠ Mono.zero →
    Mono.degreeOf i u ≠ (images.getD j 0).natDegree →
      Residue q i d (images.getD j 0).natDegree u (MvPoly.coeff u (fs.getD j 0))

/-- Invariant principle for a successful `Option`-valued fold over `List.range N`: an
invariant that holds initially and is preserved by each successful step holds of the
final result. -/
theorem foldlM_range_some {α : Type} {f : α → Nat → Option α} (Inv : Nat → α → Prop)
    {N : Nat} {x r : α} (h : (List.range N).foldlM f x = some r) (h0 : Inv 0 x)
    (hstep : ∀ k x x', k < N → Inv k x → f x k = some x' → Inv (k + 1) x') :
    Inv N r := by
  have key : ∀ m a x, a + m = N → Inv a x → (List.range' a m).foldlM f x = some r →
      Inv N r := by
    intro m
    induction m with
    | zero =>
        intro a x ha hx hr
        rw [show List.range' a 0 = [] from rfl, List.foldlM_nil] at hr
        cases hr
        have haN : a = N := by omega
        subst haN
        exact hx
    | succ m ih =>
        intro a x ha hx hr
        rw [List.range'_succ, List.foldlM_cons] at hr
        cases hfx : f x a with
        | none => simp [hfx] at hr
        | some x' =>
            simp only [hfx, Option.bind_eq_bind, Option.bind_some] at hr
            exact ih (a + 1) x' (by omega) (hstep a x x' (by omega) hx hfx) hr
  exact key N 0 x (by omega) h0 (by rw [← List.range_eq_range']; exact h)

/-- A successful multivariate diophantine solve returns one correction per factor, each
of main-variable degree strictly below the degree of the corresponding univariate image. -/
theorem diophantinePrefix_bounded {q : Nat} {i : Fin (n + 1)} {d : Fin n → Nat}
    {bs : List (MvPoly (n + 1) Int cmp)} {images witness : List ZPoly}
    {c : MvPoly (n + 1) Int cmp} {y : Nat} {ans : List (MvPoly (n + 1) Int cmp)}
    (h : diophantinePrefix q i cmp' y d bs images witness c = some ans) :
    ans.length = images.length ∧ ∀ j, j < images.length →
      MvPoly.degreeOf i (ans.getD j 0) < (images.getD j 0).natDegree := by
  unfold diophantinePrefix at h
  cases haux : diophantineAux q i cmp' d images witness ((List.finRange n).take y) bs c with
  | none => simp [haux] at h
  | some answer =>
      simp [haux] at h
      obtain ⟨_, hb, _, rfl⟩ := h
      unfold mvDegreeBounded at hb
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
        decide_eq_true_eq] at hb
      exact ⟨hb.1.symm, hb.2⟩

/-- The zero coefficient is always a `Residue`. -/
theorem residue_zero (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat) (N : Nat)
    (u : Mono (n + 1)) : Residue q i d N u 0 := Or.inl rfl

/-- One EEZ stage keeps every coefficient off the axis and the top row a
symmetric residue in the box. -/
theorem stage_reduced {q : Nat} {i : Fin (n + 1)} {d : Fin n → Nat}
    {images witness : List ZPoly} {T0 : MvPoly (n + 1) Int cmp}
    {Ls : List (MvPoly n Int cmp')} (y : Fin n)
    {factors next : List (MvPoly (n + 1) Int cmp)} (hq : 0 < q)
    (hLlen : Ls.length = images.length)
    (hstage : StageAt q i d images T0 Ls y.val factors)
    (hred : Reduced q i d images factors)
    (hrun : liftStage q i cmp' d images witness T0 Ls y factors = some next) :
    Reduced q i d images next := by
  obtain ⟨hlen, -, -, hdeg, hfree0, -⟩ := hstage
  obtain ⟨installed, hinst, hilen, higet⟩ :=
    installLeading_spec (cmp' := cmp') i (y.val + 1) factors Ls (by rw [hlen, hLlen])
  unfold liftStage at hrun
  rw [hinst] at hrun
  simp only [Option.bind_eq_bind, Option.bind_some] at hrun
  have hsel : remainingVar i y ≠ i := remainingVar_ne i y
  let Inv : Nat → List (MvPoly (n + 1) Int cmp) → Prop := fun t cur =>
    cur.length = images.length ∧ ∀ j, j < images.length → ∀ u,
      MvPoly.removeVar i u ≠ Mono.zero →
      Mono.degreeOf i u ≠ (images.getD j 0).natDegree →
        Residue q i d (images.getD j 0).natDegree u (MvPoly.coeff u (cur.getD j 0)) ∧
        (t < Mono.degreeOf (remainingVar i y) u → MvPoly.coeff u (cur.getD j 0) = 0)
  have hfin := foldlM_range_some Inv hrun ?_ ?_
  · intro j hj u hu htop
    exact (hfin.2 j hj u hu htop).1
  · refine ⟨by rw [hilen, hlen], ?_⟩
    intro j hj u hu htop
    have hjf : j < factors.length := by rw [hlen]; exact hj
    rw [higet j hjf, Frame.coeff_setLc, hdeg j hj, ite_eq_right htop]
    refine ⟨hred j hj u hu htop, ?_⟩
    intro hpos
    apply Classical.byContradiction
    intro hne
    have := supp_of_prefixNonMain (hfree0 j hj) u hne y (Nat.le_refl _)
    omega
  · intro t cur x' ht hinv hf
    obtain ⟨hclen, hcur⟩ := hinv
    cases hd : diophantinePrefix q i cmp' y.val d
        (mvComplements (installed.map (sliceVar (remainingVar i y) 0))) images witness
        (sliceVar (remainingVar i y) (t + 1)
          (reduceMod q (truncate i d (prefixNonMain i (y.val + 1) T0 - mvProduct cur)))) with
    | none =>
        simp only [hd, Option.bind_none] at hf
        cases hf
    | some Δ =>
        simp only [hd, Option.bind_some] at hf
        obtain ⟨hΔlen, hΔdeg⟩ := diophantinePrefix_bounded hd
        have hΔfree := Frame.diophantinePrefix_supp hd
        rw [applyCorrections_eq q i d (remainingVar i y) (t + 1) cur Δ
          (by rw [hclen, hΔlen])] at hf
        cases hf
        have hRlen : (Δ.map fun delta => reduceMod q (truncate i d delta)).length =
            images.length := by rw [List.length_map, hΔlen]
        have hnget : ∀ j, j < images.length →
            (List.zipWith (fun c r => c + r * MvPoly.X (remainingVar i y) ^ (t + 1)) cur
              (Δ.map fun delta => reduceMod q (truncate i d delta))).getD j 0 =
              cur.getD j 0 + reduceMod q (truncate i d (Δ.getD j 0)) *
                MvPoly.X (remainingVar i y) ^ (t + 1) := by
          intro j hj
          rw [getD_zipWith _ _ _ j (by rw [hclen]; exact hj) (by rw [hRlen]; exact hj),
            getD_map_of_lt _ _ _ (by rw [hΔlen]; exact hj)]
        refine ⟨by rw [List.length_zipWith, hclen, hRlen, Nat.min_self], ?_⟩
        intro j hj u hu htop
        have hfreeΔ : Frame.Supp (Frame.FreeOf i (fun z => y.val ≤ z.val)) (Δ.getD j 0) :=
          hΔfree _ (getD_mem (by rw [hΔlen]; exact hj))
        rw [hnget j hj, MvPoly.coeff_add, coeff_mul_pow_X]
        obtain ⟨hres, hhigh⟩ := hcur j hj u hu htop
        by_cases heq : Mono.degreeOf (remainingVar i y) u = t + 1
        · rw [ite_eq_left (by omega), hhigh (by omega), Int.zero_add, heq, Nat.sub_self]
          let w := setDeg (remainingVar i y) 0 u
          refine ⟨?_, fun h' => by omega⟩
          rw [Frame.coeff_reduceMod, coeff_truncate]
          by_cases hbox : ∀ z : Fin n, Mono.degreeOf (remainingVar i z) w ≤ d z
          · rw [ite_eq_left hbox]
            by_cases hc : MvPoly.coeff w (Δ.getD j 0) = 0
            · left
              rw [hc, symMod_zero]
            · right
              have hsym := reduceMod_symCanonical q hq (truncate i d (Δ.getD j 0)) w
              rw [Frame.coeff_reduceMod, coeff_truncate, ite_eq_left hbox] at hsym
              refine ⟨?_, ?_, hsym.1, hsym.2⟩
              · intro z
                by_cases hz : z = y
                · subst z
                  rw [heq]
                  omega
                · have hne : remainingVar i z ≠ remainingVar i y :=
                    fun h' => hz (remainingVar_inj h')
                  have := hbox z
                  rw [degreeOf_setDeg_ne hne] at this
                  exact this
              · have h1 := Frame.le_degreeOf i hc
                rw [degreeOf_setDeg_ne hsel.symm] at h1
                have := hΔdeg j hj
                omega
          · rw [ite_eq_right hbox, symMod_zero]
            left
            rfl
        · have hcorr : (if t + 1 ≤ Mono.degreeOf (remainingVar i y) u then
              MvPoly.coeff (setDeg (remainingVar i y)
                (Mono.degreeOf (remainingVar i y) u - (t + 1)) u)
                (reduceMod q (truncate i d (Δ.getD j 0))) else 0) = 0 := by
            by_cases hle : t + 1 ≤ Mono.degreeOf (remainingVar i y) u
            · rw [ite_eq_left hle, Frame.coeff_reduceMod, coeff_truncate]
              split
              · apply Classical.byContradiction
                intro hne
                have hne' : MvPoly.coeff (setDeg (remainingVar i y)
                    (Mono.degreeOf (remainingVar i y) u - (t + 1)) u) (Δ.getD j 0) ≠ 0 := by
                  intro h0
                  rw [h0, symMod_zero] at hne
                  exact hne rfl
                have := hfreeΔ _ hne' y (Nat.le_refl _)
                rw [degreeOf_setDeg] at this
                omega
              · exact symMod_zero q
            · exact ite_eq_right hle
          rw [hcorr, Int.add_zero]
          exact ⟨hres, fun h' => hhigh (by omega)⟩


/-- A seed tuple free of every non-main variable is `Reduced`. -/
theorem reduced_of_free {q : Nat} {i : Fin (n + 1)} {d : Fin n → Nat}
    {images : List ZPoly} {fs : List (MvPoly (n + 1) Int cmp)}
    (h : ∀ j, j < images.length → prefixNonMain i 0 (fs.getD j 0) = fs.getD j 0) :
    Reduced q i d images fs := by
  intro j hj u hu _
  left
  apply Classical.byContradiction
  intro hne
  have hfree := supp_of_prefixNonMain (h j hj) u hne
  apply hu
  apply mono_ext
  intro z
  rw [degreeOf_removeVar, hfree z (Nat.zero_le _), Frame.degreeOf_zero]

/-- Folding `liftStage` over consecutive variables from a `Reduced` stage succeeds, and the
resulting stage is again `Reduced`. -/
private theorem stages_reduced {inp : Input n cmp cmp'} (h : valid inp = true)
    (ys : List (Fin n)) (count : Nat)
    (hys : ys.map Fin.val = List.range' count ys.length)
    {factors : List (MvPoly (n + 1) Int cmp)}
    (hstage : IsStage inp count factors)
    (hred : Reduced inp.setup.modulus inp.setup.main
      (fun j => MvPoly.degreeOf (remainingVar inp.setup.main j)
        (shift inp.setup.main inp.setup.point inp.target)) inp.images factors) :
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
        IsStage inp (count + ys.length) next ∧
        Reduced inp.setup.modulus i d inp.images next := by
  intro i T0 Ls d
  have hv := valid_spec h
  have hq : 0 < inp.setup.modulus := by
    have := (uniValid_of hv).modulus
    omega
  have hLlen : Ls.length = inp.images.length := by
    show (inp.leading.map (shiftAll inp.setup.point)).length = _
    rw [List.length_map]
    exact hv.leadLen.symm
  induction ys generalizing count factors with
  | nil =>
      refine ⟨factors, ?_, ?_, hred⟩
      · simp
      · simpa using hstage
  | cons y ys ih =>
      have hys' : y.val = count ∧
          ys.map Fin.val = List.range' (count + 1) ys.length := by
        simpa [List.range'_succ] using hys
      have hst : IsStage inp y.val factors := hys'.1 ▸ hstage
      obtain ⟨next, hnext, hnextStage⟩ := liftStage_spec h y hst
      have hnred : Reduced inp.setup.modulus i d inp.images next :=
        stage_reduced (q := inp.setup.modulus) (i := i) (d := d) (T0 := T0) (Ls := Ls)
          y hq hLlen hst hred hnext
      rw [hys'.1] at hnextStage
      obtain ⟨final, hfinal, hfinalStage, hfinalRed⟩ :=
        ih (count + 1) hys'.2 hnextStage hnred
      refine ⟨final, ?_, ?_, hfinalRed⟩
      · rw [List.foldlM_cons, show liftStage inp.setup.modulus i cmp' d inp.images inp.witness
            T0 Ls y factors = some next from hnext]
        exact hfinal
      · have hcount : count + 1 + ys.length = count + (y :: ys).length := by
          rw [List.length_cons]
          omega
        rw [← hcount]
        exact hfinalStage

/-- The shifted factors computed for a valid input satisfy the final stage
invariant and are `Reduced`. -/
theorem liftShifted_reduced {inp : Input n cmp cmp'} (h : valid inp = true) :
    ∃ shifted, liftShifted? inp = some shifted ∧ IsStage inp n shifted ∧
      Reduced inp.setup.modulus inp.setup.main
        (fun j => MvPoly.degreeOf (remainingVar inp.setup.main j)
          (shift inp.setup.main inp.setup.point inp.target)) inp.images shifted := by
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
  have hred0 := reduced_of_free (q := inp.setup.modulus) (i := inp.setup.main)
    (d := fun j => MvPoly.degreeOf (remainingVar inp.setup.main j)
      (shift inp.setup.main inp.setup.point inp.target)) hinitialStage.2.2.2.2.1
  obtain ⟨shifted, hshifted, hshiftedStage, hshiftedRed⟩ :=
    stages_reduced h (List.finRange n) 0 hys hinitialStage hred0
  refine ⟨shifted, ?_, ?_, hshiftedRed⟩
  · simp only [liftShifted?, hinitial, liftStages]
    exact hshifted
  · simpa using hshiftedStage

end Hex.MvHensel
