/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Analytic
public import HexCoveringsTheory.Lazard
public import HexCADTheory.LazardEval
public import HexCADTheory.LazardStack
public import HexCADTheory.McCallum
public import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Analytic

/-!
# Soundness of Lazard certificates

Lazard's operator is sound (`levelSound_lazard`), so `checkQE_sound` holds for every operator.

A Lazard cover reads its root counts for `famL`, the family with Lazard evaluations in place of
nullified members (`Hex.CAD.Cert.fibreFamily`), while its path factors stay the family's own
members. The invariant `LzGood` of a checker path and its semantic path, whose levels carry
`famL`, asks that the semantic path's set be a preconnected analytic submanifold on which every
path factor has constant Lazard valuation.

* `lazardFibre_eq`: over the base, the ordinary fibres of `famL` are the Lazard evaluations
  of the family. The evaluation replayed at the parent sample (`lazardOf_sound`) has the removed
  exponents there, and the exponents are the same over the whole base (`LazardDelineation`).
* `levelSound_lazard`: the real-root parts of the Lazard evaluations, which have the roots and
  the zero cases of the ordinary fibres of `famL`, are delineated
  (`HexCADTheory.LazardDelineation.realPartDelineation`), which gives the `RootStack` of `famL`;
  each child is the rotation of a Lazard stack cell, an analytic submanifold on which the new
  members have constant Lazard valuation (`lazardValuation_snoc_eq_of_mem_stackCells`) and the
  earlier path factors keep theirs, which re-establishes `LzGood`.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula TauCeti Set HexCoveringsTheory

namespace HexCADTheory

variable {k : ℕ} {path σ : Cert.Path} {fam famL : List KPoly}

/-- **The Lazard path invariant.** Besides `SemGood`, the semantic path's set is an analytic
submanifold and every path factor has constant Lazard valuation on it. -/
structure LzGood (path σ : Cert.Path) (k : ℕ) : Prop extends SemGood path σ k where
/-- The base is an analytic submanifold. -/
  analytic : ∃ d, IsAnalyticSubmanifold d (pathSet σ k)
/-- Every path factor has constant Lazard valuation on the base. -/
  val : ∀ x, IsFactor path x → ValConst (pathSet σ k) (kpoly k x.1)

/-- `LzGood` from the path lengths, the factor arities, preconnectedness, analyticity and constant
Lazard valuations; sign invariance follows from the valuations. -/
theorem LzGood.mk' (hlen : path.length = k) (hσ : σ.length = k)
    (harity : ∀ l ∈ path, ∀ f ∈ l.family, ∀ u ∈ f, u.1.length ≤ k)
    (hconn : IsPreconnected (pathSet σ k)) (han : ∃ d, IsAnalyticSubmanifold d (pathSet σ k))
    (hval : ∀ x, IsFactor path x → ValConst (pathSet σ k) (kpoly k x.1)) : LzGood path σ k where
  length := hlen
  semLength := hσ
  arity := harity
  conn := hconn
  sign x hx := by
    obtain ⟨l, hl, hf⟩ := hx.mem
    have h := (hval x hx).signInvariant hconn
    convert h using 2 with z
    rw [eval_kpoly (harity l hl x.1 hf)]
  analytic := han
  val := hval

/-- If `l.mapM g = some l'`, then `g l[i] = some l'[i]` at every index valid in both lists. -/
private theorem getElem_of_mapM {α β : Type*} {g : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM g = some l' →
      ∀ i (hi : i < l.length) (hi' : i < l'.length), g l[i] = some l'[i]
  | [], _, _, i, hi, _ => absurd hi (by simp)
  | a :: l, l', h, i, hi, hi' => by
    rw [List.mapM_cons] at h
    cases hb₀ : g a with
    | none => simp [hb₀] at h
    | some b₀ =>
    cases hl₀ : l.mapM g with
    | none => simp [hb₀, hl₀] at h
    | some l₀ =>
    have h' : b₀ :: l₀ = l' := by simpa [hb₀, hl₀] using h
    subst h'
    cases i with
    | zero => exact hb₀
    | succ i => exact getElem_of_mapM hl₀ i (by simpa using hi) (by simpa using hi')

/-- The empty term list in Lazard form is zero. -/
theorem lazardPoly_nil : lazardPoly k [] = 0 := by
  rw [lazardPoly, show ([] : KPoly) = MvPoly.Kernel.toList (0 : RealFormula.Poly (k + 1)) from rfl,
    kpoly_toList, map_zero, map_zero, map_zero]

/-- The level family indexed by list position, read in `k + 1` variables, with the zero polynomial
at indices past its end. -/
noncomputable abbrev lazardFamily (k : ℕ) (fam : List KPoly) : ℕ → MvPolynomial (Fin (k + 1)) ℝ :=
  fun i ↦ kpoly (k + 1) (fam.getD i [])

/-- **Fibres of a Lazard cover.** Over the base, the ordinary fibres of the family `famL` whose
root counts a Lazard cover checks are the Lazard evaluations of its family. -/
theorem lazardFibre_eq {S : Set (Fin k → ℝ)} (D : LazardDelineation (lazardFamily k fam) S)
    (hfam : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) (hσ : σ.length = k) (hS : S = pathSet σ k)
    {parent : Option LiteralSample} (hP : ParentOK σ k parent) {fs : List Hex.CAD.Cert.Fibre}
    (hff : Hex.CAD.Cert.fibreFamily .lazard parent k fam fs = some famL) :
    lazardFibre (lazardFamily k fam) S = onBase famL S := by
  have hlen := length_fibreFamily hff
  have hget (i : ℕ) (hi : i < fam.length) : fam.getD i [] = fam[i] := by
    simp [List.getD_eq_getElem?_getD, hi]
  have hgetL (i : ℕ) (hi : i < famL.length) : famL.getD i [] = famL[i] := by
    simp [List.getD_eq_getElem?_getD, hi]
  funext i x
  change (lazardPoly k (fam.getD i [])).lazardEval (Polynomial.C ∘ x.val) =
    famFibre famL i (List.ofFn x.val)
  by_cases hi : i < fam.length
  swap
  · rw [famFibre, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp [lazardPoly_nil, MvPolynomial.lazardEval_zero]
  have hfi := hfam _ (List.getElem_mem hi)
  cases parent with
  | none =>
    have hk : k = 0 := hP
    subst hk
    have hL : famL = fam := by
      dsimp only [Hex.CAD.Cert.fibreFamily] at hff
      split at hff
      · exact (Option.some.inj hff).symm
      · contradiction
    subst hL
    rw [MvPolynomial.lazardEval_fin_zero, famFibre, hget i hi, eval_lazardPoly hfi]
  | some P =>
    obtain ⟨hPlen, hcs, I, θ, hI, hθ, hin⟩ := hP
    dsimp only [Hex.CAD.Cert.fibreFamily] at hff
    split at hff
    swap
    · contradiction
    rename_i hl
    simp only [beq_iff_eq] at hl
    have hfL := getElem_of_mapM hff i (by simp [hl, hi]) (by omega)
    simp only [List.getElem_zip] at hfL
    obtain ⟨-, E, hE₀, hE⟩ := lazardOf_sound hI hθ hcs hPlen hfi hfL
    have hy : (samplePoint P.coords θ).length = k := by simp [samplePoint, hPlen]
    have hx₀ : bx k (samplePoint P.coords θ) ∈ S := hS ▸ bx_mem hσ hy.ge hin
    have hexp := D.lazardExponent_eq i x
    rw [← D.lazardExponent_eq i ⟨_, hx₀⟩] at hexp
    change (lazardPoly k (fam.getD i [])).lazardExponent _ =
      (lazardPoly k (fam.getD i [])).lazardExponent _ at hexp
    rw [hget i hi] at hexp ⊢
    rw [famFibre, hgetL i (by omega), hE _ (hexp.trans hE₀)]

/-- At each base point, the real-root part of a member is zero exactly when its Lazard evaluation
is, and the two have the same real roots. -/
theorem LazardDelineation.sameRoots_realPart {n : ℕ} {ι : Type*}
    {F : ι → MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)} (D : LazardDelineation F S)
    (i : ι) (x : S) : SameRoots (LazardDelineation.realPart D i x) (lazardFibre F S i x) := by
  refine ⟨by
      rw [← not_iff_not, ← ne_eq, ← ne_eq, LazardDelineation.realPart_ne_zero_iff D,
        lazardFibre_ne_zero_iff],
    fun t ↦ ?_⟩
  by_cases hi : F i = 0
  · have h0 : lazardFibre F S i x = 0 := not_not.1 fun h ↦ (lazardFibre_ne_zero_iff x).1 h hi
    simp [LazardDelineation.realPart_of_eq_zero D hi, h0]
  · rw [LazardDelineation.isRoot_realPart D hi, ← D.isRoot_iff hi]
    rfl

/-- **Lazard's operator is sound**, with the invariant `LzGood`. -/
theorem levelSound_lazard : LevelSound .lazard LzGood where
  semGood h := h.toSemGood
  nil := LzGood.mk' rfl rfl (by simp) levelSound_collins.nil.2.conn
    ⟨0, isAnalyticSubmanifold_pathSet_nil⟩ fun x hx ↦ by
      obtain ⟨j, l, m, -, hl, -⟩ := hx
      simp at hl
  step {path σ k fam famL proj parent fs} hgood hfam hproj hP hff members hmem hne := by
    obtain rfl : members = List.range fam.length := by simpa using hmem
    simp only [Hex.CAD.Cert.projOK] at hproj
    split at hproj
    swap
    · simp at hproj
    rename_i qs hqs
    set S := pathSet σ k
    have hs := lzSpec_of hqs
    have hval : ∀ q ∈ qs, ValConst S (kpoly k q) := fun q hq ↦ by
      obtain ⟨pr, hpr⟩ := exists_prod_of_check hproj q hq
      exact valConst_of_check hpr hgood.arity (hs.arity q hq) hgood.val
    obtain ⟨d, hd⟩ := hgood.analytic
    obtain ⟨D⟩ := hs.nonempty_lazardDelineation hfam hd hgood.conn hval
    have : PreconnectedSpace S := Subtype.preconnectedSpace hgood.conn
    have hlen := length_fibreFamily hff
    have hsub : subBase famL (List.range fam.length) S = lazardFibre (lazardFamily k fam) S := by
      rw [← hlen, subBase_range, lazardFibre_eq D hfam hgood.semLength rfl hP hff]
    let R : RootStack (subBase famL (List.range fam.length) S) :=
      ⟨LazardDelineation.realPart D, LazardDelineation.realPartDelineation D,
        fun i x ↦ hsub ▸ LazardDelineation.sameRoots_realPart D i x⟩
    refine ⟨⟨R⟩, fun {cell x₀} hbounds hvalid ↦ ?_⟩
    have : ConnectedSpace S := isConnected_iff_connectedSpace.1 ⟨⟨_, x₀.2⟩, hgood.conn⟩
    have himage := pathSet_append_eq_image (fam := famL) hgood.semLength hbounds
    have hconn : IsPreconnected (pathSet (σ ++ [⟨cell, famL, List.range fam.length⟩]) (k + 1)) := by
      rw [himage]
      exact ((R.isConnected hvalid).image _ (continuous_snocCylinder S).continuousOn).isPreconnected
    obtain ⟨E, hE, heq⟩ : ∃ E ∈ stackCells S D.root,
        pathSet (σ ++ [⟨cell, famL, List.range fam.length⟩]) (k + 1) = consToSnoc k '' E := by
      rw [himage, snocCylinder_image, hsub]
      rw [hsub] at hvalid
      rcases LazardDelineation.isStackCell D hvalid with ⟨i, hE⟩ | ⟨j, hE⟩
      · exact ⟨_, mem_stackCells.2 (Or.inl ⟨i, rfl⟩), by rw [hE]⟩
      · exact ⟨_, mem_stackCells.2 (Or.inr ⟨j, rfl⟩), by rw [hE]⟩
    obtain ⟨e, -, he⟩ := D.exists_isAnalyticSubmanifold_of_mem_stackCells hd hE
    refine LzGood.mk' (by simp [hgood.length]) (by simp [hgood.semLength])
      (fun l hl f hf u hu ↦ ?_) hconn ⟨e, heq ▸ isAnalyticSubmanifold_consToSnoc_image he⟩
      fun x hx ↦ ?_
    · rcases List.mem_append.1 hl with hl | hl
      · exact (hgood.arity l hl f hf u hu).trans (Nat.le_succ k)
      · rw [List.mem_singleton] at hl
        subst hl
        exact (hfam f hf u hu).le
    rcases IsFactor.append hx with hx | hx
    · -- a factor of an earlier level depends on the base coordinates only
      obtain ⟨l, hl, hf⟩ := hx.mem
      have harity := hgood.arity l hl x.1 hf
      intro y hy y' hy'
      rw [kpoly_succ harity, lazardValuation_rename_castSucc, lazardValuation_rename_castSucc,
        hgood.val x hx _ (init_mem_pathSet hgood.semLength hy).1 _
          (init_mem_pathSet hgood.semLength hy').1]
    · -- a member of the new level
      obtain ⟨m, hm, hxm⟩ := List.getElem_of_mem (show x.1 ∈ fam from hx)
      have hF : lazardFamily k fam m = kpoly (k + 1) x.1 := by
        rw [← hxm]
        simp [lazardFamily, List.getD_eq_getElem?_getD, hm]
      rw [heq]
      rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
      have hrot (z : Fin (k + 1) → ℝ) : consToSnoc k z = Fin.snoc (Fin.tail z) (z 0) := by
        rw [consToSnoc_apply, ← cons_comp_finRotate, Fin.cons_self_tail]
      rw [hrot, hrot, ← hF]
      exact D.lazardValuation_snoc_eq_of_mem_stackCells m hE hz hz'

open Hex.CAD.Cert in
/-- **Quantifier-elimination soundness.** A certificate accepted by `checkQE S`, under any of its
operators, shows that the quantified matrix of `S` and its answer agree at every point of the
free coordinates. -/
theorem checkQE_sound {S : Statement} {cert : QECert} (h : checkQE S cert = true)
    (x : Fin S.n → ℝ) : Holds S.arity S.φ S.qs (List.ofFn x) ↔ S.ψ.toProp x := by
  rcases hop : S.operator with _ | _ | _
  · exact checkQE_sound_of (by rw [hop]; exact levelSound_collins) h x
  · exact checkQE_sound_of (by rw [hop]; exact levelSound_mcCallum) h x
  · exact checkQE_sound_of (by rw [hop]; exact levelSound_lazard) h x

open Hex.CAD.Cert in
/-- **Quantifier elimination for prenex formulas.** A certificate accepted under any operator for
the prefix view of `φ` and the answer `ψ` proves `φ ↔ ψ`. This is the form the `cad` tactic
replays. -/
theorem checkQE_sound_prenex {n : ℕ} {φ : Prenex n} {ψ : QF n} {op : Hex.CAD.Operator}
    {cert : QECert}
    (h : checkQE ⟨n, φ.toView.prefix, φ.toView.matrix.kernelBody, ψ.kernelBody, op⟩ cert = true)
    (ρ : Fin n → ℝ) : φ.toProp ρ ↔ ψ.toProp ρ :=
  (toProp_iff_holds φ ρ).trans ((checkQE_sound h ρ).trans (QF.kernel_correct ψ ρ))

/-! Trust-surface check. -/

/--
info: 'HexCADTheory.checkQE_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkQE_sound

/--
info: 'HexCADTheory.checkQE_sound_prenex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkQE_sound_prenex

end HexCADTheory
