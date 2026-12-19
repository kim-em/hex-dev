/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.FieldCellProgress
public import HexRealCoefficients.FieldBuildBudget
import all HexRealCoefficients.FieldBuildBudget

public section

/-! The bounded producer `produceWithin` eventually succeeds. For each input
there is a doubling budget `D` such that every budget `d ≥ D` produces evidence
that `FieldCells.check` accepts (`produceWithin_eventually`). The strict fold
over those cells then returns the true verdict (`produceWithin_decides`), and
`Replay.checkCells` accepts it when no original divisor vanishes
(`Replay.produceWithin_checked`). -/

namespace Hex.RCF.RealCoefficients.FieldBuild

variable {p : ZPoly} {root : SimpleRoot p} [ZPoly.CheckedIrreducible p]

/-- Every precision encloses every root, so the interval map never fails. -/
theorem intervals_total (roots : Array RealRootCount) (precision : Nat) :
    ∃ intervals, roots.mapM (fun r => rootInterval r.root precision) = some intervals := by
  have total : ∀ r : RealRootCount, (rootInterval r.root precision).isSome = true := by
    intro r
    obtain ⟨interval, found, _⟩ := rootInterval_spec r.root precision
    simp [found]
  let g := fun r : RealRootCount => (rootInterval r.root precision).get (total r)
  have hg : (fun r : RealRootCount => rootInterval r.root precision) = fun r => pure (g r) := by
    funext r
    exact Option.eq_some_of_isSome (total r)
  exact ⟨roots.map g, by rw [hg, Array.mapM_pure]; rfl⟩

/-- Doubling refinement succeeds once its remaining fuel reaches a separating
precision. -/
private theorem refine_ok (roots : Array RealRootCount) (K : Nat)
    (separated : ∀ k ≥ K, ∀ intervals,
      roots.mapM (fun r => rootInterval r.root (2 ^ k)) = some intervals →
        (IsolationCert.mk intervals).checkGaps = true) :
    ∀ f j, K ≤ j + f → ∃ k intervals,
      roots.mapM (fun r => rootInterval r.root (2 ^ k)) = some intervals ∧
      (IsolationCert.mk intervals).checkGaps = true ∧
      isolateWithin.refine (some roots) (f + 1) (2 ^ j) = .ok ⟨intervals⟩ := by
  intro f
  induction f with
  | zero =>
    intro j hj
    obtain ⟨intervals, mapped⟩ := intervals_total roots (2 ^ j)
    have gaps := separated j (by omega) intervals mapped
    refine ⟨j, intervals, mapped, gaps, ?_⟩
    simp [isolateWithin.refine, mapped, gaps]
  | succ f ih =>
    intro j hj
    obtain ⟨intervals, mapped⟩ := intervals_total roots (2 ^ j)
    by_cases gaps : (IsolationCert.mk intervals).checkGaps = true
    · refine ⟨j, intervals, mapped, gaps, ?_⟩
      simp [isolateWithin.refine, mapped, gaps]
    · obtain ⟨k, later, laterMapped, laterGaps, laterOk⟩ := ih (j + 1) (by omega)
      refine ⟨k, later, laterMapped, laterGaps, ?_⟩
      have hpow : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      simp only [isolateWithin.refine, mapped, gaps, Bool.false_eq_true, ↓reduceIte, hpow]
      exact laterOk

/-- For a nonzero squarefree head, every large enough doubling budget yields
isolation evidence built by the actual replay builder. A rejected direct
proposal falls back to root search, so no premise on the direct search is needed. -/
theorem isolateWithin_eventually {Ctx : Type u} [DecidableEq Ctx]
    (rep : RefinedIsolation p) (hrep : SimpleRoot.mk rep = root) (real : rep.root.im = 0)
    (sign : PolyQuot p root → Int)
    (meaning : ∀ a, sign a = (SignType.sign (Field.value rep a) : Int))
    (context : Ctx) (head : DensePoly (PolyQuot p root)) (nonzero : head ≠ 0)
    (squarefree : Squarefree (HexPolyTheory.Interpret.interpret
      (Field.value rep) (Field.value_eq_zero rep hrep real) head))
    (depth : Nat) :
    ∃ D, ∀ d ≥ D, ∃ cert intervals,
      isolateWithin rep hrep sign context head depth d = .ok cert ∧
      IsolationReplay.build sign FieldDecision.point context head intervals = some cert := by
  cases direct : (FieldIsolate.propose? sign FieldDecision.point head depth).bind
      (fun intervals => IsolationReplay.build sign FieldDecision.point context head intervals) with
  | some cert =>
    obtain ⟨intervals, _, built⟩ := Option.bind_eq_some_iff.mp direct
    exact ⟨0, fun d _ => ⟨cert, intervals, by simp only [isolateWithin, direct], built⟩⟩
  | none =>
    obtain ⟨K, progress⟩ := proposeRoots_progress rep hrep head nonzero
      (fun k => 2 ^ k) doubling_cofinal
    obtain ⟨first, firstProduced, _⟩ := progress K le_rfl
    obtain ⟨roots, found⟩ : ∃ roots, roots? rep hrep head = some roots := by
      cases hroots : roots? rep hrep head with
      | none => simp [proposeRoots, hroots] at firstProduced
      | some roots => exact ⟨roots, rfl⟩
    have unfoldRoots : ∀ precision, proposeRoots rep hrep head precision =
        (roots.mapM fun r => rootInterval r.root precision).map IsolationCert.mk := by
      intro precision
      simp only [proposeRoots, found, Option.bind_eq_bind, Option.bind_some]
      cases roots.mapM (fun r => rootInterval r.root precision) <;> rfl
    have separated : ∀ k ≥ K, ∀ intervals,
        roots.mapM (fun r => rootInterval r.root (2 ^ k)) = some intervals →
          (IsolationCert.mk intervals).checkGaps = true := by
      intro k hk intervals mapped
      obtain ⟨cert, produced, gaps⟩ := progress k hk
      rw [unfoldRoots, mapped] at produced
      cases Option.some.inj produced
      exact gaps
    refine ⟨K + 1, fun d hd => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, d = f + 1 := ⟨d - 1, by omega⟩
    obtain ⟨k, intervals, mapped, gaps, refined⟩ :=
      refine_ok roots K separated f 0 (by omega)
    have produced : proposeRoots rep hrep head (2 ^ k) = some ⟨intervals⟩ := by
      rw [unfoldRoots, mapped]; rfl
    obtain ⟨cert, built⟩ := proposeRoots_accepted rep hrep real sign meaning context head
      nonzero squarefree (2 ^ k) ⟨intervals⟩ produced gaps
    refine ⟨cert, ⟨intervals⟩, ?_, built⟩
    simp only [isolateWithin, direct, Nat.add_one_ne_zero, ↓reduceIte, found]
    simp only [pow_zero] at refined
    rw [refined]
    simp [built]

/-- For every input, every large enough doubling budget lets the bounded
producer succeed, for either radical normalization. The produced envelope
passes `FieldCells.check`, and every requested extra key has a recorded sign. -/
theorem produceWithin_eventually (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    [ZPoly.CheckedIrreducible p] (real : s.meetsRealAxis = true)
    {Ctx : Type u} [DecidableEq Ctx]
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (context : Ctx) (depth : Nat)
    (extraSignKeys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (monicCore : Bool) :
    ∃ D, ∀ d ≥ D, ∃ data, produceWithin p s hw hp real values formula context depth d
        extraSignKeys monicCore = .ok data ∧
      FieldCells.check data.signs context (RepresentationSpecialize.polynomial values)
        formula data.radical data.isolation data.rootSigns = true ∧
      ∀ key ∈ extraSignKeys, (data.signs.lookup? key).isSome = true := by
  let rep := Field.literalRep p s hw hp
  have hrep := Field.literalRep_mk p s hw hp
  have hr : rep.root.im = 0 := Field.literalRep_real p s hw hp real
  let prepared := Field.prepareSign p s hw hp real
  let sign := fun a : PolyQuot p (SimpleRoot.ofSquare p s hw hp) =>
    Sturm.queryPrepared prepared.val a.coeffs
  have meaning : ∀ a, sign a = (SignType.sign (Field.value rep a) : Int) :=
    Field.prepareSign_spec p s hw hp real
  let query := RepresentationSpecialize.polynomial values
  let product := RepresentationCarrier.product (formula.polys.map query)
  have productNe := RepresentationCarrier.product_ne_zero (Field.value rep)
    (Field.value_eq_zero rep hrep hr) (Field.value_one rep hrep hr)
    (Field.value_add rep hrep hr) (Field.value_mul rep hrep hr)
    (formula.polys.map query)
  obtain ⟨radical, proposal, checked, squarefree⟩ : ∃ radical,
      (if monicCore then RadicalCert.buildMonic context product
        else RadicalCert.build context product) = some radical ∧
      radical.check context product = true ∧
      Squarefree (HexPolyTheory.Interpret.interpret
        (Field.value rep) (Field.value_eq_zero rep hrep hr) radical.core) := by
    cases monicCore with
    | true =>
      obtain ⟨radical, built⟩ := RadicalCert.buildMonic_success_real
        (Field.value rep) (Field.value_eq_zero rep hrep hr)
        (Field.value_one rep hrep hr) (Field.value_add rep hrep hr)
        (Field.value_sub rep hrep hr) (Field.value_mul rep hrep hr)
        (Field.value_div rep hrep hr) (Field.value_inv rep hrep hr)
        (Field.value_natCast rep hrep hr) context product productNe
      exact ⟨radical, by simpa using built,
        RadicalCert.buildMonic_checked context product radical built,
        RadicalCert.buildMonic_squarefree (Field.value rep)
          (Field.value_eq_zero rep hrep hr) (Field.value_sub rep hrep hr)
          (Field.value_mul rep hrep hr) (Field.value_div rep hrep hr)
          (Field.value_inv rep hrep hr) (Field.value_natCast rep hrep hr)
          context product radical built⟩
    | false =>
      obtain ⟨radical, built⟩ := RadicalCert.build_success_real (Field.value rep)
        (Field.value_eq_zero rep hrep hr) (Field.value_one rep hrep hr)
        (Field.value_add rep hrep hr) (Field.value_sub rep hrep hr)
        (Field.value_mul rep hrep hr) (Field.value_div rep hrep hr)
        (Field.value_natCast rep hrep hr) context product productNe
      exact ⟨radical, by simpa using built,
        RadicalCert.build_checked context product radical built,
        RadicalCert.build_squarefree (Field.value rep)
          (Field.value_eq_zero rep hrep hr) (Field.value_sub rep hrep hr)
          (Field.value_mul rep hrep hr) (Field.value_div rep hrep hr)
          (Field.value_natCast rep hrep hr) context product radical built⟩
  have coreNe := RadicalCert.core_ne_zero context product radical checked
  obtain ⟨D, eventually⟩ := isolateWithin_eventually rep hrep hr sign meaning context
    radical.core coreNe squarefree depth
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨isolation, intervals, isolated, built⟩ := eventually d hd
  obtain ⟨rootSigns, rowsBuilt⟩ := FieldRootSigns.Table.build_success (Field.value rep)
    (Field.value_eq_zero rep hrep hr) (Field.value_one rep hrep hr)
    (Field.value_add rep hrep hr) (Field.value_sub rep hrep hr)
    (Field.value_mul rep hrep hr) (Field.value_neg rep hrep hr)
    (Field.value_inv rep hrep hr) (Field.value_natCast rep hrep hr)
    sign meaning FieldDecision.point context radical.core intervals isolation built
    query formula
  let keys := FieldCells.keys query formula radical.core isolation rootSigns ++ extraSignKeys
  obtain ⟨signs, signed⟩ := buildTable_success p s hw hp real keys
  refine ⟨⟨radical, isolation, rootSigns, signs⟩, ?_, ?_, ?_⟩
  · simp only [produceWithin]
    simp only [product, query] at proposal
    rw [proposal]
    simp only [rep, sign, prepared] at isolated rowsBuilt
    simp only [bind, Except.bind]
    rw [isolated]
    simp only []
    rw [rowsBuilt]
    simp only [keys, query] at signed
    simp only []
    rw [signed]
    rfl
  · have header := buildTable_checked p s hw hp keys signs signed
    apply FieldCells.complete signs header sign meaning context query formula
      radical checked intervals isolation built rootSigns rowsBuilt
    apply List.all_eq_true.mpr
    intro key member
    exact buildTable_lookup p s hw hp keys signs signed key (List.mem_append_left _ member)
  · intro key member
    exact buildTable_lookup p s hw hp keys signs signed key (List.mem_append_right _ member)

/-- Every large enough budget produces cells whose strict fold returns the
verdict of the fixed-field sentence, true or false. -/
theorem produceWithin_decides {p : ZPoly} {s : DyadicSquare}
    {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec}
    [ZPoly.CheckedIrreducible p] {Ctx : Type u} [DecidableEq Ctx]
    (input : Replay.Input p s hw hp Ctx n) (real : s.meetsRealAxis = true) (depth : Nat)
    (extraSignKeys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp))) (monicCore : Bool) :
    ∃ D, ∀ d ≥ D, ∃ data value, produceWithin p s hw hp real input.values input.formula
        input.context depth d extraSignKeys monicCore = .ok data ∧
      FieldCells.check data.signs input.context (RepresentationSpecialize.polynomial input.values)
        input.formula data.radical data.isolation data.rootSigns = true ∧
      input.cellValue data = some value ∧ (value = true ↔ input.toProp) := by
  obtain ⟨D, eventually⟩ := produceWithin_eventually p s hw hp real input.values input.formula
    input.context depth extraSignKeys monicCore
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨data, produced, checked, _⟩ := eventually d hd
  obtain ⟨value, folded, meaning⟩ := input.cellValue_spec data checked
  exact ⟨data, value, produced, checked, folded, meaning⟩

end Hex.RCF.RealCoefficients.FieldBuild

namespace Hex.RCF.RealCoefficients.Replay

variable {p : ZPoly} {s : DyadicSquare}
variable {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec}
variable [ZPoly.CheckedIrreducible p] {Ctx : Type u} [DecidableEq Ctx]

/-- With the original divisors among the requested keys and none of them zero,
every large enough budget produces a certificate that `checkCells` accepts
with the correct verdict. -/
theorem produceWithin_checked
    (input : Input p s hw hp Ctx n) (real : s.meetsRealAxis = true) (depth : Nat)
    (monicCore : Bool) (domains : ∀ divisor ∈ input.divisors, divisor ≠ 0) :
    ∃ D, ∀ d ≥ D, ∃ data value, FieldBuild.produceWithin p s hw hp real input.values
        input.formula input.context depth d input.divisors monicCore = .ok data ∧
      checkCells input ⟨input, data⟩ = .ok value ∧ (value = true ↔ input.toProp) := by
  obtain ⟨D, eventually⟩ := FieldBuild.produceWithin_eventually p s hw hp real input.values
    input.formula input.context depth input.divisors monicCore
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨data, produced, checked, recorded⟩ := eventually d hd
  have header := FieldCells.signs_checked data.signs input.context
    (RepresentationSpecialize.polynomial input.values) input.formula
    data.radical data.isolation data.rootSigns checked
  have guards : input.divisors.all (fun divisor =>
      (data.signs.lookup? divisor).any (fun value => Decidable.decide (value ≠ 0))) = true := by
    apply List.all_eq_true.mpr
    intro divisor member
    exact FieldTransport.lookup_complete data.signs header divisor
      (recorded divisor member) (domains divisor member)
  obtain ⟨value, folded, meaning⟩ := input.cellValue_spec data checked
  refine ⟨data, value, produced, ?_, meaning⟩
  simp only [checkCells, Input.matches_self, guards, checked, Bool.not_true,
    Bool.false_eq_true, ite_false, folded]

end Hex.RCF.RealCoefficients.Replay
