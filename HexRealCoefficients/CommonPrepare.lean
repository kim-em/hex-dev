/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.FieldProgram
public import HexRealCoefficients.FieldBudgetProgress
public import HexRealCoefficients.SourceMargins
public import HexRealCoefficients.CommonSource
public import HexRealCoefficients.Selected
public import HexRootsTheory.Transport
public import HexRootsTheory.Conjugate

public section

/-! Source preparation on the common-field route, as `CommonTactic` runs it.
Each source leaf is an authenticated anchor, a rational polynomial giving the
leaf as a value in the anchor's field, and the source polynomial and square
that select the anchor. `prepare` deduplicates the anchors, takes their common
field (using the anchor itself when there is only one), writes each anchor in
it, evaluates each leaf, and checks the source presentation. `FieldProgram.run`
then evaluates the closed arithmetic and `Prepared.input` checks the original
divisors and assembles the fixed-field sentence.

`complete` proves that this succeeds whenever every leaf's source data selects
its anchor (`Leaf.Selects`), no division or original divisor has value zero,
and the evaluation limits cover `FieldProgram.need`, and that the bounded
producer then succeeds for every large enough doubling budget, with evidence
`FieldCells.check` accepts and the verdict of the source sentence. The degree
cap `rcf.algebraic.commonDegree` is enforced earlier, when `CommonTactic`
authenticates the leaves. Completeness stops at native acceptance: kernel
replay of the quoted evidence is not covered. -/

namespace Hex.RCF.RealCoefficients.CommonPrepare

open Hex

/-- One authenticated source leaf. Its value is `field` evaluated at `anchor`;
`sourcePolynomial` and `sourceSquare` are the source data that select `anchor`. -/
structure Leaf where
  /-- The real algebraic number at which `field` is evaluated. -/
  anchor : RealAlgebraicNumber
  /-- The rational polynomial whose value at `anchor` is the leaf's value. -/
  field : DensePoly Rat
  /-- A source polynomial that vanishes at `anchor`. -/
  sourcePolynomial : DensePoly Rat
  /-- A source square whose disc contains `anchor` in its interior. -/
  sourceSquare : DyadicSquare

/-- The source data select the anchor: the source polynomial vanishes at it and
it lies strictly inside the disc of the source square. -/
@[expose] def Leaf.Selects (leaf : Leaf) : Prop :=
  (LiteralSign.realPoly leaf.sourcePolynomial).IsRoot leaf.anchor.toReal ∧
    0 < 2 * (leaf.sourceSquare.halfWidth.toRat : ℝ) ^ 2 -
      (leaf.sourceSquare.im.toRat : ℝ) ^ 2 -
      (leaf.anchor.toReal - (leaf.sourceSquare.re.toRat : ℝ)) ^ 2

/-- The real value of a leaf. -/
@[expose] noncomputable def Leaf.real (leaf : Leaf) : ℝ :=
  (LiteralSign.realPoly leaf.field).eval leaf.anchor.toReal

/-- Each distinct anchor once, in order of first occurrence. -/
@[expose] def dedup (anchors : Array RealAlgebraicNumber) : Array RealAlgebraicNumber :=
  anchors.foldl (fun seen anchor => if seen.contains anchor then seen else seen.push anchor) #[]

/-- The common field of the distinct anchors. A single anchor is its own
generator, so no primitive-element search runs. -/
@[expose] def presentation (distinct : Array RealAlgebraicNumber) : QAdjoin.Presentation :=
  if h : distinct.size = 1 then
    let generator := (distinct[0]'(by omega)).toAlgebraic
    ⟨generator, #[generator.toQAdjoin]⟩
  else QAdjoin.common (distinct.map RealAlgebraicNumber.toAlgebraic)

/-- The common generator is real. -/
theorem presentation_real (distinct : Array RealAlgebraicNumber) :
    (presentation distinct).generator.isReal = true := by
  unfold presentation
  split
  · exact (distinct[0]'(by omega)).property
  · exact Field.common_real distinct

/-- Reality of an algebraic number is the real-axis test on its square. -/
theorem meetsRealAxis_of_isReal (a : AlgebraicNumber) (h : a.isReal = true) :
    a.rep.1.square.meetsRealAxis = true :=
  (HexRootsTheory.RefinedIsolation.meetsRealAxis_iff a.rep).mpr
    ((AlgebraicNumber.isReal_iff a).mp h)

/-- Every stored isolation square carries `atomWitness`. -/
theorem atomWitness_rep (a : AlgebraicNumber) : atomWitness a.p a.rep.1.square :=
  a.rep.1.witness.atomWitness

/-- The common field of the leaves, at its generator's stored square. -/
structure Common where
  /-- The defining polynomial of the common generator. -/
  p : ZPoly
  /-- The isolating square of the common generator. -/
  s : DyadicSquare
  /-- The square `s` carries an `atomWitness` for `p`. -/
  hw : atomWitness p s
  /-- The precision of `s` is at least the Mahler precision of `p`. -/
  hp : (mahlerPrec p : Int) ≤ s.prec
  /-- The polynomial `p` is irreducible, with a checked certificate. -/
  checked : ZPoly.CheckedIrreducible p
  /-- The square `s` meets the real axis, so the generator is real. -/
  real : s.meetsRealAxis = true
  /-- Each leaf's anchor written in the common field, in leaf order. -/
  coordinates : Array (PolyQuot p (SimpleRoot.ofSquare p s hw hp))

/-- Write every anchor in the common field of the distinct anchors. The
witness, precision and reality facts are theorems about the generator, so
this step cannot fail. Every anchor occurs in the deduplicated list, so its
entry lookup always succeeds and the `none` branch is unreachable
(`value_coordinate`). -/
@[expose, reducible] def common (leaves : Array Leaf) : Common :=
  let anchors := leaves.map Leaf.anchor
  let distinct := dedup anchors
  let field := presentation distinct
  let g := field.generator
  { p := g.p, s := g.rep.1.square, hw := atomWitness_rep g, hp := g.rep.2,
    checked := g.checked,
    real := meetsRealAxis_of_isReal g (presentation_real distinct),
    coordinates := anchors.map fun anchor =>
      PolyQuot.ofSquare g.p g.rep.1.square
        (match field.entries[distinct.toList.idxOf anchor]? with
          | some entry => entry.coeffs
          | none => 0)
        (atomWitness_rep g) g.rep.2 }

attribute [instance] Common.checked

namespace Common

variable (c : Common)

/-- The field element type. -/
abbrev E := PolyQuot c.p (SimpleRoot.ofSquare c.p c.s c.hw c.hp)

/-- Each leaf's value in the common field. -/
@[expose] def values (leaves : Array Leaf) : Array c.E :=
  Array.ofFn fun i : Fin leaves.size =>
    CommonPresentation.evalAt leaves[i].field (FieldProgram.get c.coordinates i)

/-- The source presentation keys: every leaf's disc margin. -/
@[expose] def keys (leaves : Array Leaf) : List c.E :=
  (List.finRange leaves.size).map fun i : Fin leaves.size =>
    CommonPresentation.discSlack leaves[i].sourceSquare (FieldProgram.get c.coordinates i)

/-- The source presentation sign table. The exact-field builder always succeeds
on a real field. -/
@[expose] def table (leaves : Array Leaf) : LiteralSign.Table c.E :=
  (FieldBuild.buildTable c.p c.s c.hw c.hp (c.keys leaves)).get (by
    obtain ⟨table, built⟩ := FieldBuild.buildTable_success c.p c.s c.hw c.hp c.real
      (c.keys leaves)
    rw [built]; rfl)

/-- Check every leaf's source equation and strict disc margin against a table. -/
@[expose] def checks (leaves : Array Leaf) (table : LiteralSign.Table c.E) : Bool :=
  CommonPresentation.checkPresentation c.hw c.hp table
    (fun i : Fin leaves.size => leaves[i].sourcePolynomial)
    (fun i : Fin leaves.size => leaves[i].sourceSquare)
    (fun i : Fin leaves.size => FieldProgram.get c.coordinates i)

/-- A one-entry exact-field sign table for `v` and the sign it records. The
builder always succeeds on a real field and records every requested key. -/
@[expose] def signEntry (v : c.E) : LiteralSign.Table c.E × Int :=
  let built := FieldBuild.buildTable c.p c.s c.hw c.hp [v]
  have available : built.isSome = true := by
    obtain ⟨table, found⟩ := FieldBuild.buildTable_success c.p c.s c.hw c.hp c.real [v]
    simp only [built, found, Option.isSome_some]
  let table := built.get available
  (table, (table.lookup? v).get (FieldBuild.buildTable_lookup c.p c.s c.hw c.hp [v] table
    (Option.eq_some_of_isSome available) v (List.mem_singleton_self v)))

end Common

/-- How preparation declined. -/
inductive Error where
  | presentation
  | program (error : FieldProgram.Error)
  | divisor (index : Nat)
  deriving Repr, DecidableEq

/-- The common field with its accepted source presentation table. -/
structure Prepared extends Common where
  /-- The sign table that accepted the source presentation. -/
  table : LiteralSign.Table (PolyQuot p (SimpleRoot.ofSquare p s hw hp))

/-- Prepare the common field and authenticate the source presentation. -/
@[expose] def prepare (leaves : Array Leaf) : Except Error Prepared :=
  let c := common leaves
  let table := c.table leaves
  if c.checks leaves table then .ok {c with table} else .error .presentation

/-- Check every original divisor and assemble the fixed-field sentence over the
program values, with coefficients at the given nodes. -/
@[expose] def Common.input (c : Common) (values : Array c.E) (coefficients : Array Nat)
    (divisors : List Nat) (formula : RealFormula.QF (coefficients.size + 1))
    (quantifier : RealFormula.Quantifier) :
    Except Error (Replay.Input c.p c.s c.hw c.hp Unit coefficients.size) :=
  match divisors.find? (fun d => Decidable.decide (FieldProgram.get values d = 0)) with
  | some d => .error (.divisor d)
  | none => .ok
    { values := fun i => FieldProgram.get values coefficients[i]
      formula, quantifier
      divisors := divisors.map (FieldProgram.get values)
      context := () }

/-- The real leaf values. -/
@[expose] noncomputable def leafReals (leaves : Array Leaf) : Array ℝ := leaves.map (·.real)

/-- The source sentence at the real program values. -/
@[expose] noncomputable def sentence (leaves : Array Leaf) (nodes : List FieldProgram.Node)
    (coefficients : Array Nat) (formula : RealFormula.QF (coefficients.size + 1))
    (quantifier : RealFormula.Quantifier) : Prop :=
  let reals := FieldProgram.reals (leafReals leaves) nodes
  let valuation := fun x => RealFormula.append
    (fun i : Fin coefficients.size => FieldProgram.getReal reals coefficients[i]) x
  match quantifier with
  | .forallReal => ∀ x, formula.toProp (valuation x)
  | .existsReal => ∃ x, formula.toProp (valuation x)

/-! # Coordinates denote the anchors -/

private theorem mem_dedup (anchors : Array RealAlgebraicNumber) :
    ∀ a ∈ anchors, a ∈ dedup anchors := by
  unfold dedup
  rw [← Array.foldl_toList]
  intro a member
  have member := Array.mem_toList_iff.mpr member
  suffices ∀ (l : List RealAlgebraicNumber) (seen : Array RealAlgebraicNumber),
      (a ∈ l ∨ a ∈ seen) → a ∈ l.foldl (fun seen anchor =>
        if seen.contains anchor then seen else seen.push anchor) seen from
    this _ #[] (Or.inl member)
  intro l
  induction l with
  | nil => intro seen h; simpa using h
  | cons b rest ih =>
    intro seen h
    apply ih
    by_cases hb : seen.contains b = true
    · simp only [hb, ↓reduceIte]
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (Array.mem_of_contains_eq_true hb)
        · exact Or.inl h
      · exact Or.inr h
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Array.mem_push]
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-- Every entry of the common presentation denotes its distinct anchor. -/
theorem entry_value (distinct : Array RealAlgebraicNumber) (k : Nat) (hk : k < distinct.size) :
    ∃ h : k < (presentation distinct).entries.size,
      Field.value (presentation distinct).generator.rep ((presentation distinct).entries[k]) =
        distinct[k].toReal := by
  by_cases one : distinct.size = 1
  · have zero : k = 0 := by omega
    subst zero
    have eq : presentation distinct = ⟨(distinct[0]'(by omega)).toAlgebraic,
        #[(distinct[0]'(by omega)).toAlgebraic.toQAdjoin]⟩ := by
      unfold presentation; simp only [one, ↓reduceDIte]
    rw [eq]
    exact ⟨by simp, Field.generator_value _⟩
  · have eq : presentation distinct =
        QAdjoin.common (distinct.map RealAlgebraicNumber.toAlgebraic) := by
      unfold presentation; simp only [one, ↓reduceDIte]
    rw [eq]
    exact ⟨by simpa using hk, Field.common_eval distinct k hk⟩

/-- Each coordinate denotes its leaf's anchor at the common generator. -/
theorem value_coordinate (leaves : Array Leaf) (j : Nat) (hj : j < leaves.size) :
    Field.value (Field.literalRep _ _ (common leaves).hw (common leaves).hp)
      (FieldProgram.get (common leaves).coordinates j) = leaves[j].anchor.toReal := by
  have mem : leaves[j].anchor ∈ (dedup (leaves.map Leaf.anchor)).toList :=
    Array.mem_toList_iff.mpr
      (mem_dedup _ _ (Array.mem_map.mpr ⟨leaves[j], Array.getElem_mem hj, rfl⟩))
  have hidx : (dedup (leaves.map Leaf.anchor)).toList.idxOf leaves[j].anchor <
      (dedup (leaves.map Leaf.anchor)).size := by
    simpa using List.idxOf_lt_length_of_mem mem
  have same : (dedup (leaves.map Leaf.anchor))[(dedup (leaves.map Leaf.anchor)).toList.idxOf
      leaves[j].anchor] = leaves[j].anchor := by
    rw [← Array.getElem_toList]
    exact List.getElem_idxOf _
  obtain ⟨hentry, hvalue⟩ := entry_value _ _ hidx
  have coordinate : FieldProgram.get (common leaves).coordinates j =
      PolyQuot.ofSquare (common leaves).p (common leaves).s
        ((presentation (dedup (leaves.map Leaf.anchor))).entries[
          (dedup (leaves.map Leaf.anchor)).toList.idxOf leaves[j].anchor]'hentry).coeffs
        (common leaves).hw (common leaves).hp := by
    simp only [FieldProgram.get, common, Array.getElem?_map, Array.getElem?_eq_getElem hj,
      Array.getElem?_eq_getElem hentry, Option.map_some, Option.getD_some]
  rw [coordinate, Selected.value_ofSquare _ _ _ _ (common leaves).real]
  have hroot : (Field.literalRep (common leaves).p (common leaves).s (common leaves).hw
      (common leaves).hp).root =
        (presentation (dedup (leaves.map Leaf.anchor))).generator.rep.root :=
    congrArg HexRootsTheory.SimpleRoot.rootOf (HexRootsTheory.SimpleRoot.ofSquare_mk _ _ _)
  rw [hroot, ← Field.value_realPoly]
  rw [same] at hvalue
  exact hvalue

/-- Each leaf value denotes the leaf's real value. -/
theorem value_leaf (leaves : Array Leaf) (i : Nat) :
    Field.value (Field.literalRep _ _ (common leaves).hw (common leaves).hp)
      (FieldProgram.get ((common leaves).values leaves) i) =
        FieldProgram.getReal (leafReals leaves) i := by
  by_cases hi : i < leaves.size
  · have hv : FieldProgram.get ((common leaves).values leaves) i = CommonPresentation.evalAt
        leaves[i].field (FieldProgram.get (common leaves).coordinates i) := by
      simp [FieldProgram.get, Common.values, hi]
    have hreal : FieldProgram.getReal (leafReals leaves) i = leaves[i].real := by
      simp [FieldProgram.getReal, leafReals, hi]
    rw [hv, hreal, CommonPresentation.evalAt_realPoly _ _ (common leaves).real,
      value_coordinate leaves i hi]
    rfl
  · have hv : FieldProgram.get ((common leaves).values leaves) i = 0 := by
      simp [FieldProgram.get, Common.values, hi]
    have hreal : FieldProgram.getReal (leafReals leaves) i = 0 := by
      simp [FieldProgram.getReal, leafReals, hi]
    rw [hv, hreal]
    exact Field.value_zero _ (Field.literalRep_mk _ _ _ _)
      (Field.literalRep_real _ _ _ _ (common leaves).real)

/-! # The source presentation is accepted -/

/-- A real algebraic number is a real root of its integer polynomial. -/
theorem anchor_root (a : RealAlgebraicNumber) :
    (LiteralSign.realPoly (ZPoly.toRatPoly a.toAlgebraic.p)).IsRoot a.toReal := by
  have hpoly : (LiteralSign.realPoly (ZPoly.toRatPoly a.toAlgebraic.p)).map
      Complex.ofRealHom = HexRootsTheory.toPolyℂ a.toAlgebraic.p := by
    ext i
    simp [LiteralSign.realPoly, HexRootsTheory.toPolyℂ]
  apply Complex.ofReal_injective
  change Complex.ofRealHom ((LiteralSign.realPoly
    (ZPoly.toRatPoly a.toAlgebraic.p)).eval a.toReal) = Complex.ofRealHom 0
  rw [← Polynomial.eval_map_apply, hpoly, map_zero]
  change (HexRootsTheory.toPolyℂ a.toAlgebraic.p).eval (a.toReal : ℂ) = 0
  rw [RealAlgebraicNumber.ofReal_toReal a]
  exact HexRootsTheory.RefinedIsolation.isRoot a.toAlgebraic.rep

/-- A leaf whose source data are its anchor's own polynomial and stored square
selects the anchor. -/
theorem selects_self (leaf : Leaf)
    (polynomial : leaf.sourcePolynomial = ZPoly.toRatPoly leaf.anchor.toAlgebraic.p)
    (square : leaf.sourceSquare = leaf.anchor.toAlgebraic.rep.1.square) : leaf.Selects := by
  refine ⟨polynomial ▸ anchor_root leaf.anchor, ?_⟩
  rw [square]
  exact CommonPresentation.source_slack_pos leaf.anchor

/-- When every leaf selects its anchor, the source presentation check accepts. -/
theorem checks_complete (leaves : Array Leaf) (selects : ∀ leaf ∈ leaves, leaf.Selects) :
    (common leaves).checks leaves ((common leaves).table leaves) = true := by
  have built : FieldBuild.buildTable (common leaves).p (common leaves).s (common leaves).hw
      (common leaves).hp ((common leaves).keys leaves) = some ((common leaves).table leaves) :=
    (Option.some_get _).symm
  refine CommonPresentation.checkPresentation_complete (common leaves).real
    (fun i : Fin leaves.size => leaves[i].sourcePolynomial)
    (fun i : Fin leaves.size => leaves[i].sourceSquare)
    (fun i : Fin leaves.size => FieldProgram.get (common leaves).coordinates i) _ _ built
    ?_ ?_ ?_
  · intro i
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  · intro i
    rw [value_coordinate leaves i i.isLt]
    exact (selects _ (Array.getElem_mem i.isLt)).1
  · intro i
    rw [CommonPresentation.discSlack_value _ _ (common leaves).real,
      value_coordinate leaves i i.isLt]
    exact (selects _ (Array.getElem_mem i.isLt)).2

/-! # Completeness -/

/-- Every division of the program divides by a nonzero real value. -/
@[expose] def RealNonzero (leafReals : Array ℝ) (nodes : List FieldProgram.Node) : Prop :=
  ∀ k (h : k < nodes.length) a b, nodes[k] = .div a b →
    FieldProgram.getReal (FieldProgram.reals leafReals (nodes.take k)) b ≠ 0

/-- Preparation succeeds, and the bounded producer then succeeds for every
large enough doubling budget, with evidence `FieldCells.check` accepts and the
verdict of the source sentence, whenever every leaf selects its anchor, the
limits cover the program's need, and no division or original divisor has value
zero. -/
theorem complete (leaves : Array Leaf) (selects : ∀ leaf ∈ leaves, leaf.Selects)
    (nodes : List FieldProgram.Node) (limits : FieldProgram.Limits)
    (covered : limits.covers (FieldProgram.need ((common leaves).values leaves) nodes))
    (nonzero : RealNonzero (leafReals leaves) nodes)
    (coefficients : Array Nat) (divisors : List Nat)
    (domains : ∀ d ∈ divisors,
      FieldProgram.getReal (FieldProgram.reals (leafReals leaves) nodes) d ≠ 0)
    (formula : RealFormula.QF (coefficients.size + 1)) (quantifier : RealFormula.Quantifier)
    (depth : Nat) (monicCore : Bool) :
    ∃ (c : Prepared) (values : Array c.E)
      (input : Replay.Input c.p c.s c.hw c.hp Unit coefficients.size), prepare leaves = .ok c ∧
      FieldProgram.run limits (c.values leaves) nodes = .ok values ∧
      c.input values coefficients divisors formula quantifier = .ok input ∧
      (input.toProp ↔ sentence leaves nodes coefficients formula quantifier) ∧
      ∃ D, ∀ d ≥ D, ∃ data value,
        FieldBuild.produceWithin c.p c.s c.hw c.hp c.real
          input.values input.formula () depth d [] monicCore = .ok data ∧
        FieldCells.check data.signs () (RepresentationSpecialize.polynomial input.values)
          input.formula data.radical data.isolation data.rootSigns = true ∧
        input.cellValue data = some value ∧
        (value = true ↔ sentence leaves nodes coefficients formula quantifier) := by
  let c := common leaves
  let rep := Field.literalRep c.p c.s c.hw c.hp
  have hrep := Field.literalRep_mk c.p c.s c.hw c.hp
  have hr := Field.literalRep_real c.p c.s c.hw c.hp c.real
  have prepared : prepare leaves = .ok {c with table := c.table leaves} := by
    simp only [prepare, checks_complete leaves selects, ↓reduceIte, c]
  have meaning := FieldProgram.value_plain rep hrep hr (c.values leaves) (leafReals leaves)
    (value_leaf leaves) nodes
  have programNonzero : FieldProgram.Nonzero (c.values leaves) nodes := by
    intro k hk
    cases hnode : nodes[k] with
    | div a b =>
      simp only [FieldProgram.Node.nonzero]
      intro zero
      apply nonzero k hk a b hnode
      rw [← (FieldProgram.value_plain rep hrep hr (c.values leaves) (leafReals leaves)
        (value_leaf leaves) (nodes.take k)).2 b, zero]
      exact Field.value_zero rep hrep hr
    | _ => trivial
  have ran := FieldProgram.run_eq limits (c.values leaves) nodes covered programNonzero
  let values := FieldProgram.plain (c.values leaves) nodes
  have noZero : divisors.find? (fun d => Decidable.decide (FieldProgram.get values d = 0)) =
      none := by
    apply List.find?_eq_none.mpr
    intro d member
    simp only [decide_eq_true_eq]
    intro zero
    apply domains d member
    rw [← meaning.2 d, zero]
    exact Field.value_zero rep hrep hr
  let input : Replay.Input c.p c.s c.hw c.hp Unit coefficients.size :=
    { values := fun i => FieldProgram.get values coefficients[i]
      formula, quantifier
      divisors := divisors.map (FieldProgram.get values)
      context := () }
  have assembled : c.input values coefficients divisors formula quantifier = .ok input := by
    simp only [Common.input, noZero]
    rfl
  have equivalent : input.toProp ↔ sentence leaves nodes coefficients formula quantifier := by
    have hval : (fun i : Fin coefficients.size =>
        Field.value (Field.literalRep c.p c.s c.hw c.hp) (input.values i)) =
        fun i => FieldProgram.getReal (FieldProgram.reals (leafReals leaves) nodes)
          coefficients[i] := funext fun i => meaning.2 _
    unfold Replay.Input.toProp sentence
    simp only [hval]
    exact Iff.rfl
  refine ⟨{c with table := c.table leaves}, values, input, prepared, ran, assembled,
    equivalent, ?_⟩
  obtain ⟨D, eventually⟩ := FieldBuild.produceWithin_decides input c.real depth [] monicCore
  exact ⟨D, fun d hd => by
    obtain ⟨data, value, produced, checked, folded, verdict⟩ := eventually d hd
    exact ⟨data, value, produced, checked, folded, verdict.trans equivalent⟩⟩

end Hex.RCF.RealCoefficients.CommonPrepare
