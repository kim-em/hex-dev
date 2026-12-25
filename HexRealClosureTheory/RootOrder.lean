/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.RootOrder
public import HexRealClosureTheory.RootIntervals
public import HexRealClosureTheory.RootMerge
public import HexRealClosureTheory.IsolationRoots
public import HexSignDetTheory.SelectedProducer
public import HexSignDetTheory.ComparisonProducer

public section

/-!
# Correctness of the isolated-root comparison and sort

Interprets `Isolation.Root` in a real closed field `K` through a coefficient map `φ` with the
field and sign laws (`Root.value`). `Root.compare_correct` shows `Root.compare` always succeeds
and returns the order of the root values, covering every branch: points
(`Root.compare_points`), a point against a selected root through `pointQuery`
(`Root.compare_selected`, `Root.compare_point`), monic linear heads (`Root.compare_linear`), the
Thom-encoding comparison `fullOrder`, and disjoint isolating intervals (via
`Root.intervalOrder_sound`). `Root.compare_eq` shows an `.eq` result means equal values, even for
different defining polynomials.

For sorting, `Root.sort_values` and `Completion.sort_values` show a successful sort keeps exactly
the roots of the input; `Root.insertBy_success`, `Root.sortBy_success` and `Root.sort_success`
show sorting distinct roots succeeds, and `Root.insertBy_sorted`, `Root.sortBy_sorted` and
`Root.sort_sorted` show its output is strictly increasing.
-/

namespace Hex.RealClosure.Isolation
open HexPolyTheory.Interpret HexRealRootsTheory

variable {E : Type u} {K : Type v} {Ctx : Type w} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Sub E] [Mul E] [NatCast E] [Neg E] [Inv E]
variable [DecidableEq Ctx] [Div E]
variable [Field K] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
variable (φ : E → K) (hz : ∀ a, φ a = 0 ↔ a = 0)
variable (h1 : φ 1 = 1) (ha : ∀ a b, φ (a + b) = φ a + φ b)
variable (hs : ∀ a b, φ (a - b) = φ a - φ b)
variable (hm : ∀ a b, φ (a * b) = φ a * φ b)
variable (hnat : ∀ n : Nat, φ (n : E) = (n : K))
variable {sign : E → Int} (hsign : ∀ a, sign a = (SignType.sign (φ a) : Int))

omit [Add E] [Mul E] [NatCast E] [Neg E] [Inv E] [Div E] [LinearOrder K] [IsStrictOrderedRing K]
  [IsRealClosed K] in
include hz h1 hs in
/-- The actual mixed-comparison query evaluates to root minus point. -/
theorem pointQuery_eval (point : E) (x : K) :
    (interpret φ hz (pointQuery point)).eval x = x - φ point := by
  have mono : interpret φ hz (DensePoly.monomial 1 (1 : E)) = Polynomial.X := by
    ext i
    by_cases h : i = 1
    · simp [coeff_interpret, DensePoly.coeff_monomial, Polynomial.coeff_X, h, h1]
    · simp [coeff_interpret, DensePoly.coeff_monomial, Polynomial.coeff_X, h,
        (hz (Zero.zero : E)).mpr rfl]

  rw [pointQuery, interpret_sub φ hz hs, mono, interpret_C]
  simp

omit [DecidableEq K] [IsRealClosed K] in
/-- A semantic pointQuery sign has the ordinary field comparison. -/
theorem signOrder_sub (x y : K) :
    signOrder (SignType.sign (x - y) : Int) = .ok (Ord.compare x y) := by
  rcases lt_trichotomy x y with less | same | greater
  · simp [signOrder, sign_eq_neg_one_iff.mpr (sub_neg.mpr less),
      compare_lt_iff_lt.mpr less]
  · subst y
    simp [signOrder]
  · simp [signOrder, sign_eq_one_iff.mpr (sub_pos.mpr greater),
      compare_gt_iff_gt.mpr greater]

omit [Neg E] [Inv E] [Div E] in
include hz h1 ha hs hm hnat hsign in
/-- If the head of `d` has `size = 2` and leading coefficient `1`, the root of `d` is `-φ` of the
head's constant coefficient. -/
private theorem linear_root {context : Ctx}
    (d : SignDet.Descriptor E Ctx sign context)
    (size : d.raw.head.size = 2) (monic : d.raw.head.leadingCoeff = 1) :
    d.root φ hz h1 ha hs hm hnat hsign = -φ (d.raw.head.coeff 0) := by
  have hmonic : (interpret φ hz d.raw.head).Monic := by
    change (interpret φ hz d.raw.head).leadingCoeff = 1
    rw [leadingCoeff_interpret, monic, h1]
  have hd : (interpret φ hz d.raw.head).natDegree = 1 := by
    simp [natDegree_interpret, DensePoly.natDegree_eq_size_sub_one, size]
  have root := Polynomial.isRoot_of_mem_roots
    ((Tarski.mem_rootsIn _ _ _ _).mp (d.root_spec φ hz h1 ha hs hm hnat hsign).1).1
  change (interpret φ hz d.raw.head).eval (d.root φ hz h1 ha hs hm hnat hsign) = 0 at root
  rw [hmonic.eq_X_add_C hd, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    coeff_interpret] at root
  exact eq_neg_of_add_eq_zero_left root

include hz h1 ha hs hm hnat hsign in
/-- Monic linear heads compare by their constant coefficients, without
assuming that the coefficient representatives themselves form a field. -/
theorem Root.compare_linear {context : Ctx}
    (a b : SignDet.Descriptor E Ctx sign context)
    (asize : a.raw.head.size = 2) (amonic : a.raw.head.leadingCoeff = 1)
    (bsize : b.raw.head.size = 2) (bmonic : b.raw.head.leadingCoeff = 1) :
    (Root.selected a).compare (.selected b) = .ok (Ord.compare
      (a.root φ hz h1 ha hs hm hnat hsign) (b.root φ hz h1 ha hs hm hnat hsign)) := by
  have linear : a.raw.head.size = 2 ∧ a.raw.head.leadingCoeff = 1 ∧
      b.raw.head.size = 2 ∧ b.raw.head.leadingCoeff = 1 := ⟨asize, amonic, bsize, bmonic⟩
  simp only [Root.compare, ite_eq_left linear, hsign, hs]
  rw [linear_root φ hz h1 ha hs hm hnat hsign a asize amonic,
    linear_root φ hz h1 ha hs hm hnat hsign b bsize bmonic]
  rw [show φ (b.raw.head.coeff 0) - φ (a.raw.head.coeff 0) =
      -φ (a.raw.head.coeff 0) - -φ (b.raw.head.coeff 0) by ring]
  exact signOrder_sub _ _

omit [DecidableEq K] [IsRealClosed K] in
include hs hsign in
/-- Point comparisons denote the order in the common ambient field. -/
theorem Root.compare_points {context : Ctx} (a b : E) :
    (Root.point a : Root sign context).compare (.point b) = .ok (Ord.compare (φ a) (φ b)) := by
  simp only [Root.compare, hsign, hs]
  exact signOrder_sub (φ a) (φ b)

omit [Div E] in
include hz h1 ha hs hm hnat hsign in
/-- A successful selected-root/point order is its mathematical order. -/
theorem Root.comparePoint_sound {context : Ctx}
    (d : SignDet.Descriptor E Ctx sign context) (point : E) {order : Ordering}
    (accepted : Root.comparePoint d point = .ok order) :
    order = Ord.compare (d.root φ hz h1 ha hs hm hnat hsign) (φ point) := by
  cases shortcut : Root.pointOrder? d point with
  | some found =>
    have same : found = order := by simpa [Root.comparePoint, shortcut] using accepted
    subst same
    exact Root.pointOrder_sound φ hz h1 ha hs hm hnat hsign d point shortcut
  | none =>
  cases built : d.buildSigns [pointQuery point] with
  | error error => simp [Root.comparePoint, shortcut, built] at accepted
  | ok signs =>
    have value := signs.value_at_root φ hz h1 ha hs hm hnat hsign
    rw [pointQuery_eval φ hz h1 hs] at value
    have same : (Except.ok (Ord.compare (d.root φ hz h1 ha hs hm hnat hsign) (φ point)) :
        Except SignDet.BuildError Ordering) =
        Except.ok order := by
      simpa only [Root.comparePoint, shortcut, built, value, signOrder_sub] using accepted
    exact (Except.ok.inj same).symm

omit [Div E] in
include hz h1 ha hs hm hnat hsign in
/-- The upstream selected-sign success theorem discharges the fallback. -/
theorem Root.comparePoint_success (hn : ∀ a, φ (-a) = -φ a)
    (hi : ∀ a, φ a⁻¹ = (φ a)⁻¹) {context : Ctx}
    (d : SignDet.Descriptor E Ctx sign context) (point : E) :
    Root.comparePoint d point =
      .ok (Ord.compare (d.root φ hz h1 ha hs hm hnat hsign) (φ point)) := by
  cases shortcut : Root.pointOrder? d point with
  | some found =>
    simp only [Root.comparePoint, shortcut,
      Root.pointOrder_sound φ hz h1 ha hs hm hnat hsign d point shortcut]
  | none =>
  obtain ⟨signs, built⟩ := d.buildSigns_success φ hz h1 ha hs hm hnat hsign hn hi [pointQuery point]
  have value := signs.value_at_root φ hz h1 ha hs hm hnat hsign
  rw [pointQuery_eval φ hz h1 hs] at value
  simp only [Root.comparePoint, shortcut, built, value, signOrder_sub]

omit [Neg E] [Inv E] [Div E] in
include hz h1 ha hs hm hnat hsign in
/-- The exact point of a monic linear head is its selected root. -/
theorem linearPoint_root {context : Ctx}
    (d : SignDet.Descriptor E Ctx sign context) {point : E}
    (found : linearPoint? d = some point) :
    d.root φ hz h1 ha hs hm hnat hsign = φ point := by
  unfold linearPoint? at found
  split at found
  · rename_i linear
    cases found
    rw [linear_root φ hz h1 ha hs hm hnat hsign d linear.1 linear.2, hs,
      (hz 0).mpr rfl, zero_sub]
  · cases found

include hz h1 ha hs hm hnat hsign in
/-- A successful selected-root/point comparison is its mathematical order. -/
theorem Root.compare_selected_point {context : Ctx}
    (d : SignDet.Descriptor E Ctx sign context) (point : E) {order : Ordering}
    (accepted : (Root.selected d).compare (.point point) = .ok order) :
    order = Ord.compare (d.root φ hz h1 ha hs hm hnat hsign) (φ point) :=
  Root.comparePoint_sound φ hz h1 ha hs hm hnat hsign d point accepted

omit [Field K] [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem compare_swap (x y : K) : (Ord.compare x y).swap = Ord.compare y x := by
  rcases lt_trichotomy x y with less | same | greater
  · simp [compare_lt_iff_lt.mpr less, compare_gt_iff_gt.mpr less]
  · subst y
    simp
  · simp [compare_gt_iff_gt.mpr greater, compare_lt_iff_lt.mpr greater]

omit [Div E] in
include hz h1 ha hs hm hnat hsign in
/-- The swapped selected-root/point order is the point/selected-root order. -/
private theorem comparePoint_swap {context : Ctx}
    (d : SignDet.Descriptor E Ctx sign context) (point : E) {order : Ordering}
    (accepted : (Root.comparePoint d point).map Ordering.swap = .ok order) :
    order = Ord.compare (φ point) (d.root φ hz h1 ha hs hm hnat hsign) := by
  cases found : Root.comparePoint d point with
  | error error => simp [found, Except.map] at accepted
  | ok result =>
    simp only [found, Except.map, Except.ok.injEq] at accepted
    rw [← accepted, Root.comparePoint_sound φ hz h1 ha hs hm hnat hsign d point found,
      compare_swap]

include hz h1 ha hs hm hnat hsign in
/-- The opposite mixed comparison also has its actual mathematical order. -/
theorem Root.compare_point_selected {context : Ctx}
    (point : E) (d : SignDet.Descriptor E Ctx sign context) {order : Ordering}
    (accepted : (Root.point point).compare (.selected d) = .ok order) :
    order = Ord.compare (φ point) (d.root φ hz h1 ha hs hm hnat hsign) :=
  comparePoint_swap φ hz h1 ha hs hm hnat hsign d point accepted

include hz h1 ha hs hm hnat hsign in
/-- The upstream selected-sign success theorem discharges every mixed guard. -/
theorem Root.compare_selected (hn : ∀ a, φ (-a) = -φ a)
    (hi : ∀ a, φ a⁻¹ = (φ a)⁻¹) {context : Ctx}
    (d : SignDet.Descriptor E Ctx sign context) (point : E) :
    (Root.selected d).compare (.point point) =
      .ok (Ord.compare (d.root φ hz h1 ha hs hm hnat hsign) (φ point)) :=
  Root.comparePoint_success φ hz h1 ha hs hm hnat hsign hn hi d point

omit [Div E] in
include hz h1 ha hs hm hnat hsign in
/-- Under the interpretation laws, `Root.comparePoint d point` succeeds and its swapped result is
the order of `φ point` against the selected root of `d`. -/
private theorem comparePoint_swap_success (hn : ∀ a, φ (-a) = -φ a)
    (hi : ∀ a, φ a⁻¹ = (φ a)⁻¹) {context : Ctx}
    (d : SignDet.Descriptor E Ctx sign context) (point : E) :
    (Root.comparePoint d point).map Ordering.swap =
      .ok (Ord.compare (φ point) (d.root φ hz h1 ha hs hm hnat hsign)) := by
  rw [Root.comparePoint_success φ hz h1 ha hs hm hnat hsign hn hi d point]
  simp only [Except.map, compare_swap]

include hz h1 ha hs hm hnat hsign in
/-- Point/selected-root comparison also succeeds unconditionally under the
actual coefficient interpretation laws. -/
theorem Root.compare_point (hn : ∀ a, φ (-a) = -φ a)
    (hi : ∀ a, φ a⁻¹ = (φ a)⁻¹) {context : Ctx}
    (point : E) (d : SignDet.Descriptor E Ctx sign context) :
    (Root.point point).compare (.selected d) =
      .ok (Ord.compare (φ point) (d.root φ hz h1 ha hs hm hnat hsign)) :=
  comparePoint_swap_success φ hz h1 ha hs hm hnat hsign hn hi d point

omit [Neg E] [Inv E] [Div E] in
include hz h1 ha hs hm hnat hsign in
/-- If `left.fullOrder right` returns `some order`, then `order` is `Ord.compare` of the two
descriptors' interpreted roots. -/
private theorem full_order {context : Ctx}
    (left right : SignDet.Descriptor E Ctx sign context) {order : Ordering}
    (accepted : left.fullOrder right = some order) :
    order = Ord.compare (left.root φ hz h1 ha hs hm hnat hsign)
      (right.root φ hz h1 ha hs hm hnat hsign) := by
  obtain ⟨⟨head, lfull, rfull⟩, _⟩ := SignDet.Descriptor.fullOrder_eq accepted
  have correct := left.fullOrder_root φ hz h1 ha hs hm hnat hsign right head lfull rfull
  rw [accepted] at correct
  have same := Option.some.inj correct
  rw [same]
  rcases lt_trichotomy (left.root φ hz h1 ha hs hm hnat hsign)
    (right.root φ hz h1 ha hs hm hnat hsign) with less | same | greater
  · simp [less, compare_lt_iff_lt.mpr less]
  · simp [same]
  · simp [greater.not_gt, greater, compare_gt_iff_gt.mpr greater]

include hz h1 ha hs hm hnat hsign in
/-- Every comparison of actual isolation roots succeeds and returns their
mathematical order, including descriptors with different defining heads. -/
theorem Root.compare_correct (hn : ∀ a, φ (-a) = -φ a)
    (hi : ∀ a, φ a⁻¹ = (φ a)⁻¹) (hd : ∀ a b, φ (a / b) = φ a / φ b)
    {context : Ctx} (left right : Root sign context) :
    left.compare right = .ok (Ord.compare
      (left.value φ hz h1 ha hs hm hnat hsign)
      (right.value φ hz h1 ha hs hm hnat hsign)) := by
  cases left with
  | point a =>
    cases right with
    | point b => exact Root.compare_points φ hs hsign a b
    | selected b => exact Root.compare_point φ hz h1 ha hs hm hnat hsign hn hi a b
  | selected a =>
    cases right with
    | point b => exact Root.compare_selected φ hz h1 ha hs hm hnat hsign hn hi a b
    | selected b =>
      by_cases linear : a.raw.head.size = 2 ∧ a.raw.head.leadingCoeff = 1 ∧
          b.raw.head.size = 2 ∧ b.raw.head.leadingCoeff = 1
      · exact Root.compare_linear φ hz h1 ha hs hm hnat hsign a b
          linear.1 linear.2.1 linear.2.2.1 linear.2.2.2
      · cases la : linearPoint? a with
        | some x =>
          simp only [Root.compare, ite_eq_right linear, la]
          rw [comparePoint_swap_success φ hz h1 ha hs hm hnat hsign hn hi b x,
            ← linearPoint_root φ hz h1 ha hs hm hnat hsign a la]
          rfl
        | none =>
        cases lb : linearPoint? b with
        | some y =>
          simp only [Root.compare, ite_eq_right linear, la, lb]
          rw [Root.comparePoint_success φ hz h1 ha hs hm hnat hsign hn hi a y,
            ← linearPoint_root φ hz h1 ha hs hm hnat hsign b lb]
          rfl
        | none =>
        cases ordered : a.fullOrder b with
        | some order =>
          simp only [Root.compare, ite_eq_right linear, la, lb, ordered]
          simpa only [Root.value] using congrArg
            (Except.ok : Ordering → Except SignDet.BuildError Ordering)
            (full_order φ hz h1 ha hs hm hnat hsign a b ordered)
        | none =>
          cases separated : Root.intervalOrder? a b with
          | some order =>
            simp only [Root.compare, ite_eq_right linear, la, lb, ordered, separated]
            simpa only [Root.value] using congrArg
              (Except.ok : Ordering → Except SignDet.BuildError Ordering)
              (Root.intervalOrder_sound φ hz h1 ha hs hm hnat hsign a b separated)
          | none =>
            obtain ⟨comparison, built⟩ :=
              a.buildComparison_success φ hz h1 ha hs hm hnat hsign hn hi hd b
            simp only [Root.compare, ite_eq_right linear, la, lb, ordered, separated, built]
            rw [comparison.order_root φ hz h1 ha hs hm hnat hsign]
            change Except.ok _ = Except.ok (Ord.compare
              (a.root φ hz h1 ha hs hm hnat hsign) (b.root φ hz h1 ha hs hm hnat hsign))
            rcases lt_trichotomy (a.root φ hz h1 ha hs hm hnat hsign)
              (b.root φ hz h1 ha hs hm hnat hsign) with less | same | greater
            · simp [less, compare_lt_iff_lt.mpr less]
            · simp [same]
            · simp [greater.not_gt, greater, compare_gt_iff_gt.mpr greater]

include hz h1 ha hs hm hnat hsign in
/-- Equality returned by any successful comparison identifies exactly equal
mathematical root values, including two different defining polynomials. -/
theorem Root.compare_eq {context : Ctx} (left right : Root sign context) {order : Ordering}
    (accepted : left.compare right = .ok order) :
    order = .eq ↔ left.value φ hz h1 ha hs hm hnat hsign =
      right.value φ hz h1 ha hs hm hnat hsign := by
  cases left with
  | point a =>
    cases right with
    | point b =>
      rw [Root.compare_points φ hs hsign] at accepted
      rw [← Except.ok.inj accepted]
      exact compare_eq_iff_eq
    | selected d =>
      rw [Root.compare_point_selected φ hz h1 ha hs hm hnat hsign a d accepted]
      exact compare_eq_iff_eq
  | selected a =>
    cases right with
    | point b =>
      rw [Root.compare_selected_point φ hz h1 ha hs hm hnat hsign a b accepted]
      exact compare_eq_iff_eq
    | selected b =>
      by_cases linear : a.raw.head.size = 2 ∧ a.raw.head.leadingCoeff = 1 ∧
          b.raw.head.size = 2 ∧ b.raw.head.leadingCoeff = 1
      · rw [Root.compare_linear φ hz h1 ha hs hm hnat hsign a b
          linear.1 linear.2.1 linear.2.2.1 linear.2.2.2] at accepted
        rw [← Except.ok.inj accepted]
        exact compare_eq_iff_eq
      · cases la : linearPoint? a with
        | some x =>
          simp only [Root.compare, ite_eq_right linear, la] at accepted
          change order = .eq ↔ a.root φ hz h1 ha hs hm hnat hsign = b.root φ hz h1 ha hs hm hnat hsign
          rw [comparePoint_swap φ hz h1 ha hs hm hnat hsign b x accepted,
            linearPoint_root φ hz h1 ha hs hm hnat hsign a la]
          exact compare_eq_iff_eq
        | none =>
        cases lb : linearPoint? b with
        | some y =>
          simp only [Root.compare, ite_eq_right linear, la, lb] at accepted
          change order = .eq ↔ a.root φ hz h1 ha hs hm hnat hsign = b.root φ hz h1 ha hs hm hnat hsign
          rw [Root.comparePoint_sound φ hz h1 ha hs hm hnat hsign a y accepted,
            linearPoint_root φ hz h1 ha hs hm hnat hsign b lb]
          exact compare_eq_iff_eq
        | none =>
        cases ordered : a.fullOrder b with
        | some result =>
          have same : result = order := by
            simpa only [Root.compare, ite_eq_right linear, la, lb, ordered,
              Except.ok.injEq] using accepted
          rw [← same, full_order φ hz h1 ha hs hm hnat hsign a b ordered]
          exact compare_eq_iff_eq
        | none =>
          cases separated : Root.intervalOrder? a b with
          | some result =>
            have same : result = order := by
              simpa only [Root.compare, ite_eq_right linear, la, lb, ordered, separated,
                Except.ok.injEq] using accepted
            rw [← same, Root.intervalOrder_sound φ hz h1 ha hs hm hnat hsign a b separated]
            exact compare_eq_iff_eq
          | none =>
            cases built : a.buildComparison b with
            | error error =>
              simp only [Root.compare, ite_eq_right linear, la, lb, ordered, separated,
                built] at accepted
              cases accepted
            | ok comparison =>
              have same : comparison.order = order := by
                simpa only [Root.compare, ite_eq_right linear, la, lb, ordered, separated, built,
                  Except.ok.injEq] using accepted
              rw [← same]
              exact comparison.eq_iff_root_eq φ hz h1 ha hs hm hnat hsign

include hz h1 ha hs hm hnat hsign in
/-- Sorting cannot omit or introduce any mathematical root value.
`Root.sort_sorted` proves strict order under the remaining operation laws. -/
theorem Root.sort_values {context : Ctx} {roots out : List (Root sign context)}
    (accepted : Root.sort roots = .ok out) :
    (out.map (Root.value φ hz h1 ha hs hm hnat hsign)).Perm
      (roots.map (Root.value φ hz h1 ha hs hm hnat hsign)) :=
  (Root.sort_perm accepted).map _

omit [Neg E] [Inv E] [Div E] in
include hz h1 ha hs hm hnat hsign in
/-- Collecting the executable forms gives precisely the proved completion values. -/
theorem Output.entries_values {context : Ctx} (output : Output sign context) :
    output.entries.map (Root.value φ hz h1 ha hs hm hnat hsign) = output.values φ hz h1 ha hs hm hnat hsign := by
  simp [Output.entries, Output.values]

include hz h1 ha hs hm hnat hsign in
/-- A successful sort of completed isolation retains exact coverage and
distinctness for the original polynomial. Strict order remains a separate proof. -/
theorem Completion.sort_values (hn : ∀ a, φ (-a) = -φ a)
    (hi : ∀ a, φ a⁻¹ = (φ a)⁻¹) {context : Ctx} {p : DensePoly E}
    (completion : Completion sign context p) {out : List (Root sign context)}
    (accepted : completion.sort = .ok out) :
    (∀ x, x ∈ out.map (Root.value φ hz h1 ha hs hm hnat hsign) ↔
      (interpret φ hz p).IsRoot x) ∧
      (out.map (Root.value φ hz h1 ha hs hm hnat hsign)).Nodup := by
  have preserved := Root.sort_values φ hz h1 ha hs hm hnat hsign accepted
  rw [Output.entries_values φ hz h1 ha hs hm hnat hsign] at preserved
  exact ⟨fun x => preserved.mem_iff.trans
    (completion.coverage φ hz h1 ha hs hm hnat hsign hn hi x),
    preserved.nodup_iff.mpr (completion.nodup φ hz h1 ha hs hm hnat hsign hn hi)⟩

variable (hn : ∀ a, φ (-a) = -φ a) (hi : ∀ a, φ a⁻¹ = (φ a)⁻¹)
variable (hd : ∀ a b, φ (a / b) = φ a / φ b)

include hz h1 ha hs hm hnat hsign hn hi hd in
/-- The actual diagnostic-preserving sort is strictly ordered whenever it
succeeds, rather than merely permuting the input roots. -/
theorem Root.sortBy_sorted {context : Ctx} {A : Type x} (key : A → Root sign context) {roots out : List A}
    (accepted : Root.sortBy key roots = .ok out) :
    (out.map (fun a => (key a).value φ hz h1 ha hs hm hnat hsign)).Pairwise (· < ·) := by
  apply List.pairwise_map.mpr
  refine Merge.sort_sorted (fun a => (key a).value φ hz h1 ha hs hm hnat hsign) ?_
    (by intro _ _ _ h; cases h) roots accepted
  intro a b order compared
  have exact := (key a).compare_correct φ hz h1 ha hs hm hnat hsign hn hi hd (key b)
  rw [compared] at exact
  exact Except.ok.inj exact

include hz h1 ha hs hm hnat hsign hn hi hd in
/-- A list of distinct mathematical root values has a successful actual
sort and a strictly increasing output. -/
theorem Root.sortBy_success {context : Ctx} {A : Type x} (key : A → Root sign context) (roots : List A)
    (distinct : (roots.map (fun a => (key a).value φ hz h1 ha hs hm hnat hsign)).Nodup) :
    ∃ out, Root.sortBy key roots = .ok out ∧
      (out.map (fun a => (key a).value φ hz h1 ha hs hm hnat hsign)).Pairwise (· < ·) := by
  obtain ⟨out, sorted⟩ := Merge.sort_success (same := fun _ _ => .error SignDet.BuildError.system)
    (fun a => (key a).value φ hz h1 ha hs hm hnat hsign)
    (fun a b => (key a).compare_correct φ hz h1 ha hs hm hnat hsign hn hi hd (key b))
    (by intro _ _ _ h; cases h) roots distinct
  exact ⟨out, sorted, Root.sortBy_sorted φ hz h1 ha hs hm hnat hsign hn hi hd key sorted⟩

include hz h1 ha hs hm hnat hsign hn hi hd in
/-- Merging runs that are each strictly increasing gives a strictly
increasing list whenever it succeeds. -/
theorem Root.mergeBy_sorted {context : Ctx} {A : Type x} (key : A → Root sign context)
    {runs : List (List A)} {out : List A}
    (ordered : ∀ run ∈ runs,
      (run.map (fun a => (key a).value φ hz h1 ha hs hm hnat hsign)).Pairwise (· < ·))
    (accepted : Root.mergeBy key runs = .ok out) :
    (out.map (fun a => (key a).value φ hz h1 ha hs hm hnat hsign)).Pairwise (· < ·) := by
  apply List.pairwise_map.mpr
  refine Merge.mergeRuns_sorted (fun a => (key a).value φ hz h1 ha hs hm hnat hsign) ?_
    (by intro _ _ _ h; cases h) runs (fun run member => List.pairwise_map.mp (ordered run member))
    accepted
  intro a b order compared
  have exact := (key a).compare_correct φ hz h1 ha hs hm hnat hsign hn hi hd (key b)
  rw [compared] at exact
  exact Except.ok.inj exact

include hz h1 ha hs hm hnat hsign hn hi hd in
/-- Runs with distinct mathematical root values have a successful actual
merge. -/
theorem Root.mergeBy_success {context : Ctx} {A : Type x} (key : A → Root sign context)
    (runs : List (List A))
    (distinct : (runs.flatten.map (fun a => (key a).value φ hz h1 ha hs hm hnat hsign)).Nodup) :
    ∃ out, Root.mergeBy key runs = .ok out :=
  Merge.mergeRuns_success (same := fun _ _ => .error SignDet.BuildError.system)
    (fun a => (key a).value φ hz h1 ha hs hm hnat hsign)
    (fun a b => (key a).compare_correct φ hz h1 ha hs hm hnat hsign hn hi hd (key b))
    (by intro _ _ _ h; cases h) runs distinct

include hz h1 ha hs hm hnat hsign hn hi hd in
/-- The root-only specialization of successful strict sorting. -/
theorem Root.sort_success {context : Ctx} (roots : List (Root sign context))
    (distinct : (roots.map (Root.value φ hz h1 ha hs hm hnat hsign)).Nodup) :
    ∃ out, Root.sort roots = .ok out ∧
      (out.map (Root.value φ hz h1 ha hs hm hnat hsign)).Pairwise (· < ·) :=
  Root.sortBy_success φ hz h1 ha hs hm hnat hsign hn hi hd id roots distinct

include hz h1 ha hs hm hnat hsign hn hi hd in
/-- Successful root-only sorting has strict mathematical order. -/
theorem Root.sort_sorted {context : Ctx} {roots out : List (Root sign context)}
    (accepted : Root.sort roots = .ok out) :
    (out.map (Root.value φ hz h1 ha hs hm hnat hsign)).Pairwise (· < ·) :=
  Root.sortBy_sorted φ hz h1 ha hs hm hnat hsign hn hi hd id accepted

end Hex.RealClosure.Isolation

/-- info: 'Hex.RealClosure.Isolation.Root.compare_selected_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Root.compare_selected_point
/-- info: 'Hex.RealClosure.Isolation.Completion.sort_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Completion.sort_values

/-- info: 'Hex.RealClosure.Isolation.Root.compare_point_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Root.compare_point_selected

/-- info: 'Hex.RealClosure.Isolation.Root.compare_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Root.compare_selected
/-- info: 'Hex.RealClosure.Isolation.Root.compare_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Root.compare_point
/-- info: 'Hex.RealClosure.Isolation.Root.compare_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Root.compare_eq

/-- info: 'Hex.RealClosure.Isolation.Root.compare_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Root.compare_linear

/-- info: 'Hex.RealClosure.Isolation.Root.compare_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Root.compare_correct

/-- info: 'Hex.RealClosure.Isolation.Root.sort_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Root.sort_success

/-- info: 'Hex.RealClosure.Isolation.Root.sort_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Root.sort_sorted
