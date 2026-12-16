/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.BisectionFrontier
public import HexSturmTheory.Soundness

public section

/-!
# Root counts are preserved by frontier refinement

`Frontier.rootSet` is the finite set of interpreted roots covered by a frontier, its emitted roots
and the roots in its cells, and `Frontier.mem_rootSet` matches it with `Frontier.Roots`. Over a real
closed field, `Cell.count_card` shows a cell's cached count is the number of roots in its interval,
using Sturm query soundness. `Frontier.rootSet_card` shows that for disjoint cells and distinct
emitted roots that are not roots of the head, the cached counts plus the number of emitted roots
equal the size of the root set, and `Frontier.refine?_count` concludes that refinement preserves the
number of roots in the original interval.
-/

namespace Hex.RealClosure.Bisection
open HexPolyTheory.Interpret HexSturmTheory HexRealRootsTheory.Tarski

private def union {K : Type v} [DecidableEq K] (sets : List (Finset K)) : Finset K :=
  sets.foldr (fun a b => a ∪ b) ∅

private theorem mem_union {K : Type v} [DecidableEq K] (sets : List (Finset K)) (x : K) :
    x ∈ union sets ↔ ∃ s ∈ sets, x ∈ s := by
  induction sets with
  | nil => simp [union]
  | cons head rest ih =>
    change x ∈ head ∪ union rest ↔ _
    rw [Finset.mem_union, ih]
    constructor
    · rintro (hx | ⟨s, hs, hx⟩)
      · exact ⟨head, by simp, hx⟩
      · exact ⟨s, List.mem_cons_of_mem _ hs, hx⟩
    · rintro ⟨s, hs, hx⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · exact Or.inl hx
      · exact Or.inr ⟨s, hs, hx⟩

private theorem union_disjoint {K : Type v} [DecidableEq K] (head : Finset K)
    (sets : List (Finset K)) (all : ∀ s ∈ sets, _root_.Disjoint head s) :
    _root_.Disjoint head (union sets) := by
  apply Finset.disjoint_left.mpr
  intro x hx hm
  obtain ⟨s, hs, hxs⟩ := (mem_union sets x).mp hm
  exact Finset.disjoint_left.mp (all s hs) hx hxs

private theorem union_card {K : Type v} [DecidableEq K] (sets : List (Finset K))
    (disjoint : sets.Pairwise _root_.Disjoint) : (union sets).card = (sets.map Finset.card).sum := by
  induction sets with
  | nil => simp [union]
  | cons head rest ih =>
    obtain ⟨all, tail⟩ := List.pairwise_cons.mp disjoint
    change (head ∪ union rest).card = (head.card :: rest.map Finset.card).sum
    rw [Finset.card_union_of_disjoint (union_disjoint head rest all), List.sum_cons, ih tail]

variable {E : Type u} {K : Type v} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Sub E] [Mul E] [NatCast E] [Neg E] [Inv E]
variable [Field K] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K]
variable (φ : E → K) (hz : ∀ a, φ a = 0 ↔ a = 0)
variable (h1 : φ 1 = 1) (ha : ∀ a b, φ (a + b) = φ a + φ b)
variable (hs : ∀ a b, φ (a - b) = φ a - φ b)
variable (hm : ∀ a b, φ (a * b) = φ a * φ b)
variable (sign : E → Int) (hzero : ∀ a, sign a = 0 ↔ φ a = 0)
variable (hn : ∀ a, φ (-a) = -φ a) (hi : ∀ a, φ a⁻¹ = (φ a)⁻¹)
variable (hnat : ∀ n : Nat, φ (n : E) = (n : K))
variable (hpos : ∀ a, sign a = 1 ↔ 0 < φ a) (hneg : ∀ a, sign a < 0 ↔ φ a < 0)

/-- Finite semantic root set of an emitted-root list and its retained cells.
This is not an executable root constructor. -/
noncomputable def Frontier.rootSet (frontier : Frontier sign) : Finset K :=
  (frontier.removed.map φ).toFinset ∪ union
    (frontier.cells.map fun cell => rootsIn (interpret φ hz frontier.head)
      (.finite (φ cell.lower)) (.finite (φ cell.upper)))

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- Semantic membership matches the actual frontier coverage predicate. -/
theorem Frontier.mem_rootSet (frontier : Frontier sign) (x : K) :
    x ∈ frontier.rootSet φ hz sign ↔ frontier.Roots φ hz sign x := by
  have hp := frontier.head_nonzero φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg
  simp only [Frontier.rootSet, Finset.mem_union, List.mem_toFinset, List.mem_map, mem_union,
    Polynomial.IsRoot.def, Frontier.Roots]
  constructor
  · rintro (⟨r, hr, rfl⟩ | ⟨_, ⟨cell, hc, rfl⟩, hx⟩)
    · exact Or.inl ⟨r, hr, rfl⟩
    · obtain ⟨root, interval⟩ := (mem_rootsIn_iff _ hp _ _ x).mp hx
      exact Or.inr ⟨root, (cell.lower, cell.upper), ⟨cell, hc, rfl⟩, interval⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨root, _, ⟨cell, hc, rfl⟩, hx⟩)
    · exact Or.inl ⟨r, hr, rfl⟩
    · exact Or.inr ⟨_, ⟨cell, hc, rfl⟩, (mem_rootsIn_iff _ hp _ _ x).mpr ⟨root, hx⟩⟩

/-- A retained cell is admissible for its head and its cached count is the
number of roots of that head in its open interval. -/
@[expose] def Cell.Valid {p : DensePoly E} (cell : Cell sign p) : Prop :=
  Domain φ hz p (.finite cell.lower) (.finite cell.upper) ∧
    cell.count = ((rootsIn (interpret φ hz p)
      (.finite (φ cell.lower)) (.finite (φ cell.upper))).card : Int)

/-- Every retained cell's cached count is the number of roots of the current
head in its open interval. -/
@[expose] def Frontier.Counted (frontier : Frontier sign) : Prop :=
  ∀ c ∈ frontier.cells.map (fun cell => (cell.lower, cell.upper, cell.count)),
    c.2.2 = ((rootsIn (interpret φ hz frontier.head)
      (.finite (φ c.1)) (.finite (φ c.2.1))).card : Int)

/-- An admissible frontier whose cached counts are root counts. -/
@[expose] def Frontier.Valid (frontier : Frontier sign) : Prop :=
  frontier.Admissible φ hz sign ∧ frontier.Counted φ hz sign

omit [IsStrictOrderedRing K] in
/-- Each cell of a valid frontier is valid for the frontier's head. -/
theorem Frontier.Valid.cell {frontier : Frontier sign} (valid : frontier.Valid φ hz sign)
    {cell : Cell sign frontier.head} (member : cell ∈ frontier.cells) :
    cell.Valid φ hz sign :=
  ⟨valid.1 _ (List.mem_map_of_mem member), valid.2 _ (List.mem_map_of_mem member)⟩

variable [IsRealClosed K] (hsign : ∀ a, sign a = (SignType.sign (φ a) : Int))

include hz h1 ha hs hm hnat hn hi hsign in
/-- The count of an actual prepared finite domain is its root count. -/
private theorem count_card (domain : Sturm.PreparedDomain E) (binding : domain.sign = sign)
    {p : DensePoly E} {lower upper : E} (head : domain.head = p)
    (hl : domain.lower = .finite lower) (hu : domain.upper = .finite upper) :
    Sturm.countPrepared domain =
      (rootsIn (interpret φ hz p) (.finite (φ lower)) (.finite (φ upper))).card := by
  rw [countPrepared_sound φ hz h1 ha hs hm hnat sign hsign hn hi domain binding, head, hl, hu]
  rfl

include hz h1 ha hs hm hnat hn hi hsign in
/-- The initial frontier is valid: its one cell is counted on the fresh
preparation of the whole interval. -/
theorem Frontier.prepare?_valid {p : DensePoly E} {lower upper : E}
    {frontier : Frontier sign} (accepted : Frontier.prepare? sign p lower upper = some frontier) :
    frontier.Valid φ hz sign := by
  have hsg := sign_spec φ sign hsign
  refine ⟨Frontier.prepare?_admissible φ hz h1 ha hs hm sign (fun a => (hsg a).2.2.1)
    hn hi hnat (fun a => (hsg a).1) (fun a => (hsg a).2.1) accepted, ?_⟩
  obtain ⟨head, _, _, _⟩ := Frontier.prepare?_result accepted
  obtain ⟨domain, prepared, counts⟩ := Frontier.prepare?_count accepted
  have bound := Sturm.prepare_eq_some _ _ _ _ _ prepared
  intro c member
  rw [counts, List.mem_singleton] at member
  subst member
  rw [head]
  exact count_card φ hz h1 ha hs hm sign hn hi hnat hsign domain bound.1 bound.2.1 bound.2.2.1
    bound.2.2.2

include hz h1 ha hs hm hnat hn hi hsign in
/-- A step of a valid frontier with disjoint cells is valid. The halves are
counted on the split's prepared domains. Every other cell keeps its count: it
is disjoint from the selected cell, so a root cut removes no root inside it.
Without disjointness transport is unsound: if a selected cell `(-2, 4)` of
`(X - 1)(X - 3)` overlapped a retained cell `(0, 2)` with count one, the cut
at `1` would leave the quotient `X - 3` with no root in `(0, 2)`. -/
theorem Frontier.advance?_valid (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after)) {next : Frontier sign}
    (accepted : frontier.advance? before selected after chosen = some next)
    (valid : frontier.Valid φ hz sign) (disjoint : frontier.Disjoint φ sign) :
    next.Valid φ hz sign := by
  have hsg := sign_spec φ sign hsign
  have hzero := fun a => (hsg a).2.2.1
  have hpos := fun a => (hsg a).1
  have hneg := fun a => (hsg a).2.1
  refine ⟨frontier.advance?_admissible φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg
    before selected after chosen accepted valid.1, ?_⟩
  obtain ⟨split, _, hhead, _, hcells⟩ :=
    frontier.advance?_cells sign before selected after chosen accepted
  obtain ⟨leftDomain, rightDomain⟩ :=
    split.domains φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg
  have hl : φ selected.lower < φ (midpoint selected.lower selected.upper) := leftDomain.2.2.1
  have hu : φ (midpoint selected.lower selected.upper) < φ selected.upper := rightDomain.2.2.1
  have perm := (select_perm chosen).map (fun cell => (cell.lower, cell.upper, cell.count))
  have pairs := (select_perm chosen).map (fun cell => (cell.lower, cell.upper))
  have symm {a b : E × E}
      (h : ∀ x : K, InInterval (.finite (φ a.1)) (.finite (φ a.2)) x →
        ¬ InInterval (.finite (φ b.1)) (.finite (φ b.2)) x) :
      ∀ x : K, InInterval (.finite (φ b.1)) (.finite (φ b.2)) x →
        ¬ InInterval (.finite (φ a.1)) (.finite (φ a.2)) x := by
    intro x hb ha
    exact h x ha hb
  have separated := disjoint.perm pairs symm
  simp only [List.map_cons, List.pairwise_cons] at separated
  have nonzero := frontier.head_nonzero φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg
  have nextNonzero := next.head_nonzero φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg
  rw [hhead] at nextNonzero
  intro c member
  rw [hhead]
  rcases List.mem_cons.mp (hcells.mem_iff.mp member) with rfl | member
  · exact count_card φ hz h1 ha hs hm sign hn hi hnat hsign split.left split.left_bound.1
      split.left_bound.2.1 split.left_bound.2.2.1 split.left_bound.2.2.2
  rcases List.mem_cons.mp member with rfl | member
  · exact count_card φ hz h1 ha hs hm sign hn hi hnat hsign split.right split.right_bound.1
      split.right_bound.2.1 split.right_bound.2.2.1 split.right_bound.2.2.2
  obtain ⟨cell, present, rfl⟩ := List.mem_map.mp member
  rw [valid.2 _ (perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_map_of_mem present)))]
  congr 2
  ext x
  rw [mem_rootsIn_iff _ nonzero, mem_rootsIn_iff _ nextNonzero]
  have root := split.mode.roots φ hz h1 hs hm x
  simp only [Polynomial.IsRoot.def] at root
  constructor
  · rintro ⟨hp, inside⟩
    rcases root.mp hp with ⟨r, hr, rfl⟩ | active
    · have cut := split.mode.mem_removed r hr
      subst r
      exact absurd inside (separated.1 (cell.lower, cell.upper)
        (List.mem_map_of_mem present) _ (by simpa only [inInterval_iff] using And.intro hl hu))
    · exact ⟨active, inside⟩
  · rintro ⟨active, inside⟩
    exact ⟨root.mpr (Or.inr active), inside⟩

include hz h1 ha hs hm hnat hn hi hsign in
/-- Validity holds through the entire traversal of a valid frontier with
disjoint cells. -/
theorem traverse?_valid (budget : Nat) (frontier : Frontier sign)
    {result : Frontier sign} (accepted : traverse? budget frontier = some result)
    (valid : frontier.Valid φ hz sign) (disjoint : frontier.Disjoint φ sign) :
    result.Valid φ hz sign := by
  have hsg := sign_spec φ sign hsign
  induction budget generalizing frontier with
  | zero =>
    simp only [traverse?, Option.some.injEq] at accepted
    subst result
    exact valid
  | succ budget ih =>
    simp only [traverse?] at accepted
    split at accepted
    · simp only [Option.some.injEq] at accepted
      subst result
      exact valid
    · rename_i before cell after hc
      cases hnext : frontier.advance? before cell after hc with
      | none => simp [hnext] at accepted
      | some next =>
        simp [hnext] at accepted
        exact ih next accepted
          (frontier.advance?_valid φ hz h1 ha hs hm sign hn hi hnat hsign
            before cell after hc hnext valid disjoint)
          (frontier.advance?_disjoint φ hz h1 ha hs hm sign (fun a => (hsg a).2.2.1)
            hn hi hnat (fun a => (hsg a).1) (fun a => (hsg a).2.1) before cell after hc hnext
            disjoint)

include hz h1 ha hs hm hnat hn hi hsign in
/-- Preparing and refining a finite interval returns a valid frontier: every
cached count, including those transported across root cuts, is the number of
roots of the final head in its cell. This needs a real closed field. Over `ℚ`
a cached count is a Sturm count, which counts roots in the real closure:
`X ^ 2 - 2` on `(0, 2)` has count one but no rational root. -/
theorem Frontier.refine?_valid {p : DensePoly E} {lower upper : E}
    {initial result : Frontier sign}
    (prepared : Frontier.prepare? sign p lower upper = some initial)
    (refined : initial.refine? = some result) :
    result.Valid φ hz sign := by
  obtain ⟨_, _, _, coords⟩ := Frontier.prepare?_result prepared
  have disjoint : initial.Disjoint φ sign := by simp [Frontier.Disjoint, coords]
  exact traverse?_valid φ hz h1 ha hs hm sign hn hi hnat hsign _ initial refined
    (Frontier.prepare?_valid φ hz h1 ha hs hm sign hn hi hnat hsign prepared) disjoint

omit [One E] [Add E] [Sub E] [Mul E] [NatCast E] [Neg E] [Inv E]
  [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem counts_card {p : DensePoly E} (cells : List (Cell sign p))
    (each : ∀ cell ∈ cells, cell.count = ((rootsIn (interpret φ hz p)
      (.finite (φ cell.lower)) (.finite (φ cell.upper))).card : Int)) :
    (cells.map (·.count)).sum = ((cells.map fun cell =>
      (rootsIn (interpret φ hz p) (.finite (φ cell.lower)) (.finite (φ cell.upper))).card).sum : Nat) := by
  induction cells with
  | nil => simp
  | cons cell cells ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [each cell List.mem_cons_self, ih (fun c m => each c (List.mem_cons_of_mem _ m))]

omit [IsStrictOrderedRing K] [IsRealClosed K] in
/-- Disjoint retained intervals and distinct excluded emissions make the sum
of cached counts plus emitted values equal the frontier's finite root count. -/
theorem Frontier.rootSet_card (frontier : Frontier sign)
    (counted : frontier.Counted φ hz sign) (disjoint : frontier.Disjoint φ sign)
    (distinct : frontier.removed.Pairwise (fun a b => φ a ≠ φ b))
    (excluded : ∀ r ∈ frontier.removed, ¬ (interpret φ hz frontier.head).IsRoot (φ r)) :
    (frontier.cells.map (·.count)).sum + frontier.removed.length =
      (frontier.rootSet φ hz sign).card := by
  let sets := frontier.cells.map fun cell => rootsIn (interpret φ hz frontier.head)
    (.finite (φ cell.lower)) (.finite (φ cell.upper))
  have separated : sets.Pairwise _root_.Disjoint := by
    apply List.pairwise_map.mpr
    have source := List.pairwise_map.mp disjoint
    apply source.imp
    intro a b hab
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hab x ((mem_rootsIn _ _ _ _).mp hx).2 ((mem_rootsIn _ _ _ _).mp hy).2
  have noOverlap : _root_.Disjoint (frontier.removed.map φ).toFinset (union sets) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨_, hs, hx⟩ := (mem_union sets (φ r)).mp hy
    obtain ⟨cell, _, rfl⟩ := List.mem_map.mp hs
    exact excluded r hr (Polynomial.isRoot_of_mem_roots ((mem_rootsIn _ _ _ _).mp hx).1)
  have emitted : (frontier.removed.map φ).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr distinct)
  have hc := union_card sets separated
  have counts := counts_card φ hz sign frontier.cells
    (fun cell member => counted _ (List.mem_map_of_mem member))
  unfold Frontier.rootSet
  rw [Finset.card_union_of_disjoint noOverlap, List.toFinset_card_of_nodup emitted, List.length_map]
  have cardEq : (union sets).card = (frontier.cells.map fun cell =>
      (rootsIn (interpret φ hz frontier.head) (.finite (φ cell.lower)) (.finite (φ cell.upper))).card).sum := by
    simpa only [sets, List.map_map, Function.comp_def] using hc
  rw [cardEq, Nat.cast_add, counts]
  exact add_comm _ _

include hz h1 ha hs hm hnat hn hi hsign in
/-- The capped entry preserves the original interval's root count, including
emitted values and all retained cached counts. -/
theorem Frontier.refine?_count {p : DensePoly E} {lower upper : E}
    {initial result : Frontier sign}
    (prepared : Frontier.prepare? sign p lower upper = some initial)
    (refined : initial.refine? = some result) :
    (result.cells.map (·.count)).sum + result.removed.length =
      (rootsIn (interpret φ hz p) (.finite (φ lower)) (.finite (φ upper))).card := by
  have hsg := sign_spec φ sign hsign
  obtain ⟨_, coverage, distinct, excluded, disjoint, _, _⟩ :=
    Frontier.refine?_spec φ hz h1 ha hs hm sign (fun a => (hsg a).2.2.1)
      hn hi hnat (fun a => (hsg a).1) (fun a => (hsg a).2.1) prepared refined
  have nonzero := initial.head_nonzero φ hz h1 ha hs hm sign
    (fun a => (hsg a).2.2.1) hn hi hnat (fun a => (hsg a).1) (fun a => (hsg a).2.1)
  rw [(Frontier.prepare?_result prepared).1] at nonzero
  have equal : result.rootSet φ hz sign =
      rootsIn (interpret φ hz p) (.finite (φ lower)) (.finite (φ upper)) := by
    ext x
    rw [result.mem_rootSet φ hz h1 ha hs hm sign (fun a => (hsg a).2.2.1)
      hn hi hnat (fun a => (hsg a).1) (fun a => (hsg a).2.1), coverage x,
      mem_rootsIn_iff _ nonzero]
    rfl
  rw [← equal]
  exact result.rootSet_card φ hz sign
    (Frontier.refine?_valid φ hz h1 ha hs hm sign hn hi hnat hsign prepared refined).2
    disjoint distinct excluded

end Hex.RealClosure.Bisection

/-- info: 'Hex.RealClosure.Bisection.Frontier.advance?_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Frontier.advance?_valid
/-- info: 'Hex.RealClosure.Bisection.Frontier.refine?_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Frontier.refine?_valid
/-- info: 'Hex.RealClosure.Bisection.Frontier.rootSet_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Frontier.rootSet_card
/-- info: 'Hex.RealClosure.Bisection.Frontier.refine?_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Frontier.refine?_count

/-- info: 'Hex.RealClosure.Bisection.Frontier.mem_rootSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Frontier.mem_rootSet
