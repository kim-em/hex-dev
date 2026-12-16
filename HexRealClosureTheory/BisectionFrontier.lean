/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.BisectionFrontier
public import HexRealClosureTheory.BisectionRoots

public section

/-!
# Correctness of bisection frontiers

`Frontier.Roots` is the set of points covered by a frontier: its emitted roots together with the
roots of its head in its cells' open intervals, and `Frontier.Disjoint` says those intervals are
pairwise disjoint. `Frontier.Admissible` says every pending cell is a valid Sturm domain for the
head. Under a lawful coefficient interpretation, `Frontier.prepare?_admissible`,
`Frontier.advance?_admissible` and `traverse?_admissible` show it holds throughout, and under it
`Frontier.advance?_success`, `traverse?_success` and `Frontier.refine?_success` show every step of
the refinement succeeds.

`Frontier.prepare?_roots` shows an initial frontier covers exactly the roots in its interval, and
the `advance?` and `traverse?` lemmas show each step preserves the covered roots (`_roots`), keeps
emitted roots off the head (`_nonvanishing`) and distinct (`_distinct`), and keeps the intervals
disjoint (`_disjoint`); `Frontier.head_nonzero` shows the head stays nonzero.
`Frontier.refine?_spec` collects these for a prepared and refined interval, together with the node
bound `2 * (p.natDegree + 1)`.
-/

namespace Hex.RealClosure.Bisection
open HexPolyTheory.Interpret HexSturmTheory HexRealRootsTheory.Tarski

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

/-- Roots emitted so far together with active roots in the retained intervals. -/
@[expose] def Frontier.Roots (frontier : Frontier sign) (x : K) : Prop :=
  (∃ r ∈ frontier.removed, x = φ r) ∨
    (interpret φ hz frontier.head).IsRoot x ∧
      ∃ bounds ∈ frontier.cells.map (fun cell => (cell.lower, cell.upper)),
        InInterval (.finite (φ bounds.1)) (.finite (φ bounds.2)) x

/-- Distinct retained open intervals have no common point. -/
@[expose] def Frontier.Disjoint (frontier : Frontier sign) : Prop :=
  (frontier.cells.map (fun cell => (cell.lower, cell.upper))).Pairwise
    (fun a b => ∀ x : K, InInterval (.finite (φ a.1)) (.finite (φ a.2)) x →
      ¬ InInterval (.finite (φ b.1)) (.finite (φ b.2)) x)

/-- Every retained cell's finite open interval is an admissible query domain
for the frontier's current head. This invariant gives traversal success over
every ordered field. -/
@[expose] def Frontier.Admissible (frontier : Frontier sign) : Prop :=
  ∀ bounds ∈ frontier.cells.map (fun cell => (cell.lower, cell.upper)),
    Domain φ hz frontier.head (.finite bounds.1) (.finite bounds.2)

include hz h1 hs hm in
omit [NatCast E] [Neg E] [Inv E] [IsStrictOrderedRing K] in
/-- A cut keeps every admissible domain of the old head admissible for the
head after the cut, whether or not the cut lies inside it. -/
theorem Mode.transport_domain {p : DensePoly E} {point : E} (mode : Mode sign p point)
    {lower upper : Endpoint E} (domain : Domain φ hz p lower upper) :
    Domain φ hz mode.head lower upper := by
  cases mode with
  | regular _ => exact domain
  | root d =>
    exact ⟨d.quotient_nonzero φ hz h1 hs hm, d.squarefree φ hz h1 hs hm domain.2.1,
      domain.2.2.1, d.nonvanishing φ hz h1 hs hm _ domain.2.2.2.1,
      d.nonvanishing φ hz h1 hs hm _ domain.2.2.2.2⟩

/-- One step as a permutation of the retained cells: the two halves of the
selected cell, then every other cell with its endpoints and count unchanged. -/
theorem Frontier.advance?_cells (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after)) {next : Frontier sign}
    (accepted : frontier.advance? before selected after chosen = some next) :
    ∃ split, Bisection.bisect? sign frontier.head selected.lower selected.upper = some split ∧
      next.head = split.mode.head ∧
      next.removed.Perm (frontier.removed ++ split.mode.removed.toList) ∧
      (next.cells.map fun cell => (cell.lower, cell.upper, cell.count)).Perm
        ((selected.lower, midpoint selected.lower selected.upper, Sturm.countPrepared split.left) ::
          (midpoint selected.lower selected.upper, selected.upper, Sturm.countPrepared split.right) ::
            (cellsOf (before ++ after)).map fun cell => (cell.lower, cell.upper, cell.count)) := by
  obtain ⟨split, hsplit, hhead, hremoved, hcells⟩ :=
    frontier.advance?_result before selected after chosen accepted
  refine ⟨split, hsplit, hhead, hremoved, ?_⟩
  rw [hcells]
  simp only [cellsOf, List.filterMap_append, List.map_append]
  exact List.perm_middle.trans (List.perm_middle.cons _)

/-- The retained intervals after one step, up to order. -/
private theorem Frontier.advance?_bounds (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after)) {next : Frontier sign}
    (accepted : frontier.advance? before selected after chosen = some next) :
    ∃ split, Bisection.bisect? sign frontier.head selected.lower selected.upper = some split ∧
      next.head = split.mode.head ∧
      next.removed.Perm (frontier.removed ++ split.mode.removed.toList) ∧
      (next.cells.map (fun cell => (cell.lower, cell.upper))).Perm
        ([(selected.lower, midpoint selected.lower selected.upper),
          (midpoint selected.lower selected.upper, selected.upper)] ++
            (cellsOf (before ++ after)).map (fun cell => (cell.lower, cell.upper))) := by
  obtain ⟨split, hsplit, hhead, hremoved, hcells⟩ :=
    frontier.advance?_cells sign before selected after chosen accepted
  refine ⟨split, hsplit, hhead, hremoved, ?_⟩
  have pairs := hcells.map (fun t : E × E × Int => (t.1, t.2.1))
  simpa only [List.map_map, Function.comp_def, List.map_cons, List.cons_append,
    List.nil_append] using pairs

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- Every frontier's current head is semantically nonzero: it is the head of
the frontier's validated derivative chain. -/
theorem Frontier.head_nonzero (frontier : Frontier sign) :
    interpret φ hz frontier.head ≠ 0 := by
  have valid := prepared_domain φ hz ha hs hm sign hneg hzero h1 hn hi hnat hpos
    frontier.chain frontier.bound.1
  rw [frontier.bound.2] at valid
  exact valid.1

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- The initial frontier's one cell is the admissible prepared interval. -/
theorem Frontier.prepare?_admissible {p : DensePoly E} {lower upper : E}
    {frontier : Frontier sign} (accepted : Frontier.prepare? sign p lower upper = some frontier) :
    frontier.Admissible φ hz sign := by
  obtain ⟨head, _, _, coords⟩ := Frontier.prepare?_result accepted
  obtain ⟨domain, prepared, _⟩ := Frontier.prepare?_count accepted
  have bound := Sturm.prepare_eq_some _ _ _ _ _ prepared
  have valid := prepared_domain φ hz ha hs hm sign hneg hzero h1 hn hi hnat hpos domain bound.1
  rw [bound.2.1, bound.2.2.1, bound.2.2.2] at valid
  intro bounds member
  rw [coords, List.mem_singleton] at member
  subst member
  rw [head]
  exact valid

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- A step keeps every cell admissible for the new head. The two halves are
the split's prepared domains; every other cell keeps its admissible interval
through the cut, whether or not the cut is a root. -/
theorem Frontier.advance?_admissible (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after)) {next : Frontier sign}
    (accepted : frontier.advance? before selected after chosen = some next)
    (old : frontier.Admissible φ hz sign) : next.Admissible φ hz sign := by
  obtain ⟨split, _, hhead, _, hcoords⟩ :=
    frontier.advance?_bounds sign before selected after chosen accepted
  obtain ⟨leftDomain, rightDomain⟩ :=
    split.domains φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg
  have perm := (select_perm chosen).map (fun cell => (cell.lower, cell.upper))
  intro bounds member
  rw [hhead]
  have member := hcoords.mem_iff.mp member
  simp only [List.cons_append, List.nil_append, List.mem_cons] at member
  rcases member with rfl | rfl | member
  · exact leftDomain
  · exact rightDomain
  · exact split.mode.transport_domain φ hz h1 hs hm sign
      (old bounds (perm.mem_iff.mpr (List.mem_cons_of_mem _ member)))

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- Every selected native step of an admissible frontier succeeds: its chosen
cell supplies the domain of the split. -/
theorem Frontier.advance?_success (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after))
    (admissible : frontier.Admissible φ hz sign) :
    (frontier.advance? before selected after chosen).isSome = true := by
  rw [Frontier.advance?_isSome]
  have member : (selected.lower, selected.upper) ∈
      frontier.cells.map (fun cell => (cell.lower, cell.upper)) :=
    List.mem_map_of_mem ((select_perm chosen).mem_iff.mpr (List.mem_cons_self ..))
  exact bisect?_success φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg
    frontier.head selected.lower selected.upper (admissible _ member)

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- Admissibility holds through the entire traversal. -/
theorem traverse?_admissible (budget : Nat) (frontier : Frontier sign)
    {result : Frontier sign} (accepted : traverse? budget frontier = some result)
    (old : frontier.Admissible φ hz sign) : result.Admissible φ hz sign := by
  induction budget generalizing frontier with
  | zero =>
    simp only [traverse?, Option.some.injEq] at accepted
    subst result
    exact old
  | succ budget ih =>
    simp only [traverse?] at accepted
    split at accepted
    · simp only [Option.some.injEq] at accepted
      subst result
      exact old
    · rename_i before cell after hc
      cases hnext : frontier.advance? before cell after hc with
      | none => simp [hnext] at accepted
      | some next =>
        simp [hnext] at accepted
        exact ih next accepted (frontier.advance?_admissible φ hz h1 ha hs hm sign
          hzero hn hi hnat hpos hneg before cell after hc hnext old)

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- The entire finite traversal of an admissible frontier succeeds under the
shared coefficient interpretation. -/
theorem traverse?_success (budget : Nat) (frontier : Frontier sign)
    (admissible : frontier.Admissible φ hz sign) :
    (traverse? budget frontier).isSome = true := by
  induction budget generalizing frontier with
  | zero => rfl
  | succ budget ih =>
    simp only [traverse?]
    split
    · rfl
    · rename_i before cell after hc
      have total := frontier.advance?_success φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg
        before cell after hc admissible
      cases hnext : frontier.advance? before cell after hc with
      | none => simp [hnext] at total
      | some next =>
        simpa [hnext] using ih next (frontier.advance?_admissible φ hz h1 ha hs hm sign
          hzero hn hi hnat hpos hneg before cell after hc hnext admissible)

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- A checked step preserves every root represented by the frontier. This
uses the actual split and the transported intervals, including count-one cells. -/
theorem Frontier.advance?_roots (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after)) {next : Frontier sign}
    (accepted : frontier.advance? before selected after chosen = some next) (x : K) :
    frontier.Roots φ hz sign x ↔ next.Roots φ hz sign x := by
  obtain ⟨split, hsplit, hhead, hremoved, hcoords⟩ :=
    frontier.advance?_bounds sign before selected after chosen accepted
  have perm := (select_perm chosen).map (fun cell => (cell.lower, cell.upper))
  have hr := fun r => hremoved.mem_iff (a := r)
  have hc := fun b => hcoords.mem_iff (a := b)
  have intervals :
      (∃ bounds ∈ frontier.cells.map (fun cell => (cell.lower, cell.upper)),
        InInterval (.finite (φ bounds.1)) (.finite (φ bounds.2)) x) ↔
      InInterval (.finite (φ selected.lower)) (.finite (φ selected.upper)) x ∨
        ∃ bounds ∈ (cellsOf (before ++ after)).map (fun cell => (cell.lower, cell.upper)),
          InInterval (.finite (φ bounds.1)) (.finite (φ bounds.2)) x := by
    constructor
    · rintro ⟨bounds, hb, hx⟩
      have hm := perm.mem_iff.mp hb
      simp only [List.map_cons, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact Or.inl hx
      · exact Or.inr ⟨bounds, hm, hx⟩
    · rintro (hx | ⟨bounds, hb, hx⟩)
      · exact ⟨(selected.lower, selected.upper), perm.mem_iff.mpr (by simp), hx⟩
      · exact ⟨bounds, perm.mem_iff.mpr (by simp [hb]), hx⟩
  have partition := split.partition φ hz h1 hs hm ha hzero hn hi hnat hpos hneg x
  simp only [split.left_bound.2.1, split.right_bound.2.1,
    split.left_bound.2.2.1, split.left_bound.2.2.2,
    split.right_bound.2.2.1, split.right_bound.2.2.2, Endpoint.map] at partition
  have root := split.mode.roots φ hz h1 hs hm x
  simp only [Frontier.Roots, hhead, hr, hc, intervals,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Option.mem_toList]
  simp only [or_and_right, exists_or, exists_eq_left]
  simp only [Option.mem_def] at root partition
  constructor
  · rintro (old | ⟨hp, selected | pending⟩)
    · exact Or.inl (Or.inl old)
    · rcases partition.mp ⟨hp, selected⟩ with cut | left | right
      · exact Or.inl (Or.inr cut)
      · exact Or.inr ⟨left.1, Or.inl (Or.inl left.2)⟩
      · exact Or.inr ⟨right.1, Or.inl (Or.inr right.2)⟩
    · rcases root.mp hp with cut | active
      · exact Or.inl (Or.inr cut)
      · exact Or.inr ⟨active, Or.inr pending⟩
  · rintro ((old | cut) | ⟨active, (left | right) | pending⟩)
    · exact Or.inl old
    · have original := partition.mpr (Or.inl cut)
      exact Or.inr ⟨original.1, Or.inl original.2⟩
    · have original := partition.mpr (Or.inr (Or.inl ⟨active, left⟩))
      exact Or.inr ⟨original.1, Or.inl original.2⟩
    · have original := partition.mpr (Or.inr (Or.inr ⟨active, right⟩))
      exact Or.inr ⟨original.1, Or.inl original.2⟩
    · exact Or.inr ⟨root.mpr (Or.inr active), Or.inr pending⟩

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- Finite traversal preserves the complete frontier root coverage. -/
theorem traverse?_roots (budget : Nat) (frontier : Frontier sign) {result : Frontier sign}
    (accepted : traverse? budget frontier = some result) (x : K) :
    frontier.Roots φ hz sign x ↔ result.Roots φ hz sign x := by
  induction budget generalizing frontier with
  | zero =>
    simp only [traverse?, Option.some.injEq] at accepted
    subst result
    rfl
  | succ budget ih =>
    simp only [traverse?] at accepted
    split at accepted
    · simp only [Option.some.injEq] at accepted
      subst result
      rfl
    · rename_i before cell after hc
      cases hnext : frontier.advance? before cell after hc with
      | none => simp [hnext] at accepted
      | some next =>
        simp [hnext] at accepted
        exact (frontier.advance?_roots φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg
          before cell after hc hnext x).trans (ih next accepted)

omit [IsStrictOrderedRing K] in
/-- An accepted initial frontier contains exactly the original roots inside
its supplied open interval, with no removed points. -/
theorem Frontier.prepare?_roots {p : DensePoly E} {lower upper : E}
    {frontier : Frontier sign} (accepted : Frontier.prepare? sign p lower upper = some frontier)
    (x : K) : frontier.Roots φ hz sign x ↔
      (interpret φ hz p).IsRoot x ∧ InInterval (.finite (φ lower)) (.finite (φ upper)) x := by
  obtain ⟨head, removed, _, coords⟩ := Frontier.prepare?_result accepted
  simp [Frontier.Roots, head, removed, coords]

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- Once emitted, a coefficient root is excluded from every later active head. -/
theorem Frontier.advance?_nonvanishing (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after)) {next : Frontier sign}
    (accepted : frontier.advance? before selected after chosen = some next)
    (old : ∀ r ∈ frontier.removed, ¬ (interpret φ hz frontier.head).IsRoot (φ r)) :
    ∀ r ∈ next.removed, ¬ (interpret φ hz next.head).IsRoot (φ r) := by
  obtain ⟨split, _, hhead, hremoved, _⟩ :=
    frontier.advance?_result before selected after chosen accepted
  intro r hr
  replace hr := hremoved.mem_iff.mp hr
  rw [hhead]
  rcases List.mem_append.mp hr with earlier | emitted
  · intro active
    exact old r earlier ((split.mode.roots φ hz h1 hs hm (φ r)).mpr (Or.inr active))
  · have cut : r = midpoint selected.lower selected.upper :=
      split.mode.mem_removed r (by simpa only [Option.mem_toList, Option.mem_def] using emitted)
    subst r
    obtain ⟨left, _⟩ := split.domains φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg
    exact left.2.2.2.2

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- A successful traversal continues to exclude every emitted root. -/
theorem traverse?_nonvanishing (budget : Nat) (frontier : Frontier sign)
    {result : Frontier sign} (accepted : traverse? budget frontier = some result)
    (old : ∀ r ∈ frontier.removed, ¬ (interpret φ hz frontier.head).IsRoot (φ r)) :
    ∀ r ∈ result.removed, ¬ (interpret φ hz result.head).IsRoot (φ r) := by
  induction budget generalizing frontier with
  | zero =>
    simp only [traverse?, Option.some.injEq] at accepted
    subst result
    exact old
  | succ budget ih =>
    simp only [traverse?] at accepted
    split at accepted
    · simp only [Option.some.injEq] at accepted
      subst result
      exact old
    · rename_i before cell after hc
      cases hnext : frontier.advance? before cell after hc with
      | none => simp [hnext] at accepted
      | some next =>
        simp [hnext] at accepted
        exact ih next accepted (frontier.advance?_nonvanishing φ hz h1 ha hs hm sign
          hzero hn hi hnat hpos hneg before cell after hc hnext old)

include hz h1 hs hm in
omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A step emits no value equal to an earlier emitted value. This is semantic
inequality and does not assert equality laws on raw coefficient syntax. -/
theorem Frontier.advance?_distinct (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after)) {next : Frontier sign}
    (accepted : frontier.advance? before selected after chosen = some next)
    (excluded : ∀ r ∈ frontier.removed, ¬ (interpret φ hz frontier.head).IsRoot (φ r))
    (old : frontier.removed.Pairwise (fun a b => φ a ≠ φ b)) :
    next.removed.Pairwise (fun a b => φ a ≠ φ b) := by
  obtain ⟨split, _, _, hremoved, _⟩ :=
    frontier.advance?_result before selected after chosen accepted
  refine (hremoved.pairwise_iff (fun h e => h e.symm)).mpr ?_
  rw [List.pairwise_append]
  refine ⟨old, ?_, ?_⟩
  · cases split.mode.removed <;> simp
  · intro a ha b hb heq
    have member : b ∈ split.mode.removed := by
      simpa only [Option.mem_toList, Option.mem_def] using hb
    have root := (split.mode.roots φ hz h1 hs hm (φ b)).mpr (Or.inl ⟨b, member, rfl⟩)
    exact excluded a ha (heq.symm ▸ root)

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- Traversal preserves distinctness of the emitted mathematical values. -/
theorem traverse?_distinct (budget : Nat) (frontier : Frontier sign)
    {result : Frontier sign} (accepted : traverse? budget frontier = some result)
    (excluded : ∀ r ∈ frontier.removed, ¬ (interpret φ hz frontier.head).IsRoot (φ r))
    (old : frontier.removed.Pairwise (fun a b => φ a ≠ φ b)) :
    result.removed.Pairwise (fun a b => φ a ≠ φ b) := by
  induction budget generalizing frontier with
  | zero =>
    simp only [traverse?, Option.some.injEq] at accepted
    subst result
    exact old
  | succ budget ih =>
    simp only [traverse?] at accepted
    split at accepted
    · simp only [Option.some.injEq] at accepted
      subst result
      exact old
    · rename_i before cell after hc
      cases hnext : frontier.advance? before cell after hc with
      | none => simp [hnext] at accepted
      | some next =>
        simp [hnext] at accepted
        apply ih next accepted
        · exact frontier.advance?_nonvanishing φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg
            before cell after hc hnext excluded
        · exact frontier.advance?_distinct φ hz h1 hs hm sign
            before cell after hc hnext excluded old

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- A step preserves disjointness of the actual retained intervals. -/
theorem Frontier.advance?_disjoint (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after)) {next : Frontier sign}
    (accepted : frontier.advance? before selected after chosen = some next)
    (old : frontier.Disjoint φ sign) : next.Disjoint φ sign := by
  obtain ⟨split, _, _, _, hcoords⟩ :=
    frontier.advance?_bounds sign before selected after chosen accepted
  have perm := (select_perm chosen).map (fun cell => (cell.lower, cell.upper))
  have symm {a b : E × E}
      (h : ∀ x : K, InInterval (.finite (φ a.1)) (.finite (φ a.2)) x →
        ¬ InInterval (.finite (φ b.1)) (.finite (φ b.2)) x) :
      ∀ x : K, InInterval (.finite (φ b.1)) (.finite (φ b.2)) x →
        ¬ InInterval (.finite (φ a.1)) (.finite (φ a.2)) x := by
    intro x hb ha
    exact h x ha hb
  have original := old.perm perm symm
  simp only [List.map_cons, List.pairwise_cons] at original
  obtain ⟨against, remaining⟩ := original
  obtain ⟨leftDomain, rightDomain⟩ :=
    split.domains φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg
  have hl : φ selected.lower < φ (midpoint selected.lower selected.upper) := leftDomain.2.2.1
  have hu : φ (midpoint selected.lower selected.upper) < φ selected.upper := rightDomain.2.2.1
  unfold Frontier.Disjoint
  refine (hcoords.pairwise_iff symm).mpr ?_
  simp only [List.cons_append, List.nil_append, List.pairwise_cons]
  refine ⟨?_, ?_, remaining⟩
  · intro bounds hb x hx hy
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · simp only [inInterval_iff] at hx hy
      exact lt_asymm hx.2 hy.1
    · apply against bounds hb x
      · simp only [inInterval_iff] at hx ⊢
        exact ⟨hx.1, hx.2.trans hu⟩
      · exact hy
  · intro bounds hb x hx hy
    apply against bounds hb x
    · simp only [inInterval_iff] at hx ⊢
      exact ⟨hl.trans hx.1, hx.2⟩
    · exact hy

omit [IsStrictOrderedRing K] in
/-- The values an item position occupies: its open interval or its point. -/
@[expose] def Occupies : (E × E) ⊕ E → K → Prop
  | .inl bounds, x => InInterval (.finite (φ bounds.1)) (.finite (φ bounds.2)) x
  | .inr v, x => x = φ v

omit [IsStrictOrderedRing K] in
/-- Every position lies strictly to the left of each later position. -/
@[expose] def Frontier.Ordered (frontier : Frontier sign) : Prop :=
  (frontier.items.map Item.position).Pairwise
    (fun a b => ∀ x y, Occupies φ a x → Occupies φ b y → x < y)

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- A step keeps the positions in increasing order: the two halves and the
cut point lie inside the selected cell, in that order. -/
theorem Frontier.advance?_ordered (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after)) {next : Frontier sign}
    (accepted : frontier.advance? before selected after chosen = some next)
    (old : frontier.Ordered φ sign) : next.Ordered φ sign := by
  obtain ⟨split, hs', positions⟩ :=
    frontier.advance?_position before selected after chosen accepted
  obtain ⟨leftDomain, rightDomain⟩ :=
    split.domains φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg
  have hl : φ selected.lower < φ (midpoint selected.lower selected.upper) := leftDomain.2.2.1
  have hu : φ (midpoint selected.lower selected.upper) < φ selected.upper := rightDomain.2.2.1
  let R : (E × E) ⊕ E → (E × E) ⊕ E → Prop :=
    fun a b => ∀ x y, Occupies φ a x → Occupies φ b y → x < y
  let S : (E × E) ⊕ E := .inl (selected.lower, selected.upper)
  have inside {c : (E × E) ⊕ E}
      (hc : c = .inl (selected.lower, midpoint selected.lower selected.upper) ∨ c ∈ split.mode.removed.toList.map .inr ∨
        c = .inl (midpoint selected.lower selected.upper, selected.upper)) :
      ∀ x, Occupies φ c x → Occupies φ S x := by
    intro x hx
    rcases hc with rfl | hc | rfl
    · simp only [Occupies, inInterval_iff] at hx ⊢
      exact ⟨hx.1, hx.2.trans hu⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
      have := split.mode.mem_removed r (by simpa using hr)
      subst this
      simp only [Occupies, inInterval_iff] at hx ⊢
      subst hx
      exact ⟨hl, hu⟩
    · simp only [Occupies, inInterval_iff] at hx ⊢
      exact ⟨hl.trans hx.1, hx.2⟩
  have below {b c : (E × E) ⊕ E} (hb : R b S) (hc : ∀ x, Occupies φ c x → Occupies φ S x) :
      R b c := fun x y hx hy => hb x y hx (hc y hy)
  have above {b c : (E × E) ⊕ E} (hb : R S b) (hc : ∀ x, Occupies φ c x → Occupies φ S x) :
      R c b := fun x y hx hy => hb x y (hc x hx) hy
  have point {q : (E × E) ⊕ E} (hq : q ∈ split.mode.removed.toList.map .inr) :
      ∀ x, Occupies φ q x → x = φ (midpoint selected.lower selected.upper) := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    have := split.mode.mem_removed r (by simpa using hr)
    subst this
    exact hx
  have original : (frontier.items.map Item.position).Pairwise R := old
  rw [select_eq chosen] at original
  simp only [List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons,
    List.mem_cons, forall_eq_or_imp] at original
  obtain ⟨hB, ⟨hSA, hA⟩, cross⟩ := original
  unfold Frontier.Ordered
  rw [positions]
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons]
  refine ⟨hB, ⟨?_, ⟨?_, ⟨?_, hA⟩, ?_⟩⟩, ?_⟩
  · rintro c (hc | rfl | hc)
    · intro x y hx hy
      rw [point hc y hy]
      simp only [Occupies, inInterval_iff] at hx
      exact hx.2
    · intro x y hx hy
      simp only [Occupies, inInterval_iff] at hx hy
      exact hx.2.trans hy.1
    · exact above (hSA c hc) (inside (Or.inl rfl))
  · cases h : split.mode.removed <;> simp
  · intro c hc
    exact above (hSA c hc) (inside (Or.inr (Or.inr rfl)))
  · rintro q hq c (rfl | hc)
    · intro x y hx hy
      rw [point hq x hx]
      simp only [Occupies, inInterval_iff] at hy
      exact hy.1
    · exact above (hSA c hc) (inside (Or.inr (Or.inl hq)))
  · intro b hb
    have hS := (cross b hb).1
    rintro c (rfl | (hc | rfl | hc))
    · exact below hS (inside (Or.inl rfl))
    · exact below hS (inside (Or.inr (Or.inl hc)))
    · exact below hS (inside (Or.inr (Or.inr rfl)))
    · exact (cross b hb).2 c hc

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- Increasing position order holds through the entire traversal. -/
theorem traverse?_ordered (budget : Nat) (frontier : Frontier sign)
    {result : Frontier sign} (accepted : traverse? budget frontier = some result)
    (old : frontier.Ordered φ sign) : result.Ordered φ sign := by
  induction budget generalizing frontier with
  | zero =>
    simp only [traverse?, Option.some.injEq] at accepted
    subst result
    exact old
  | succ budget ih =>
    simp only [traverse?] at accepted
    split at accepted
    · simp only [Option.some.injEq] at accepted
      subst result
      exact old
    · rename_i before cell after hc
      cases hnext : frontier.advance? before cell after hc with
      | none => simp [hnext] at accepted
      | some next =>
        simp [hnext] at accepted
        exact ih next accepted (frontier.advance?_ordered φ hz h1 ha hs hm sign
          hzero hn hi hnat hpos hneg before cell after hc hnext old)

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- Disjoint retained intervals remain disjoint through the entire traversal. -/
theorem traverse?_disjoint (budget : Nat) (frontier : Frontier sign)
    {result : Frontier sign} (accepted : traverse? budget frontier = some result)
    (old : frontier.Disjoint φ sign) : result.Disjoint φ sign := by
  induction budget generalizing frontier with
  | zero =>
    simp only [traverse?, Option.some.injEq] at accepted
    subst result
    exact old
  | succ budget ih =>
    simp only [traverse?] at accepted
    split at accepted
    · simp only [Option.some.injEq] at accepted
      subst result
      exact old
    · rename_i before cell after hc
      cases hnext : frontier.advance? before cell after hc with
      | none => simp [hnext] at accepted
      | some next =>
        simp [hnext] at accepted
        exact ih next accepted (frontier.advance?_disjoint φ hz h1 ha hs hm sign
          hzero hn hi hnat hpos hneg before cell after hc hnext old)

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- The capped entry point succeeds on every admissible frontier under the
shared coefficient interpretation. -/
theorem Frontier.refine?_success (frontier : Frontier sign)
    (admissible : frontier.Admissible φ hz sign) :
    frontier.refine?.isSome = true :=
  traverse?_success φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg _ frontier admissible

include hz h1 ha hs hm hzero hn hi hnat hpos hneg in
/-- Preparing and refining a finite interval preserves exactly its original
roots, within the fixed node allowance. Emitted values are distinct and
excluded from the current head; retained intervals are disjoint; positions are in increasing order. -/
theorem Frontier.refine?_spec {p : DensePoly E} {lower upper : E}
    {initial result : Frontier sign}
    (prepared : Frontier.prepare? sign p lower upper = some initial)
    (refined : initial.refine? = some result) :
    result.nodes ≤ 2 * (p.natDegree + 1) ∧
    (∀ x : K, result.Roots φ hz sign x ↔
      (interpret φ hz p).IsRoot x ∧ InInterval (.finite (φ lower)) (.finite (φ upper)) x) ∧
    result.removed.Pairwise (fun a b => φ a ≠ φ b) ∧
    (∀ r ∈ result.removed, ¬ (interpret φ hz result.head).IsRoot (φ r)) ∧
    result.Disjoint φ sign ∧ result.Ordered φ sign ∧
    (select result.items = none ∨ result.nodes = 2 * (p.natDegree + 1)) := by
  obtain ⟨head, removed, nodes, coords⟩ := Frontier.prepare?_result prepared
  have excluded : ∀ r ∈ initial.removed, ¬ (interpret φ hz initial.head).IsRoot (φ r) := by
    simp [removed]
  have distinct : initial.removed.Pairwise (fun a b => φ a ≠ φ b) := by simp [removed]
  have disjoint : initial.Disjoint φ sign := by simp [Frontier.Disjoint, coords]
  have ordered : initial.Ordered φ sign := by
    simp [Frontier.Ordered, Frontier.prepare?_position prepared]
  have trace : traverse? (2 * (initial.head.natDegree + 1)) initial = some result := refined
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [head, nodes, Nat.zero_add] using traverse?_nodes _ initial trace
  · intro x
    exact (traverse?_roots φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg _ initial trace x).symm.trans
      (Frontier.prepare?_roots φ hz sign prepared x)
  · exact traverse?_distinct φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg _ initial trace excluded distinct
  · exact traverse?_nonvanishing φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg _ initial trace excluded
  · exact traverse?_disjoint φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg _ initial trace disjoint
  · exact traverse?_ordered φ hz h1 ha hs hm sign hzero hn hi hnat hpos hneg _ initial trace ordered
  · simpa only [head, nodes, Nat.zero_add] using traverse?_stopped _ initial trace

end Hex.RealClosure.Bisection

/-- info: 'Hex.RealClosure.Bisection.Mode.transport_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Mode.transport_domain
/-- info: 'Hex.RealClosure.Bisection.Frontier.prepare?_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Frontier.prepare?_admissible
/-- info: 'Hex.RealClosure.Bisection.Frontier.advance?_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Frontier.advance?_admissible
/-- info: 'Hex.RealClosure.Bisection.traverse?_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.traverse?_admissible
/-- info: 'Hex.RealClosure.Bisection.Frontier.advance?_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Frontier.advance?_success
/-- info: 'Hex.RealClosure.Bisection.traverse?_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.traverse?_success

/-- info: 'Hex.RealClosure.Bisection.Frontier.advance?_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Frontier.advance?_roots
/-- info: 'Hex.RealClosure.Bisection.traverse?_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.traverse?_roots
/-- info: 'Hex.RealClosure.Bisection.Frontier.prepare?_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Frontier.prepare?_roots
/-- info: 'Hex.RealClosure.Bisection.Frontier.advance?_nonvanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Frontier.advance?_nonvanishing

/-- info: 'Hex.RealClosure.Bisection.traverse?_nonvanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.traverse?_nonvanishing
/-- info: 'Hex.RealClosure.Bisection.Frontier.advance?_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Frontier.advance?_distinct
/-- info: 'Hex.RealClosure.Bisection.traverse?_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.traverse?_distinct

/-- info: 'Hex.RealClosure.Bisection.Frontier.advance?_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Frontier.advance?_disjoint

/-- info: 'Hex.RealClosure.Bisection.Frontier.head_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Frontier.head_nonzero

/-- info: 'Hex.RealClosure.Bisection.traverse?_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.traverse?_disjoint

/-- info: 'Hex.RealClosure.Bisection.Frontier.refine?_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Frontier.refine?_success

/-- info: 'Hex.RealClosure.Bisection.Frontier.refine?_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Frontier.refine?_spec
