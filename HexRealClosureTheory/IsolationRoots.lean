/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.IsolationRoots
public import HexRealClosureTheory.Isolation
public import HexRealClosureTheory.BisectionCounts
public import HexSignDetTheory.RootList
public import HexSignDetTheory.ThomRoots

public section

/-!
# Root coverage of finite real-root isolation

Over a real closed field, the points and root descriptors emitted by `Isolation.complete?` are
exactly the real roots of the input, each once. `Output.values` gives the real values of an
output. `completeCell_spec`, `completeCells_coverage` and `completeCells_nodup` treat the
bisection cells, `Route.complete_coverage` a whole route, and `Completion.coverage` and
`Completion.nodup` a successful isolation result. `complete?_none_invalid` shows that an absent
result only occurs for a zero or non-square-free input.
-/

namespace Hex.RealClosure.Isolation
open HexPolyTheory.Interpret HexRealRootsTheory.Tarski

variable {E : Type u} {K : Type v} {Ctx : Type w} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Sub E] [Mul E] [NatCast E] [Neg E] [Inv E] [DecidableEq Ctx]
variable [Field K] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K]
variable (φ : E → K) (hz : ∀ a, φ a = 0 ↔ a = 0)
variable (h1 : φ 1 = 1) (ha : ∀ a b, φ (a + b) = φ a + φ b)
variable (hs : ∀ a b, φ (a - b) = φ a - φ b)
variable (hm : ∀ a b, φ (a * b) = φ a * φ b)
variable (hnat : ∀ n : Nat, φ (n : E) = (n : K))
variable {sign : E → Int} (hsign : ∀ a, sign a = (SignType.sign (φ a) : Int))
variable (hn : ∀ a, φ (-a) = -φ a) (hi : ∀ a, φ a⁻¹ = (φ a)⁻¹)

include hz h1 ha hs hm hnat hsign hn hi in
/-- A completed absent domain cannot have a nonzero squarefree mathematical
head. In particular, a failed capped refinement on a valid domain is never
silently reported as absent. -/
theorem complete?_none_invalid {context : Ctx} (p : DensePoly E)
    (absent : complete? sign context p = .ok none) :
    interpret φ hz p = 0 ∨ ¬ Squarefree (interpret φ hz p) := by
  by_contra invalid
  have nonzero : interpret φ hz p ≠ 0 := by
    intro zero
    exact invalid (Or.inl zero)
  have squarefree : Squarefree (interpret φ hz p) := by
    by_contra notSimple
    exact invalid (Or.inr notSimple)
  have total := search?_success φ hz h1 ha hs hm sign hsign hn hi hnat p
    nonzero squarefree
  rw [complete?_none_search absent] at total
  cases total

variable [IsRealClosed K]

/-- Interpret both actual isolation output forms in the same ambient field. -/
@[expose] noncomputable def Root.value {context : Ctx} : Root sign context → K
  | .point x => φ x
  | .selected d => d.root φ hz h1 ha hs hm hnat hsign

/-- Mathematical values of the actual emitted roots, in output order. -/
@[expose] noncomputable def Output.values {context : Ctx} (roots : Output sign context) : List K :=
  roots.roots.map (Root.value φ hz h1 ha hs hm hnat hsign)

include hz h1 ha hs hm hnat hsign hn hi in
/-- If `buildRoots` accepts `head` between `lower` and `upper` with descriptors `out`, then `x` is
the root of a descriptor in `out` exactly when `x` is a root of the interpreted `head` lying in
`InInterval` of the interpreted endpoints. -/
private theorem enumeration_coverage {context : Ctx} {head : DensePoly E}
    {lower upper : Endpoint E} {out : List (SignDet.Descriptor E Ctx sign context)}
    (accepted : SignDet.Descriptor.buildRoots sign context head lower upper = .ok (some out))
    (x : K) :
    x ∈ out.map (fun d => d.root φ hz h1 ha hs hm hnat hsign) ↔
      (interpret φ hz head).IsRoot x ∧ InInterval (lower.map φ) (upper.map φ) x := by
  have coverage := SignDet.Descriptor.buildRoots_coverage φ hz h1 ha hs hm hnat hsign accepted
  have nonzero := (SignDet.Descriptor.buildRoots_domain φ hz h1 ha hs hm hnat hsign hn hi accepted).1
  rw [← coverage.1 x, mem_rootsIn_iff _ nonzero]
  rfl

include hz h1 ha hs hm hnat hsign hn hi in
omit [IsRealClosed K] in
/-- An admissible retained domain eliminates the absent enumeration result. -/
theorem cell_enumeration_present (context : Ctx) {head : DensePoly E}
    (cell : Bisection.Cell sign head)
    (valid : HexSturmTheory.Domain φ hz head (.finite cell.lower) (.finite cell.upper)) :
    SignDet.Descriptor.buildRoots sign context head (.finite cell.lower) (.finite cell.upper) ≠ .ok none := by
  intro absent
  exact (SignDet.Descriptor.buildRoots_none_iff φ hz h1 ha hs hm hnat hsign hn hi
    context head (.finite cell.lower) (.finite cell.upper)).mp absent valid

omit [IsRealClosed K] in
include hz h1 ha hs hm hnat hsign hn hi in
/-- Whole-line domain validity eliminates the absent enumeration result. -/
theorem Whole.enumeration_present (context : Ctx) {p : DensePoly E} (whole : Whole sign p) :
    SignDet.Descriptor.buildRoots sign context whole.domain.head
      whole.domain.lower whole.domain.upper ≠ .ok none := by
  have valid := whole.domain_valid φ hz h1 ha hs hm sign hsign hn hi hnat
  intro absent
  apply (SignDet.Descriptor.buildRoots_none_iff φ hz h1 ha hs hm hnat hsign hn hi
    context whole.domain.head whole.domain.lower whole.domain.upper).mp absent
  simpa only [whole.bound.2.1, whole.bound.2.2.1, whole.bound.2.2.2] using valid

include hz h1 ha hs hm hnat hsign hn hi in
/-- Count-zero cells of a valid cell are empty, count-one descriptors select
their unique root without derivatives, and unresolved enumeration covers every
root once. -/
theorem completeCell_spec (context : Ctx) {head : DensePoly E}
    (chain : Sturm.PreparedDomain E) (cell : Bisection.Cell sign head)
    (valid : cell.Valid φ hz sign)
    {out : List (SignDet.Descriptor E Ctx sign context)}
    (accepted : completeCell context chain cell = .ok out) :
    (∀ x : K, x ∈ out.map (fun d => d.root φ hz h1 ha hs hm hnat hsign) ↔
      (interpret φ hz head).IsRoot x ∧
        InInterval (.finite (φ cell.lower)) (.finite (φ cell.upper)) x) ∧
      (out.map fun d => d.root φ hz h1 ha hs hm hnat hsign).Nodup := by
  have nonzero := valid.1.1
  by_cases empty : cell.count = 0
  · have output : out = [] := by simpa only [completeCell, empty, ↓reduceIte, Except.ok.injEq] using accepted.symm
    subst out
    have card := valid.2
    have hcard : (rootsIn (interpret φ hz head) (.finite (φ cell.lower))
        (.finite (φ cell.upper))).card = 0 := by
      exact_mod_cast card.symm.trans empty
    have noRoots := Finset.card_eq_zero.mp hcard
    refine ⟨?_, by simp⟩
    intro x
    constructor
    · simp
    · intro root
      have member := (mem_rootsIn_iff _ nonzero _ _ x).mpr root
      simp [noRoots] at member
  · by_cases single : cell.count = 1
    · let raw : SignDet.RawDescriptor E Ctx :=
        ⟨context, head, .finite cell.lower, .finite cell.upper, [], []⟩
      cases prepared : chain.withEndpoints? (.finite cell.lower) (.finite cell.upper) with
      | none => simp [completeCell, single, prepared] at accepted
      | some domain =>
      cases built : SignDet.buildPrepared context domain [] with
      | error error => simp [completeCell, single, prepared, built] at accepted
      | ok replay =>
        cases restored : SignDet.Descriptor.ofReplay? sign context raw replay.val with
        | none => simp [completeCell, single, prepared, built, raw, restored] at accepted
        | some descriptor =>
          have output : out = [descriptor] := by
            simpa [completeCell, single, prepared, built, raw, restored] using accepted.symm
          subst out
          have binding := SignDet.Descriptor.ofReplay_raw restored
          refine ⟨?_, by simp⟩
          intro x
          simp only [List.map_cons, List.map_nil, List.mem_singleton]
          constructor
          · intro same
            subst x
            have root := (descriptor.root_spec φ hz h1 ha hs hm hnat hsign).1
            rw [binding] at root
            exact (mem_rootsIn_iff _ nonzero _ _ _).mp root
          · intro root
            apply descriptor.root_unique φ hz h1 ha hs hm hnat hsign x
            · rw [binding]
              exact (mem_rootsIn_iff _ nonzero _ _ x).mpr root
            · simp [binding, raw, SignDet.RawDescriptor.queries, SignDet.signsAt]
    · cases produced : SignDet.Descriptor.buildRoots sign context head
        (.finite cell.lower) (.finite cell.upper) with
      | error error => simp [completeCell, empty, single, produced] at accepted
      | ok result =>
        cases result with
        | none => simp [completeCell, empty, single, produced] at accepted
        | some roots =>
          have output : out = roots := by
            simpa only [completeCell, empty, single, ↓reduceIte, produced, Except.ok.injEq] using accepted.symm
          subst out
          exact ⟨fun x => by
            simpa only [Endpoint.map] using
              enumeration_coverage φ hz h1 ha hs hm hnat hsign hn hi produced x,
            (SignDet.Descriptor.buildRoots_coverage φ hz h1 ha hs hm hnat hsign produced).2⟩

include hz h1 ha hs hm hnat hsign hn hi in
/-- Completion of valid cells covers every emitted point and the union of every
actual retained open cell. -/
theorem completeItems_coverage (context : Ctx) {head : DensePoly E}
    (chain : Sturm.PreparedDomain E) (items : List (Bisection.Item sign head))
    (valid : ∀ cell ∈ Bisection.cellsOf items, cell.Valid φ hz sign)
    {out : List (Root sign context)}
    (accepted : completeItems context chain items = .ok out) (x : K) :
    x ∈ out.map (Root.value φ hz h1 ha hs hm hnat hsign) ↔
      (∃ r ∈ Bisection.pointsOf items, x = φ r) ∨
        ∃ cell ∈ Bisection.cellsOf items, (interpret φ hz head).IsRoot x ∧
          InInterval (.finite (φ cell.lower)) (.finite (φ cell.upper)) x := by
  induction items generalizing out with
  | nil =>
    have empty : out = [] := by simpa only [completeItems, Except.ok.injEq] using accepted.symm
    simp [empty, Bisection.pointsOf, Bisection.cellsOf]
  | cons item items ih =>
    cases item with
    | point v =>
      cases rest : completeItems context chain items with
      | error error => simp [completeItems, rest] at accepted
      | ok tail =>
        have output : out = .point v :: tail := by
          simpa only [completeItems, rest, Except.ok.injEq] using accepted.symm
        subst output
        rw [List.map_cons, List.mem_cons, ih (by simpa [Bisection.cellsOf, Bisection.Item.cell?]
          using valid) rest]
        simp only [Bisection.pointsOf, Bisection.cellsOf, List.filterMap_cons,
          Bisection.Item.point?, Bisection.Item.cell?, List.mem_cons, Root.value]
        constructor
        · rintro (rfl | ⟨r, hr, rfl⟩ | other)
          · exact Or.inl ⟨v, Or.inl rfl, rfl⟩
          · exact Or.inl ⟨r, Or.inr hr, rfl⟩
          · exact Or.inr other
        · rintro (⟨r, rfl | hr, rfl⟩ | other)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨r, hr, rfl⟩)
          · exact Or.inr (Or.inr other)
    | cell cell =>
      have valid : cell.Valid φ hz sign ∧ ∀ c ∈ Bisection.cellsOf items, c.Valid φ hz sign := by
        simpa [Bisection.cellsOf, Bisection.Item.cell?] using valid
      cases produced : completeCell context chain cell with
      | error error => simp [completeItems, produced] at accepted
      | ok roots =>
        cases rest : completeItems context chain items with
        | error error => simp [completeItems, produced, rest] at accepted
        | ok tail =>
          have output : out = roots.map .selected ++ tail := by
            simpa only [completeItems, produced, rest, Except.ok.injEq] using accepted.symm
          subst output
          have cellRoots := (completeCell_spec φ hz h1 ha hs hm hnat hsign hn hi context chain cell
            valid.1 produced).1 x
          rw [List.map_append, List.mem_append, List.map_map, ih valid.2 rest]
          simp only [Function.comp_def, Root.value] at cellRoots ⊢
          rw [cellRoots]
          simp only [Bisection.pointsOf, Bisection.cellsOf, List.filterMap_cons,
            Bisection.Item.point?, Bisection.Item.cell?, List.mem_cons]
          constructor
          · rintro (root | points | ⟨other, member, root⟩)
            · exact Or.inr ⟨cell, Or.inl rfl, root⟩
            · exact Or.inl points
            · exact Or.inr ⟨other, Or.inr member, root⟩
          · rintro (points | ⟨other, rfl | member, root⟩)
            · exact Or.inr (Or.inl points)
            · exact Or.inl root
            · exact Or.inr (Or.inr ⟨other, member, root⟩)

include hz h1 ha hs hm hnat hsign in
/-- Every completed cell lists its roots in strictly increasing order. -/
theorem completeCell_sorted (context : Ctx) {head : DensePoly E}
    (chain : Sturm.PreparedDomain E) (cell : Bisection.Cell sign head)
    {out : List (SignDet.Descriptor E Ctx sign context)}
    (accepted : completeCell context chain cell = .ok out) :
    (out.map fun d => d.root φ hz h1 ha hs hm hnat hsign).Pairwise (· < ·) := by
  by_cases empty : cell.count = 0
  · have output : out = [] := by
      simpa only [completeCell, empty, ↓reduceIte, Except.ok.injEq] using accepted.symm
    simp [output]
  · by_cases single : cell.count = 1
    · let raw : SignDet.RawDescriptor E Ctx :=
        ⟨context, head, .finite cell.lower, .finite cell.upper, [], []⟩
      cases prepared : chain.withEndpoints? (.finite cell.lower) (.finite cell.upper) with
      | none => simp [completeCell, single, prepared] at accepted
      | some domain =>
      cases built : SignDet.buildPrepared context domain [] with
      | error error => simp [completeCell, single, prepared, built] at accepted
      | ok replay =>
        cases restored : SignDet.Descriptor.ofReplay? sign context raw replay.val with
        | none => simp [completeCell, single, prepared, built, raw, restored] at accepted
        | some descriptor =>
          have output : out = [descriptor] := by
            simpa [completeCell, single, prepared, built, raw, restored] using accepted.symm
          simp [output]
    · cases produced : SignDet.Descriptor.buildRoots sign context head
        (.finite cell.lower) (.finite cell.upper) with
      | error error => simp [completeCell, empty, single, produced] at accepted
      | ok result =>
        cases result with
        | none => simp [completeCell, empty, single, produced] at accepted
        | some roots =>
          have output : out = roots := by
            simpa only [completeCell, empty, single, ↓reduceIte, produced, Except.ok.injEq] using
              accepted.symm
          subst out
          exact SignDet.Descriptor.buildRoots_ordered φ hz h1 ha hs hm hnat hsign produced

include hz h1 ha hs hm hnat hsign hn hi in
/-- Every completed root of a cell lies in its open interval. -/
private theorem completeCell_inside (context : Ctx) {head : DensePoly E}
    (chain : Sturm.PreparedDomain E) (cell : Bisection.Cell sign head)
    {out : List (SignDet.Descriptor E Ctx sign context)}
    (accepted : completeCell context chain cell = .ok out) {x : K}
    (member : x ∈ out.map (fun d => d.root φ hz h1 ha hs hm hnat hsign)) :
    InInterval (.finite (φ cell.lower)) (.finite (φ cell.upper)) x := by
  by_cases empty : cell.count = 0
  · have output : out = [] := by
      simpa only [completeCell, empty, ↓reduceIte, Except.ok.injEq] using accepted.symm
    simp [output] at member
  · by_cases single : cell.count = 1
    · let raw : SignDet.RawDescriptor E Ctx :=
        ⟨context, head, .finite cell.lower, .finite cell.upper, [], []⟩
      cases prepared : chain.withEndpoints? (.finite cell.lower) (.finite cell.upper) with
      | none => simp [completeCell, single, prepared] at accepted
      | some domain =>
      cases built : SignDet.buildPrepared context domain [] with
      | error error => simp [completeCell, single, prepared, built] at accepted
      | ok replay =>
        cases restored : SignDet.Descriptor.ofReplay? sign context raw replay.val with
        | none => simp [completeCell, single, prepared, built, raw, restored] at accepted
        | some descriptor =>
          have output : out = [descriptor] := by
            simpa [completeCell, single, prepared, built, raw, restored] using accepted.symm
          subst out
          have binding := SignDet.Descriptor.ofReplay_raw restored
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at member
          subst x
          have root := (descriptor.root_spec φ hz h1 ha hs hm hnat hsign).1
          rw [binding] at root
          exact ((mem_rootsIn _ _ _ _).mp root).2
    · cases produced : SignDet.Descriptor.buildRoots sign context head
        (.finite cell.lower) (.finite cell.upper) with
      | error error => simp [completeCell, empty, single, produced] at accepted
      | ok result =>
        cases result with
        | none => simp [completeCell, empty, single, produced] at accepted
        | some roots =>
          have output : out = roots := by
            simpa only [completeCell, empty, single, ↓reduceIte, produced, Except.ok.injEq] using
              accepted.symm
          subst out
          simpa only [Endpoint.map] using
            ((enumeration_coverage φ hz h1 ha hs hm hnat hsign hn hi produced x).mp member).2

include hz h1 ha hs hm hnat hsign hn hi in
/-- Every completed value is an emitted point or lies in a retained cell. -/
private theorem completeItems_inside (context : Ctx) {head : DensePoly E}
    (chain : Sturm.PreparedDomain E) (items : List (Bisection.Item sign head))
    {out : List (Root sign context)}
    (accepted : completeItems context chain items = .ok out) {x : K}
    (member : x ∈ out.map (Root.value φ hz h1 ha hs hm hnat hsign)) :
    (∃ r ∈ Bisection.pointsOf items, x = φ r) ∨
      ∃ cell ∈ Bisection.cellsOf items,
        InInterval (.finite (φ cell.lower)) (.finite (φ cell.upper)) x := by
  induction items generalizing out with
  | nil =>
    have empty : out = [] := by simpa only [completeItems, Except.ok.injEq] using accepted.symm
    simp [empty] at member
  | cons item items ih =>
    cases item with
    | point v =>
      cases rest : completeItems context chain items with
      | error error => simp [completeItems, rest] at accepted
      | ok tail =>
        have output : out = .point v :: tail := by
          simpa only [completeItems, rest, Except.ok.injEq] using accepted.symm
        subst output
        simp only [List.map_cons, List.mem_cons, Root.value] at member
        simp only [Bisection.pointsOf, Bisection.cellsOf, List.filterMap_cons,
          Bisection.Item.point?, Bisection.Item.cell?, List.mem_cons]
        rcases member with rfl | member
        · exact Or.inl ⟨v, Or.inl rfl, rfl⟩
        · rcases ih rest member with ⟨r, hr, rfl⟩ | other
          · exact Or.inl ⟨r, Or.inr hr, rfl⟩
          · exact Or.inr other
    | cell cell =>
      cases produced : completeCell context chain cell with
      | error error => simp [completeItems, produced] at accepted
      | ok roots =>
        cases rest : completeItems context chain items with
        | error error => simp [completeItems, produced, rest] at accepted
        | ok tail =>
          have output : out = roots.map .selected ++ tail := by
            simpa only [completeItems, produced, rest, Except.ok.injEq] using accepted.symm
          subst output
          rw [List.map_append, List.mem_append, List.map_map] at member
          simp only [Bisection.pointsOf, Bisection.cellsOf, List.filterMap_cons,
            Bisection.Item.point?, Bisection.Item.cell?, List.mem_cons]
          rcases member with member | member
          · exact Or.inr ⟨cell, Or.inl rfl, completeCell_inside φ hz h1 ha hs hm hnat hsign hn hi
              context chain cell produced (by simpa only [Function.comp_def, Root.value] using member)⟩
          · rcases ih rest member with points | ⟨other, present, inside⟩
            · exact Or.inl points
            · exact Or.inr ⟨other, Or.inr present, inside⟩

include hz h1 ha hs hm hnat hsign hn hi in
/-- Every completed value occupies one of the completed positions. -/
private theorem completeItems_occupied (context : Ctx) {head : DensePoly E}
    (chain : Sturm.PreparedDomain E) (items : List (Bisection.Item sign head))
    {out : List (Root sign context)}
    (accepted : completeItems context chain items = .ok out) {x : K}
    (member : x ∈ out.map (Root.value φ hz h1 ha hs hm hnat hsign)) :
    ∃ q ∈ items.map Bisection.Item.position, Bisection.Occupies φ q x := by
  rcases completeItems_inside φ hz h1 ha hs hm hnat hsign hn hi context chain items accepted
    member with ⟨r, hr, rfl⟩ | ⟨cell, present, inside⟩
  · obtain ⟨item, hitem, hpoint⟩ := List.mem_filterMap.mp hr
    cases item with
    | cell _ => simp [Bisection.Item.point?] at hpoint
    | point v =>
      simp only [Bisection.Item.point?, Option.some.injEq] at hpoint
      subst hpoint
      exact ⟨.inr v, List.mem_map_of_mem hitem, rfl⟩
  · obtain ⟨item, hitem, hcell⟩ := List.mem_filterMap.mp present
    cases item with
    | point _ => simp [Bisection.Item.cell?] at hcell
    | cell c =>
      simp only [Bisection.Item.cell?, Option.some.injEq] at hcell
      subst hcell
      exact ⟨.inl (c.lower, c.upper), List.mem_map_of_mem hitem, inside⟩

include hz h1 ha hs hm hnat hsign hn hi in
/-- Completion of a frontier whose positions are in increasing order lists
every value in strictly increasing order. -/
theorem completeItems_sorted (context : Ctx) {head : DensePoly E}
    (chain : Sturm.PreparedDomain E) (items : List (Bisection.Item sign head))
    {out : List (Root sign context)}
    (accepted : completeItems context chain items = .ok out)
    (ordered : (items.map Bisection.Item.position).Pairwise
      (fun a b => ∀ x y, Bisection.Occupies φ a x → Bisection.Occupies φ b y → x < y)) :
    (out.map (Root.value φ hz h1 ha hs hm hnat hsign)).Pairwise (· < ·) := by
  induction items generalizing out with
  | nil =>
    have empty : out = [] := by simpa only [completeItems, Except.ok.injEq] using accepted.symm
    simp [empty]
  | cons item items ih =>
    rw [List.map_cons, List.pairwise_cons] at ordered
    obtain ⟨first, ordered⟩ := ordered
    cases item with
    | point v =>
      cases rest : completeItems context chain items with
      | error error => simp [completeItems, rest] at accepted
      | ok tail =>
        have output : out = .point v :: tail := by
          simpa only [completeItems, rest, Except.ok.injEq] using accepted.symm
        subst output
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨?_, ih rest ordered⟩
        intro y later
        obtain ⟨q, hq, hy⟩ := completeItems_occupied φ hz h1 ha hs hm hnat hsign hn hi context
          chain items rest later
        exact first q hq _ y rfl hy
    | cell cell =>
      cases produced : completeCell context chain cell with
      | error error => simp [completeItems, produced] at accepted
      | ok roots =>
        cases rest : completeItems context chain items with
        | error error => simp [completeItems, produced, rest] at accepted
        | ok tail =>
          have output : out = roots.map .selected ++ tail := by
            simpa only [completeItems, produced, rest, Except.ok.injEq] using accepted.symm
          subst output
          rw [List.map_append, List.map_map, List.pairwise_append]
          refine ⟨by simpa only [Function.comp_def, Root.value] using
              completeCell_sorted φ hz h1 ha hs hm hnat hsign context chain cell produced,
            ih rest ordered, ?_⟩
          intro x member y later
          have inside := completeCell_inside φ hz h1 ha hs hm hnat hsign hn hi context chain cell
            produced (by simpa only [Function.comp_def, Root.value] using member)
          obtain ⟨q, hq, hy⟩ := completeItems_occupied φ hz h1 ha hs hm hnat hsign hn hi context
            chain items rest later
          exact first q hq x y inside hy

/-- A bounded route's frontier is valid; the whole-line route keeps no cell
counts. -/
@[expose] def Route.Valid {p : DensePoly E} : Route sign p → Prop
  | .bounded _ frontier => frontier.Valid φ hz sign
  | .whole _ => True

include hz h1 ha hs hm hnat hsign hn hi in
/-- Every checked search route is valid: a bounded route is the refinement of
its prepared bound interval. -/
theorem Search.valid {p : DensePoly E} (result : Search sign p) : result.route.Valid φ hz := by
  cases route : result.route with
  | whole _ => trivial
  | bounded bound frontier =>
    have computed := result.computed
    rw [route] at computed
    obtain ⟨_, initial, prepared, refined⟩ := dispatch?_bounded computed
    exact Bisection.Frontier.refine?_valid φ hz h1 ha hs hm sign hn hi hnat hsign prepared refined

include hz h1 ha hs hm hnat hsign hn hi in
/-- Successful descriptor completion of a valid route preserves exactly the
root values of its actual capped route, including all previously emitted cut
points. -/
theorem Route.complete_coverage {context : Ctx} {p : DensePoly E}
    (route : Route sign p) (valid : route.Valid φ hz) {out : Output sign context}
    (accepted : route.complete context = .ok out) (x : K) :
    x ∈ out.values φ hz h1 ha hs hm hnat hsign ↔ route.Roots φ hz sign x := by
  cases route with
  | bounded bound frontier =>
    cases produced : completeItems context frontier.chain frontier.items with
    | error error => simp [Route.complete, produced] at accepted
    | ok roots =>
      have output : out = ⟨roots⟩ := by
        simpa only [Route.complete, produced, Except.ok.injEq] using accepted.symm
      rw [output]
      simp only [Output.values]
      rw [completeItems_coverage φ hz h1 ha hs hm hnat hsign hn hi context _ _
        (fun _ member => Bisection.Frontier.Valid.cell φ hz sign valid member) produced x]
      simp only [Route.Roots, Bisection.Frontier.Roots, Bisection.Frontier.removed,
        Bisection.Frontier.cells, List.mem_map]
      aesop
  | whole stored =>
    cases produced : SignDet.Descriptor.buildRoots sign context stored.domain.head
        stored.domain.lower stored.domain.upper with
    | error error => simp [Route.complete, produced] at accepted
    | ok result =>
      cases result with
      | none => simp [Route.complete, produced] at accepted
      | some roots =>
        have output : out = ⟨roots.map .selected⟩ := by
          simpa only [Route.complete, produced, Except.ok.injEq] using accepted.symm
        rw [output]
        simpa only [Output.values, List.map_map, Function.comp_def, Root.value, Route.Roots] using
          enumeration_coverage φ hz h1 ha hs hm hnat hsign hn hi produced x

include hz h1 ha hs hm hnat hsign hn hi in
/-- Every successful actual isolation completion contains exactly all roots
of the original input. `complete?_success` proves producer totality and
`Root.sort_success` gives global strict ordering. -/
theorem Completion.coverage {context : Ctx} {p : DensePoly E}
    (completion : Completion sign context p) (x : K) :
    x ∈ completion.roots.values φ hz h1 ha hs hm hnat hsign ↔
      (interpret φ hz p).IsRoot x :=
  (completion.search.route.complete_coverage φ hz h1 ha hs hm hnat hsign hn hi
    (completion.search.valid φ hz h1 ha hs hm hnat hsign hn hi) completion.computed x).trans
      (completion.search.roots φ hz h1 ha hs hm sign hsign hn hi hnat x)

include hz h1 ha hs hm hnat hsign hn hi in
/-- Actual completion lists its roots in strictly increasing order: bisection
keeps its positions ordered and each unresolved cell is enumerated in order. -/
theorem Completion.sorted {context : Ctx} {p : DensePoly E}
    (completion : Completion sign context p) :
    (completion.roots.values φ hz h1 ha hs hm hnat hsign).Pairwise (· < ·) := by
  have accepted := completion.computed
  cases route : completion.search.route with
  | bounded bound frontier =>
    rw [route] at accepted
    obtain ⟨_, _, _, _, _, ordered, _⟩ :=
      completion.search.bounded_spec φ hz h1 ha hs hm sign hsign hn hi hnat route
    cases produced : completeItems context frontier.chain frontier.items with
    | error error => simp [Route.complete, produced] at accepted
    | ok roots =>
      have output : completion.roots = ⟨roots⟩ := by
        simpa only [Route.complete, produced, Except.ok.injEq] using accepted.symm
      rw [output, Output.values]
      exact completeItems_sorted φ hz h1 ha hs hm hnat hsign hn hi context _ _ produced ordered
  | whole stored =>
    rw [route] at accepted
    cases produced : SignDet.Descriptor.buildRoots sign context stored.domain.head
        stored.domain.lower stored.domain.upper with
    | error error => simp [Route.complete, produced] at accepted
    | ok result =>
      cases result with
      | none => simp [Route.complete, produced] at accepted
      | some roots =>
        have output : completion.roots = ⟨roots.map .selected⟩ := by
          simpa only [Route.complete, produced, Except.ok.injEq] using accepted.symm
        rw [output]
        simpa only [Output.values, List.map_map, Function.comp_def, Root.value] using
          SignDet.Descriptor.buildRoots_ordered φ hz h1 ha hs hm hnat hsign produced

include hz h1 ha hs hm hnat hsign hn hi in
/-- Actual completion emits each mathematical root exactly once. -/
theorem Completion.nodup {context : Ctx} {p : DensePoly E}
    (completion : Completion sign context p) :
    (completion.roots.values φ hz h1 ha hs hm hnat hsign).Nodup :=
  (completion.sorted φ hz h1 ha hs hm hnat hsign hn hi).imp ne_of_lt

end Hex.RealClosure.Isolation

/-- info: 'Hex.RealClosure.Isolation.Search.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Search.valid

/-- info: 'Hex.RealClosure.Isolation.complete?_none_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Isolation.complete?_none_invalid

/-- info: 'Hex.RealClosure.Isolation.completeItems_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.completeItems_coverage
/-- info: 'Hex.RealClosure.Isolation.Route.complete_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Route.complete_coverage
/-- info: 'Hex.RealClosure.Isolation.Completion.coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Completion.coverage

/-- info: 'Hex.RealClosure.Isolation.completeItems_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.completeItems_sorted
/-- info: 'Hex.RealClosure.Isolation.Completion.sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Completion.sorted
/-- info: 'Hex.RealClosure.Isolation.Completion.nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Completion.nodup

/-- info: 'Hex.RealClosure.Isolation.completeCell_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.completeCell_spec
/-- info: 'Hex.RealClosure.Isolation.cell_enumeration_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.cell_enumeration_present
/-- info: 'Hex.RealClosure.Isolation.Whole.enumeration_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Whole.enumeration_present
