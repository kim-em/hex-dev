/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.Bisection

public section

/-!
# Bisection frontiers for real root isolation

A `Cell` is a finite open interval with its cached root count, and a `Frontier` holds the current
polynomial, one prepared Sturm chain for it, its pending cells and cut points in position order,
and the number of bisection nodes used. `select` picks the first cell with more than one root
(`select_none`, `select_perm`, `select_count`). `Frontier.advance?` bisects it with
`Bisection.splitOn?` on the frontier's chain and counts only the two new halves. After a root cut
the frontier keeps the quotient's chain and transports the other cells to the quotient unchanged
(`Mode.rebind`). `traverse?` repeats this within a node budget (`traverse?_nodes`,
`traverse?_stopped`), and `Frontier.refine?` runs it with budget `2 * (degree + 1)`. The resulting
cells, with at most one root each when selection is exhausted, are passed on for completion
rather than reported as a root set.
-/

namespace Hex.RealClosure.Bisection

variable {E : Type u} [Zero E] [DecidableEq E]

/-- A finite open interval of the current head and its cached root count.
It retains no prepared domain: the frontier owns one validated derivative
chain for its head, and a root cut transports pending cells to the quotient
unchanged. The companion proves the cached count for every cell of an actual
frontier. -/
structure Cell (sign : E → Int) (p : DensePoly E) where
  /-- The lower endpoint of the open interval. -/
  lower : E
  /-- The upper endpoint of the open interval. -/
  upper : E
  /-- The stored count. Frontier producers initialize it with `Sturm.countPrepared` and carry it
  forward for cells that are not split. -/
  count : Int

/-- Bind a pending cell to the deflated head after a root cut outside it. Its
endpoints and count are retained, with no new preparation or count. -/
@[expose] def Cell.transport {sign : E → Int} {p : DensePoly E} (cell : Cell sign p)
    (head : DensePoly E) : Cell sign head :=
  ⟨cell.lower, cell.upper, cell.count⟩

/-- Transport keeps the lower endpoint. -/
@[simp] theorem Cell.transport_lower {sign : E → Int} {p : DensePoly E} (cell : Cell sign p)
    (head : DensePoly E) : (cell.transport head).lower = cell.lower := rfl

/-- Transport keeps the upper endpoint. -/
@[simp] theorem Cell.transport_upper {sign : E → Int} {p : DensePoly E} (cell : Cell sign p)
    (head : DensePoly E) : (cell.transport head).upper = cell.upper := rfl

/-- Transport copies the stored count to the cell with the new head. -/
@[simp] theorem Cell.transport_count {sign : E → Int} {p : DensePoly E} (cell : Cell sign p)
    (head : DensePoly E) : (cell.transport head).count = cell.count := rfl

/-- One position of an ordered frontier: a retained open cell or an emitted
cut point. Items are kept in increasing order of their intervals and points. -/
inductive Item (sign : E → Int) (p : DensePoly E) where
  | cell (cell : Cell sign p)
  | point (value : E)

/-- The retained cell at this position, if any. -/
@[expose] def Item.cell? {sign : E → Int} {p : DensePoly E} : Item sign p → Option (Cell sign p)
  | .cell c => some c
  | .point _ => none

/-- The emitted cut point at this position, if any. -/
@[expose] def Item.point? {sign : E → Int} {p : DensePoly E} : Item sign p → Option E
  | .cell _ => none
  | .point v => some v

/-- The retained cells of an item list, in order. -/
@[expose] def cellsOf {sign : E → Int} {p : DensePoly E} (items : List (Item sign p)) :
    List (Cell sign p) :=
  items.filterMap Item.cell?

/-- The emitted cut points of an item list, in order. -/
@[expose] def pointsOf {sign : E → Int} {p : DensePoly E} (items : List (Item sign p)) : List E :=
  items.filterMap Item.point?

/-- The coordinates an item occupies: the endpoints of an open cell, or an
emitted point. -/
@[expose] def Item.position {sign : E → Int} {p : DensePoly E} : Item sign p → (E × E) ⊕ E
  | .cell c => .inl (c.lower, c.upper)
  | .point v => .inr v

/-- Transport one item to a new head; emitted points are unchanged. -/
@[expose] def Item.transport {sign : E → Int} {p : DensePoly E} (head : DensePoly E) :
    Item sign p → Item sign head
  | .cell c => .cell (c.transport head)
  | .point v => .point v

/-- Transport keeps every position. -/
@[simp] theorem Item.transport_position {sign : E → Int} {p : DensePoly E} (head : DensePoly E)
    (item : Item sign p) : (item.transport head).position = item.position := by
  cases item <;> rfl

/-- Transport to the same head changes nothing. -/
theorem Item.transport_self {sign : E → Int} {p : DensePoly E} (item : Item sign p) :
    item.transport p = item := by
  cases item <;> rfl

/-- Transport maps exactly the cells of an item list, in order. -/
theorem cellsOf_transport {sign : E → Int} {p : DensePoly E} (head : DensePoly E)
    (items : List (Item sign p)) :
    cellsOf (items.map (Item.transport head)) = (cellsOf items).map (·.transport head) := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    cases item <;> simp [cellsOf, Item.cell?, Item.transport, List.filterMap_cons] at ih ⊢ <;>
      exact ih

/-- Transport keeps every emitted point, in order. -/
theorem pointsOf_transport {sign : E → Int} {p : DensePoly E} (head : DensePoly E)
    (items : List (Item sign p)) : pointsOf (items.map (Item.transport head)) = pointsOf items := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    cases item <;> simp [pointsOf, Item.point?, Item.transport, List.filterMap_cons] at ih ⊢ <;>
      exact ih

/-- Choose the leftmost cell containing multiple roots, returning the items
before and after it. Every earlier cell has at most one root, so this is
the same cell that a depth-first stack of pending cells would select. -/
@[expose] def select {sign : E → Int} {p : DensePoly E} :
    List (Item sign p) → Option (List (Item sign p) × Cell sign p × List (Item sign p))
  | [] => none
  | .cell cell :: items =>
    if cell.count > 1 then some ([], cell, items)
    else (select items).map fun (before, selected, after) => (.cell cell :: before, selected, after)
  | .point value :: items =>
    (select items).map fun (before, selected, after) => (.point value :: before, selected, after)

/-- Exhaustion means every retained cell has a cached count of at most one. -/
theorem select_none {sign : E → Int} {p : DensePoly E} (items : List (Item sign p)) :
    select items = none ↔ ∀ cell ∈ cellsOf items, cell.count ≤ 1 := by
  induction items with
  | nil => simp [select, cellsOf]
  | cons item items ih =>
    cases item with
    | point value =>
      simp only [select, Option.map_eq_none_iff, ih]
      simp [cellsOf, Item.cell?]
    | cell cell =>
      simp only [select]
      split
      · rename_i h
        simp only [reduceCtorEq, false_iff]
        intro all
        have hc := all cell (by simp [cellsOf, Item.cell?])
        omega
      · rename_i h
        simp only [Option.map_eq_none_iff, ih]
        simp only [cellsOf, Item.cell?, List.filterMap_cons, List.mem_cons, forall_eq_or_imp]
        constructor
        · intro rest
          exact ⟨by omega, rest⟩
        · exact fun all => all.2

/-- A selection splits the item list around the selected cell. -/
theorem select_eq {sign : E → Int} {p : DensePoly E}
    {items : List (Item sign p)} {before after : List (Item sign p)} {selected : Cell sign p}
    (chosen : select items = some (before, selected, after)) :
    items = before ++ .cell selected :: after := by
  induction items generalizing before after selected with
  | nil => simp [select] at chosen
  | cons item items ih =>
    cases item with
    | point value =>
      simp only [select] at chosen
      cases hc : select items with
      | none => simp [hc] at chosen
      | some result =>
        obtain ⟨b, s, a⟩ := result
        simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at chosen
        obtain ⟨rfl, rfl, rfl⟩ := chosen
        simp [ih hc]
    | cell cell =>
      simp only [select] at chosen
      split at chosen
      · simp only [Option.some.injEq, Prod.mk.injEq] at chosen
        obtain ⟨rfl, rfl, rfl⟩ := chosen
        rfl
      · cases hc : select items with
        | none => simp [hc] at chosen
        | some result =>
          obtain ⟨b, s, a⟩ := result
          simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at chosen
          obtain ⟨rfl, rfl, rfl⟩ := chosen
          simp [ih hc]

/-- Selecting a cell neither drops nor duplicates the other intervals. -/
theorem select_perm {sign : E → Int} {p : DensePoly E}
    {items : List (Item sign p)} {before after : List (Item sign p)} {selected : Cell sign p}
    (chosen : select items = some (before, selected, after)) :
    (cellsOf items).Perm (selected :: cellsOf (before ++ after)) := by
  rw [select_eq chosen]
  simp only [cellsOf, List.filterMap_append, List.filterMap_cons, Item.cell?]
  exact List.perm_middle

/-- The selection policy never spends a node on a count-zero or count-one cell. -/
theorem select_count {sign : E → Int} {p : DensePoly E}
    {items : List (Item sign p)} {before after : List (Item sign p)} {selected : Cell sign p}
    (chosen : select items = some (before, selected, after)) : selected.count > 1 := by
  induction items generalizing before after selected with
  | nil => simp [select] at chosen
  | cons item items ih =>
    cases item with
    | point value =>
      simp only [select] at chosen
      cases hc : select items with
      | none => simp [hc] at chosen
      | some result =>
        obtain ⟨b, s, a⟩ := result
        simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at chosen
        obtain ⟨rfl, rfl, rfl⟩ := chosen
        exact ih hc
    | cell cell =>
      simp only [select] at chosen
      split at chosen
      · rename_i h
        simp only [Option.some.injEq, Prod.mk.injEq] at chosen
        obtain ⟨rfl, rfl, rfl⟩ := chosen
        exact h
      · cases hc : select items with
        | none => simp [hc] at chosen
        | some result =>
          obtain ⟨b, s, a⟩ := result
          simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at chosen
          obtain ⟨rfl, rfl, rfl⟩ := chosen
          exact ih hc

variable [One E] [Add E] [Sub E] [Mul E]

/-- Bind the items on one side of a cut to the head after the cut. A regular
cut keeps the list itself. A root cut transports every pending cell to the
quotient with its endpoints and count, without preparing or counting it again. -/
@[expose] def Mode.rebind {sign : E → Int} {p : DensePoly E} {point : E}
    (mode : Mode sign p point) (items : List (Item sign p)) : List (Item sign mode.head) :=
  match mode with
  | .regular _ => items
  | .root d => items.map (Item.transport d.quotient)

/-- Rebinding is transport to the head after the cut. -/
theorem Mode.rebind_eq {sign : E → Int} {p : DensePoly E} {point : E}
    (mode : Mode sign p point) (items : List (Item sign p)) :
    mode.rebind items = items.map (Item.transport mode.head) := by
  cases mode with
  | regular _ =>
    show items = items.map (Item.transport p)
    conv => lhs; rw [← List.map_id items]
    exact List.map_congr_left (fun item _ => (Item.transport_self item).symm)
  | root d => rfl

/-- Rebinding keeps every item at its position. -/
theorem Mode.rebind_position {sign : E → Int} {p : DensePoly E} {point : E}
    (mode : Mode sign p point) (items : List (Item sign p)) :
    (mode.rebind items).map Item.position = items.map Item.position := by
  rw [Mode.rebind_eq, List.map_map]
  exact List.map_congr_left (fun item _ => Item.transport_position mode.head item)

/-- Rebinding keeps every emitted point. -/
theorem Mode.rebind_points {sign : E → Int} {p : DensePoly E} {point : E}
    (mode : Mode sign p point) (items : List (Item sign p)) :
    pointsOf (mode.rebind items) = pointsOf items := by
  rw [Mode.rebind_eq]
  exact pointsOf_transport mode.head items

/-- Rebinding keeps every cell's endpoints and count, in order. -/
theorem Mode.rebind_cells {sign : E → Int} {p : DensePoly E} {point : E}
    (mode : Mode sign p point) (items : List (Item sign p)) :
    (cellsOf (mode.rebind items)).map (fun c => (c.lower, c.upper, c.count)) =
      (cellsOf items).map (fun c => (c.lower, c.upper, c.count)) := by
  rw [Mode.rebind_eq, cellsOf_transport, List.map_map]
  rfl

variable [NatCast E] [Neg E] [Inv E]

/-- A frontier owns one current head, one validated derivative chain for it,
and an ordered list of cells bound to that head and emitted coefficient roots.
Every cell reuses the chain through `withEndpoints?`. -/
structure Frontier (sign : E → Int) where
  private mk ::
  /-- The current polynomial, after any root cuts. -/
  head : DensePoly E
  /-- A prepared domain whose Sturm chain is reused to prepare each cell with its own endpoints. -/
  chain : Sturm.PreparedDomain E
  /-- The chain has the frontier's sign and head. -/
  bound : chain.sign = sign ∧ chain.head = head
  /-- The retained cells and emitted root cut points. Under the coefficient laws,
  `Frontier.refine?_spec` proves that each interpreted position lies strictly to the left of
  every later one after successful preparation and refinement. -/
  items : List (Item sign head)
  /-- The number of bisection nodes used so far. -/
  nodes : Nat
  /-- The frontier retains at least one cell. -/
  nonempty : cellsOf items ≠ []

/-- The retained open cells, in increasing order. -/
@[expose] def Frontier.cells {sign : E → Int} (frontier : Frontier sign) : List (Cell sign frontier.head) :=
  cellsOf frontier.items

/-- The emitted coefficient roots, in increasing order. -/
@[expose] def Frontier.removed {sign : E → Int} (frontier : Frontier sign) : List E :=
  pointsOf frontier.items

/-- The prepared domain of one cell, reusing the frontier's derivative chain
and checking only the cell's endpoints. -/
@[expose] def Frontier.domain? {sign : E → Int} (frontier : Frontier sign)
    (cell : Cell sign frontier.head) : Option (Sturm.PreparedDomain E) :=
  frontier.chain.withEndpoints? (.finite cell.lower) (.finite cell.upper)

/-- A cell's domain is exactly the fresh preparation of its endpoints for the
current head. -/
theorem Frontier.domain?_eq {sign : E → Int} (frontier : Frontier sign)
    (cell : Cell sign frontier.head) :
    frontier.domain? cell = Sturm.prepare sign frontier.head (.finite cell.lower) (.finite cell.upper) := by
  rw [Frontier.domain?, Sturm.PreparedDomain.withEndpoints_eq, frontier.bound.1, frontier.bound.2]

/-- The initial finite frontier has no emitted roots and has used no nodes.
Its one cell takes its count from the fresh preparation of the whole interval. -/
def Frontier.prepare? (sign : E → Int) (p : DensePoly E) (lower upper : E) :
    Option (Frontier sign) :=
  match h : Sturm.prepare sign p (.finite lower) (.finite upper) with
  | none => none
  | some domain =>
    have bound := Sturm.prepare_eq_some _ _ _ _ _ h
    some ⟨p, domain, ⟨bound.1, bound.2.1⟩, [.cell ⟨lower, upper, Sturm.countPrepared domain⟩], 0,
      by simp [cellsOf, Item.cell?]⟩

/-- Frontier preparation has exactly the domain of the shared preparation. -/
theorem Frontier.prepare?_isSome (sign : E → Int) (p : DensePoly E) (lower upper : E) :
    (Frontier.prepare? sign p lower upper).isSome =
      (Sturm.prepare sign p (.finite lower) (.finite upper)).isSome := by
  unfold Frontier.prepare?
  split <;> simp_all

/-- Initial construction retains exactly the supplied head and interval. -/
theorem Frontier.prepare?_result {sign : E → Int} {p : DensePoly E} {lower upper : E}
    {frontier : Frontier sign} (accepted : Frontier.prepare? sign p lower upper = some frontier) :
    frontier.head = p ∧ frontier.removed = [] ∧ frontier.nodes = 0 ∧
      frontier.cells.map (fun cell => (cell.lower, cell.upper)) = [(lower, upper)] := by
  unfold Frontier.prepare? at accepted
  split at accepted
  · cases accepted
  · cases Option.some.inj accepted
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- The initial cell's count is the shared count of the fresh preparation of
the whole interval. -/
theorem Frontier.prepare?_count {sign : E → Int} {p : DensePoly E} {lower upper : E}
    {frontier : Frontier sign} (accepted : Frontier.prepare? sign p lower upper = some frontier) :
    ∃ domain, Sturm.prepare sign p (.finite lower) (.finite upper) = some domain ∧
      frontier.cells.map (fun cell => (cell.lower, cell.upper, cell.count)) =
        [(lower, upper, Sturm.countPrepared domain)] := by
  unfold Frontier.prepare? at accepted
  split at accepted
  · cases accepted
  · rename_i domain h
    cases Option.some.inj accepted
    exact ⟨domain, h, rfl⟩

/-- The initial frontier occupies exactly its one prepared interval. -/
theorem Frontier.prepare?_position {sign : E → Int} {p : DensePoly E} {lower upper : E}
    {frontier : Frontier sign} (accepted : Frontier.prepare? sign p lower upper = some frontier) :
    frontier.items.map Item.position = [.inl (lower, upper)] := by
  unfold Frontier.prepare? at accepted
  split at accepted
  · cases accepted
  · cases Option.some.inj accepted
    rfl

/-- Split one cell at `point` over the frontier's chain. The split fails unless
`point` lies strictly between the cell's endpoints. A regular cut reuses the
chain for both halves; a root cut prepares the quotient's chain once. -/
def Frontier.split? {sign : E → Int} (frontier : Frontier sign) (cell : Cell sign frontier.head)
    (point : E) :
    Option (Split sign frontier.head (.finite cell.lower) (.finite cell.upper) point) :=
  splitOn? frontier.chain frontier.bound (.finite cell.lower) (.finite cell.upper) point

/-- Splitting at the midpoint over the frontier's chain returns exactly the
fresh bisection, including its data. -/
@[simp] theorem Frontier.bisect_eq {sign : E → Int} (frontier : Frontier sign)
    (cell : Cell sign frontier.head) :
    frontier.split? cell (midpoint cell.lower cell.upper) =
      Bisection.bisect? sign frontier.head cell.lower cell.upper :=
  splitOn?_eq _ _ _ _ _

/-- Perform one selected bisection in place, computing the midpoint once for
the split and both halves. A root cut emits its point between the two halves
and transports every other cell to the quotient with its endpoints and count
unchanged; the quotient chain of the left half becomes the frontier's chain. -/
def Frontier.advance? {sign : E → Int} (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (_chosen : select frontier.items = some (before, selected, after)) :
    Option (Frontier sign) := do
  let point := midpoint selected.lower selected.upper
  let split ← frontier.split? selected point
  let left : Cell sign split.mode.head := ⟨selected.lower, point, Sturm.countPrepared split.left⟩
  let right : Cell sign split.mode.head := ⟨point, selected.upper, Sturm.countPrepared split.right⟩
  return ⟨split.mode.head, split.left, ⟨split.left_bound.1, split.left_bound.2.1⟩,
    split.mode.rebind before ++ .cell left ::
      (split.mode.removed.toList.map (Item.point : E → Item sign split.mode.head) ++
        .cell right :: split.mode.rebind after),
    frontier.nodes + 1, by simp [cellsOf, List.filterMap_append, Item.cell?]⟩

/-- Advancement succeeds exactly when the actual split succeeds. -/
theorem Frontier.advance?_isSome {sign : E → Int} (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after)) :
    (frontier.advance? before selected after chosen).isSome = true ↔
      (Bisection.bisect? sign frontier.head selected.lower selected.upper).isSome = true := by
  cases hs : Bisection.bisect? sign frontier.head selected.lower selected.upper with
  | none => simp [Frontier.advance?, hs]
  | some split => simp [Frontier.advance?, hs]

/-- Every successful advancement spends exactly one node. -/
theorem Frontier.advance?_nodes {sign : E → Int} (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after)) {next : Frontier sign}
    (accepted : frontier.advance? before selected after chosen = some next) :
    next.nodes = frontier.nodes + 1 := by
  cases hs : Bisection.bisect? sign frontier.head selected.lower selected.upper with
  | none => simp [Frontier.advance?, hs] at accepted
  | some split =>
    simp [Frontier.advance?, hs] at accepted
    cases accepted
    rfl

/-- The returned frontier records the actual split. Its cells are the
unselected cells with unchanged endpoints and counts, and the two halves
counted on the split's prepared domains, in position order; its emitted points
are the earlier ones and the cut point. -/
theorem Frontier.advance?_result {sign : E → Int} (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after)) {next : Frontier sign}
    (accepted : frontier.advance? before selected after chosen = some next) :
    ∃ split, Bisection.bisect? sign frontier.head selected.lower selected.upper = some split ∧
      next.head = split.mode.head ∧
      next.removed.Perm (frontier.removed ++ split.mode.removed.toList) ∧
      next.cells.map (fun cell => (cell.lower, cell.upper, cell.count)) =
        (cellsOf before).map (fun cell => (cell.lower, cell.upper, cell.count)) ++
          (selected.lower, midpoint selected.lower selected.upper, Sturm.countPrepared split.left) ::
          (midpoint selected.lower selected.upper, selected.upper, Sturm.countPrepared split.right) ::
          (cellsOf after).map (fun cell => (cell.lower, cell.upper, cell.count)) := by
  cases hs : Bisection.bisect? sign frontier.head selected.lower selected.upper with
  | none => simp [Frontier.advance?, hs] at accepted
  | some split =>
    simp [Frontier.advance?, hs] at accepted
    cases accepted
    refine ⟨split, rfl, rfl, ?_, ?_⟩
    · have pb := split.mode.rebind_points before
      have pa := split.mode.rebind_points after
      have frontierPoints : frontier.removed = pointsOf before ++ pointsOf after := by
        simp only [Frontier.removed, select_eq chosen, pointsOf, List.filterMap_append,
          List.filterMap_cons, Item.point?]
      simp only [Frontier.removed, pointsOf, List.filterMap_append, List.filterMap_cons,
        Item.point?, List.filterMap_map] at pb pa frontierPoints ⊢
      rw [frontierPoints, pb, pa]
      cases split.mode.removed with
      | none => simp
      | some v =>
        simp only [Option.toList_some, List.filterMap_cons, List.filterMap_nil,
          List.append_assoc]
        exact List.Perm.append_left _ (List.perm_append_comm (l₁ := [v]))
    · have cb := split.mode.rebind_cells before
      have ca := split.mode.rebind_cells after
      simp only [cellsOf] at cb ca
      simp only [Frontier.cells, cellsOf, List.filterMap_append, List.filterMap_cons,
        Item.cell?, List.map_append, List.map_cons, cb, ca]
      cases split.mode.removed with
      | none => simp
      | some v => simp [Item.cell?]

/-- The returned items keep every unselected position and replace the
selected cell by its two halves around the emitted cut point, in order. -/
theorem Frontier.advance?_position {sign : E → Int} (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after)) {next : Frontier sign}
    (accepted : frontier.advance? before selected after chosen = some next) :
    ∃ split, Bisection.bisect? sign frontier.head selected.lower selected.upper = some split ∧
      next.items.map Item.position =
        before.map Item.position ++
          .inl (selected.lower, midpoint selected.lower selected.upper) ::
            (split.mode.removed.toList.map .inr ++
              .inl (midpoint selected.lower selected.upper, selected.upper) ::
                after.map Item.position) := by
  cases hs : Bisection.bisect? sign frontier.head selected.lower selected.upper with
  | none => simp [Frontier.advance?, hs] at accepted
  | some split =>
    simp [Frontier.advance?, hs] at accepted
    cases accepted
    refine ⟨split, rfl, ?_⟩
    simp only [List.map_append, List.map_cons, split.mode.rebind_position, List.map_map]
    rfl

/-- Internally bounded traversal. Each recursive call spends exactly one
bisection node; exhaustion preserves all remaining cells for BKR completion. -/
@[expose] def traverse? {sign : E → Int} : Nat → Frontier sign → Option (Frontier sign)
  | 0, frontier => some frontier
  | budget + 1, frontier =>
    match chosen : select frontier.items with
    | none => some frontier
    | some (before, selected, after) => do
      let next ← frontier.advance? before selected after chosen
      traverse? budget next

/-- A successful traversal cannot exceed its internal node allowance. -/
theorem traverse?_nodes {sign : E → Int} (budget : Nat) (frontier : Frontier sign)
    {result : Frontier sign} (accepted : traverse? budget frontier = some result) :
    result.nodes ≤ frontier.nodes + budget := by
  induction budget generalizing frontier with
  | zero =>
    simp only [traverse?, Option.some.injEq] at accepted
    subst result
    omega
  | succ budget ih =>
    simp only [traverse?] at accepted
    split at accepted
    · simp only [Option.some.injEq] at accepted
      subst result
      omega
    · rename_i before cell after hc
      cases hn : frontier.advance? before cell after hc with
      | none => simp [hn] at accepted
      | some next =>
        simp [hn] at accepted
        have bound := ih next accepted
        have spent := frontier.advance?_nodes before cell after hc hn
        omega

/-- Traversal stops only when selection is exhausted or its node budget is spent. -/
theorem traverse?_stopped {sign : E → Int} (budget : Nat) (frontier : Frontier sign)
    {result : Frontier sign} (accepted : traverse? budget frontier = some result) :
    select result.items = none ∨ result.nodes = frontier.nodes + budget := by
  induction budget generalizing frontier with
  | zero =>
    simp only [traverse?, Option.some.injEq] at accepted
    subst result
    exact Or.inr (by omega)
  | succ budget ih =>
    simp only [traverse?] at accepted
    split at accepted
    · rename_i hc
      simp only [Option.some.injEq] at accepted
      subst result
      exact Or.inl hc
    · rename_i before cell after hc
      cases hnext : frontier.advance? before cell after hc with
      | none => simp [hnext] at accepted
      | some next =>
        simp [hnext] at accepted
        rcases ih next accepted with done | spent
        · exact Or.inl done
        · have nodes := frontier.advance?_nodes before cell after hc hnext
          exact Or.inr (by omega)

/-- The finite policy is fixed by the input degree, not a requested accuracy.
Call this once after `prepare?`; each call grants a new allowance based on
the supplied current head. The node bound is for one prepare-then-refine run.
This returns a frontier for completion, never a purported partial root set. -/
@[expose] def Frontier.refine? {sign : E → Int} (frontier : Frontier sign) :
    Option (Frontier sign) :=
  traverse? (2 * (frontier.head.natDegree + 1)) frontier

end Hex.RealClosure.Bisection

/-- info: 'Hex.RealClosure.Bisection.select_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.select_none
/-- info: 'Hex.RealClosure.Bisection.select_perm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.select_perm
/-- info: 'Hex.RealClosure.Bisection.traverse?_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.traverse?_nodes

/-- info: 'Hex.RealClosure.Bisection.select_count' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.select_count
/-- info: 'Hex.RealClosure.Bisection.traverse?_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.traverse?_stopped

/-- info: 'Hex.RealClosure.Bisection.Frontier.bisect_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Frontier.bisect_eq
