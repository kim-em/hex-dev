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

A `Cell` is a finite interval prepared for Sturm queries with its root count, and a `Frontier`
holds the current polynomial, its pending cells, the exact roots removed at cut points and the
number of bisection nodes used. `select` picks the first cell with more than one root
(`select_none`, `select_perm`, `select_count`). `Frontier.advance?` bisects it with
`Cell.bisect?`, re-preparing the other cells against the deflated polynomial after a root cut
(`Mode.reprepare?`). `traverse?` repeats this within a node budget (`traverse?_nodes`,
`traverse?_stopped`), and `Frontier.refine?` runs it with budget `2 * (degree + 1)`. The resulting
cells, with at most one root each when selection is exhausted, are passed on for completion
rather than reported as a root set.
-/

namespace Hex.RealClosure.Bisection

variable {E : Type u} [Zero E] [DecidableEq E] [One E] [Add E] [Sub E] [Mul E]
variable [NatCast E] [Neg E] [Inv E]

/-- A finite interval checked against the exact current head and sign operation.
Its root count is computed once for this actual domain and retained. -/
structure Cell (sign : E → Int) (p : DensePoly E) where
  private mk ::
  lower : E
  upper : E
  domain : Sturm.PreparedDomain E
  bound : domain.sign = sign ∧ domain.head = p ∧
    domain.lower = .finite lower ∧ domain.upper = .finite upper
  count : Int
  count_eq : count = Sturm.queryPrepared domain 1

/-- Prepare a finite cell using the shared domain producer. -/
def Cell.prepare? (sign : E → Int) (p : DensePoly E) (lower upper : E) :
    Option (Cell sign p) :=
  match h : Sturm.prepare sign p (.finite lower) (.finite upper) with
  | none => none
  | some domain => some ⟨lower, upper, domain, Sturm.prepare_eq_some _ _ _ _ _ h,
      Sturm.countPrepared domain, Sturm.countPrepared_eq domain⟩

/-- A successful cell retains the supplied finite endpoints literally. -/
theorem Cell.prepare?_endpoints {sign : E → Int} {p : DensePoly E} {lower upper : E}
    {cell : Cell sign p} (accepted : Cell.prepare? sign p lower upper = some cell) :
    cell.lower = lower ∧ cell.upper = upper := by
  unfold Cell.prepare? at accepted
  split at accepted
  · cases accepted
  · cases Option.some.inj accepted
    exact ⟨rfl, rfl⟩

/-- Cell construction has exactly the domain of the shared preparation. -/
theorem Cell.prepare?_isSome (sign : E → Int) (p : DensePoly E) (lower upper : E) :
    (Cell.prepare? sign p lower upper).isSome =
      (Sturm.prepare sign p (.finite lower) (.finite upper)).isSome := by
  unfold Cell.prepare?
  split <;> simp_all

/-- Bisect the actual stored domain, reusing its unchanged derivative chain. -/
def Cell.bisect? {sign : E → Int} {p : DensePoly E} (cell : Cell sign p) :
    Option (Split sign p (.finite cell.lower) (.finite cell.upper)
      (midpoint cell.lower cell.upper)) := by
  let output := splitPrepared? cell.domain (midpoint cell.lower cell.upper)
  simpa only [cell.bound.1, cell.bound.2.1, cell.bound.2.2.1, cell.bound.2.2.2] using output

/-- Stored-domain bisection returns exactly the fresh split, including its data. -/
@[simp] theorem Cell.bisect_eq {sign : E → Int} {p : DensePoly E} (cell : Cell sign p) :
    cell.bisect? = Bisection.bisect? sign p cell.lower cell.upper := by
  unfold Cell.bisect?
  rw [splitPrepared?_eq]
  rcases cell with ⟨lower, upper, domain, bound, count, count_eq⟩
  rcases bound with ⟨hs, hp, hl, hu⟩
  cases domain
  cases hs
  cases hp
  cases hl
  cases hu
  rfl

/-- Replace the head by preparing the same endpoints again. In particular,
no count or endpoint certificate for an old head is retained after deflation. -/
@[expose] def Cell.reprepare? {sign : E → Int} {p : DensePoly E}
    (cell : Cell sign p) (head : DensePoly E) : Option (Cell sign head) :=
  Cell.prepare? sign head cell.lower cell.upper

/-- Rebind a collection only when the classified cut changes its head. -/
@[expose] def Mode.reprepare? {sign : E → Int} {p : DensePoly E} {point : E}
    (mode : Mode sign p point) (cells : List (Cell sign p)) :
    Option (List (Cell sign mode.head)) :=
  match mode with
  | .regular _ => some cells
  | .root d => cells.mapM fun cell => cell.reprepare? d.quotient

/-- Recomputing pending domains changes no interval coordinates. -/
theorem Cell.reprepare?_endpoints {sign : E → Int} {p head : DensePoly E}
    (cells : List (Cell sign p)) {pending : List (Cell sign head)}
    (accepted : cells.mapM (fun cell => cell.reprepare? head) = some pending) :
    pending.map (fun cell => (cell.lower, cell.upper)) =
      cells.map (fun cell => (cell.lower, cell.upper)) := by
  induction cells generalizing pending with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at accepted
    subst pending
    rfl
  | cons cell cells ih =>
    simp only [List.mapM_cons] at accepted
    cases hc : cell.reprepare? head with
    | none => simp [hc] at accepted
    | some output =>
      cases hr : cells.mapM (fun cell => cell.reprepare? head) with
      | none => simp [hc, hr] at accepted
      | some rest =>
        simp [hc, hr] at accepted
        subst pending
        have ends := Cell.prepare?_endpoints hc
        simp only [List.map_cons, ends.1, ends.2, ih hr]

/-- Both cut modes retain all pending interval coordinates. -/
theorem Mode.reprepare?_endpoints {sign : E → Int} {p : DensePoly E} {point : E}
    (mode : Mode sign p point) (cells : List (Cell sign p))
    {pending : List (Cell sign mode.head)} (accepted : mode.reprepare? cells = some pending) :
    pending.map (fun cell => (cell.lower, cell.upper)) =
      cells.map (fun cell => (cell.lower, cell.upper)) := by
  cases mode with
  | regular _ =>
    have he : cells = pending := Option.some.inj accepted
    rw [← he]
    rfl
  | root d => exact Cell.reprepare?_endpoints cells accepted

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

/-- Rebind one item's cell; emitted points are unchanged. -/
@[expose] def Item.map? {sign : E → Int} {p head : DensePoly E}
    (f : Cell sign p → Option (Cell sign head)) : Item sign p → Option (Item sign head)
  | .cell c => (f c).map .cell
  | .point v => some (.point v)

/-- Rebinding items rebinds exactly their cells, in order, and keeps their points. -/
theorem Item.mapM_map? {sign : E → Int} {p head : DensePoly E}
    (f : Cell sign p → Option (Cell sign head)) (items : List (Item sign p))
    {out : List (Item sign head)} (accepted : items.mapM (Item.map? f) = some out) :
    (cellsOf items).mapM f = some (cellsOf out) ∧ pointsOf out = pointsOf items := by
  induction items generalizing out with
  | nil =>
    have empty : out = [] := by simpa using accepted.symm
    subst empty
    exact ⟨rfl, rfl⟩
  | cons item items ih =>
    rw [List.mapM_cons] at accepted
    cases hi : Item.map? f item with
    | none => simp [hi] at accepted
    | some first =>
      cases hr : items.mapM (Item.map? f) with
      | none => simp [hi, hr] at accepted
      | some rest =>
        obtain rfl : out = first :: rest := by simpa [hi, hr, eq_comm] using accepted
        obtain ⟨cells, points⟩ := ih hr
        cases item with
        | cell c =>
          cases hc : f c with
          | none => simp [Item.map?, hc] at hi
          | some c' =>
            simp only [Item.map?, hc, Option.map_some, Option.some.injEq] at hi
            subst first
            refine ⟨?_, by simpa [pointsOf, Item.point?, List.filterMap_cons] using points⟩
            simp only [cellsOf, Item.cell?, List.filterMap_cons] at cells ⊢
            rw [List.mapM_cons, hc, cells]
            rfl
        | point v =>
          simp only [Item.map?, Option.some.injEq] at hi
          subst first
          exact ⟨by simpa [cellsOf, Item.cell?, List.filterMap_cons] using cells,
            by simpa [pointsOf, Item.point?, List.filterMap_cons] using points⟩

/-- Rebind the items on one side of a cut only when the cut changes the head. -/
@[expose] def Mode.rebind? {sign : E → Int} {p : DensePoly E} {point : E}
    (mode : Mode sign p point) (items : List (Item sign p)) :
    Option (List (Item sign mode.head)) :=
  match mode with
  | .regular _ => some items
  | .root d => items.mapM (Item.map? (·.reprepare? d.quotient))

/-- Rebinding the two sides separately rebinds their concatenation. -/
theorem Mode.rebind?_append {sign : E → Int} {p : DensePoly E} {point : E}
    (mode : Mode sign p point) {a b : List (Item sign p)} {ea eb : List (Item sign mode.head)}
    (ha : mode.rebind? a = some ea) (hb : mode.rebind? b = some eb) :
    mode.rebind? (a ++ b) = some (ea ++ eb) := by
  cases mode with
  | regular _ =>
    cases Option.some.inj ha
    cases Option.some.inj hb
    rfl
  | root d =>
    simp only [Mode.rebind?] at ha hb ⊢
    rw [List.mapM_append, ha, hb]
    rfl

/-- Rebinding the items is exactly the pending-cell rebinding of their cells,
and it retains every emitted point in order. -/
theorem Mode.rebind?_spec {sign : E → Int} {p : DensePoly E} {point : E}
    (mode : Mode sign p point) (items : List (Item sign p))
    {out : List (Item sign mode.head)} (accepted : mode.rebind? items = some out) :
    mode.reprepare? (cellsOf items) = some (cellsOf out) ∧ pointsOf out = pointsOf items := by
  cases mode with
  | regular _ =>
    cases Option.some.inj accepted
    exact ⟨rfl, rfl⟩
  | root d => exact Item.mapM_map? _ items accepted

/-- Rebinding cells without moving their endpoints keeps every item at its
position. -/
theorem Item.mapM_position {sign : E → Int} {p head : DensePoly E}
    (f : Cell sign p → Option (Cell sign head))
    (keeps : ∀ c c', f c = some c' → c'.lower = c.lower ∧ c'.upper = c.upper)
    (items : List (Item sign p))
    {out : List (Item sign head)} (accepted : items.mapM (Item.map? f) = some out) :
    out.map Item.position = items.map Item.position := by
  induction items generalizing out with
  | nil =>
    have empty : out = [] := by simpa using accepted.symm
    subst empty
    rfl
  | cons item items ih =>
    rw [List.mapM_cons] at accepted
    cases hi : Item.map? f item with
    | none => simp [hi] at accepted
    | some first =>
      cases hr : items.mapM (Item.map? f) with
      | none => simp [hi, hr] at accepted
      | some rest =>
        obtain rfl : out = first :: rest := by simpa [hi, hr, eq_comm] using accepted
        rw [List.map_cons, List.map_cons, ih hr]
        cases item with
        | cell c =>
          cases hc : f c with
          | none => simp [Item.map?, hc] at hi
          | some c' =>
            simp only [Item.map?, hc, Option.map_some, Option.some.injEq] at hi
            subst first
            have ends := keeps c c' hc
            simp [Item.position, ends.1, ends.2]
        | point v =>
          simp only [Item.map?, Option.some.injEq] at hi
          subst first
          rfl

/-- Rebinding keeps every item at its position. -/
theorem Mode.rebind?_position {sign : E → Int} {p : DensePoly E} {point : E}
    (mode : Mode sign p point) (items : List (Item sign p))
    {out : List (Item sign mode.head)} (accepted : mode.rebind? items = some out) :
    out.map Item.position = items.map Item.position := by
  cases mode with
  | regular _ =>
    cases Option.some.inj accepted
    rfl
  | root d =>
    exact Item.mapM_position _ (fun _ _ h => Cell.prepare?_endpoints h) items accepted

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

/-- Exhaustion means every retained cell has at most one root according to
its actual shared prepared query. -/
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

/-- A frontier owns one current head and an ordered list of cells bound to
that head and emitted coefficient roots. -/
structure Frontier (sign : E → Int) where
  private mk ::
  head : DensePoly E
  items : List (Item sign head)
  nodes : Nat
  nonempty : cellsOf items ≠ []

/-- The retained open cells, in increasing order. -/
@[expose] def Frontier.cells {sign : E → Int} (frontier : Frontier sign) : List (Cell sign frontier.head) :=
  cellsOf frontier.items

/-- The emitted coefficient roots, in increasing order. -/
@[expose] def Frontier.removed {sign : E → Int} (frontier : Frontier sign) : List E :=
  pointsOf frontier.items

/-- The initial finite frontier has no emitted roots and has used no nodes. -/
def Frontier.prepare? (sign : E → Int) (p : DensePoly E) (lower upper : E) :
    Option (Frontier sign) := do
  let cell ← Cell.prepare? sign p lower upper
  return ⟨p, [.cell cell], 0, by simp [cellsOf, Item.cell?]⟩

/-- Frontier preparation has exactly the domain of its initial cell. -/
theorem Frontier.prepare?_isSome (sign : E → Int) (p : DensePoly E) (lower upper : E) :
    (Frontier.prepare? sign p lower upper).isSome =
      (Cell.prepare? sign p lower upper).isSome := by
  cases h : Cell.prepare? sign p lower upper <;> simp [Frontier.prepare?, h]

/-- Initial construction retains exactly the supplied head and interval. -/
theorem Frontier.prepare?_result {sign : E → Int} {p : DensePoly E} {lower upper : E}
    {frontier : Frontier sign} (accepted : Frontier.prepare? sign p lower upper = some frontier) :
    frontier.head = p ∧ frontier.removed = [] ∧ frontier.nodes = 0 ∧
      frontier.cells.map (fun cell => (cell.lower, cell.upper)) = [(lower, upper)] := by
  cases hc : Cell.prepare? sign p lower upper with
  | none => simp [Frontier.prepare?, hc] at accepted
  | some cell =>
    simp [Frontier.prepare?, hc] at accepted
    cases accepted
    have ends := Cell.prepare?_endpoints hc
    exact ⟨rfl, rfl, rfl, by simp [Frontier.cells, cellsOf, Item.cell?, ends.1, ends.2]⟩

/-- The initial frontier occupies exactly its one prepared interval. -/
theorem Frontier.prepare?_position {sign : E → Int} {p : DensePoly E} {lower upper : E}
    {frontier : Frontier sign} (accepted : Frontier.prepare? sign p lower upper = some frontier) :
    frontier.items.map Item.position = [.inl (lower, upper)] := by
  cases hc : Cell.prepare? sign p lower upper with
  | none => simp [Frontier.prepare?, hc] at accepted
  | some cell =>
    simp [Frontier.prepare?, hc] at accepted
    cases accepted
    have ends := Cell.prepare?_endpoints hc
    simp [Item.position, ends.1, ends.2]

/-- Perform one selected bisection in place. A root cut emits its point
between the two halves and re-prepares every other cell against the
quotient, including the cells whose previous count was one. Failure remains
explicit if any shared preparation rejects the new head. -/
def Frontier.advance? {sign : E → Int} (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (_chosen : select frontier.items = some (before, selected, after)) :
    Option (Frontier sign) := do
  let split ← selected.bisect?
  let point := midpoint selected.lower selected.upper
  let left : Cell sign split.mode.head :=
    ⟨selected.lower, point, split.left, split.left_bound, Sturm.countPrepared split.left, Sturm.countPrepared_eq split.left⟩
  let right : Cell sign split.mode.head :=
    ⟨point, selected.upper, split.right, split.right_bound, Sturm.countPrepared split.right, Sturm.countPrepared_eq split.right⟩
  let earlier ← split.mode.rebind? before
  let later ← split.mode.rebind? after
  return ⟨split.mode.head,
    earlier ++ .cell left :: (split.mode.removed.toList.map .point ++ .cell right :: later),
    frontier.nodes + 1, by simp [cellsOf, List.filterMap_append, Item.cell?]⟩

/-- Advancement succeeds exactly when the actual split and both rebindings
succeed. -/
theorem Frontier.advance?_isSome {sign : E → Int} (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after)) :
    (frontier.advance? before selected after chosen).isSome = true ↔
      ∃ split, bisect? sign frontier.head selected.lower selected.upper = some split ∧
        (split.mode.rebind? before).isSome = true ∧ (split.mode.rebind? after).isSome = true := by
  cases hs : bisect? sign frontier.head selected.lower selected.upper with
  | none => simp [Frontier.advance?, hs]
  | some split =>
    cases hb : split.mode.rebind? before with
    | none => simp [Frontier.advance?, hs, hb]
    | some earlier =>
      cases ha : split.mode.rebind? after with
      | none => simp [Frontier.advance?, hs, hb, ha]
      | some later => simp [Frontier.advance?, hs, hb, ha]

/-- Every successful advancement spends exactly one node. -/
theorem Frontier.advance?_nodes {sign : E → Int} (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after)) {next : Frontier sign}
    (accepted : frontier.advance? before selected after chosen = some next) :
    next.nodes = frontier.nodes + 1 := by
  cases hs : bisect? sign frontier.head selected.lower selected.upper with
  | none => simp [Frontier.advance?, hs] at accepted
  | some split =>
    cases hb : split.mode.rebind? before with
    | none => simp [Frontier.advance?, hs, hb] at accepted
    | some earlier =>
      cases ha : split.mode.rebind? after with
      | none => simp [Frontier.advance?, hs, hb, ha] at accepted
      | some later =>
        simp [Frontier.advance?, hs, hb, ha] at accepted
        cases accepted
        rfl

/-- The returned frontier records the actual split, the rebound cells on
both sides and the emitted point. Up to order, its intervals are the two
halves and the rebound pending cells, and its emitted points are the earlier
ones and the cut point; the order itself is that of the interval positions. -/
theorem Frontier.advance?_result {sign : E → Int} (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after)) {next : Frontier sign}
    (accepted : frontier.advance? before selected after chosen = some next) :
    ∃ split, bisect? sign frontier.head selected.lower selected.upper = some split ∧
      ∃ pending, split.mode.reprepare? (cellsOf (before ++ after)) = some pending ∧
        next.head = split.mode.head ∧
        next.removed.Perm (frontier.removed ++ split.mode.removed.toList) ∧
        (next.cells.map (fun cell => (cell.lower, cell.upper))).Perm
          ([(selected.lower, midpoint selected.lower selected.upper),
            (midpoint selected.lower selected.upper, selected.upper)] ++
              pending.map (fun cell => (cell.lower, cell.upper))) := by
  cases hs : bisect? sign frontier.head selected.lower selected.upper with
  | none => simp [Frontier.advance?, hs] at accepted
  | some split =>
    cases hb : split.mode.rebind? before with
    | none => simp [Frontier.advance?, hs, hb] at accepted
    | some earlier =>
      cases ha : split.mode.rebind? after with
      | none => simp [Frontier.advance?, hs, hb, ha] at accepted
      | some later =>
        simp [Frontier.advance?, hs, hb, ha] at accepted
        cases accepted
        have whole := split.mode.rebind?_append hb ha
        refine ⟨split, rfl, cellsOf (earlier ++ later), (split.mode.rebind?_spec _ whole).1, rfl, ?_, ?_⟩
        · have pb := (split.mode.rebind?_spec before hb).2
          have pa := (split.mode.rebind?_spec after ha).2
          have frontierPoints : frontier.removed = pointsOf before ++ pointsOf after := by
            simp only [Frontier.removed, select_eq chosen, pointsOf, List.filterMap_append,
              List.filterMap_cons, Item.point?]
          simp only [Frontier.removed, pointsOf, List.filterMap_append, List.filterMap_cons,
            Item.point?, List.filterMap_map] at pb pa frontierPoints ⊢
          rw [frontierPoints, pb, pa]
          cases split.mode.removed with
          | none => simp
          | some v =>
            simp only [Option.toList_some, List.map_cons, List.map_nil, List.filterMap_cons,
              Item.point?, List.filterMap_nil, List.cons_append, List.nil_append, List.append_assoc,
              List.singleton_append]
            exact List.Perm.append_left _ (List.perm_append_comm (l₁ := [v]))
        · simp only [Frontier.cells, cellsOf, List.filterMap_append, List.filterMap_cons,
            Item.cell?, List.map_append, List.map_cons]
          cases split.mode.removed with
          | none =>
            simp only [Option.toList_none, List.map_nil, List.nil_append, List.filterMap_cons,
              Item.cell?, List.map_cons, List.map_append]
            exact List.perm_middle.trans (List.Perm.cons _ List.perm_middle)
          | some v =>
            simp only [Option.toList_some, List.map_cons, List.map_nil, List.cons_append,
              List.nil_append, List.filterMap_cons, Item.cell?, List.map_append]
            exact List.perm_middle.trans (List.Perm.cons _ List.perm_middle)

/-- The returned items keep every unselected position and replace the
selected cell by its two halves around the emitted cut point, in order. -/
theorem Frontier.advance?_position {sign : E → Int} (frontier : Frontier sign)
    (before : List (Item sign frontier.head)) (selected : Cell sign frontier.head)
    (after : List (Item sign frontier.head))
    (chosen : select frontier.items = some (before, selected, after)) {next : Frontier sign}
    (accepted : frontier.advance? before selected after chosen = some next) :
    ∃ split, bisect? sign frontier.head selected.lower selected.upper = some split ∧
      next.items.map Item.position =
        before.map Item.position ++
          .inl (selected.lower, midpoint selected.lower selected.upper) ::
            (split.mode.removed.toList.map .inr ++
              .inl (midpoint selected.lower selected.upper, selected.upper) ::
                after.map Item.position) := by
  cases hs : bisect? sign frontier.head selected.lower selected.upper with
  | none => simp [Frontier.advance?, hs] at accepted
  | some split =>
    cases hb : split.mode.rebind? before with
    | none => simp [Frontier.advance?, hs, hb] at accepted
    | some earlier =>
      cases ha : split.mode.rebind? after with
      | none => simp [Frontier.advance?, hs, hb, ha] at accepted
      | some later =>
        simp [Frontier.advance?, hs, hb, ha] at accepted
        cases accepted
        refine ⟨split, rfl, ?_⟩
        simp only [List.map_append, List.map_cons, split.mode.rebind?_position _ hb,
          split.mode.rebind?_position _ ha, List.map_map]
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
/-- info: 'Hex.RealClosure.Bisection.select_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.select_perm
/-- info: 'Hex.RealClosure.Bisection.traverse?_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.traverse?_nodes

/-- info: 'Hex.RealClosure.Bisection.select_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.select_count
/-- info: 'Hex.RealClosure.Bisection.traverse?_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.traverse?_stopped

/-- info: 'Hex.RealClosure.Bisection.Cell.bisect_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.Cell.bisect_eq
