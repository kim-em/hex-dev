/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.Isolation
public import HexSignDet.RootList

public section

/-!
# Root descriptors from isolation routes

`Isolation.Output` collects the exact roots removed at bisection cut points together with root
descriptors for the remaining roots, in no particular order. `completeCell` handles one
bisection cell by its Sturm root count: none for an empty cell, one descriptor with no derivative
queries for a single-root cell, and `SignDet.Descriptor.buildRoots` otherwise. `Route.complete`
applies this to every cell of a bounded route, or `buildRoots` to a whole-line route.
`Route.completeImpl` is its compiled form: `completeItemsWith` threads one
`SignDet.MomentCache` through the cells of the frontier's head.
`complete?` runs `search?` followed by `Route.complete`, returning a `Completion` and keeping a
failed search (`none`) separate from internal errors (`complete?_none_search`,
`complete?_none_unprepared`).
-/

namespace Hex.RealClosure.Isolation

variable {E : Type u} {Ctx : Type v} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Sub E] [Mul E] [NatCast E] [Neg E] [Inv E]
variable [DecidableEq Ctx]

/-- An emitted coefficient value or a root selected by an actual descriptor.
Both forms retain the coefficient carrier and immutable context. -/
inductive Root (sign : E → Int) (context : Ctx) where
  | point (value : E)
  | selected (descriptor : SignDet.Descriptor E Ctx sign context)

/-- Root values emitted by capped bisection and descriptors completing its
remaining cells, in the order of the frontier positions. The companion proves
coverage and distinctness; increasing order is certified when factor lists are
merged. -/
structure Output (sign : E → Int) (context : Ctx) where
  /-- Roots as coefficient values or checked descriptors. Bounded completion follows frontier
  order, with descriptors in Thom order within each cell. Whole-line completion returns
  descriptors in Thom order. -/
  roots : List (Root sign context)

/-- Complete one actual cell according to its retained root count. Empty
cells emit nothing; singleton cells query no derivatives, preparing their
domain from the frontier's chain with only the endpoint guards checked. Only
unresolved cells use all-derivative enumeration. -/
@[expose] def completeCell {sign : E → Int} (context : Ctx) {head : DensePoly E}
    (chain : Sturm.PreparedDomain E) (cell : Bisection.Cell sign head) :
    Except SignDet.BuildError (List (SignDet.Descriptor E Ctx sign context)) :=
  if cell.count = 0 then .ok []
  else if cell.count = 1 then
    let raw : SignDet.RawDescriptor E Ctx :=
      ⟨context, head, .finite cell.lower, .finite cell.upper, [], []⟩
    match chain.withEndpoints? (.finite cell.lower) (.finite cell.upper) with
    | none => .error .system
    | some domain =>
      match SignDet.buildPrepared context domain [] with
      | .error error => .error error
      | .ok replay =>
        match SignDet.Descriptor.ofReplay? sign context raw replay.val with
        | none => .error .replay
        | some descriptor => .ok [descriptor]
  else
    match SignDet.Descriptor.buildRoots sign context head (.finite cell.lower) (.finite cell.upper) with
    | .error error => .error error
    | .ok none => .error .system
    | .ok (some roots) => .ok roots

/-- Complete every position of an ordered frontier: emitted points stay in
place and each cell is replaced by its descriptors in Thom order. Producer
failures stay diagnostic. -/
@[expose] def completeItems {sign : E → Int} (context : Ctx) {head : DensePoly E}
    (chain : Sturm.PreparedDomain E) :
    List (Bisection.Item sign head) → Except SignDet.BuildError (List (Root sign context))
  | [] => .ok []
  | .point value :: items =>
    match completeItems context chain items with
    | .error error => .error error
    | .ok rest => .ok (.point value :: rest)
  | .cell cell :: items =>
    match completeCell context chain cell with
    | .error error => .error error
    | .ok roots =>
      match completeItems context chain items with
      | .error error => .error error
      | .ok rest => .ok (roots.map .selected ++ rest)

/-- Complete the actual search route. Bounded completion retains every emitted
point in place and enumerates every remaining cell; whole-line completion
uses its stored head and endpoints. Compiled code runs `Route.completeImpl`
(`Route.complete_eq_impl`), which retargets the frontier's prepared domain for
unresolved cells, shares one moment cache across them, and uses the stored
whole-line domain. -/
@[expose] def Route.complete {sign : E → Int} {p : DensePoly E} (context : Ctx) :
    Route sign p → Except SignDet.BuildError (Output sign context)
  | .bounded _ frontier =>
    match completeItems context frontier.chain frontier.items with
    | .error error => .error error
    | .ok roots => .ok ⟨roots⟩
  | .whole stored =>
    match SignDet.Descriptor.buildRoots sign context stored.domain.head
        stored.domain.lower stored.domain.upper with
    | .error error => .error error
    | .ok none => .error .system
    | .ok (some roots) => .ok ⟨roots.map .selected⟩

/-- `completeCell` with a moment cache for the frontier's head. Unresolved
cells retarget the frontier's prepared domain and reuse cached moment data. -/
def completeCellWith {sign : E → Int} (context : Ctx) {head : DensePoly E}
    (chain : Sturm.PreparedDomain E) (hc : chain.sign = sign ∧ chain.head = head)
    (cache : SignDet.MomentCache sign head true) (cell : Bisection.Cell sign head) :
    Except SignDet.BuildError (List (SignDet.Descriptor E Ctx sign context)) ×
      SignDet.MomentCache sign head true :=
  if cell.count = 0 then (.ok [], cache)
  else if cell.count = 1 then (completeCell context chain cell, cache)
  else
    match SignDet.Descriptor.buildRootsWith cache context chain hc
        (.finite cell.lower) (.finite cell.upper) with
    | (.error error, cache) => (.error error, cache)
    | (.ok none, cache) => (.error .system, cache)
    | (.ok (some roots), cache) => (.ok roots, cache)

/-- The cache leaves each cell's completion unchanged. -/
theorem completeCellWith_eq {sign : E → Int} (context : Ctx) {head : DensePoly E}
    (chain : Sturm.PreparedDomain E) (hc : chain.sign = sign ∧ chain.head = head)
    (cache : SignDet.MomentCache sign head true) (cell : Bisection.Cell sign head) :
    (completeCellWith context chain hc cache cell).1 = completeCell context chain cell := by
  unfold completeCellWith
  split
  · simp only [completeCell, *, ↓reduceIte]
  · split
    · rfl
    · rename_i h0 h1
      have he := SignDet.Descriptor.buildRootsWith_eq cache context chain hc
        (.finite cell.lower) (.finite cell.upper)
      revert he
      generalize SignDet.Descriptor.buildRootsWith cache context chain hc _ _ = r
      obtain ⟨r, c⟩ := r
      intro he
      dsimp only at he
      simp only [completeCell, h0, h1, ↓reduceIte, ← he]
      rcases r with _ | _ | _ <;> rfl

/-- `completeItems` threading one moment cache through every cell. -/
def completeItemsWith {sign : E → Int} (context : Ctx) {head : DensePoly E}
    (chain : Sturm.PreparedDomain E) (hc : chain.sign = sign ∧ chain.head = head)
    (cache : SignDet.MomentCache sign head true) :
    List (Bisection.Item sign head) →
      Except SignDet.BuildError (List (Root sign context)) × SignDet.MomentCache sign head true
  | [] => (.ok [], cache)
  | .point value :: items =>
    match completeItemsWith context chain hc cache items with
    | (.error error, cache) => (.error error, cache)
    | (.ok rest, cache) => (.ok (.point value :: rest), cache)
  | .cell cell :: items =>
    match completeCellWith context chain hc cache cell with
    | (.error error, cache) => (.error error, cache)
    | (.ok roots, cache) =>
      match completeItemsWith context chain hc cache items with
      | (.error error, cache) => (.error error, cache)
      | (.ok rest, cache) => (.ok (roots.map .selected ++ rest), cache)

/-- The threaded cache leaves frontier completion unchanged. -/
theorem completeItemsWith_eq {sign : E → Int} (context : Ctx) {head : DensePoly E}
    (chain : Sturm.PreparedDomain E) (hc : chain.sign = sign ∧ chain.head = head)
    (cache : SignDet.MomentCache sign head true) (items : List (Bisection.Item sign head)) :
    (completeItemsWith context chain hc cache items).1 = completeItems context chain items := by
  induction items generalizing cache with
  | nil => rfl
  | cons item items ih =>
    cases item with
    | point value =>
      have he := ih cache
      unfold completeItemsWith completeItems
      revert he
      generalize completeItemsWith context chain hc cache items = r
      obtain ⟨r, c⟩ := r
      intro he
      dsimp only at he
      rw [← he]
      rcases r with _ | _ <;> rfl
    | cell cell =>
      have hcell := completeCellWith_eq context chain hc cache cell
      unfold completeItemsWith completeItems
      revert hcell
      generalize completeCellWith context chain hc cache cell = r
      obtain ⟨r, c⟩ := r
      intro hcell
      dsimp only at hcell
      rw [← hcell]
      rcases r with _ | roots
      · rfl
      · have he := ih c
        dsimp only
        revert he
        generalize completeItemsWith context chain hc c items = q
        obtain ⟨q, d⟩ := q
        intro he
        dsimp only at he
        rw [← he]
        rcases q with _ | _ <;> rfl

/-- Compiled form of `Route.complete`: one moment cache is shared by all
cells of a bounded route, and the whole-line route uses its stored domain. -/
def Route.completeImpl {sign : E → Int} {p : DensePoly E} (context : Ctx) :
    Route sign p → Except SignDet.BuildError (Output sign context)
  | .bounded _ frontier =>
    match (completeItemsWith context frontier.chain frontier.bound [] frontier.items).1 with
    | .error error => .error error
    | .ok roots => .ok ⟨roots⟩
  | .whole stored =>
    match (SignDet.Descriptor.buildRootsWith [] context stored.domain ⟨stored.bound.1, rfl⟩
        stored.domain.lower stored.domain.upper).1 with
    | .error error => .error error
    | .ok none => .error .system
    | .ok (some roots) => .ok ⟨roots.map .selected⟩

/-- Compiled code runs `Route.completeImpl` for `Route.complete`. -/
@[csimp] theorem Route.complete_eq_impl : @Route.complete = @Route.completeImpl := by
  funext E Ctx _ _ _ _ _ _ _ _ _ _ sign p context route
  cases route with
  | bounded bound frontier =>
    simp only [Route.complete, Route.completeImpl, completeItemsWith_eq]
  | whole stored =>
    simp only [Route.complete, Route.completeImpl, SignDet.Descriptor.buildRootsWith_eq]

/-- Successful completion tied to the actual capped search and enumeration.
All constructor evidence is erased from native execution. -/
structure Completion (sign : E → Int) (context : Ctx) (p : DensePoly E) where
  private mk ::
  /-- The checked search of the input. -/
  search : Search sign p
  /-- The completed roots. -/
  roots : Output sign context
  /-- `roots` is the result of completing the search's route. -/
  computed : search.route.complete context = .ok roots

/-- Run finite bound search, capped bisection and shared descriptor enumeration.
The absent search domain is separate from internal producer failures. -/
def complete? (sign : E → Int) (context : Ctx) (p : DensePoly E) :
    Except SignDet.BuildError (Option (Completion sign context p)) :=
  match search? sign p with
  | none =>
    match Bounds.find? sign p with
    | none => .ok none
    | some bound =>
      if (Bisection.Frontier.prepare? sign p (-bound.value) bound.value).isSome then
        .error .system
      else .ok none
  | some search =>
    match h : search.route.complete context with
    | .error error => .error error
    | .ok roots => .ok (some ⟨search, roots, h⟩)

/-- Successful dispatch and completion give the actual checked wrapper result. -/
theorem complete?_of_search {sign : E → Int} {context : Ctx} {p : DensePoly E}
    (search : Search sign p) (searched : search? sign p = some search)
    (roots : Output sign context) (completed : search.route.complete context = .ok roots) :
    ∃ result, complete? sign context p = .ok (some result) := by
  unfold complete?
  simp only [searched]
  split
  · rename_i error failed
    rw [completed] at failed
    cases failed
  · exact ⟨_, rfl⟩

/-- An absent completed domain came from a failed search. -/
theorem complete?_none_search {sign : E → Int} {context : Ctx}
    {p : DensePoly E} (absent : complete? sign context p = .ok none) :
    search? sign p = none := by
  cases searched : search? sign p with
  | none => rfl
  | some search =>
    simp only [complete?, searched] at absent
    split at absent <;> cases absent

/-- A missing completed domain after an accepted finite bound means the
initial domain itself was rejected. Failure after that point is diagnostic. -/
theorem complete?_none_unprepared {sign : E → Int} {context : Ctx}
    {p : DensePoly E} {bound : Bounds.Bound sign p}
    (accepted : complete? sign context p = .ok none)
    (bounded : Bounds.find? sign p = some bound) :
    Bisection.Frontier.prepare? sign p (-bound.value) bound.value = none := by
  cases prepared : Bisection.Frontier.prepare? sign p (-bound.value) bound.value with
  | none => rfl
  | some initial =>
    cases searched : search? sign p with
    | none => simp [complete?, searched, bounded, prepared] at accepted
    | some search =>
      simp only [complete?, searched] at accepted
      split at accepted <;> cases accepted

end Hex.RealClosure.Isolation
