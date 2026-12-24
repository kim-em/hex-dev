/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.IsolationRoots
public import HexRealClosure.RootMerge
public import HexSignDet.Compare
public import HexSignDet.SelectedSigns

public section

/-!
# Ordering isolated roots

An `Isolation.Root` is either a coefficient point or a root selected by a sign-determination
descriptor. `Root.compare` orders two such roots: points by the sign of their difference; a point
against a selected root by a separating descriptor endpoint (`Root.pointOrder?`) when one exists,
otherwise by the sign of `pointQuery` at the root; two selected roots by their constant terms when
both heads are monic linear, as a point against the other root when exactly one head is monic
linear (`linearPoint?`), and otherwise by the Thom-encoding comparison `fullOrder`, disjoint
isolating intervals (`Root.intervalOrder?`, `endpointsLE`), or the general `buildComparison`. `Root.sortBy`, `Root.sort` and `Completion.sort` sort roots with this
comparison, and `Root.mergeBy` merges runs that are each strictly increasing; a single input run
is returned as supplied, without comparisons. Equal roots met by a comparison are reported as an error. The `_perm`
theorems show that a successful sort permutes its input and a successful merge permutes the
concatenated runs.
-/

namespace Hex.RealClosure.Isolation

variable {E : Type u} {Ctx : Type v} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Sub E] [Mul E] [NatCast E] [Neg E] [Inv E]
variable [DecidableEq Ctx]

/-- Convert a checked ternary sign to an order. Invalid coefficient signs
remain an internal diagnostic. -/
@[expose] def signOrder (s : Int) : Except SignDet.BuildError Ordering :=
  if s = -1 then .ok .lt
  else if s = 0 then .ok .eq
  else if s = 1 then .ok .gt
  else .error .system

/-- The polynomial whose sign at a selected root compares it to a point. -/
@[expose] def pointQuery (x : E) : DensePoly E :=
  DensePoly.monomial 1 1 - DensePoly.C x

/-- A sufficient order test for two finite interval endpoints. Infinite
endpoints retain the general comparison path. Invalid signs never pass. -/
@[expose] def endpointsLE (sign : E → Int) : Endpoint E → Endpoint E → Bool
  | .finite upper, .finite lower =>
      let observed := sign (upper - lower)
      observed == -1 || observed == 0
  | _, _ => false

/-- Disjoint open descriptor intervals determine strict root order, including
intervals sharing one finite endpoint. Overlap retains general comparison. -/
@[expose] def Root.intervalOrder? {sign : E → Int} {context : Ctx}
    (left right : SignDet.Descriptor E Ctx sign context) : Option Ordering :=
  if endpointsLE sign left.raw.upper right.raw.lower then some .lt
  else if endpointsLE sign right.raw.upper left.raw.lower then some .gt
  else none

/-- A finite descriptor endpoint on the far side of a point orders the
selected root against it, because the selected root lies strictly inside the
open descriptor interval. It tests `x - lower` and then `upper - x`, one
coefficient-sign evaluation per finite endpoint tested and at most two in total,
instead of the selected-sign query that `Root.comparePoint` keeps as the
fallback. An invalid sign fails that endpoint test rather than deciding order.
Adjacent cut points and cells of one factor are always decided this way. -/
@[expose] def Root.pointOrder? {sign : E → Int} {context : Ctx}
    (d : SignDet.Descriptor E Ctx sign context) (x : E) : Option Ordering :=
  if endpointsLE sign (.finite x) d.raw.lower then some .gt
  else if endpointsLE sign d.raw.upper (.finite x) then some .lt
  else none

variable [Div E]

/-- The monic linear head `X + c` selects the exact point `0 - c`. -/
@[expose] def linearPoint? {sign : E → Int} {context : Ctx}
    (d : SignDet.Descriptor E Ctx sign context) : Option E :=
  if d.raw.head.size = 2 ∧ d.raw.head.leadingCoeff = 1 then some (0 - d.raw.head.coeff 0)
  else none

/-- Order a selected root against a point: a separating descriptor endpoint
when one exists, otherwise the shared selected-sign producer. -/
@[expose] def Root.comparePoint {sign : E → Int} {context : Ctx}
    (d : SignDet.Descriptor E Ctx sign context) (x : E) : Except SignDet.BuildError Ordering :=
  match Root.pointOrder? d x with
  | some order => .ok order
  | none =>
    match d.buildSigns [pointQuery x] with
    | .error error => .error error
    | .ok signs => signOrder signs.value

/-- Compare the actual output forms. Point comparisons use one difference.
Mixed comparisons use `Root.comparePoint`. Two monic linear heads use the
difference of their constant coefficients; one monic linear head is compared
as its exact point against the other root. Full encodings of the same head use
the shared Thom comparison. Disjoint open intervals use their endpoint order;
remaining descriptors use the common-product comparison.
No failure is interpreted as equality.
The companion proves producer success and mathematical order in all cases. -/
@[expose] def Root.compare {sign : E → Int} {context : Ctx} :
    Root sign context → Root sign context → Except SignDet.BuildError Ordering
  | .point a, .point b => signOrder (sign (a - b))
  | .selected d, .point x => Root.comparePoint d x
  | .point x, .selected d => (Root.comparePoint d x).map Ordering.swap
  | .selected a, .selected b =>
      if a.raw.head.size = 2 ∧ a.raw.head.leadingCoeff = 1 ∧
          b.raw.head.size = 2 ∧ b.raw.head.leadingCoeff = 1 then
        signOrder (sign (b.raw.head.coeff 0 - a.raw.head.coeff 0))
      else
        match linearPoint? a, linearPoint? b with
        | some x, _ => (Root.comparePoint b x).map Ordering.swap
        | none, some y => Root.comparePoint a y
        | none, none =>
          match a.fullOrder b with
          | some order => .ok order
          | none =>
            match Root.intervalOrder? a b with
            | some order => .ok order
            | none =>
              match a.buildComparison b with
              | .error error => .error error
              | .ok comparison => .ok comparison.order

/-- Sort entries by their selected roots, retaining whole entries and
comparison diagnostics. Equal roots are an internal duplicate diagnostic.
Natural merging makes concatenated sorted factor lists cost `N - 1` run-detection
comparisons plus at most `N ⌈log₂ k⌉` merge comparisons for `k` lists. -/
@[expose] def Root.sortBy {sign : E → Int} {context : Ctx} {A : Type x}
    (key : A → Root sign context) (roots : List A) : Except SignDet.BuildError (List A) :=
  Merge.sort (fun a b => (key a).compare (key b)) (fun _ _ => .error .system) roots

/-- Successful sorting is a permutation of the actual input. Mathematical
strict sortedness is separate from this computational preservation theorem. -/
theorem Root.sortBy_perm {sign : E → Int} {context : Ctx} {A : Type x}
    (key : A → Root sign context)
    {roots out : List A} (accepted : Root.sortBy key roots = .ok out) :
    out.Perm roots :=
  Merge.sort_perm (by intro _ _ _ h; cases h) roots accepted

/-- Merge runs that are each already in increasing root order, retaining
whole entries and comparison diagnostics. Equal roots are an internal
duplicate diagnostic. Merging `r` runs of `N` entries makes at most
`N ⌈log₂ r⌉` calls to `Root.compare` and none for a single run; one call may
evaluate several coefficient signs. -/
@[expose] def Root.mergeBy {sign : E → Int} {context : Ctx} {A : Type x}
    (key : A → Root sign context) (runs : List (List A)) : Except SignDet.BuildError (List A) :=
  Merge.mergeRuns (fun a b => (key a).compare (key b)) (fun _ _ => .error .system) runs

/-- A successful merge is a permutation of the concatenated runs. -/
theorem Root.mergeBy_perm {sign : E → Int} {context : Ctx} {A : Type x}
    (key : A → Root sign context)
    {runs : List (List A)} {out : List A} (accepted : Root.mergeBy key runs = .ok out) :
    out.Perm runs.flatten :=
  Merge.mergeRuns_perm (by intro _ _ _ h; cases h) runs accepted

/-- Sort roots with the actual comparator, retaining diagnostic failures. -/
@[expose] def Root.sort {sign : E → Int} {context : Ctx}
    (roots : List (Root sign context)) : Except SignDet.BuildError (List (Root sign context)) :=
  Root.sortBy id roots

/-- A successful `Root.sort` returns a permutation of its input. -/
theorem Root.sort_perm {sign : E → Int} {context : Ctx}
    {roots out : List (Root sign context)} (accepted : Root.sort roots = .ok out) :
    out.Perm roots := Root.sortBy_perm id accepted

/-- The actual completed roots, in frontier order. -/
@[expose] def Output.entries {sign : E → Int} {context : Ctx}
    (output : Output sign context) : List (Root sign context) :=
  output.roots

/-- Sort the actual completed output, retaining comparison diagnostics. -/
@[expose] def Completion.sort {sign : E → Int} {context : Ctx} {p : DensePoly E}
    (completion : Completion sign context p) :
    Except SignDet.BuildError (List (Root sign context)) :=
  Root.sort completion.roots.entries

end Hex.RealClosure.Isolation
