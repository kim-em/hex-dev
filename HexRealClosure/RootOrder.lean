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
descriptor. `Root.compare` orders two such roots: points by the sign of their difference, a point
against a selected root by the sign of `pointQuery` at the root, and two selected roots by their
constant terms when both heads are monic linear, otherwise by the Thom-encoding comparison
`fullOrder`, disjoint isolating intervals (`Root.intervalOrder?`, `endpointsLE`), or the general
`buildComparison`. `Root.insertBy`, `Root.sortBy`, `Root.insert`, `Root.sort` and
`Completion.sort` sort roots with this comparison, reporting equal roots as an error; the `_perm`
theorems show a successful sort permutes its input.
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

variable [Div E]

/-- Compare the actual output forms. Point comparisons use one difference;
mixed comparisons use the shared selected-sign producer. Two monic linear
heads use the difference of their constant coefficients. Full encodings of
the same head use the shared Thom comparison. Disjoint open intervals use
their endpoint order; remaining descriptors use the common-product comparison.
No failure is interpreted as equality.
The companion proves producer success and mathematical order in all cases. -/
@[expose] def Root.compare {sign : E → Int} {context : Ctx} :
    Root sign context → Root sign context → Except SignDet.BuildError Ordering
  | .point a, .point b => signOrder (sign (a - b))
  | .selected d, .point x =>
      match d.buildSigns [pointQuery x] with
      | .error error => .error error
      | .ok signs => signOrder signs.value
  | .point x, .selected d =>
      match d.buildSigns [pointQuery x] with
      | .error error => .error error
      | .ok signs =>
        match signOrder signs.value with
        | .error error => .error error
        | .ok order => .ok order.swap
  | .selected a, .selected b =>
      if a.raw.head.size = 2 ∧ a.raw.head.leadingCoeff = 1 ∧
          b.raw.head.size = 2 ∧ b.raw.head.leadingCoeff = 1 then
        signOrder (sign (b.raw.head.coeff 0 - a.raw.head.coeff 0))
      else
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

/-- Sort roots with the actual comparator, retaining diagnostic failures. -/
@[expose] def Root.sort {sign : E → Int} {context : Ctx}
    (roots : List (Root sign context)) : Except SignDet.BuildError (List (Root sign context)) :=
  Root.sortBy id roots

theorem Root.sort_perm {sign : E → Int} {context : Ctx}
    {roots out : List (Root sign context)} (accepted : Root.sort roots = .ok out) :
    out.Perm roots := Root.sortBy_perm id accepted

/-- Collect the actual point and descriptor output before ordering. -/
@[expose] def Output.entries {sign : E → Int} {context : Ctx}
    (output : Output sign context) : List (Root sign context) :=
  output.points.map Root.point ++ output.descriptors.map Root.selected

/-- Sort the actual completed output, retaining comparison diagnostics. -/
@[expose] def Completion.sort {sign : E → Int} {context : Ctx} {p : DensePoly E}
    (completion : Completion sign context p) :
    Except SignDet.BuildError (List (Root sign context)) :=
  Root.sort completion.roots.entries

end Hex.RealClosure.Isolation
