/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.RootFactors

public section

/-!
# Complete real roots with multiplicities

`Roots.roots?` runs `assembleRuns` (zero extraction, Yun's square-free decomposition and isolation
of each factor into ordered runs) and merges the runs by root with `Isolation.Root.mergeBy`, keeping
each multiplicity; the zero polynomial gives the separate `Output.all` case. `Roots.roots` is the total
operation; it returns an internal producer failure as `Output.error`, which the companion
proves does not occur under the coefficient interpretation laws (`roots_success`).
`roots_of_success` identifies `roots` with a successful `roots?`; `roots?_finite` describes the
merge and `roots?_all` relates the zero case to `assemble`.
-/

namespace Hex.RealClosure.Roots

variable {E : Type u} {Ctx : Type v} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Sub E] [Mul E] [NatCast E] [Neg E] [Inv E] [Div E]
variable [DecidableEq Ctx]

/-- Complete zero extraction and Yun isolation, then merge the ordered factor
runs without detaching their multiplicities. Internal failures remain
visible at this diagnostic boundary. -/
@[expose] def roots? (sign : E → Int) (context : Ctx) (p : DensePoly E) :
    Except SignDet.BuildError (Output sign context) :=
  match assembleRuns sign context p with
  | .error error => .error error
  | .ok .all => .ok .all
  | .ok (.finite runs) =>
    match Isolation.Root.mergeBy Entry.root runs with
    | .error error => .error error
    | .ok sorted => .ok (.finite sorted)

/-- The ordinary complete root operation. An internal producer failure is
returned as `Output.error`; the companion proves it does not occur when `sign`
satisfies the coefficient interpretation laws (`roots_success`). -/
@[expose] def roots (sign : E → Int) (context : Ctx) (p : DensePoly E) :
    Output sign context :=
  match roots? sign context p with
  | .ok output => output
  | .error error => .error error

/-- The checked producer reports failures through `Except`, never as `Output.error`. -/
theorem roots?_ne_error (sign : E → Int) (context : Ctx) (p : DensePoly E)
    (error : SignDet.BuildError) :
    roots? sign context p ≠ .ok (.error error) := by
  intro h
  unfold roots? at h
  repeat' (first | (split at h) | (cases h))

/-- The total API returns its actual successful checked construction. -/
theorem roots_of_success {sign : E → Int} {context : Ctx} {p : DensePoly E}
    {output : Output sign context} (built : roots? sign context p = .ok output) :
    roots sign context p = output := by simp only [roots, built]

/-- A finite checked output retains the exact factor runs and their merge. -/
theorem roots?_finite {sign : E → Int} {context : Ctx} {p : DensePoly E}
    {out : List (Entry sign context)} (built : roots? sign context p = .ok (.finite out)) :
    ∃ runs, assembleRuns sign context p = .ok (.finite runs) ∧
      Isolation.Root.mergeBy Entry.root runs = .ok out := by
  cases assembled : assembleRuns sign context p with
  | error error => simp [roots?, assembled] at built
  | ok output =>
    cases output with
    | all => simp [roots?, assembled] at built
    | finite runs =>
      cases merged : Isolation.Root.mergeBy Entry.root runs with
      | error error => simp [roots?, assembled, merged] at built
      | ok result =>
        have same : result = out := by simpa [roots?, assembled, merged] using built
        exact ⟨runs, rfl, same ▸ merged⟩

/-- The merged runs flatten to the actual assembly. -/
theorem assemble_of_runs {sign : E → Int} {context : Ctx} {p : DensePoly E}
    {runs : List (List (Entry sign context))}
    (assembled : assembleRuns sign context p = .ok (.finite runs)) :
    assemble sign context p = .ok (.finite runs.flatten) := by
  simp [assemble, assembled]

/-- Merging preserves the separate all-roots case exactly. -/
theorem roots?_all {sign : E → Int} {context : Ctx} (p : DensePoly E) :
    roots? sign context p = .ok .all ↔ assemble sign context p = .ok .all := by
  cases assembled : assembleRuns sign context p with
  | error error => simp [roots?, assemble, assembled]
  | ok output =>
    cases output with
    | all => simp [roots?, assemble, assembled]
    | finite runs =>
      cases merged : Isolation.Root.mergeBy Entry.root runs <;>
        simp [roots?, assemble, assembled, merged]

end Hex.RealClosure.Roots
