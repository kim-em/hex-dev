/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Round.Basic

@[expose] public section

/-! The labelled-phase contract of the signature routes (`PLAN-refines-signature.md`
§2.4, §2.5).

`resumeBasis` runs `Signature.F4.step` while the plain checkpoint is at
`.input` and the labelled phase is at `.input` or `.rounds`. Each successful
labelled step ends in one of the exits below, which the driver turns into a
plain-F4 checkpoint:

* `.rounds`: the labelled invariant `I` (stream D's `SigInv`);
* `.interreduce`: `Round.Ready`, the hypotheses of final interreduction;
* `.complete`: `Round.Unit`, the unit basis;
* `.handover`: `Handover`, the echelon form plain F4 restarts from.

`Contract context generators I` is what the driver needs of `I`: it starts at
the end of input normalization and every labelled round from it reaches an
exit. The other input exits do not involve `I` and are proved with the
driver. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Driver
open Hex.Groebner Solve
open scoped Solve

variable (context : Context)

/-- **The handover exit**: a valid arena and scratch, and the echelon form is
a canonical, nonzero, monic basis with distinct leading monomials that spans
the input ideal when it is nonempty. Plain F4 restarts from a nonempty echelon
form (`F4.restart`) and starts from the generators otherwise. -/
structure Handover (F : List (Poly context)) (s : Workspace) (echelon : Array BasisElement) :
    Prop where
  table : TableValid s.table context.variables
  support : Support.SupportValid s.support
  basis : Round.Basis context s.table echelon
  ideal : echelon ≠ #[] →
    Ideal.span {x | x ∈ denotes context s.table echelon} = Ideal.span {f | f ∈ F}

/-- Where a successful labelled step may end, for the labelled invariant `I`:
`I` at `.rounds`, `Round.Ready` at `.interreduce`, `Round.Unit` at
`.complete` and `Handover` at `.handover`. No step ends at `.input`. -/
def Exit (F : List (Poly context)) (I : Workspace → Signature.Checkpoint → Prop)
    (s : Workspace) (cp : Signature.Checkpoint) : Prop :=
  match cp.phase with
  | .input => False
  | .rounds => I s cp
  | .interreduce => Round.Ready context F s cp.state.basis cp.cache
  | .complete => Round.Unit context F s cp.state.basis
  | .handover => Handover context F s cp.echelon

/-- **The labelled-phase contract** for raw generators and a labelled
invariant `I`, under every allowance vector:
* `valid`: `I` keeps a valid arena and support scratch;
* `input`: a successful labelled input step from a valid arena and scratch
  that ends at `.rounds` establishes `I`;
* `round`: a successful labelled round from `I` reaches an exit.

`input` and `round` are required only on contexts the signature route
supports (`Signature.supports`), the only contexts on which `resumeBasis`
runs a labelled step. -/
structure Contract (generators : Array RawPolynomial)
    (I : Workspace → Signature.Checkpoint → Prop) : Prop where
  valid : ∀ s cp, I s cp → TableValid s.table context.variables ∧ Support.SupportValid s.support
  input : ∀ (limits : Limits) (s s' : Workspace) (cp cp' : Signature.Checkpoint),
    Signature.supports context = true → cp.phase = .input →
    TableValid s.table context.variables → Support.SupportValid s.support →
    (Signature.F4.step context limits generators cp).run s = (.ok cp', s') →
    cp'.phase = .rounds → I s' cp'
  round : ∀ (limits : Limits) (s s' : Workspace) (cp cp' : Signature.Checkpoint),
    Signature.supports context = true → cp.phase = .rounds → I s cp →
    (Signature.F4.step context limits generators cp).run s = (.ok cp', s') →
    Exit context (generators.toList.map (denoteRaw context)) I s' cp'

end HexGroebnerTheory.Refines.Driver
