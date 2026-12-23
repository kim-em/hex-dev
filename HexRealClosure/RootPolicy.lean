/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.IsolationPolicy
public import HexRealClosure.CompleteRoots
public import HexRealClosure.ZeroFactor
public import HexRealClosure.Yun

public section

/-!
# Complete real roots under an isolation policy

`Roots.Policy.assemble` follows `Roots.assemble` (removal of the power of `X`, Yun's square-free
decomposition, completion of each factor) but completes each factor with the given
`Isolation.Policy`; `Roots.Policy.factorEntries` completes and flattens a given factor list. `Roots.Policy.roots?` merges the finite assembled runs (one per factor,
plus a singleton run for zero when a positive power of `X` was extracted) with
`Isolation.Root.mergeBy`, and `Roots.Policy.roots` is the total form, using `Roots.roots` directly
for the standard policy. The `_standard` theorems show the standard policy agrees with the
default pipeline, and `roots_of_success`, `roots?_finite` and `roots?_all` describe the results.
-/

namespace Hex.RealClosure.Roots.Policy

variable {E : Type u} {Ctx : Type v} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Sub E] [Mul E] [NatCast E] [Neg E] [Inv E]
variable [DecidableEq Ctx]

/-- Complete each actual Yun factor under the selected isolation policy and
attach its emitted label, giving one run per factor in factor order. An
absent factor domain or a zero label is an internal error, never an empty
result. -/
@[expose] def factorRuns (policy : Isolation.Policy) (sign : E → Int) (context : Ctx) :
    List (DensePoly E × Nat) → Except SignDet.BuildError (List (List (Entry sign context)))
  | [] => .ok []
  | (factor, label) :: rest =>
    if positive : 0 < label then
      match policy.complete? sign context factor with
      | .error error => .error error
      | .ok none => .error .system
      | .ok (some completion) =>
        match factorRuns policy sign context rest with
        | .error error => .error error
        | .ok runs => .ok
            (completion.entries.map (fun root => ⟨root, label, positive⟩) :: runs)
    else .error .system

/-- All factor entries, in factor order. -/
@[expose] def factorEntries (policy : Isolation.Policy) (sign : E → Int) (context : Ctx)
    (factors : List (DensePoly E × Nat)) : Except SignDet.BuildError (List (Entry sign context)) :=
  match factorRuns policy sign context factors with
  | .error error => .error error
  | .ok runs => .ok runs.flatten

/-- `factorEntries` of the empty factor list succeeds with no entries. -/
@[simp] theorem factorEntries_nil (policy : Isolation.Policy) (sign : E → Int) (context : Ctx) :
    factorEntries policy sign context [] = .ok [] := rfl

/-- The flattened entries unfold exactly as the factor recursion. -/
theorem factorEntries_cons_eq (policy : Isolation.Policy) (sign : E → Int) (context : Ctx)
    (factor : DensePoly E) (label : Nat) (rest : List (DensePoly E × Nat)) :
    factorEntries policy sign context ((factor, label) :: rest) =
      if positive : 0 < label then
        match policy.complete? sign context factor with
        | .error error => .error error
        | .ok none => .error .system
        | .ok (some completion) =>
          match factorEntries policy sign context rest with
          | .error error => .error error
          | .ok entries => .ok
              (completion.entries.map (fun root => ⟨root, label, positive⟩) ++ entries)
      else .error .system := by
  by_cases positive : 0 < label
  · simp only [factorEntries, factorRuns, positive, dite_true]
    cases policy.complete? sign context factor with
    | error e => rfl
    | ok result =>
      cases result with
      | none => rfl
      | some completion =>
        cases factorRuns policy sign context rest with
        | error e => rfl
        | ok runs => simp
  · simp [factorEntries, factorRuns, positive]

/-- Successful recursion retains the actual completion of the first factor
and the actual result of completing every remaining factor. -/
theorem factorEntries_cons {policy : Isolation.Policy} {sign : E → Int} {context : Ctx}
    {factor : DensePoly E} {label : Nat} {rest : List (DensePoly E × Nat)}
    {out : List (Entry sign context)}
    (accepted : factorEntries policy sign context ((factor, label) :: rest) = .ok out) :
    ∃ positive : 0 < label, ∃ completion : Isolation.Output sign context,
      ∃ entries, policy.complete? sign context factor = .ok (some completion) ∧
        factorEntries policy sign context rest = .ok entries ∧
        out = completion.entries.map (fun root => ⟨root, label, positive⟩) ++ entries := by
  rw [factorEntries_cons_eq] at accepted
  by_cases positive : 0 < label
  · cases produced : policy.complete? sign context factor with
    | error error => simp [positive, produced] at accepted
    | ok result =>
      cases result with
      | none => simp [positive, produced] at accepted
      | some completion =>
        cases remaining : factorEntries policy sign context rest with
        | error error => simp [positive, produced, remaining] at accepted
        | ok entries =>
          exact ⟨positive, completion, entries, rfl, rfl, by
            simpa [positive, produced, remaining] using accepted.symm⟩
  · simp [positive] at accepted

/-- The standard policy executes the original factor completion exactly. -/
theorem factorRuns_standard (sign : E → Int) (context : Ctx)
    (factors : List (DensePoly E × Nat)) :
    factorRuns .standard sign context factors = Roots.factorRuns sign context factors := by
  induction factors with
  | nil => rfl
  | cons factor factors ih =>
    rcases factor with ⟨p, label⟩
    by_cases positive : 0 < label
    · cases produced : Isolation.complete? sign context p with
      | error error => simp [factorRuns, Roots.factorRuns, positive,
          Isolation.Policy.complete?_standard, produced, Except.map]
      | ok result =>
        cases result with
        | none => simp [factorRuns, Roots.factorRuns, positive,
            Isolation.Policy.complete?_standard, produced, Except.map]
        | some completion =>
          simp [factorRuns, Roots.factorRuns, positive,
            Isolation.Policy.complete?_standard, produced, Except.map, ih]
          rfl
    · simp [factorRuns, Roots.factorRuns, positive]

/-- The standard policy flattens the original factor completion exactly. -/
theorem factorEntries_standard (sign : E → Int) (context : Ctx)
    (factors : List (DensePoly E × Nat)) :
    factorEntries .standard sign context factors = Roots.factorEntries sign context factors := by
  simp only [factorEntries, Roots.factorEntries, factorRuns_standard]
  rfl

variable [Div E]

/-- Execute zero extraction, the raw Yun recurrence and every actual factor
completion under the selected policy, keeping the factor runs apart for the
merge. The extracted zero is restored once with its original label. -/
@[expose] def assembleRuns (policy : Isolation.Policy) (sign : E → Int) (context : Ctx)
    (p : DensePoly E) : Except SignDet.BuildError (Assembly sign context) :=
  if p.isZero then .ok .all
  else
    let removed := ZeroFactor.remove p
    match Yun.decomposeRaw removed.1 with
    | .zero => .error .system
    | .factors _ factors =>
      match factorRuns policy sign context factors.toList with
      | .error error => .error error
      | .ok runs =>
        if positive : 0 < removed.2 then
          .ok (.finite ([⟨.point 0, removed.2, positive⟩] :: runs))
        else .ok (.finite runs)

/-- The assembled entries, in run order. This intermediate result retains
diagnostics and is not globally ordered. -/
@[expose] def assemble (policy : Isolation.Policy) (sign : E → Int) (context : Ctx) (p : DensePoly E) :
    Except SignDet.BuildError (Output sign context) :=
  match assembleRuns policy sign context p with
  | .error error => .error error
  | .ok .all => .ok .all
  | .ok (.finite runs) => .ok (.finite runs.flatten)

/-- Flattened assembly unfolds as zero extraction, Yun and the flattened
factor entries. -/
theorem assemble_eq (policy : Isolation.Policy) (sign : E → Int) (context : Ctx)
    (p : DensePoly E) :
    assemble policy sign context p =
      if p.isZero then .ok .all
      else
        let removed := ZeroFactor.remove p
        match Yun.decomposeRaw removed.1 with
        | .zero => .error .system
        | .factors _ factors =>
          match factorEntries policy sign context factors.toList with
          | .error error => .error error
          | .ok entries =>
            if positive : 0 < removed.2 then
              .ok (.finite (⟨.point 0, removed.2, positive⟩ :: entries))
            else .ok (.finite entries) := by
  by_cases zero : p.isZero
  · simp [assemble, assembleRuns, zero]
  · simp only [assemble, assembleRuns, zero, Bool.false_eq_true, ↓reduceIte]
    cases Yun.decomposeRaw (ZeroFactor.remove p).1 with
    | zero => rfl
    | factors _ factors =>
      simp only [factorEntries]
      cases factorRuns policy sign context factors.toList with
      | error e => rfl
      | ok runs =>
        by_cases positive : 0 < (ZeroFactor.remove p).2 <;> simp [positive]

/-- Assembly reports producer failures through `Except`, never as `Output.error`. -/
theorem assemble_ne_error (policy : Isolation.Policy) (sign : E → Int) (context : Ctx)
    (p : DensePoly E) (error : SignDet.BuildError) :
    assemble policy sign context p ≠ .ok (.error error) := by
  intro h
  unfold assemble at h
  repeat' (first | (split at h) | (cases h) | (dsimp only at h))

/-- The standard policy retains the original Yun and zero extraction pipeline. -/
theorem assembleRuns_standard (sign : E → Int) (context : Ctx) (p : DensePoly E) :
    assembleRuns .standard sign context p = Roots.assembleRuns sign context p := by
  simp only [assembleRuns, Roots.assembleRuns, factorRuns_standard]
  rfl

/-- The standard policy retains the original flattened assembly. -/
theorem assemble_standard (sign : E → Int) (context : Ctx) (p : DensePoly E) :
    assemble .standard sign context p = Roots.assemble sign context p := by
  simp only [assemble, Roots.assemble, assembleRuns_standard]
  rfl

/-- Run the selected finite isolation policy for every actual Yun factor,
then merge the ordered factor runs with their original multiplicities. -/
@[expose] def roots? (policy : Isolation.Policy) (sign : E → Int) (context : Ctx)
    (p : DensePoly E) : Except SignDet.BuildError (Output sign context) :=
  match assembleRuns policy sign context p with
  | .error error => .error error
  | .ok .all => .ok .all
  | .ok (.finite runs) =>
    match Isolation.Root.mergeBy Entry.root runs with
    | .error error => .error error
    | .ok sorted => .ok (.finite sorted)

/-- The checked producer reports failures through `Except`, never as `Output.error`. -/
theorem roots?_ne_error (policy : Isolation.Policy) (sign : E → Int) (context : Ctx)
    (p : DensePoly E) (error : SignDet.BuildError) :
    roots? policy sign context p ≠ .ok (.error error) := by
  intro h
  unfold roots? at h
  repeat' (first | (split at h) | (cases h))

/-- The default diagnostic API is unchanged, including internal errors. -/
theorem roots?_standard (sign : E → Int) (context : Ctx) (p : DensePoly E) :
    roots? .standard sign context p = Roots.roots? sign context p := by
  simp only [roots?, Roots.roots?, assembleRuns_standard]
  rfl

/-- The ordinary complete root operation for a policy. An internal producer
failure is returned as `Output.error`; the companion proves it does not occur
when `sign` satisfies the coefficient interpretation laws (`roots_success`). -/
@[expose] def roots (policy : Isolation.Policy) (sign : E → Int) (context : Ctx) (p : DensePoly E) :
    Output sign context :=
  match policy with
  | .standard => Roots.roots sign context p
  | policy =>
    match roots? policy sign context p with
    | .ok output => output
    | .error error => .error error

/-- Standard ordinary roots use the original implementation. -/
theorem roots_standard (sign : E → Int) (context : Ctx) (p : DensePoly E) :
    roots .standard sign context p = Roots.roots sign context p := rfl

/-- The total API returns its actual successful checked construction. -/
theorem roots_of_success {policy : Isolation.Policy} {sign : E → Int} {context : Ctx} {p : DensePoly E}
    {output : Output sign context} (built : roots? policy sign context p = .ok output) :
    roots policy sign context p = output := by
  cases policy with
  | standard =>
    exact Roots.roots_of_success (by rwa [roots?_standard] at built)
  | bounded => simp only [roots, built]
  | whole => simp only [roots, built]

/-- A finite checked output retains the exact factor runs and their merge. -/
theorem roots?_finite {policy : Isolation.Policy} {sign : E → Int} {context : Ctx} {p : DensePoly E}
    {out : List (Entry sign context)} (built : roots? policy sign context p = .ok (.finite out)) :
    ∃ runs, assembleRuns policy sign context p = .ok (.finite runs) ∧
      Isolation.Root.mergeBy Entry.root runs = .ok out := by
  cases assembled : assembleRuns policy sign context p with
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
theorem assemble_of_runs {policy : Isolation.Policy} {sign : E → Int} {context : Ctx}
    {p : DensePoly E} {runs : List (List (Entry sign context))}
    (assembled : assembleRuns policy sign context p = .ok (.finite runs)) :
    assemble policy sign context p = .ok (.finite runs.flatten) := by
  simp [assemble, assembled]

/-- Merging preserves the separate all-roots case exactly. -/
theorem roots?_all (policy : Isolation.Policy) {sign : E → Int} {context : Ctx} (p : DensePoly E) :
    roots? policy sign context p = .ok .all ↔ assemble policy sign context p = .ok .all := by
  cases assembled : assembleRuns policy sign context p with
  | error error => simp [roots?, assemble, assembled]
  | ok output =>
    cases output with
    | all => simp [roots?, assemble, assembled]
    | finite runs =>
      cases merged : Isolation.Root.mergeBy Entry.root runs <;>
        simp [roots?, assemble, assembled, merged]

end Hex.RealClosure.Roots.Policy
