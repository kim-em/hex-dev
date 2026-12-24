/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.RootOrder
public import HexRealClosure.ZeroFactor
public import HexRealClosure.Yun

public section

/-!
# Assembling roots from Yun factors

`Roots.Entry` is an isolated root with a positive multiplicity, and `Roots.Output` is either `all`
(for the zero polynomial) or a finite list of entries. `Roots.assemble` removes the power of `X`
with `ZeroFactor.remove`, runs the square-free decomposition `Yun.decomposeRaw`, and completes each
factor with `Isolation.complete?` through `factorEntries`, labelling its roots with the factor's
multiplicity and restoring the root at zero. The result is not yet ordered; `factorEntries_cons`
unfolds one successful step.
-/

namespace Hex.RealClosure.Roots

variable {E : Type u} {Ctx : Type v} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Sub E] [Mul E] [NatCast E] [Neg E] [Inv E]
variable [DecidableEq Ctx]

/-- One selected output value with its original positive multiplicity. -/
structure Entry (sign : E → Int) (context : Ctx) where
  /-- The selected root. -/
  root : Isolation.Root sign context
  /-- The positive multiplicity label attached to this root. -/
  multiplicity : Nat
  /-- The multiplicity is positive. -/
  positive : 0 < multiplicity

/-- Root output, retaining zero's separate all-roots case without finite
multiplicities. `assemble` produces intermediate entries; `roots` orders them
and its companion proves total success and exact mathematical roots. `error`
reports an internal producer failure, which the companion excludes under the
coefficient interpretation laws. -/
inductive Output (sign : E → Int) (context : Ctx) where
  | all
  | finite (entries : List (Entry sign context))
  | error (error : SignDet.BuildError)

/-- Complete each actual Yun factor and attach its emitted label, giving one
run per factor in factor order. Each run lists its factor's roots in the
order of the completed frontier, which the companion proves increasing. An
absent factor domain or a zero label is an internal error, never an empty
result. -/
@[expose] def factorRuns (sign : E → Int) (context : Ctx) :
    List (DensePoly E × Nat) → Except SignDet.BuildError (List (List (Entry sign context)))
  | [] => .ok []
  | (factor, label) :: rest =>
    if positive : 0 < label then
      match Isolation.complete? sign context factor with
      | .error error => .error error
      | .ok none => .error .system
      | .ok (some completion) =>
        match factorRuns sign context rest with
        | .error error => .error error
        | .ok runs => .ok
            (completion.roots.entries.map (fun root => ⟨root, label, positive⟩) :: runs)
    else .error .system

/-- All factor entries, in factor order. -/
@[expose] def factorEntries (sign : E → Int) (context : Ctx)
    (factors : List (DensePoly E × Nat)) : Except SignDet.BuildError (List (Entry sign context)) :=
  match factorRuns sign context factors with
  | .error error => .error error
  | .ok runs => .ok runs.flatten

/-- `factorEntries` of the empty factor list succeeds with no entries. -/
@[simp] theorem factorEntries_nil (sign : E → Int) (context : Ctx) :
    factorEntries sign context [] = .ok [] := rfl

/-- The flattened entries unfold exactly as the factor recursion. -/
theorem factorEntries_cons_eq (sign : E → Int) (context : Ctx) (factor : DensePoly E)
    (label : Nat) (rest : List (DensePoly E × Nat)) :
    factorEntries sign context ((factor, label) :: rest) =
      if positive : 0 < label then
        match Isolation.complete? sign context factor with
        | .error error => .error error
        | .ok none => .error .system
        | .ok (some completion) =>
          match factorEntries sign context rest with
          | .error error => .error error
          | .ok entries => .ok
              (completion.roots.entries.map (fun root => ⟨root, label, positive⟩) ++ entries)
      else .error .system := by
  by_cases positive : 0 < label
  · simp only [factorEntries, factorRuns, positive, dite_true]
    cases Isolation.complete? sign context factor with
    | error e => rfl
    | ok result =>
      cases result with
      | none => rfl
      | some completion =>
        cases factorRuns sign context rest with
        | error e => rfl
        | ok runs => simp
  · simp [factorEntries, factorRuns, positive]

/-- Successful recursion retains the actual completion of the first factor
and the actual result of completing every remaining factor. -/
theorem factorEntries_cons {sign : E → Int} {context : Ctx}
    {factor : DensePoly E} {label : Nat} {rest : List (DensePoly E × Nat)}
    {out : List (Entry sign context)}
    (accepted : factorEntries sign context ((factor, label) :: rest) = .ok out) :
    ∃ positive : 0 < label, ∃ completion : Isolation.Completion sign context factor,
      ∃ entries, Isolation.complete? sign context factor = .ok (some completion) ∧
        factorEntries sign context rest = .ok entries ∧
        out = completion.roots.entries.map (fun root => ⟨root, label, positive⟩) ++ entries := by
  rw [factorEntries_cons_eq] at accepted
  by_cases positive : 0 < label
  · cases produced : Isolation.complete? sign context factor with
    | error error => simp [positive, produced] at accepted
    | ok result =>
      cases result with
      | none => simp [positive, produced] at accepted
      | some completion =>
        cases remaining : factorEntries sign context rest with
        | error error => simp [positive, produced, remaining] at accepted
        | ok entries =>
          exact ⟨positive, completion, entries, rfl, rfl, by
            simpa [positive, produced, remaining] using accepted.symm⟩
  · simp [positive] at accepted

variable [Div E]

/-- Zero extraction and Yun completion before the global merge: either every
value is a root, or one run per factor, with the extracted zero first as a
singleton run. -/
inductive Assembly (sign : E → Int) (context : Ctx) where
  | all
  | finite (runs : List (List (Entry sign context)))

/-- Execute zero extraction, the raw Yun recurrence and every actual factor
completion, keeping the factor runs apart for the merge. The extracted zero
is restored once with its original label, as a separate one-entry run.
Diagnostics are retained. -/
@[expose] def assembleRuns (sign : E → Int) (context : Ctx) (p : DensePoly E) :
    Except SignDet.BuildError (Assembly sign context) :=
  if p.isZero then .ok .all
  else
    let removed := ZeroFactor.remove p
    match Yun.decomposeRaw removed.1 with
    | .zero => .error .system
    | .factors _ factors =>
      match factorRuns sign context factors.toList with
      | .error error => .error error
      | .ok runs =>
        if positive : 0 < removed.2 then
          .ok (.finite ([⟨.point 0, removed.2, positive⟩] :: runs))
        else .ok (.finite runs)

/-- The assembled entries, in run order. This intermediate result retains
diagnostics and is not globally ordered. -/
@[expose] def assemble (sign : E → Int) (context : Ctx) (p : DensePoly E) :
    Except SignDet.BuildError (Output sign context) :=
  match assembleRuns sign context p with
  | .error error => .error error
  | .ok .all => .ok .all
  | .ok (.finite runs) => .ok (.finite runs.flatten)

/-- Flattened assembly unfolds as zero extraction, Yun and the flattened
factor entries. -/
theorem assemble_eq (sign : E → Int) (context : Ctx) (p : DensePoly E) :
    assemble sign context p =
      if p.isZero then .ok .all
      else
        let removed := ZeroFactor.remove p
        match Yun.decomposeRaw removed.1 with
        | .zero => .error .system
        | .factors _ factors =>
          match factorEntries sign context factors.toList with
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
      cases factorRuns sign context factors.toList with
      | error e => rfl
      | ok runs =>
        by_cases positive : 0 < (ZeroFactor.remove p).2 <;> simp [positive]

/-- Assembly reports producer failures through `Except`, never as `Output.error`. -/
theorem assemble_ne_error (sign : E → Int) (context : Ctx) (p : DensePoly E)
    (error : SignDet.BuildError) : assemble sign context p ≠ .ok (.error error) := by
  intro h
  unfold assemble at h
  repeat' (first | (split at h) | (cases h) | (dsimp only at h))

end Hex.RealClosure.Roots
