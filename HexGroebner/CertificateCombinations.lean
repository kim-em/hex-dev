/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CertificateCombination

@[expose] public section

/-! Every quotient identity of a pair check in one native call
(`combinationsAttempt`). `combinations_eq` states that the batch decides each
row as `combination` does. -/

namespace Hex.Groebner.Certificate

/-- One quotient identity: the quotient entries and the target. -/
abbrev Row := List (Nat × Hex.MvPoly.Kernel.PolyList Nat) × Hex.MvPoly.Kernel.PolyList Nat

/-- Pure model of the native batch: the portable answer of every row when every
row is in `combinationSupported`, and `none` otherwise. -/
def combinationsAttemptPortable (p n : Nat) (basis : Array (Hex.MvPoly.Kernel.PolyList Nat)) (rows : List Row) :
    Option (List Bool) :=
  if rows.all fun r => combinationSupported p n basis r.1 r.2 then
    some (rows.map fun r => combinationPortable (.prime p) basis r.1 r.2) else none

/-- Native batch of `combinationAttempt` (`lean_hex_groebner_combinations`, in
`ffi/combination.c`). All arguments are borrowed; no Lean object is retained or
mutated. The provider validates `combinationSupported` for every row and
returns `none` if any row is outside it. Otherwise it decides every row as
`lean_hex_groebner_combination` does, parsing each addressed basis member once
for the whole call and clearing one accumulation table between rows. Agreement
with this body is the audited native obligation, exercised by
`CombinationConformance` and `certificate_native_selftest.c`. Scratch storage
is freed before return; allocation failure aborts through the Lean runtime. -/
@[extern "lean_hex_groebner_combinations"]
def combinationsAttempt (p n : @& Nat) (basis : @& Array (Hex.MvPoly.Kernel.PolyList Nat)) (rows : @& List Row) :
    Option (List Bool) :=
  combinationsAttemptPortable p n basis rows

theorem combinationsAttempt_some {p n : Nat} {basis : Array (Hex.MvPoly.Kernel.PolyList Nat)} {rows : List Row}
    {answers : List Bool} (h : combinationsAttempt p n basis rows = some answers) :
    answers = rows.map fun r => combination (.prime p) n basis r.1 r.2 := by
  unfold combinationsAttempt combinationsAttemptPortable at h
  split at h
  · simp only [Option.some.injEq] at h
    simp only [← h, combination_eq]
  · simp at h

/-- Every row's identity, natively in one call for prime residues where
supported, otherwise row by row. -/
def combinations (C : Coefficients) (n : Nat) (basis : Array (Hex.MvPoly.Kernel.PolyList Nat)) (rows : List Row) :
    List Bool :=
  match C with
  | .prime p =>
    match combinationsAttempt p n basis rows with
    | some answers => answers
    | none => rows.map fun r => combination (.prime p) n basis r.1 r.2
  | C => rows.map fun r => combination C n basis r.1 r.2

theorem combinations_eq (C : Coefficients) (n : Nat) (basis : Array (Hex.MvPoly.Kernel.PolyList Nat)) (rows : List Row) :
    combinations C n basis rows = rows.map fun r => combination C n basis r.1 r.2 := by
  unfold combinations
  split
  · split
    · exact combinationsAttempt_some ‹_›
    · rfl
  · rfl

end Hex.Groebner.Certificate
