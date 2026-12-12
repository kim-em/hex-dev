/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Coefficients

@[expose] public section

/-! Exact checking of one sparse quotient identity `∑ qₖ·gₖ = target` over
canonical residue term lists. `combinationPortable` is the kernel-reducible
specification used by `checkBasis`; compiled replay calls an approved native
accumulator on its supported range and the portable body everywhere else. -/

namespace Hex.Groebner.Certificate

/-- Sum canonical code polynomials with a tail-recursive accumulator,
without changing their storage order. -/
def sum (C : Coefficients) (rows : List (Hex.MvPoly.Kernel.PolyList Nat)) :
    Hex.MvPoly.Kernel.PolyList Nat :=
  rows.foldl C.addPoly []

/-- Products of a sparse quotient row with the addressed basis members, or none
for an out-of-range index. -/
def sparseProducts (C : Coefficients) (basis : Array (Hex.MvPoly.Kernel.PolyList Nat)) :
    List (Nat × Hex.MvPoly.Kernel.PolyList Nat) → Option (List (Hex.MvPoly.Kernel.PolyList Nat))
  | [] => some []
  | (k, q) :: rest => do
    let g ← basis[k]?
    let rows ← sparseProducts C basis rest
    return C.mulPoly q g :: rows

/-- Specification: every index is valid and the canonical sum of the products
`q·basis[k]` equals `target` exactly as term lists. -/
def combinationPortable (C : Coefficients) (basis : Array (Hex.MvPoly.Kernel.PolyList Nat))
    (quotients : List (Nat × Hex.MvPoly.Kernel.PolyList Nat)) (target : Hex.MvPoly.Kernel.PolyList Nat) : Bool :=
  match sparseProducts C basis quotients with
  | none => false
  | some rows => Hex.MvPoly.Kernel.beq (sum C rows) target

/-- Canonical residue list with every exponent below `2^31`. -/
def combinationFits (p n : Nat) (f : Hex.MvPoly.Kernel.PolyList Nat) : Bool :=
  Hex.MvPoly.Kernel.isCanonicalMod p n f && f.all fun t => t.1.all (· < 2147483648)

/-- The native range: `2 ≤ p < 2^32`, at most 4096 variables, a fitting
target, and for every entry a fitting quotient and a valid index addressing a
fitting basis member. -/
def combinationSupported (p n : Nat) (basis : Array (Hex.MvPoly.Kernel.PolyList Nat))
    (quotients : List (Nat × Hex.MvPoly.Kernel.PolyList Nat)) (target : Hex.MvPoly.Kernel.PolyList Nat) : Bool :=
  2 ≤ p && p < 4294967296 && n ≤ 4096 && combinationFits p n target &&
    quotients.all fun e => combinationFits p n e.2 &&
      match basis[e.1]? with
      | some g => combinationFits p n g
      | none => false

/-- Pure model of the native attempt: the portable answer on the supported
range and `none` outside it. -/
def combinationAttemptPortable (p n : Nat) (basis : Array (Hex.MvPoly.Kernel.PolyList Nat))
    (quotients : List (Nat × Hex.MvPoly.Kernel.PolyList Nat)) (target : Hex.MvPoly.Kernel.PolyList Nat) : Option Bool :=
  if combinationSupported p n basis quotients target then
    some (combinationPortable (.prime p) basis quotients target) else none

/-- Native sparse accumulation (`lean_hex_groebner_combination`, in
`ffi/combination.c`). All arguments are borrowed; no Lean object is retained
or mutated. The provider validates exactly `combinationSupported` while
unpacking exponents into `uint32` vectors, and returns `none` outside it. On
the supported range it accumulates `-target` and every product term
`(s·t, a·b mod p)` for `(s,a) ∈ q`, `(t,b) ∈ basis[k]` into one open-addressed
table keyed by the exact exponent vector (multilinear hashes with per-call
random weights, so expected probes per update are constant on every input;
full-key comparison on every probe; `uint64` residues reduced below `p`), and
answers whether every
accumulated coefficient is zero. On that range the inputs are canonical, so
the canonical portable sum equals `target` as a list exactly when the
polynomial identity holds modulo `p`; that agreement is the audited native
obligation, exercised by `CombinationConformance`. Scratch storage is freed
before return; allocation failure aborts through the Lean runtime. -/
@[extern "lean_hex_groebner_combination"]
def combinationAttempt (p n : @& Nat) (basis : @& Array (Hex.MvPoly.Kernel.PolyList Nat))
    (quotients : @& List (Nat × Hex.MvPoly.Kernel.PolyList Nat)) (target : @& Hex.MvPoly.Kernel.PolyList Nat) :
    Option Bool :=
  combinationAttemptPortable p n basis quotients target

/-- The checked identity over prime residues, using the native accumulator
where supported. -/
def combinationPrime (p n : Nat) (basis : Array (Hex.MvPoly.Kernel.PolyList Nat))
    (quotients : List (Nat × Hex.MvPoly.Kernel.PolyList Nat)) (target : Hex.MvPoly.Kernel.PolyList Nat) : Bool :=
  match combinationAttempt p n basis quotients target with
  | some answer => answer
  | none => combinationPortable (.prime p) basis quotients target

/-- The checked identity: native accumulation for prime residues on its
supported range, the portable specification for every other code arithmetic. -/
def combination (C : Coefficients) (n : Nat) (basis : Array (Hex.MvPoly.Kernel.PolyList Nat))
    (quotients : List (Nat × Hex.MvPoly.Kernel.PolyList Nat)) (target : Hex.MvPoly.Kernel.PolyList Nat) : Bool :=
  match C with
  | .prime p => combinationPrime p n basis quotients target
  | C@(.ops ..) => combinationPortable C basis quotients target

/-- The dispatching check denotes its portable specification. -/
theorem combination_eq (C : Coefficients) (n : Nat) (basis : Array (Hex.MvPoly.Kernel.PolyList Nat))
    (quotients : List (Nat × Hex.MvPoly.Kernel.PolyList Nat)) (target : Hex.MvPoly.Kernel.PolyList Nat) :
    combination C n basis quotients target = combinationPortable C basis quotients target := by
  cases C with
  | ops => rfl
  | prime p =>
    show combinationPrime p n basis quotients target = _
    unfold combinationPrime combinationAttempt combinationAttemptPortable
    split <;> rename_i h <;> split at h <;> simp_all

end Hex.Groebner.Certificate
