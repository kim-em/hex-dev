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
accumulator, for prime residues or for digit codes with closure or table
products, on its supported range and the portable body everywhere else. -/

namespace Hex.Groebner.Certificate

/-- Add adjacent pairs of rows. -/
def pairUp (C : Coefficients) : List (Hex.MvPoly.Kernel.PolyList Nat) → List (Hex.MvPoly.Kernel.PolyList Nat)
  | a :: b :: rest => C.addPoly a b :: pairUp C rest
  | rows => rows

/-- Rounds of `pairUp` until one row remains, at most `fuel` of them; the
remaining rows are then added in order. -/
def sumRounds (C : Coefficients) : Nat → List (Hex.MvPoly.Kernel.PolyList Nat) → Hex.MvPoly.Kernel.PolyList Nat
  | _, [] => []
  | _, [a] => a
  | 0, rows => rows.foldl C.addPoly []
  | fuel + 1, rows => sumRounds C fuel (pairUp C rows)

/-- Sum canonical code polynomials as a balanced tree of additions, without
changing their storage order. Each term takes part in logarithmically many
merges, rather than one per later row as in a left fold; this matters most
under kernel reduction. -/
def sum (C : Coefficients) (rows : List (Hex.MvPoly.Kernel.PolyList Nat)) :
    Hex.MvPoly.Kernel.PolyList Nat :=
  sumRounds C rows.length rows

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

/-- The native range for digit codes: `2 ≤ p < 2^32`, `p^k < 2^32`, at most 4096
variables, a fitting target, and for every entry a fitting quotient, a valid
index addressing a fitting basis member, and every product `mul a b` of a
quotient code and a member code below `p^k`. -/
def combinationDigitsSupported (p k : Nat) (mul : Nat → Nat → Nat) (n : Nat)
    (basis : Array (Hex.MvPoly.Kernel.PolyList Nat))
    (quotients : List (Nat × Hex.MvPoly.Kernel.PolyList Nat)) (target : Hex.MvPoly.Kernel.PolyList Nat) : Bool :=
  2 ≤ p && p < 4294967296 && p ^ k < 4294967296 && n ≤ 4096 &&
    combinationFits (p ^ k) n target &&
    quotients.all fun e => combinationFits (p ^ k) n e.2 &&
      match basis[e.1]? with
      | some g => combinationFits (p ^ k) n g &&
          e.2.all fun s => g.all fun t => Nat.blt (mul s.2 t.2) (p ^ k)
      | none => false

/-- Pure model of the native digit-code attempt: the portable answer on the
supported range and `none` outside it. -/
def combinationDigitsAttemptPortable (p k : Nat) (mul : Nat → Nat → Nat) (neg : Nat → Nat)
    (n : Nat) (basis : Array (Hex.MvPoly.Kernel.PolyList Nat))
    (quotients : List (Nat × Hex.MvPoly.Kernel.PolyList Nat)) (target : Hex.MvPoly.Kernel.PolyList Nat) :
    Option Bool :=
  if combinationDigitsSupported p k mul n basis quotients target then
    some (combinationPortable (.digits p k mul neg) basis quotients target) else none

/-- Native sparse accumulation over digit codes
(`lean_hex_groebner_combination_digits`, in `ffi/combination_digits.c`). All
arguments are borrowed; no Lean object is retained or mutated. The provider
validates exactly `combinationDigitsSupported`, forming every product with the
`mul` closure itself and returning `none` when one is not below `p^k`. On the
supported range it accumulates the digitwise negation of `target` and every
nonzero product into one hash table keyed by the exact exponent vector, as
`combinationAttempt` does, adding codes digitwise modulo `p`, and answers
whether every accumulated code is zero. Codes below `p^k` under digitwise
addition form the group `(ℤ/p)^k` for every `mul`, and every list involved is
canonical, so the canonical portable sum equals `target` as a list exactly
when the accumulated identity holds; that agreement is the audited native
obligation, exercised by `ExtensionConformance`. -/
@[extern "lean_hex_groebner_combination_digits"]
def combinationDigitsAttempt (p k : @& Nat) (mul : @& (Nat → Nat → Nat)) (neg : @& (Nat → Nat))
    (n : @& Nat) (basis : @& Array (Hex.MvPoly.Kernel.PolyList Nat))
    (quotients : @& List (Nat × Hex.MvPoly.Kernel.PolyList Nat)) (target : @& Hex.MvPoly.Kernel.PolyList Nat) :
    Option Bool :=
  combinationDigitsAttemptPortable p k mul neg n basis quotients target

/-- The checked identity over digit codes, using the native accumulator where
supported. -/
def combinationDigits (p k : Nat) (mul : Nat → Nat → Nat) (neg : Nat → Nat) (n : Nat)
    (basis : Array (Hex.MvPoly.Kernel.PolyList Nat))
    (quotients : List (Nat × Hex.MvPoly.Kernel.PolyList Nat)) (target : Hex.MvPoly.Kernel.PolyList Nat) : Bool :=
  match combinationDigitsAttempt p k mul neg n basis quotients target with
  | some answer => answer
  | none => combinationPortable (.digits p k mul neg) basis quotients target

/-- Pure model of the native attempt over table digit codes: the portable
answer on the digit-code range with the table product, when the tables fit
32-bit indices (`Table.fits`), and `none` otherwise. -/
def combinationLogsAttemptPortable (p k : Nat) (T : Coefficients.Table) (n : Nat)
    (basis : Array (Hex.MvPoly.Kernel.PolyList Nat))
    (quotients : List (Nat × Hex.MvPoly.Kernel.PolyList Nat)) (target : Hex.MvPoly.Kernel.PolyList Nat) :
    Option Bool :=
  if T.fits && combinationDigitsSupported p k T.mul n basis quotients target then
    some (combinationPortable (.logs p k T) basis quotients target) else none

/-- Native sparse accumulation over table digit codes
(`lean_hex_groebner_combination_logs`, in `ffi/combination_digits.c`). All
arguments are borrowed. It is the provider of `combinationDigitsAttempt` with
every product evaluated as `T.mul` by lookups in copies of the tables instead
of by closure calls (`ffi/code_mul.h`), which return `none` exactly where
`Table.fits` fails. The agreement of those lookups with `Table.mul`, including
its default values outside the arrays, is part of the audited native
obligation, exercised by `ExtensionConformance`. -/
@[extern "lean_hex_groebner_combination_logs"]
def combinationLogsAttempt (p k : @& Nat) (T : @& Coefficients.Table) (n : @& Nat)
    (basis : @& Array (Hex.MvPoly.Kernel.PolyList Nat))
    (quotients : @& List (Nat × Hex.MvPoly.Kernel.PolyList Nat)) (target : @& Hex.MvPoly.Kernel.PolyList Nat) :
    Option Bool :=
  combinationLogsAttemptPortable p k T n basis quotients target

/-- The checked identity over table digit codes, using the native accumulator
where supported. -/
def combinationLogs (p k : Nat) (T : Coefficients.Table) (n : Nat)
    (basis : Array (Hex.MvPoly.Kernel.PolyList Nat))
    (quotients : List (Nat × Hex.MvPoly.Kernel.PolyList Nat)) (target : Hex.MvPoly.Kernel.PolyList Nat) : Bool :=
  match combinationLogsAttempt p k T n basis quotients target with
  | some answer => answer
  | none => combinationPortable (.logs p k T) basis quotients target

/-- The checked identity: native accumulation for prime residues and digit
codes on their supported ranges, the portable specification for every other
code arithmetic. -/
def combination (C : Coefficients) (n : Nat) (basis : Array (Hex.MvPoly.Kernel.PolyList Nat))
    (quotients : List (Nat × Hex.MvPoly.Kernel.PolyList Nat)) (target : Hex.MvPoly.Kernel.PolyList Nat) : Bool :=
  match C with
  | .prime p => combinationPrime p n basis quotients target
  | C@(.ops ..) => combinationPortable C basis quotients target
  | .digits p k mul neg => combinationDigits p k mul neg n basis quotients target
  | .logs p k T => combinationLogs p k T n basis quotients target

/-- The dispatching check denotes its portable specification. -/
theorem combination_eq (C : Coefficients) (n : Nat) (basis : Array (Hex.MvPoly.Kernel.PolyList Nat))
    (quotients : List (Nat × Hex.MvPoly.Kernel.PolyList Nat)) (target : Hex.MvPoly.Kernel.PolyList Nat) :
    combination C n basis quotients target = combinationPortable C basis quotients target := by
  cases C with
  | ops => rfl
  | digits p k mul neg =>
    show combinationDigits p k mul neg n basis quotients target = _
    unfold combinationDigits combinationDigitsAttempt combinationDigitsAttemptPortable
    split <;> rename_i h <;> split at h <;> simp_all
  | logs p k T =>
    show combinationLogs p k T n basis quotients target = _
    unfold combinationLogs combinationLogsAttempt combinationLogsAttemptPortable
    split <;> rename_i h <;> split at h <;> simp_all
  | prime p =>
    show combinationPrime p n basis quotients target = _
    unfold combinationPrime combinationAttempt combinationAttemptPortable
    split <;> rename_i h <;> split at h <;> simp_all

end Hex.Groebner.Certificate
