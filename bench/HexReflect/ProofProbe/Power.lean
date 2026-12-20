/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexReflect.ProofProbe.Support
public meta import HexReflect.ProofProbe.Support

public meta section

/-!
Literal powers and a product with many monomials, whose proofs the kernel
replays: a monomial power, powers of sums, and the product
`(x₀ + 1) ⋯ (x₇ + 1)` of the `runConvert` family at `n = 8`, with 256 terms.

The two `zmod2` probes are regressions for powers whose kernel replay through
core's `Poly.pow` nests one product per unit of the exponent and stops with
`(kernel) deep recursion detected`. At the default `maxRecDepth` of 512, core's
`Expr.toPoly` replays `(x₀ * x₁) ^ n` and `(x₀ + 1) ^ n` over `Int` at `n = 350`
and stops at `n = 400`, and core's `Expr.toPolyC` replays `(1 + x₀) ^ n` over
`ZMod64 2` at `n = 450` and stops at `n = 512`, and `(x₀ * x₁) ^ n` stops at
`n = 600`. `normalize` squares a base with one term, so `(x₀ * x₁) ^ 1000` over
`Int` and `(x₀ * x₁) ^ 600` over `ZMod64 2` replay at the default limit. It
multiplies any other base in runs of `powRun` products, so its depth does not
grow with the exponent: `(1 + x₀) ^ 128` over `ZMod64 2` replays at
`maxRecDepth` 128, and at 80, where core's `Expr.toPolyC` needs 256 (at 128 it
replays `n = 120` and stops from `n = 128`). The lowered limit keeps that probe
under a second; a base with several terms past `n = 400` at the default limit
costs tens of seconds in the kernel either way.

The kernel refuses `Nat.pow` once the exponent reaches `2 ^ 32`, even at base
`1`. `normalize` computes a power of the literal `0`, `1` or `-1` without it
(`litPow`), so `1 ^ 10000000000` replays, as do the literal, cast and
characteristic branches in `unitLiterals`; through `Int.pow` each is refused.

The kernel evaluates `Nat.pow` of a one-word base above `1` only up to the
exponent `2 ^ 24`, and Lean's native `Nat.pow` aborts the process from the exponent
`2 ^ 32` at a base above `1`; `natPow` squares a base above `1` by `Nat.mul`
above `2 ^ 24`.
Under a raised coefficient-bit limit, `2 ^ (2 ^ 24 + 1)` is proved, where
`Nat.pow` gives a proof the kernel refuses; a power above `kernelNumeralBits` is
declined by name, where `2 ^ (2 ^ 28 + 1)` gave a refused proof and
`2 ^ (2 ^ 32)` aborted.
-/

namespace Hex.Reflect.ProofProbe

open Lean Meta

/-- info: terms [1, 31, 66, 256] -/
#guard_msgs in
run_meta withAtoms 8 fun xs => do
  let x := xs[0]!
  let y := xs[1]!
  let one ← intLit 1
  let product ← (xs.extract 1 8).foldlM (fun acc v => do mul acc (← add v one))
    (← add x one)
  let inputs := #[← pow x 4096, ← pow (← add x one) 30,
    ← pow (← add (← add x y) one) 10, product]
  let counts ← proveBatch `Hex.Reflect.ProofProbe.power xs inputs
  logInfo m!"terms {counts.toList}"

/-- info: terms [1] -/
#guard_msgs in
run_meta withAtoms 2 fun xs => do
  let counts ← proveBatch `Hex.Reflect.ProofProbe.monomialPower xs
    #[← pow (← mul xs[0]! xs[1]!) 1000]
  logInfo m!"terms {counts.toList}"

/-- info: terms [1] -/
#guard_msgs in
run_meta withAtoms 1 fun xs => do
  let counts ← proveBatch `Hex.Reflect.ProofProbe.unitPower xs
    #[← pow (← intLit 1) 10000000000]
  logInfo m!"terms {counts.toList}"

/-- The kernel checks `normalize char? e = p` on every literal branch of
`toPoly` and `toPolyC` at a unit base and an exponent past `2 ^ 32`. -/
def unitLiterals : List (Option Nat × RingExpr) :=
  [(none, .pow (.num (-1)) 10000000001), (none, .pow (.num 0) 10000000000),
    (none, .pow (.intCast (-1)) 10000000000), (none, .pow (.natCast 1) 10000000001),
    (some 7, .pow (.num (-1)) 10000000001), (some 0, .pow (.num 1) 10000000000)]

/-- info: kernel [true, true, true, true, true, true] -/
#guard_msgs in
run_meta do
  let mut ok := #[]
  for ((c, e), i) in unitLiterals.zipIdx do
    let lhs := mkApp2 (mkConst ``normalize) (toExpr c) (toExpr e)
    let rhs := toExpr (normalize c e)
    let name := Name.mkNum `Hex.Reflect.ProofProbe.unitLiteral i
    let type ← mkEq lhs rhs
    let value ← mkEqRefl rhs
    let decl := Declaration.thmDecl { name, levelParams := [], type, value }
    ok := ok.push (← try addDecl decl; pure true catch _ => pure false)
  logInfo m!"kernel {ok.toList}"

/-- `ZMod64 2`. -/
def zmod2 : Expr := mkApp2 (mkConst ``Hex.ZMod64) (mkNatLit 2) (mkConst ``Hex.ZMod64.boundsTwo)

/-- info: terms [1] -/
#guard_msgs in
run_meta withAtomsOf zmod2 2 fun xs => do
  let counts ← proveBatch `Hex.Reflect.ProofProbe.residueMonomialPower xs
    #[← pow (← mul xs[0]! xs[1]!) 600]
  logInfo m!"terms {counts.toList}"

/-- info: terms [2] -/
#guard_msgs in
set_option maxRecDepth 128 in
run_meta withAtomsOf zmod2 1 fun xs => do
  let one ← mkAppOptM ``OfNat.ofNat #[zmod2, mkRawNatLit 1, none]
  let counts ← proveBatch `Hex.Reflect.ProofProbe.residueRunPower xs
    #[← pow (← add one xs[0]!) 128]
  logInfo m!"terms {counts.toList}"

/-- Reflect `2 ^ k * x₀` with `checkProofs` under a coefficient-bit limit of
`bits`, and report the outcome. -/
def budgetOutcome (bits k : Nat) : MetaM MessageData := withAtoms 1 fun xs => do
  let e ← mul (← pow (← intLit 2) k) xs[0]!
  match ← reflectRingBatch #[e] .grevlex { checkProofs := true, budget := { coefficientBits := bits } } with
  | .success batch _ => return m!"success {(batch.entries.map (·.conversion.terms.length)).toList}"
  | o => return o.toMessageData fun _ => m!""

/-- info: success [1] -/
#guard_msgs in
run_meta do logInfo (← budgetOutcome (2 ^ 26) (2 ^ 24 + 1))

/--
info: declined: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 536870912, requested 536870914 by a power of a 2-bit literal to the exponent 268435457: its size bound exceeds 536870912 bits, past which the kernel may refuse the numeral (its LEAN_NAT_MAX_SIZE limit)
-/
#guard_msgs in
run_meta do logInfo (← budgetOutcome (2 ^ 64) (2 ^ 28 + 1))

/--
info: declined: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 536870912, requested 8589934592 by a power of a 2-bit literal to the exponent 4294967296: its size bound exceeds 536870912 bits, past which the kernel may refuse the numeral (its LEAN_NAT_MAX_SIZE limit)
-/
#guard_msgs in
run_meta do logInfo (← budgetOutcome (2 ^ 64) (2 ^ 32))

/-- The session's check of a literal power of a `bits`-bit literal to the exponent `k` under a
coefficient-bit limit of `2 ^ 30`: charged, and declined by name above `kernelNumeralBits`. -/
def literalOutcome (bits k : Nat) : MetaM MessageData := do
  try
    run (do guardPower ⟨bits, k, true⟩; pure m!"accepted") { budget := { coefficientBits := 2 ^ 30 } }
  catch e => return e.toMessageData

-- At the literal cap: a bound of `2 ^ 29` bits is accepted, one of `2 ^ 29 + 1` declined.
/-- info: accepted -/
#guard_msgs in
run_meta do logInfo (← literalOutcome 2 (2 ^ 28))

/--
info: hex-reflect declined: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 536870912, requested 536870913 by a power of a 3-bit literal to the exponent 178956971: its size bound exceeds 536870912 bits, past which the kernel may refuse the numeral (its LEAN_NAT_MAX_SIZE limit)
-/
#guard_msgs in
run_meta do logInfo (← literalOutcome 3 178956971)

/-- The session's check of a power of a coefficient of `bits` bits to the exponent `k`
from a base with one term, which charges nothing and declines only a result past
`kernelMaxBits`. -/
def coefficientOutcome (bits k : Nat) : MetaM MessageData := do
  try
    run (do guardPower ⟨bits, k, false⟩; pure m!"accepted")
  catch e => return e.toMessageData

-- At the one-term cap: `2 ^ (2 ^ 30 - 1)` has `2 ^ 30` bits; at three bits the
-- coefficient is at least `4`, and `4 ^ (2 ^ 29)` has `2 ^ 30 + 1`.
/-- info: accepted -/
#guard_msgs in
run_meta do logInfo (← coefficientOutcome 2 (2 ^ 30 - 1))

/--
info: hex-reflect declined: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 1073741824, requested 1073741825 by a power of a 2-bit coefficient to the exponent 1073741824: its result has more than 1073741824 bits, which the kernel refuses in a numeral (its LEAN_NAT_MAX_SIZE limit)
-/
#guard_msgs in
run_meta do logInfo (← coefficientOutcome 2 (2 ^ 30))

-- A 1025-bit coefficient to the exponent `2 ^ 20 - 1`: at least `2 ^ 30 - 1023` bits.
/-- info: accepted -/
#guard_msgs in
run_meta do logInfo (← coefficientOutcome 1025 (2 ^ 20 - 1))

/-- Reflect `(2 * x₀) ^ k` under a coefficient-bit limit of `bits` (the default `2 ^ 18`), with
or without `checkProofs`. -/
def termOutcome (k : Nat) (check : Bool) (bits : Nat := 2 ^ 18) : MetaM MessageData :=
  withAtoms 1 fun xs => do
  let e ← pow (← mul (← intLit 2) xs[0]!) k
  match ← reflectRingBatch #[e] .grevlex { checkProofs := check, budget := { coefficientBits := bits } } with
  | .success batch _ => return m!"success {(batch.entries.map (·.conversion.terms.length)).toList}"
  | o => return o.toMessageData fun _ => m!""

/-- info: success [1] -/
#guard_msgs in
run_meta do logInfo (← termOutcome (2 ^ 18 + 1) true)

-- The squaring charges nothing: it passes under a limit of `0`.
/-- info: success [1] -/
#guard_msgs in
run_meta do logInfo (← termOutcome (2 ^ 18 + 1) true 0)

/--
info: declined: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 1073741824, requested 1073741825 by a power of a 2-bit coefficient to the exponent 1073741824: its result has more than 1073741824 bits, which the kernel refuses in a numeral (its LEAN_NAT_MAX_SIZE limit)
-/
#guard_msgs in
run_meta do logInfo (← termOutcome (2 ^ 30) true)

/--
info: declined: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 1073741824, requested 1073741825 by a power of a 2-bit coefficient to the exponent 1073741824: its result has more than 1073741824 bits, which the kernel refuses in a numeral (its LEAN_NAT_MAX_SIZE limit)
-/
#guard_msgs in
run_meta do logInfo (← termOutcome (2 ^ 30) false)

/-- Reflect `((1 ^ 1) ^ k) * x₀` with `checkProofs := chk` at the default limits,
and report the outcome. -/
def squaringOutcome (k : Nat) (chk : Bool) : MetaM MessageData := withAtoms 1 fun xs => do
  let e ← mul (← pow (← pow (← intLit 1) 1) k) xs[0]!
  match ← reflectRingBatch #[e] .grevlex { checkProofs := chk } with
  | .success batch _ => return m!"success {(batch.entries.map (·.conversion.terms.length)).toList}"
  | o => return o.toMessageData fun _ => m!""

-- The squaring of a one-term base recurses in the kernel once per bit of the
-- exponent, and once more per set bit: at the default `maxRecDepth` of 512 an
-- exponent of `squaringBits 512` bits, all set, is proved, and one of a bit more is
-- declined by name in both modes. A `maxRecDepth` of `0` is unlimited, and so is the
-- guard.
/-- info: success [1] -/
#guard_msgs in
run_meta do logInfo (← squaringOutcome (2 ^ 512 - 1) true)

/--
info: declined: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 512, requested 513 by the squaring of a polynomial with one term to an exponent of 513 bits: the kernel replays it one level of recursion per bit, and above 512 bits at maxRecDepth = 512 its replay may exceed that limit (raise maxRecDepth)
-/
#guard_msgs in
run_meta do logInfo (← squaringOutcome (2 ^ 512) true)

/--
info: declined: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 512, requested 513 by the squaring of a polynomial with one term to an exponent of 513 bits: the kernel replays it one level of recursion per bit, and above 512 bits at maxRecDepth = 512 its replay may exceed that limit (raise maxRecDepth)
-/
#guard_msgs in
run_meta do logInfo (← squaringOutcome (2 ^ 512) false)

/-- info: success [1] -/
#guard_msgs in
set_option maxRecDepth 0 in
run_meta do logInfo (← squaringOutcome (2 ^ 600) false)

end Hex.Reflect.ProofProbe
