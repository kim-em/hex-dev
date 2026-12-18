/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexRealCoefficients.Basic

/-! Goals whose terms share subterms, built by repeated squaring or doubling.
Each source walk must follow the DAG size: as a tree, every goal below has
more than `2^40` nodes. Except where an outcome is stated, any outcome is
acceptable, as long as it is quick. -/

namespace Hex.RCF.DagWalksTests

open Lean Meta Elab Term

/-- `x * x + 1`, or `x * x + c` for a supplied real `c`, as the shared seed. -/
meta def seed (x : Expr) (c : Option Expr := none) : MetaM Expr := do
  let c ← match c with
    | some c => pure c
    | none => mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 1, none]
  mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[x, x], c]

/-- `∀ x : ℝ, 0 < s`, with `s` the seed combined with itself `depth` times by
`op`, sharing each step's operands, and with `tail` added at the end. -/
meta def shared (op : Name) (depth : Nat) (c tail : Option Expr := none) : MetaM Expr :=
  withLocalDeclD `x (mkConst ``Real) fun x => do
    let mut s ← seed x c
    for _ in [0:depth] do s ← mkAppM op #[s, s]
    if let some tail := tail then s ← mkAppM ``HAdd.hAdd #[s, tail]
    let zero ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
    mkForallFVars #[x] (← mkAppM ``LT.lt #[zero, s])

/-- The squaring goal as a chain of `let` bindings, `let s := s * s` each step. -/
meta def letChain (depth : Nat) : MetaM Expr :=
  withLocalDeclD `x (mkConst ``Real) fun x => do
    let rec go : Nat → Expr → MetaM Expr
      | 0, s => do
          let zero ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
          mkAppM ``LT.lt #[zero, s]
      | n + 1, s => do
          let value ← mkAppM ``HMul.hMul #[s, s]
          withLetDecl `s (mkConst ``Real) value fun s' => do
            mkLetFVars #[s'] (← go n s')
    mkForallFVars #[x] (← go depth (← seed x))

/-- `√2`. -/
meta def sqrtTwo : MetaM Expr := do
  mkAppM ``Real.sqrt #[← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 2, none]]

/-- `∀ x : ℝ, 0 < x * x + c + √2`, with `c` the literal `1` squared `depth`
times, sharing each step's operands. -/
meta def closedSquares (depth : Nat) : MetaM Expr := do
  let mut c ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 1, none]
  for _ in [0:depth] do c ← mkAppM ``HMul.hMul #[c, c]
  shared ``HAdd.hAdd 0 (some c) (some (← sqrtTwo))

/-- `∀ x : ℝ, p`, with `p := 0 < x * x + 1` conjoined with itself `depth`
times, sharing each step's operands. -/
meta def conjunctions (depth : Nat) : MetaM Expr :=
  withLocalDeclD `x (mkConst ``Real) fun x => do
    let zero ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
    let mut p ← mkAppM ``LT.lt #[zero, ← seed x]
    for _ in [0:depth] do p := mkApp2 (mkConst ``And) p p
    mkForallFVars #[x] p

/-- `1 / 2` as a real. -/
meta def half : MetaM Expr := do
  mkAppM ``HDiv.hDiv #[← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 1, none],
    ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 2, none]]

/-- The scientific literal `0.5` as a real. -/
meta def pointFive : MetaM Expr := do
  mkAppOptM ``OfScientific.ofScientific
    #[mkConst ``Real, none, mkRawNatLit 5, mkConst ``Bool.true, mkRawNatLit 1]

/-- The rational cast `((2⁻¹ : ℚ) : ℝ)`, outside the reflected syntax. -/
meta def castHalf : MetaM Expr := do
  let q ← mkAppM ``Inv.inv #[← mkAppOptM ``OfNat.ofNat #[mkConst ``Rat, mkRawNatLit 2, none]]
  mkAppOptM ``Rat.cast #[mkConst ``Real, none, q]

elab "dag_square% " d:num : term => shared ``HMul.hMul d.getNat
elab "dag_double% " d:num : term => shared ``HAdd.hAdd d.getNat
elab "dag_root% " d:num : term => do shared ``HAdd.hAdd d.getNat (tail := some (← sqrtTwo))
elab "dag_let% " d:num : term => letChain d.getNat
elab "dag_point% " d:num : term => do shared ``HAdd.hAdd d.getNat (tail := some (← pointFive))
elab "dag_cast% " d:num : term => do shared ``HAdd.hAdd d.getNat (tail := some (← castHalf))
elab "dag_half% " d:num : term => do shared ``HAdd.hAdd d.getNat (some (← half))
elab "dag_closed% " d:num : term => closedSquares d.getNat
elab "dag_and% " d:num : term => conjunctions d.getNat

set_option maxHeartbeats 400000

-- Squaring: the reflected polynomial stops at the reflected coefficient-bit guard.
/-- error: rcf: reflected coefficient bits (uninterruptible-evaluation guard) exceeded: limit 16384 -/
#guard_msgs in
example : dag_square% 50 := by rcf

-- The `let` chain is not rational `rcf` syntax.
/-- error: rcf: unsupported proposition in the quantifier body -/
#guard_msgs (substring := true) in
example : dag_let% 50 := by rcf

-- Doubling keeps the polynomial small, so the walks alone decide the cost.
example : dag_double% 50 := by rcf

-- Doubling `x * x + 1 / 2` keeps the polynomial small, but the unreduced
-- kernel denominator squares at each step.
/-- error: rcf: reflected coefficient bits (uninterruptible-evaluation guard) exceeded: limit 16384 -/
#guard_msgs in
example : dag_half% 50 := by rcf

-- `0.5` is reflected, so the doubling DAG stays on the reflected path.
example : dag_point% 50 := by rcf

-- A cast of a nonliteral rational sends the doubling DAG to the parser, whose `rcf_ring`
-- identity proof would walk it as a tree.
/-- error: rcf: a comparison outside the reflected syntax expands to more than 100000 syntax nodes -/
#guard_msgs in
example : dag_cast% 50 := by rcf

-- A cast of a nonliteral rational sends the power to the parser, which declines a product past
-- its coefficient-bit guard before computing it.
/-- error: rcf: polynomial coefficient bits (uninterruptible-evaluation guard) exceeded: limit 4096 -/
#guard_msgs in
example : ∀ x : ℝ, 0 ≤ (((3 * 2⁻¹ : ℚ) : ℝ) * x) ^ 4000 := by rcf

-- `√2` sends the parser's closed coefficient `c` to `norm_num`, which would
-- walk it as a tree.
/-- error: rcf: a closed coefficient expands to more than 100000 syntax nodes -/
#guard_msgs in
example : dag_closed% 50 := by rcf

-- A shared conjunction is a tree in the reflected formula.
/-- error: rcf: the formula has more than 20000 connectives and atoms -/
#guard_msgs in
example : dag_and% 50 := by rcf

-- A trailing `√2` reaches the coefficient handlers, and their root scan
-- visits the doubling DAG before it finds the root.
#guard_msgs (drop error) in
example : dag_root% 50 := by rcf

/-- The exact-syntax scan of a squaring DAG over `√2`. -/
meta def exactSquares (depth : Nat) : MetaM Bool := do
  let mut s ← sqrtTwo
  for _ in [0:depth] do s ← mkAppM ``HMul.hMul #[s, s]
  RealCoefficients.Registration.exactSyntax s

/-- info: true -/
#guard_msgs in
run_meta logInfo m!"{← exactSquares 60}"

-- Relation collection over a doubling DAG; there is no algebraic coefficient
-- to rewrite, so the answer is `none` once the difference is collected.
/-- info: true -/
#guard_msgs in
run_meta do
  let target ← shared ``HAdd.hAdd 50
  logInfo m!"{(← RealCoefficients.Relations.reduce? #[] target).isNone}"

-- A comparison whose difference is beyond the tree-size guard declines before
-- collection and `ring` replay, whose `norm_num` would walk the doubling DAG
-- `T` of 2^40 nodes as a tree, in either root spelling.
/-- info: [false, false] -/
#guard_msgs in
set_option maxHeartbeats 200000 in
open Qq in
run_meta do
  let mut t : Q(ℝ) := q((0 : ℝ))
  for _ in [0:40] do t := q($t + $t)
  let targets := #[
    q(∀ x : ℝ, Real.sqrt $t + x * (Real.sqrt 2 * Real.sqrt 2 - 2) ≥ 0),
    q(∀ x : ℝ, $t ^ (1 / 2 : ℝ) + x * (Real.sqrt 2 * Real.sqrt 2 - 2) ≥ 0)]
  let outcomes ← targets.mapM fun target => do
    return (← RealCoefficients.Relations.reduce? #[] target).isSome
  logInfo m!"{outcomes.toList}"

-- Ring replay also declines synthesized operands beyond the tree-size guard:
-- `(x + A) ^ 32`, for a registered `A = √T` that fits once, expands to 33
-- copies of `A` in the collected sum.
/-- info: false -/
#guard_msgs in
set_option maxHeartbeats 200000 in
open Qq in
run_meta do
  let mut t : Q(ℝ) := q((0 : ℝ))
  for _ in [0:10] do t := q($t + $t)
  let a : Q(ℝ) := q(Real.sqrt $t)
  let target := q(∀ x : ℝ, (x + $a) ^ 32 + x * (Real.sqrt 2 * Real.sqrt 2 - 2) ≥ 0)
  logInfo m!"{(← RealCoefficients.Relations.reduce? #[(`A, a)] target).isSome}"

end Hex.RCF.DagWalksTests
