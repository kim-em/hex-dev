/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexReflect
public meta import HexReflect

public meta section

/-!
Shared helpers for the `hex-reflect` proof probes.

Each probe builds a batch of `Int` expressions over local atoms, runs the
proof-producing session `reflectRingBatch` with `checkProofs`, and adds every
reconstructed interpretation proof as a theorem abstracted over the atoms, so
the kernel checks it in the probe's own build.
-/

namespace Hex.Reflect.ProofProbe

open Lean Meta

/-- `Int`. -/
def intExpr : Expr := mkConst ``Int

/-- The integer literal `n`. -/
def intLit (n : Nat) : MetaM Expr :=
  mkAppOptM ``OfNat.ofNat #[intExpr, mkRawNatLit n, none]

/-- `a + b`. -/
def add (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]

/-- `a * b`. -/
def mul (a b : Expr) : MetaM Expr := mkAppM ``HMul.hMul #[a, b]

/-- `a ^ k` for a literal exponent `k`. -/
def pow (a : Expr) (k : Nat) : MetaM Expr := mkAppM ``HPow.hPow #[a, mkNatLit k]

/-- Run `k` with `n` atoms `x₀, …, x_(n-1)` of type `ty` in the local context. -/
def withAtomsOf {α : Type} [Inhabited α] (ty : Expr) (n : Nat) (k : Array Expr → MetaM α) :
    MetaM α :=
  withLocalDeclsDND ((Array.range n).map fun i => (Name.mkNum `x i, ty)) k

/-- Run `k` with `n` integer atoms `x₀, …, x_(n-1)` in the local context. -/
def withAtoms {α : Type} [Inhabited α] (n : Nat) (k : Array Expr → MetaM α) : MetaM α :=
  withAtomsOf intExpr n k

/-- Reflect `inputs` as one batch with `checkProofs`, and add the
interpretation proof of entry `i` as the theorem `pre.e<i>`, abstracted over
`atoms`. Fails unless the batch succeeds. Returns the term count of every
entry. -/
def proveBatch (pre : Name) (atoms inputs : Array Expr) : MetaM (Array Nat) := do
  match ← reflectRingBatch inputs .grevlex { checkProofs := true } with
  | .success batch _ =>
    let mut counts := #[]
    for h : i in [0:batch.entries.size] do
      let e := batch.entries[i]
      let ty ← mkForallFVars atoms (← instantiateMVars (← inferType e.result.proof))
      let val ← mkLambdaFVars atoms (← instantiateMVars e.result.proof)
      let name := Name.str pre s!"e{i}"
      addDecl (.thmDecl { name, levelParams := [], type := ty, value := val })
      counts := counts.push e.conversion.terms.length
    return counts
  | o => throwError "the batch did not succeed: {o.toMessageData fun _ => m!""}"

end Hex.Reflect.ProofProbe
