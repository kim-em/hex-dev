/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealClosure.TowerRoots

public section

/-!
Print the context-signature literal of the native square-root tower
`α₁ = √2`, `αⱼ₊₁ = √αⱼ` at depths 1, 2 and 3, one serialized literal per line.
These are the contexts of the `depth` cases of `hexrealclosure_tables`.
`scripts/bench/real_closure_tables.py signatures` runs this with
`lake env lean --run` and checks how each literal extends its parent's.
-/

open Hex Hex.RealClosure Tower

private def registry : BaseContext.Registry := fun _ => none
private def base : Context registry := Context.base (BaseContext.rational registry)

private structure Level where
  context : Context registry
  value : context.Value

private def sqrtLevel (level : Level) : Except String Level := do
  let c := level.context
  let head : DensePoly c.Value := DensePoly.ofCoeffs #[0, 1] * DensePoly.ofCoeffs #[0, 1] -
    DensePoly.C level.value
  match c.roots? head with
  | .ok (.finite [_, upper]) => return ⟨upper.root.context, upper.root.value⟩
  | _ => throw "square-root level: expected two roots"

private def tower : Nat → Except String Level
  | 0 => pure ⟨base, ((2 : Nat) : base.Value)⟩
  | d + 1 => do sqrtLevel (← tower d)

def main : IO UInt32 := do
  for d in [1, 2, 3] do
    match tower d with
    | .ok l => IO.println (String.fromUTF8! l.context.signature.literal.toJson.writeBytes)
    | .error e => IO.eprintln e; return 1
  return 0
