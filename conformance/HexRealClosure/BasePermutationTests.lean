/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.BasePermutation
public meta import HexRealClosure.BasePermutation

public section

/-!
# Provider-permutation inclusion conformance checks

Checks `BaseTower.Inclusion.make?` and its embedding for keyed transcendental providers `a`,
`b`, `c`.

- **Oracle:** none (expected values are the hand-computed variable images of each permutation)
- **Mode:** always
- **Covered operations:**
  - `BaseTower.Inclusion.make?`
  - `BaseTower.Inclusion.embedding`
  - `BaseTower.exchange?`
- **Covered properties:**
  - all six orderings of three providers are accepted
  - enlargement and cyclic reordering move each variable to its key's target position
  - rational coefficients are fixed
- **Covered edge cases:**
  - the empty source (rational inclusion)
  - missing, dropped or duplicated keys and an out-of-range exchange position are rejected
-/

namespace Hex.RealClosure.BaseContext.BaseTower

private def a : ConstantKey := ⟨"a", 1⟩
private def b : ConstantKey := ⟨"b", 1⟩
private def c : ConstantKey := ⟨"c", 1⟩

private def check : IO Unit := do
  for target in [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]] do
    unless (Inclusion.make? [a, b, c] target).isSome do
      throw (IO.userError "three-provider permutation rejected")
  let some larger := Inclusion.make? [a, b] [c, b, a]
    | throw (IO.userError "enlargement with reversed source keys rejected")
  let x : BaseTower 2 := RationalFn.C RationalFn.X
  let y : BaseTower 2 := RationalFn.X
  let three : BaseTower 2 := RationalFn.C (RationalFn.C (3 : Rat))
  let outer : BaseTower 3 := RationalFn.X
  let middle : BaseTower 3 := RationalFn.C RationalFn.X
  let inner : BaseTower 3 := RationalFn.C (RationalFn.C RationalFn.X)
  let targetThree : BaseTower 3 := RationalFn.C (RationalFn.C (RationalFn.C (3 : Rat)))
  unless larger.embedding.value (x / (y - three)) = outer / (middle - targetThree) do
    throw (IO.userError "enlarged fraction has incorrect variable positions")
  let some reordered := Inclusion.make? [a, b, c] [c, a, b]
    | throw (IO.userError "three-provider cycle rejected")
  unless reordered.embedding.value ((inner * middle + outer) / (outer - inner)) =
      (middle * outer + inner) / (inner - middle) do
    throw (IO.userError "cyclic permutation changed fraction incorrectly")
  let some rational := Inclusion.make? [] [c, b, a]
    | throw (IO.userError "rational inclusion rejected")
  unless rational.embedding.value (3 : Rat) = targetThree do
    throw (IO.userError "rational inclusion changed a coefficient")
  unless (Inclusion.make? [a, b] [a, c]).isNone &&
      (Inclusion.make? [a, b] [a]).isNone &&
      (Inclusion.make? [a, a] [a, b]).isNone &&
      (Inclusion.make? [a] [a, a]).isNone &&
      (exchange? 2 [1]).isNone do
    throw (IO.userError "invalid key or exchange position accepted")

#eval check

end Hex.RealClosure.BaseContext.BaseTower
