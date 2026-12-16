/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.TowerRoots
public import HexRealClosure.TowerEnlargement

/-!
# Exploration examples over an infinitesimal base

Native exploration examples over `ℚ(ε)`: the selected square root of `ε`,
integer reciprocal bounds, a second infinitesimal adjoined after the square
root, and the corrected paper Example 3.

- **Oracle:** none (expected values are hand-derived signs and root orders)
- **Mode:** always
- **Covered operations:**
  - `Context.base`
  - `Context.sign`
  - `Context.roots`
  - `Root.compare`
  - `Root.signAt`
  - `Context.enlargeWithParameter?`
- **Covered properties:**
  - `0 < ε < 1`, and `1/ε` exceeds each integer from `-10⁴⁰` to `10⁴⁰` in a fixed list
  - `X² - ε` has two simple roots in increasing order, and the positive one lies in `(ε, 1)`
  - enlarging after `√ε` adds one infinitesimal `δ`, keeps the root level and `√ε`, and puts `δ`
    below `ε^k` and `(√ε)^k` for `k = 1, 2, 10, 50`
  - `(εX² - 1)(εX³ - 1)` has the three simple roots `-v < u < v` with `u = ε^(-1/3)`,
    `v = ε^(-1/2)`, and the third derivative `60ε²X² - 6ε` separates `u` from `v`
- **Covered edge cases:**
  - a coefficient field that is itself an infinitesimal extension
-/

namespace Hex.RealClosure.Tower.ExplorationTests

private def registry : BaseContext.Registry := fun _ => none
private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def power {context : Context registry} (a : context.Value) (n : Nat) : context.Value :=
  (List.replicate n a).foldl (· * ·) 1

private def integer {context : Context registry} (n : Int) : context.Value :=
  if 0 ≤ n then NatCast.natCast n.toNat else -NatCast.natCast n.natAbs

private def run : IO Unit := do
  let rational := BaseContext.rational registry
  let base := Context.base rational.infinitesimal
  let epsilon : base.Value := BaseContext.Element.infinitesimal rational
  let x : base.Poly := DensePoly.ofCoeffs #[0, 1]
  -- `1/ε` exceeds every fixed integer, and `0 < ε < 1`.
  require (base.sign epsilon == 1 && base.sign (epsilon - 1) == -1) "ε is not in (0,1)"
  for n in ([-(10 ^ 40), -1, 0, 1, 10 ^ 6, 10 ^ 40] : List Int) do
    require (base.sign (epsilon⁻¹ - integer n) == 1) s!"1/ε ≤ {n}"
  -- `0 < ε < sqrt(ε) < 1` for the selected positive root of `X²-ε`.
  let .finite [negative, positive] := base.roots (x * x - DensePoly.C epsilon)
    | throw (IO.userError "X²-ε does not have two simple roots")
  require (negative.multiplicity == 1 && positive.multiplicity == 1 &&
      negative.root.compare positive.root == .lt) "X²-ε roots changed order or multiplicity"
  let root := positive.root
  require (root.signAt x == 1 && root.signAt (x - DensePoly.C epsilon) == 1 &&
      root.signAt (x - 1) == -1 && root.signAt (x * x - DensePoly.C epsilon) == 0)
    "sqrt(ε) is not in (ε,1)"
  -- A second infinitesimal `δ` adjoined after `sqrt(ε)` lies below every fixed
  -- positive power of `ε` and of `sqrt(ε)`; enlargement keeps the selected root.
  let some enlarged := root.context.enlargeWithParameter?
    | throw (IO.userError "enlargement after sqrt(ε) failed")
  let next := enlarged.conversion.context
  let delta := enlarged.parameter
  let s := enlarged.conversion.value root.value
  let e := enlarged.conversion.value (root.embed epsilon)
  require (next.signature.base == (Context.base rational.infinitesimal.infinitesimal).signature.base &&
      next.signature.roots.length == root.context.signature.roots.length)
    "enlargement did not add one infinitesimal below the retained root"
  require (next.sign delta == 1 && next.sign s == 1 && s * s == e &&
      next.sign (s - e) == 1 && next.sign (s - 1) == -1) "enlargement changed sqrt(ε)"
  for k in [1, 2, 10, 50] do
    require (next.sign (delta - power e k) == -1 && next.sign (delta - power s k) == -1)
      s!"δ is not below power {k}"
  -- Corrected Example 3: `(εX²-1)(εX³-1)` has roots `-v < u < v`, where
  -- `u = ε^(-1/3)`, `v = ε^(-1/2)`; `P''' = 60ε²X²-6ε` separates `u` and `v`.
  let square := DensePoly.C epsilon * x * x - 1
  let cube := DensePoly.C epsilon * x * x * x - 1
  let p := square * cube
  let third := DensePoly.C (integer 60 * epsilon * epsilon) * x * x - DensePoly.C (integer 6 * epsilon)
  require (p.derivative.derivative.derivative == third) "wrong Example 3 third derivative"
  let .finite [left, middle, right] := base.roots p
    | throw (IO.userError "Example 3 does not have three real roots")
  require ([left, middle, right].all (·.multiplicity == 1) &&
      left.root.compare middle.root == .lt && middle.root.compare right.root == .lt)
    "Example 3 roots changed order or multiplicity"
  require (left.root.signAt x == -1 && left.root.signAt square == 0 &&
      middle.root.signAt (x - 1) == 1 && middle.root.signAt cube == 0 &&
      right.root.signAt (x - 1) == 1 && right.root.signAt square == 0)
    "Example 3 roots are not -v, u, v"
  require ([left, middle, right].map (·.root.signAt third) == [1, -1, 1])
    "P''' does not separate u and v"
  IO.println "exploration examples passed"

#eval run

end Hex.RealClosure.Tower.ExplorationTests
