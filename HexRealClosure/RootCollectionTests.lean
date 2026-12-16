/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.RootCollection
public import HexRealClosure.TowerCatalog

public section

/-!
# Root collection conformance checks

Checks collecting selected roots into one shared context with `Context.collect?` and
`Context.collect`, for `√2`, `√3`, a rational point and the conjugates `±√2`.

- **Oracle:** none (expected values are hand-determined root equations, signs and the identity
  `s⁴ - 10s² + 1 = 0` for `s = √2 + √3`)
- **Mode:** always
- **Covered operations:**
  - `Context.collect?`
  - `Context.collect`
  - `Context.roots`
  - `Root.ofSelection`
  - `entry.apply`
- **Covered properties:**
  - collected roots keep their equations, signs and order
  - arithmetic and inversion mixing roots from different sources holds in the shared context
  - `apply` transports products and inverses from each source context
  - source contexts and their readers remain valid, and the shared context rejects serialized
    values of a source context
  - collected conjugates are increasing and sum to zero, with inversion over the reducible
    defining polynomial
- **Covered edge cases:**
  - a non-monic defining polynomial (`3(X² - 3)`)
  - a rational point `0`
  - the same root collected twice
-/

namespace Hex.RealClosure.Tower.Collection.Tests

private def registry : BaseContext.Registry := fun _ => none

private def require (test : Bool) (message : String) : IO Unit :=
  unless test do throw (IO.userError message)

private def selected (parent : Context registry) (p : DensePoly parent.Value)
    (lower upper : parent.Value) : Option (Root parent) :=
  match SignDet.Descriptor.validate parent.sign parent.signature
      { context := parent.signature, head := p, lower := .finite lower,
        upper := .finite upper, indices := [], signs := [] } with
  | none => none
  | some descriptor => some (Root.ofSelection parent (.selected descriptor))

private def run : IO Unit := do
  let base := Context.base (BaseContext.rational registry)
  let two : base.Value := 1 + 1
  let three : base.Value := two + 1
  let x : DensePoly base.Value := DensePoly.ofCoeffs #[0, 1]
  let some alpha := selected base (x * x - DensePoly.C two) 1 two
    | throw (IO.userError "first collection descriptor rejected")
  let some beta := selected base (DensePoly.scale three (x * x - DensePoly.C three)) 1 two
    | throw (IO.userError "nonmonic collection descriptor rejected")
  let some collection := base.collect? [alpha, .point 0, beta]
    | throw (IO.userError "collection failed")
  let [first, zero, last] := collection.entries
    | throw (IO.userError "collection changed input length")
  let shared := collection.input.context
  let a := first.value
  let b := last.value
  require (shared.sign (a * a - collection.input.value two) == 0)
    "first root equation changed after later nonlinear transport"
  require (shared.sign (b * b - collection.input.value three) == 0)
    "nonmonic last root equation changed"
  require (shared.sign zero.value == 0) "coefficient point changed"
  require (shared.sign a == 1 && shared.sign b == 1 && shared.sign (b - a) == 1)
    "shared root ordering changed"
  let sum := a + b
  let ten : shared.Value := NatCast.natCast 10
  require (shared.sign (sum * sum * sum * sum - ten * sum * sum + 1) == 0)
    "mixed-field arithmetic failed"
  require (shared.sign (sum * sum⁻¹ - 1) == 0) "shared-context inversion failed"
  for entry in collection.entries do
    let old := entry.source.context
    let value := entry.source.value
    require (shared.sign (entry.apply (value * value) - entry.value * entry.value) == 0)
      "whole old-context multiplication changed"
    require (shared.sign (entry.apply ((value - 1)⁻¹) * (entry.value - 1) - 1) == 0)
      "old-context inverse did not survive transport"
    require (old.sign value == shared.sign entry.value) "old context became invalid"
  require (alpha.context.sign (alpha.value * alpha.value - alpha.embed two) == 0)
    "original root handle became invalid"
  require (match shared.read (beta.context.write beta.value) with
    | .error _ => true
    | .ok _ => false) "old root evidence entered the shared context without conversion"
  let .ok restored := alpha.context.read (alpha.context.write alpha.value)
    | throw (IO.userError "old context reader stopped accepting its value")
  require (alpha.context.sign (restored - alpha.value) == 0) "old context reader changed its value"
  let .finite conjugates := base.roots (x * x - DensePoly.C two)
    | throw (IO.userError "quadratic roots returned all")
  let conjugateCollection := base.collect (conjugates.map (·.root))
  let [negative, positive] := conjugateCollection.values
    | throw (IO.userError "quadratic collection lost a conjugate")
  let conjugateContext := conjugateCollection.input.context
  require (conjugateContext.sign (negative + positive) == 0)
    "collected conjugates changed their relation"
  let difference := positive - negative
  require (conjugateContext.sign difference == 1) "collected conjugates are not increasing"
  require (conjugateContext.sign (difference * difference⁻¹ - 1) == 0)
    "inverse splitting over the reducible conjugate definition failed"
  let duplicate := base.collect [alpha, alpha]
  let [left, right] := duplicate.values
    | throw (IO.userError "duplicate collection lost an input handle")
  require (duplicate.input.context.sign (left - right) == 0)
    "duplicate root collection changed selection"
  IO.println "common root contexts, nonlinear transport and mixed arithmetic checks passed"

#eval run

end Hex.RealClosure.Tower.Collection.Tests
