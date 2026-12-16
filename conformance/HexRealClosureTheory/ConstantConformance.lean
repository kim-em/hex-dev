/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.BaseContext
public meta import HexRealClosure.BaseContext
public import HexRationalFnTheory.Correspondence
public import HexOrderedFnTheory.LiouvilleTests
public meta import HexOrderedFnTheory.LiouvilleTests

/-!
# `RealContext.constant` conformance

Checks `RealContext.constant` on the registered Liouville provider for
`liouvilleNumber 2 = Σ_{i ≥ 0} 2^(-i!) = 81/64 + 2^(-24) + 2^(-120) + …`.
The search-progress premises of the constructor are proved for this provider in
the theory library, so this module imports `HexOrderedFnTheory`.

- **Oracle:** none (expected signs are hand calculations from the series:
  `81/64 < liouvilleNumber 2 < 81/64 + 2^(-23)`)
- **Mode:** always
- **Covered operations:** `RealContext.constant`, `RealContext.approx`, and `Element.sign`
  over the constant's `Context.real`
- **Covered properties:**
  - the constant extends the key list of the rational prefix by its key
  - the signs of `X - 5/4` and `X - 13/10`, and of the adversarial offsets below, equal the
    hand-calculated signs of `liouvilleNumber 2 - c` (spot values, pinned with `#guard_msgs`)
  - the sign is multiplicative and odd on the checked elements
  - `approx` at width `δ` returns bounds of width at most `δ` that meet
    `[81/64, 81/64 + 2^(-23)]`
- **Covered edge cases:**
  - zero, as `X - X`, has sign `0`
  - an unregistered key name is not present in the registry
- **Adversarial cases:**
  - `X - 81/64` and `X - (81/64 + 2^(-23))`, whose values are `≈ ±2^(-24)`, so the sign needs
    the `i = 4` term of the series
-/

namespace Hex.RealClosure.BaseContext.ConstantConformance

open OrderedFn OrderedFn.Oracle

local instance (priority := 2000) : Lean.Grind.Field Rat := Lean.Grind.instFieldRat

private def key : ConstantKey := ⟨"liouville", 1⟩
private def registry : Registry := fun k =>
  if k.name = "liouville" then some OrderedFn.LiouvilleTests.provider else none
private abbrev prefixContext := RealContext.rational registry

private theorem present : (registry key).isSome = true := by
  simp [registry, key]

private theorem cast_source (F G : Lean.Grind.Field Rat) (h : F = G)
    (he : @Real.Registration Rat F inferInstance = @Real.Registration Rat G inferInstance)
    (r : @Real.Registration Rat F inferInstance) :
    @Real.Registration.source Rat G inferInstance (cast he r) =
      @Real.Registration.source Rat F inferInstance r := by
  cases h
  rfl

private theorem source_eq :
    prefixContext.source key present = OrderedFn.LiouvilleCoreTests.registered.source := by
  simp only [OrderedFn.LiouvilleCoreTests.registered,
    cast_source _ _ HexRationalFnTheory.ratField_eq]
  rfl

private theorem signProgress (f : RationalFn Rat) :
    Acc (Next (Real.attempt (prefixContext.source key present) f)) 0 := by
  rw [source_eq]
  exact OrderedFn.LiouvilleCoreTests.registered.signProgress f

private theorem approxProgress (f : RationalFn Rat) (δ : Rat) :
    Acc (Next (Real.approxAttempt (prefixContext.source key present)
      f (Real.requestWidth δ))) 0 := by
  rw [source_eq]
  exact OrderedFn.LiouvilleCoreTests.registered.approxProgress f δ

private abbrev constant := prefixContext.constant key present signProgress approxProgress
private abbrev context := Context.real constant

/-- The element `X - c` of the constant's field, whose value is `liouvilleNumber 2 - c`. -/
private def offset (c : Rat) : Element context := ⟨RationalFn.X - RationalFn.C c⟩

/-- `81/64`, the partial sum through `i = 3`. -/
private def partial3 : Rat := 81 / 64

#guard constant.chain.keys == [key]
#guard !(registry ⟨"pi", 1⟩).isSome

/-- Signs of `X - 5/4`, `X - 13/10`, `X - 81/64`, `X - (81/64 + 2^(-23))` and `X - X`. -/
private def signs : List Int :=
  [(offset (5 / 4)).sign, (offset (13 / 10)).sign, (offset partial3).sign,
    (offset (partial3 + 1 / 2 ^ 23)).sign, (offset 0 - offset 0).sign]

/-- info: [1, -1, 1, -1, 0] -/
#guard_msgs in #eval signs

/-- The sign is multiplicative and odd on products and negations of the offsets. -/
private def multiplicative : Bool :=
  let xs := [offset (5 / 4), offset (13 / 10), offset partial3,
    offset (partial3 + 1 / 2 ^ 23), offset 0 - offset 0]
  xs.all fun a => (-a).sign == -a.sign && xs.all fun b => (a * b).sign == a.sign * b.sign

#guard multiplicative

/-- Bounds for the constant itself at widths `2^(-10)`, `2^(-30)` and `2^(-50)` are ordered,
have width at most the request and meet `[81/64, 81/64 + 2^(-23)]`. -/
private def approxChecks : List Bool :=
  [1 / 2 ^ 10, 1 / 2 ^ 30, 1 / 2 ^ 50].map fun (δ : Rat) =>
    let b := constant.approx RationalFn.X δ
    decide (b.lower ≤ b.upper) && decide (b.upper - b.lower ≤ δ) &&
      decide (partial3 ≤ b.upper) && decide (b.lower ≤ partial3 + 1 / 2 ^ 23)

#guard approxChecks == [true, true, true]

end Hex.RealClosure.BaseContext.ConstantConformance
