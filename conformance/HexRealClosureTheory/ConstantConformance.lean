/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.BaseContext
public meta import HexRealClosure.BaseContext
public import HexRealClosure.BaseCatalog
public import HexRealClosure.BaseHistory
public meta import HexRealClosure.BaseHistory
public meta import HexRealClosure.BaseCatalog
public import HexRationalFnTheory.Correspondence
public import HexOrderedFnTheory.LiouvilleTests
public meta import HexOrderedFnTheory.LiouvilleTests

/-!
# `RealContext.constant` conformance

Checks `RealContext.constant` on the registered Liouville provider for
`liouvilleNumber 2 = Σ_{i ≥ 0} 2^(-i!) = 81/64 + 2^(-24) + 2^(-120) + …`.
The search-progress premises of the constructor are proved for this provider in
the theory library, so this module imports `HexOrderedFnTheory`.

- **Oracle:** none (expected values are hand calculations from the series:
  `81/64 + 2^(-24) + 2^(-120) < liouvilleNumber 2 < 81/64 + 2^(-24) + 2^(-119)`)
- **Mode:** always
- **Covered operations:**
  - `RealContext.constant`, on keys of versions `1`, `0` and `2^64`
  - `RealContext.approx` of the constant, at widths `2^(-10)`, `2^(-30)`, `2^(-50)`, `0` and `-1`
  - `Catalog.insert` and `Catalog.readElement` of a value over the constant's context
  - `Element.sign` over the constant's `Context.real`, with spot values pinned by `#guard_msgs`
    for `X - 5/4`, `X - 13/10` (typical), `X - X` (zero) and the adversarial offsets below
- **Covered properties:**
  - the constant extends the empty key list of the rational prefix by its key
  - `X - 1` is positive in each constructed context
  - the sign is multiplicative and odd on the checked elements
  - `approx` returns ordered bounds of width at most the request, or at most `1` for a
    nonpositive request, that meet the interval `(81/64 + 2^(-24) + 2^(-120), 81/64 + 2^(-24) + 2^(-119))`
    containing the constant
- **Covered edge cases:**
  - zero, as `X - X`, has sign `0`
  - key version `0`, and nonpositive widths `0` and `-1`
  - an unregistered key name is not present in the registry
  - a written value is rejected by `Catalog.readElement` when the catalog holds no
    constant, or only the same provider's constant under a different key version
- **Adversarial cases:**
  - `X - 81/64` and `X - (81/64 + 2^(-23))`, whose values are `≈ ±2^(-24)`, so the sign needs
    the `i = 4` term of the series
  - key version `2^64`
-/

namespace Hex.RealClosure.BaseContext.ConstantConformance

open OrderedFn OrderedFn.Oracle

local instance (priority := 2000) : Lean.Grind.Field Rat := Lean.Grind.instFieldRat

private def key (version : Nat) : ConstantKey := ⟨"liouville", version⟩
private def registry : Registry := fun k =>
  if k.name = "liouville" then some OrderedFn.LiouvilleTests.provider else none
private abbrev prefixContext := RealContext.rational registry

private theorem present (version : Nat) : (registry (key version)).isSome = true := by
  simp [registry, key]

private theorem cast_source (F G : Lean.Grind.Field Rat) (h : F = G)
    (he : @Real.Registration Rat F inferInstance = @Real.Registration Rat G inferInstance)
    (r : @Real.Registration Rat F inferInstance) :
    @Real.Registration.source Rat G inferInstance (cast he r) =
      @Real.Registration.source Rat F inferInstance r := by
  cases h
  rfl

private theorem source_eq (version : Nat) :
    prefixContext.source (key version) (present version) =
      OrderedFn.LiouvilleCoreTests.registered.source := by
  simp only [OrderedFn.LiouvilleCoreTests.registered,
    cast_source _ _ HexRationalFnTheory.ratField_eq]
  rfl

private theorem signProgress (version : Nat) (f : RationalFn Rat) :
    Acc (Next (Real.attempt (prefixContext.source (key version) (present version)) f)) 0 := by
  rw [source_eq]
  exact OrderedFn.LiouvilleCoreTests.registered.signProgress f

private theorem approxProgress (version : Nat) (f : RationalFn Rat) (δ : Rat) :
    Acc (Next (Real.approxAttempt (prefixContext.source (key version) (present version))
      f (Real.requestWidth δ))) 0 := by
  rw [source_eq]
  exact OrderedFn.LiouvilleCoreTests.registered.approxProgress f δ

private abbrev constant (version : Nat) :=
  prefixContext.constant (key version) (present version) (signProgress version)
    (approxProgress version)
private abbrev context (version : Nat) := Context.real (constant version)

/-- The element `X - c` of the constant's field, whose value is `liouvilleNumber 2 - c`. -/
private def offset (version : Nat) (c : Rat) : Element (context version) :=
  ⟨RationalFn.X - RationalFn.C c⟩

/-- `81/64`, the partial sum through `i = 3`. -/
private def partial3 : Rat := 81 / 64

/-- `81/64 + 2^(-24)`, the partial sum through `i = 4`. -/
private def partial4 : Rat := partial3 + 1 / 2 ^ 24

/-- The key versions of the constructed contexts. -/
private def versions : List Nat := [1, 0, 2 ^ 64]

#guard prefixContext.chain.keys == []
#guard versions.all fun v => (constant v).chain.keys == [key v] && (offset v 1).sign == 1
#guard !(registry ⟨"pi", 1⟩).isSome

/-- `X - 5/4`, `X - 13/10`, `X - 81/64`, `X - (81/64 + 2^(-23))` and `X - X`. -/
private def elements : List (Element (context 1)) :=
  [5 / 4, 13 / 10, partial3, partial3 + 1 / 2 ^ 23].map (offset 1) ++
    [offset 1 0 - offset 1 0]

/-- info: [1, -1, 1, -1, 0] -/
#guard_msgs in #eval elements.map Element.sign

/-- The sign is multiplicative and odd on products and negations of the elements. -/
private def multiplicative : Bool :=
  elements.all fun a =>
    (-a).sign == -a.sign && elements.all fun b => (a * b).sign == a.sign * b.sign

#guard multiplicative

/-- Requested widths and the width cap each must meet: the request itself when positive,
and `1` otherwise. -/
private def widths : List (Rat × Rat) :=
  [(1 / 2 ^ 10, 1 / 2 ^ 10), (1 / 2 ^ 30, 1 / 2 ^ 30), (1 / 2 ^ 50, 1 / 2 ^ 50), (0, 1), (-1, 1)]

/-- Bounds for the constant itself are ordered, meet their width cap, and meet the interval
`(partial4 + 2^(-120), partial4 + 2^(-119))` that contains the constant. -/
private def approxChecks : List Bool :=
  widths.map fun (δ, cap) =>
    let b := (constant 1).approx RationalFn.X δ
    decide (b.lower ≤ b.upper) && decide (b.upper - b.lower ≤ cap) &&
      decide (partial4 + 1 / 2 ^ 120 < b.upper) && decide (b.lower < partial4 + 1 / 2 ^ 119)

#guard approxChecks == [true, true, true, true, true]

/-- A catalog holding the constant context of key version `version`. -/
private def catalogOf (version : Nat) : Option (Catalog registry) :=
  (Catalog.empty registry).insert (PackedContext.pack (context version)).realPrefix

/-- The value `X - 1`, written over the version-`1` constant. -/
private def written := (offset 1 1).write

/-- A changed registration is rejected: `written` reads back with sign `1` through a catalog
holding the version-`1` constant, and is rejected by the empty catalog and by catalogs
holding only the version-`0` or version-`2^64` constant of the same provider. -/
private def registrationChecks : List Bool :=
  [((catalogOf 1).bind fun c => (c.readElement written).map PackedElement.sign) == some 1,
    ((Catalog.empty registry).readElement written).isNone,
    ((catalogOf 0).map fun c => (c.readElement written).isNone) == some true,
    ((catalogOf (2 ^ 64)).map fun c => (c.readElement written).isNone) == some true]

#guard registrationChecks == [true, true, true, true]

/-- A stage reader that supplies the registered provider's progress for `key 1` and `key 0`
exactly at the rational prefix, and nothing elsewhere. -/
private def offerRational (parent : RealPrefix registry) (wanted : ConstantKey) :
    Option (parent.Step wanted) := by
  if path : parent.keys = (RealPrefix.pack prefixContext).keys then
    have same : parent = .pack prefixContext := RealPrefix.keys_inj path
    subst parent
    if equal : wanted = key 1 then
      subst wanted
      exact some ⟨present 1, signProgress 1, approxProgress 1⟩
    else if equal : wanted = key 0 then
      subst wanted
      exact some ⟨present 0, signProgress 0, approxProgress 0⟩
    else exact none
  else exact none

/-- A stage reader that supplies no progress. -/
private def noProgress (parent : RealPrefix registry) (key : ConstantKey) :
    Option (parent.Step key) := none

/-- `RealPrefix.extend?` with no new keys returns the prefix; a key already in the prefix is
reused without asking the reader; a new key with no supplied progress is rejected; a new key
whose progress is supplied at the rational prefix is appended; `key 0`, supplied only at the
rational prefix, is appended there but rejected after `key 1`, since each new key asks for
progress at the prefix just constructed. -/
private def extendChecks : List Bool :=
  [(RealPrefix.extend? noProgress (.pack (constant 1)) []).map (·.keys) == some [key 1],
    (RealPrefix.extend? noProgress (.pack (constant 1)) [key 1, key 1]).map (·.keys) ==
      some [key 1],
    (RealPrefix.extend? noProgress (.pack (constant 1)) [key 1, key 0]).isNone,
    (RealPrefix.extend? offerRational (.pack prefixContext) [key 1]).map (·.keys) ==
      some [key 1],
    (RealPrefix.extend? offerRational (.pack prefixContext) [key 0]).map (·.keys) ==
      some [key 0],
    (RealPrefix.extend? offerRational (.pack prefixContext) [key 1, key 0]).isNone]

#guard extendChecks == [true, true, true, true, true, true]

end Hex.RealClosure.BaseContext.ConstantConformance
