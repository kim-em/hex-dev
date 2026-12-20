/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.Ambient
public import HexRealClosureTheory.Deflation

public section

/-!
# Ambient real closure conformance checks

Checks the infinitesimal interpretations of `HexRealClosureTheory.Ambient` on `ℚ(δ)` and on the
nested field `ℚ(δ)(ε)` by stating and proving `example`s.

- **Oracle:** none (expected facts are theorem statements proved from the library lemmas)
- **Mode:** always
- **Covered operations:**
  - `Ambient.mappedHom`
  - `Ambient.coefficientHom`
  - `Ambient.nativeHom`
  - `Ambient.infinitesimal`
  - `interpret_linearFactor`
- **Covered properties:**
  - `mappedHom` maps constants to `coefficientHom`, maps `X` to the ambient `X`, preserves signs
    and is strictly monotone
  - the mapped first infinitesimal lies below every power of it embedded as a coefficient
  - `nativeHom` maps `X` to a positive element with a square root strictly between it and `1`
  - `nativeHom` preserves signs, constants, addition, inverse, division and reflects zero
  - the native interpretation of `linearFactor root` is `X - C root`
- **Covered edge cases:**
  - zero, through `nativeHom_zero`
-/

open Hex.RealClosure
open scoped Hex.OrderedFn.Infinitesimal

section Mapped
attribute [local instance 2000] Field.toGrindField

/-- The ℚ(δ) base maps into the same semantic second-infinitesimal
ambient field, preserving constants, the indeterminate, signs and order. -/
private noncomputable def nested : Ambient (Hex.RationalFn (Hex.RationalFn Rat)) :=
  Ambient.infinitesimal (Hex.RationalFn Rat)

private def coefficients : Rat →+* Hex.RationalFn Rat :=
  HexRationalFnTheory.constantHom

private theorem coefficients_ordered : StrictMono coefficients :=
  fun a b less => (Hex.OrderedFn.Infinitesimal.C_lt a b).mpr less

example (a : Rat) :
    Ambient.mappedHom coefficients nested (Hex.RationalFn.C a) =
      Ambient.coefficientHom nested (coefficients a) :=
  Ambient.mappedHom_C coefficients nested a

example :
    Ambient.mappedHom coefficients nested (Hex.RationalFn.X : Hex.RationalFn Rat) =
      nested.inclusion (Hex.RationalFn.X : Hex.RationalFn (Hex.RationalFn Rat)) :=
  Ambient.mappedHom_X coefficients nested

example (q : Hex.RationalFn Rat) :
    Hex.OrderedFn.Infinitesimal.sign Hex.OrderedFn.orderSign q =
      (SignType.sign (Ambient.mappedHom coefficients nested q) : Int) :=
  Ambient.mappedHom_sign coefficients coefficients_ordered nested q

example (p q : Hex.RationalFn Rat) (less : p < q) :
    Ambient.mappedHom coefficients nested p < Ambient.mappedHom coefficients nested q :=
  (Ambient.mappedHom_strictMono coefficients coefficients_ordered nested) less

example (n : ℕ) :
    Ambient.mappedHom coefficients nested (Hex.RationalFn.X : Hex.RationalFn Rat) <
      Ambient.coefficientHom nested ((Hex.RationalFn.X : Hex.RationalFn Rat) ^ n) := by
  rw [Ambient.mappedHom_X, Ambient.coefficientHom_apply]
  exact nested.monotone (Hex.OrderedFn.Infinitesimal.X_lt_pow n)

end Mapped

example : ∃ s : (Ambient.infinitesimal Rat).Carrier,
    0 < s ∧ s ^ 2 = Ambient.nativeHom HexRationalFnTheory.ratField_eq
      (Ambient.infinitesimal Rat) (Hex.RationalFn.X : Hex.RationalFn Rat) ∧
    Ambient.nativeHom HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat)
      (Hex.RationalFn.X : Hex.RationalFn Rat) < s ∧ s < 1 := by
  simp only [Ambient.nativeHom_X]
  exact Ambient.exists_sqrt_X (Ambient.infinitesimal Rat)

example (f : Hex.RationalFn Rat) :
    Hex.OrderedFn.Infinitesimal.sign Hex.OrderedFn.orderSign f =
      (SignType.sign (Ambient.nativeHom HexRationalFnTheory.ratField_eq
        (Ambient.infinitesimal Rat) f) : Int) :=
  Ambient.nativeHom_sign HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat) f

example (a : Rat) :
    Ambient.nativeHom HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat)
      (Hex.RationalFn.C a : Hex.RationalFn Rat) =
      (Ambient.infinitesimal Rat).inclusion
        (@Hex.RationalFn.C Rat (Field.toGrindField (K := Rat)) inferInstance a) :=
  Ambient.nativeHom_C HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat) a

example (f h : Hex.RationalFn Rat) :
    Ambient.nativeHom HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat) (f + h) =
      Ambient.nativeHom HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat) f +
        Ambient.nativeHom HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat) h :=
  (Ambient.nativeHom HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat)).map_add f h

example (f : Hex.RationalFn Rat) :
    Ambient.nativeHom HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat) f = 0 ↔
      f = 0 :=
  Ambient.nativeHom_zero HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat) f

example (f : Hex.RationalFn Rat) :
    Ambient.nativeHom HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat) f⁻¹ =
      (Ambient.nativeHom HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat) f)⁻¹ :=
  Ambient.nativeHom_inv HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat) f

example (f h : Hex.RationalFn Rat) :
    Ambient.nativeHom HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat) (f / h) =
      Ambient.nativeHom HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat) f /
        Ambient.nativeHom HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat) h :=
  Ambient.nativeHom_div HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat) f h

/-- The native interpretation supplies the actual deflation bridge hypotheses. -/
example (root : Hex.RationalFn Rat) :
    HexPolyTheory.Interpret.interpret
      (Ambient.nativeHom HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat))
      (Ambient.nativeHom_zero HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat))
      (linearFactor root) = Polynomial.X - Polynomial.C
        (Ambient.nativeHom HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat) root) := by
  letI : Field (Hex.RationalFn Rat) := HexPolyTheory.fieldOfGrind
  let hom := Ambient.nativeHom HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat)
  exact interpret_linearFactor hom
    (Ambient.nativeHom_zero HexRationalFnTheory.ratField_eq (Ambient.infinitesimal Rat))
    hom.map_one (fun a b => map_sub hom a b) root
