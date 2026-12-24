/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexSignDet.Codec.Json

public section

/-!
# Literal JSON data for tower contexts

`Literal` and `Literals` are the certificate JSON value types of `SignDet.Codec.Json`, used as
the literal identity data of tower contexts. This file provides list and array conversions for
`Literals` with their roundtrip lemmas, and the identity conversions `Literal.toJson` and
`Literal.ofJson`.
-/

namespace Hex.RealClosure.Tower

/-- Context identity uses the same literal JSON tree as certificates. Integer
values have one representation; equality retains every literal field. -/
abbrev Literal := Hex.SignDet.Codec.Json.Value
/-- A sequence of literals, as the JSON value sequence `Json.Values`. -/
abbrev Literals := Hex.SignDet.Codec.Json.Values

namespace Literals

/-- The literals as a list. -/
@[expose] def toList (xs : Literals) : List Literal := Hex.SignDet.Codec.Json.Values.toList xs
/-- The literals of a list. -/
@[expose] def ofList (xs : List Literal) : Literals := Hex.SignDet.Codec.Json.Values.ofList xs
/-- The literals as an array. -/
@[expose] def toArray (xs : Literals) : Array Literal := Hex.SignDet.Codec.Json.Values.toArray xs

/-- `ofList` inverts `toList`. -/
@[simp] theorem ofList_toList (xs : Literals) : ofList xs.toList = xs := by
  exact Hex.SignDet.Codec.Json.Values.ofList_toList xs

/-- `toList` inverts `ofList`. -/
@[simp] theorem toList_ofList (xs : List Literal) : (ofList xs).toList = xs := by
  exact Hex.SignDet.Codec.Json.Values.toList_ofList xs

/-- `toArray` is the array of `toList`. -/
@[simp] theorem toArray_eq (xs : Literals) : xs.toArray = xs.toList.toArray :=
  Hex.SignDet.Codec.Json.Values.toArray_eq xs

end Literals

/-- Literal data is already in the certificate JSON type. -/
@[expose] def Literal.toJson (literal : Literal) : Hex.SignDet.Codec.Json := literal

/-- Conversion is the identity and therefore preserves every JSON constructor. -/
@[expose] def Literal.ofJson (literal : Hex.SignDet.Codec.Json) : Option Literal := some literal

/-- `Literal.ofJson` inverts `Literal.toJson`. -/
@[simp] theorem Literal.ofJson_toJson (literal : Literal) :
    Literal.ofJson literal.toJson = some literal := rfl

/-- A literal read by `Literal.ofJson` prints back to its JSON. -/
theorem Literal.toJson_ofJson (j : Hex.SignDet.Codec.Json) (x : Literal)
    (h : Literal.ofJson j = some x) : x.toJson = j := by
  exact (Option.some.inj h).symm

end Hex.RealClosure.Tower
