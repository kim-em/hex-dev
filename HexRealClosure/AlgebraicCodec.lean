/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.Algebraic
public import HexSignDet.Codec.Laws
import all HexSignDet.Codec.Basic
import all HexSignDet.Codec.Json

public section

/-!
# JSON codec for algebraic extension elements

`Element.codec` encodes an `Element` literally: the zero as `[]` and a nonzero as its stored
polynomial with its cached sign. Decoding validates every predecessor coefficient and recomputes
the sign through `Element.restore?`. `Element.codec_lawful` proves the roundtrip, and
`Element.codec_refines` shows a refining predecessor reader gives a refining element reader. The
file also provides a `Hashable` instance on stored literals.
-/

namespace Hex.RealClosure.Algebraic
open SignDet

variable {E Ctx : Type} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Neg E] [Sub E] [Mul E] [Inv E] [Div E] [NatCast E]
variable [DecidableEq Ctx] {coeffSign : E → Int} {parent : Ctx}
variable {context : Context E Ctx coeffSign parent}

/-- Hash stored literals in their fixed context. Graph sharing still checks
exact equality after lookup; equal denotations do not merge distinct keys. -/
@[expose] instance [Hashable E] : Hashable (Element context) :=
  ⟨fun a => hash (a.polynomial.toArray, a.sign)⟩

/-- Exact stored coefficient encoding: `[]` is the unique zero, while a
nonzero is `[polynomial, cachedSign]`. Decoding checks every predecessor
coefficient, rejects trailing zeros, and recomputes the claimed sign. -/
@[expose] def Element.codec (value : ValueCodec E) : ValueCodec (Element context) where
  encode a := match a.stored with
    | none => .arr #[]
    | some p => .arr #[Codec.poly value p.polynomial, Codec.Json.of p.sign]
  decode j := do
    let fields ← j.getArr?
    match fields.toList with
    | [] => return 0
    | [p, s] =>
      let polynomial ← Codec.readPoly value p
      let claimed ← Codec.Json.decode (α := Int) s
      match Element.restore? polynomial claimed with
      | some a => return a
      | none => throw "stored sign rejected"
    | _ => throw "wrong stored value field count"

/-- Changing the predecessor reader preserves every accepted literal when it
preserves each accepted predecessor coefficient. -/
theorem Element.codec_refines (strict complete : ValueCodec E)
    (h : strict.Refines complete) :
    (Element.codec (context := context) strict).Refines (Element.codec complete) := by
  intro j a ha
  unfold Element.codec at ha ⊢
  dsimp only at ha ⊢
  cases hf : j.getArr? with
  | error e => simp [hf, bind, Except.bind] at ha
  | ok fields =>
    simp only [hf, bind, Except.bind] at ha ⊢
    split at ha
    · rename_i hs
      simpa only [hs] using ha
    · rename_i p s hs
      cases hp : Codec.readPoly strict p with
      | error e => simp [hp] at ha
      | ok polynomial =>
        have hc := Codec.readPoly_refines strict complete h p polynomial hp
        simp only [hp, hc] at ha ⊢
        exact ha
    · simp at ha

/-- This roundtrip is literal, so it also preserves certificate bindings to
noncanonical representatives. It requires no field laws on raw values. -/
theorem Element.codec_lawful (value : ValueCodec E) (h : value.Lawful) :
    (Element.codec (context := context) value).Lawful := by
  intro a
  cases hs : a.stored with
  | none =>
    have ha : a = 0 := Element.ext (hs.trans Element.stored_zero.symm)
    subst a
    simp [Element.codec, Element.stored_zero, Codec.Json.getArr_arr, bind, Except.bind,
      pure, Except.pure]
  | some p =>
    simp [Element.codec, hs, Codec.Json.getArr_arr, bind, Except.bind, pure, Except.pure,
      Codec.read_poly value h, Element.restore?_stored a p hs]

end Hex.RealClosure.Algebraic

/-- info: 'Hex.RealClosure.Algebraic.Element.codec_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Algebraic.Element.codec_lawful
