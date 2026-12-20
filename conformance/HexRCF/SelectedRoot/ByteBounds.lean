/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRCF.SelectedRoot.ByteData
public import Batteries.Data.Except
-- `bounded` unfolds and kernel-reduces these modules' definitions.
import all HexSignDet.Codec.Bytes
import all Batteries.Data.Except

public section

open Hex.SignDet
namespace Hex.RCF.SelectedRootTests.ByteBounds

/-- `Codec.checkBytes` as a structurally recursive scan with the five loop
variables (quoted, escaped, depth, number, digits) passed as arguments. The
kernel evaluates it in time linear in the input; the `forIn` loop over a
tuple state is quadratic. -/
def scan (lim : Codec.Limits) : List UInt8 → Bool → Bool → Nat → Bool → Nat → Except String Unit
  | [], quoted, _, depth, _, _ =>
      if quoted || depth != 0 then .error "truncated certificate syntax" else .ok ()
  | b :: rest, quoted, escaped, depth, number, digits =>
    let c := b.toNat
    if quoted then
      if escaped then scan lim rest true false depth number digits
      else if c == 92 then scan lim rest true true depth number digits
      else if c == 34 then scan lim rest false escaped depth number digits
      else scan lim rest true escaped depth number digits
    else
    let k (number : Bool) : Except String Unit :=
      if c == 34 then scan lim rest true escaped depth number digits
      else if c == 91 || c == 123 then
        if depth + 1 > lim.depth then .error "certificate nesting limit exceeded"
        else scan lim rest quoted escaped (depth + 1) number digits
      else if c == 93 || c == 125 then
        if depth == 0 then .error "unmatched closing delimiter"
        else scan lim rest quoted escaped (depth - 1) number digits
      else if c == 45 then scan lim rest quoted escaped depth true 0
      else if 48 ≤ c && c ≤ 57 then
        if 1 > lim.digits then .error "integer token limit exceeded"
        else scan lim rest quoted escaped depth true 1
      else scan lim rest quoted escaped depth number digits
    if number then
      if 48 ≤ c && c ≤ 57 then
        if digits + 1 > lim.digits then .error "integer token limit exceeded"
        else scan lim rest quoted escaped depth number (digits + 1)
      else if c == 46 || c == 69 || c == 101 then .error "noninteger numeric token"
      else k false
    else k number


abbrev State := Bool × Bool × Nat × Bool × Nat

/-- The loop body of `Codec.checkBytes`, definitionally equal to its elaboration. -/
def step (lim : Codec.Limits) (byte : UInt8) (s : State) : Except String (ForInStep State) :=
  let (quoted, escaped, depth, number, digits) := s
  let c := byte.toNat
  if quoted then
    if escaped then pure (.yield (quoted, false, depth, number, digits))
    else if c == 92 then pure (.yield (quoted, true, depth, number, digits))
    else if c == 34 then pure (.yield (false, escaped, depth, number, digits))
    else pure (.yield (quoted, escaped, depth, number, digits))
  else
  let k (number : Bool) (digits : Nat) : Except String (ForInStep State) :=
    if c == 34 then pure (.yield (true, escaped, depth, number, digits))
    else if c == 91 || c == 123 then
      if depth + 1 > lim.depth then throw "certificate nesting limit exceeded"
      else pure (.yield (quoted, escaped, depth + 1, number, digits))
    else if c == 93 || c == 125 then
      if depth == 0 then throw "unmatched closing delimiter"
      else pure (.yield (quoted, escaped, depth - 1, number, digits))
    else if c == 45 then pure (.yield (quoted, escaped, depth, true, 0))
    else if 48 ≤ c && c ≤ 57 then
      if 1 > lim.digits then throw "integer token limit exceeded"
      else pure (.yield (quoted, escaped, depth, true, 1))
    else pure (.yield (quoted, escaped, depth, number, digits))
  if number then
    if 48 ≤ c && c ≤ 57 then
      if digits + 1 > lim.digits then throw "integer token limit exceeded"
      else pure (.yield (quoted, escaped, depth, number, digits + 1))
    else if c == 46 || c == 69 || c == 101 then throw "noninteger numeric token"
    else k false digits
  else k number digits

theorem loop (lim : Codec.Limits) (l : List UInt8) (s : State) :
    (do let r ← forIn l s (step lim)
        if (r.1 || r.2.2.1 != 0) = true then throw "truncated certificate syntax" else pure ()) =
      scan lim l s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 := by
  induction l generalizing s with
  | nil => obtain ⟨q, e, d, n, g⟩ := s; simp only [scan]; rfl
  | cons b rest ih =>
    obtain ⟨q, e, d, n, g⟩ := s
    rw [List.forIn_cons, scan]
    simp only [step]
    cases q <;> cases e <;> cases n <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals (repeat' split)
    all_goals try simp only [*, pure_bind]
    all_goals rfl

theorem checkBytes_eq (lim : Codec.Limits) (input : ByteArray) (h : ¬ input.size > lim.bytes) :
    Codec.checkBytes lim input = scan lim input.data.toList false false 0 false 0 := by
  unfold Codec.checkBytes
  simp only [h, ite_false, Codec.forIn_data, ← Array.forIn_toList]
  show forIn _ _ (step lim) >>= _ = _
  exact loop lim _ _

set_option maxRecDepth 32768 in
theorem bounded : Codec.checkBytes {} Hex.RCF.SelectedRootTests.ByteData.literal = .ok () := by
  rw [checkBytes_eq _ _ (by decide +kernel)]
  decide +kernel

end Hex.RCF.SelectedRootTests.ByteBounds
