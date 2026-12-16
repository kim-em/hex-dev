/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.TowerContext

public section

/-!
# Tower signature codec conformance checks

Checks the JSON codec `Signature.codec` on the empty signature and on arbitrary signatures, and
audits the axioms of the codec theorems.

- **Oracle:** none (expected values are the hand-written encoding `[[], 0, []]` of the empty
  signature, stated as theorems)
- **Mode:** always
- **Covered operations:**
  - `Signature.codec.encode`
  - `Signature.codec.decode`
- **Covered properties:**
  - the empty signature encodes to `[[], 0, []]` and decodes back (`encode`, `decode`)
  - any signature decodes from its literal (`frozen`)
  - `Signature.codec_encode`, `Signature.codec_literal` and these theorems depend only on
    `propext`, `Classical.choice` and `Quot.sound`
- **Covered edge cases:**
  - the empty signature
-/

namespace Hex.RealClosure.Tower.SignatureCodecTests
open Hex.SignDet

@[expose] def signature : Signature := ⟨⟨[], 0⟩, []⟩

@[expose] def packet : Codec.Json :=
  .array (.cons (.array .nil) (.cons (.number 0) (.cons (.array .nil) .nil)))

/-- An ordinary importer can identify a frozen full-signature packet. -/
theorem encode : Signature.codec.encode signature = packet := by
  rw [Signature.codec_encode]
  rfl

theorem decode : Signature.codec.decode packet = .ok signature := by
  have literal : packet = signature.literal.toJson := rfl
  rw [literal]
  exact Signature.codec_literal signature

/-- The same public decoder equation applies to arbitrary full signatures. -/
theorem frozen (source : Signature) (data : Codec.Json)
    (literal : data = source.literal.toJson) :
    Signature.codec.decode data = .ok source := by
  rw [literal]
  exact Signature.codec_literal source

/-- info: 'Hex.RealClosure.Tower.Signature.codec_encode' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Signature.codec_encode

/-- info: 'Hex.RealClosure.Tower.Signature.codec_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Signature.codec_literal

/-- info: 'Hex.RealClosure.Tower.SignatureCodecTests.encode' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms encode

/-- info: 'Hex.RealClosure.Tower.SignatureCodecTests.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decode

/-- info: 'Hex.RealClosure.Tower.SignatureCodecTests.frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frozen

end Hex.RealClosure.Tower.SignatureCodecTests
