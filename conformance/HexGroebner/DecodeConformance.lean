/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.NativeDecode

public section

namespace Hex.Groebner.DecodeConformance
open Native.Decode

/-- Compare the native remap with its portable reference on rows of every
length, including partial trailing columns, identifiers above 32 bits and
non-scalar identifiers. Columns stay inside the identifier array, where the
portable reads do not panic; the C self-test covers the columns beyond it. -/
def runtimeChecks (seed : Nat) : Bool := Id.run do
  for size in [1,5,40] do
    for wide in [false,true] do
      let columns := (Array.range size).map fun k =>
        let v := (k * 7919 + seed) % 100003
        if wide && k % 3 == 1 then v + 2^40 else if wide && k % 7 == 2 then v + 2^80 else v
      for bytes in [0,3,4,9,64,203] do
        let row := ByteArray.mk <| (Array.range bytes).map fun b =>
          let column := (b / 4 * 13 + seed) % size
          (column >>> (8 * (b % 4))).toUInt8
        if remap columns row != remapPortable columns row then return false
  return true

#guard runtimeChecks 0
#guard runtimeChecks 17

end Hex.Groebner.DecodeConformance
