/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Std

public section

/-!
Conversions of integers of any size to binary64.

Above `2 ^ 53` the core `Float.ofNat` and `Float.ofInt` round through the reference model
`Float.Model.ofScientific`, which shifts the mantissa one bit at a time with a big-integer
remainder at each step: time quadratic in the bit length, in one step that no heartbeat check
interrupts. For an integer of `2 ^ 18` bits that is seconds. Every integer of magnitude at least
`2 ^ 1024` rounds to an infinity, so `Float.ofLargeNat` and `Float.ofLargeInt` return it directly
and otherwise call the core conversion: the same result, bit for bit, in time linear in the bit
length.
-/

/-- `Float.ofNat n`, returning the infinity directly when `n` is at least `2 ^ 1024`. -/
@[inline] def Float.ofLargeNat (n : Nat) : Float :=
  if n.log2 < 1024 then Float.ofNat n else Float.inf

/-- `Float.ofInt i`, returning the infinity directly when `|i|` is at least `2 ^ 1024`. -/
@[inline] def Float.ofLargeInt : Int → Float
  | .ofNat n => Float.ofLargeNat n
  | .negSucc n => Float.neg (Float.ofLargeNat (Nat.succ n))

end

-- The same bits as the core conversions on both sides of `2 ^ 1024`, for either sign.
#guard [2 ^ 53 + 1, 2 ^ 1023, 2 ^ 1024 - 1, 2 ^ 1024, 2 ^ 1024 + 1].all fun n =>
  (Float.ofLargeNat n).toBits == (Float.ofNat n).toBits
#guard [(0 : Int), 1, -1, 2 ^ 1023, -2 ^ 1023, 2 ^ 1024 - 1, -(2 ^ 1024 - 1), 2 ^ 1024,
    -2 ^ 1024].all fun i =>
  (Float.ofLargeInt i).toBits == (Float.ofInt i).toBits
-- Far past the range, an infinity of the right sign.
#guard Float.ofLargeInt (2 ^ 262144) == 1 / 0 && Float.ofLargeInt (-2 ^ 262144) == -1 / 0
