/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

@[expose] public section

/-! Digitwise addition of base-`p` codes.

The extension-field codes of `HexGroebner.Adapter` are the base-`p` digits of
reduced representatives, and field addition adds them digit by digit modulo
`p`. `digitAdd p k` is that operation on the first `k` digits. On the codes
below `p^k` it is the group `(ℤ/p)^k` for every `p ≥ 1`, whatever the field's
multiplication, which is what lets compiled replay accumulate sums in any
order.

`digitAdd` computes `digitAddPortable` natively
(`HexGroebner/ffi/field_codes.c`) for `2 ≤ p < 2^31`, `p^k < 2^32` and scalar
codes, and calls the exported portable definition everywhere else. -/

namespace Hex.Groebner

/-- Sum modulo `p` of the first `k` base-`p` digits of `a` and `b`, as a code. -/
@[export lean_hex_groebner_digit_add_portable]
def digitAddPortable (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b => (a % p + b % p) % p + p * digitAddPortable p k (a / p) (b / p)

/-- `digitAddPortable`, natively on its fast range. -/
@[extern "lean_hex_groebner_digit_add"]
def digitAdd (p k a b : Nat) : Nat := digitAddPortable p k a b

end Hex.Groebner
