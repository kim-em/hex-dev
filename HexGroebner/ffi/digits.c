/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Kept apart from field_codes.c so that executables importing
   HexGroebner.Digits without HexGroebner.FieldCodes link: field_codes.c calls
   back into the portable definitions exported by FieldCodes. */
#include <lean/lean.h>
#include <stdint.h>

/* Digitwise addition of base-p codes (HexGroebner/Digits.lean). The fast range
   is scalar 2 <= p < 2^31, scalar k with p^k < 2^32, and scalar codes; the
   result reads the low k base-p digits of each code, as the portable
   recursion does, so codes at or above p^k are handled exactly too. */

extern lean_object *lean_hex_groebner_digit_add_portable(lean_object *, lean_object *,
    lean_object *, lean_object *);

LEAN_EXPORT lean_obj_res lean_hex_groebner_digit_add(lean_obj_arg p_obj, lean_obj_arg k_obj,
    lean_obj_arg a_obj, lean_obj_arg b_obj) {
    if (lean_is_scalar(p_obj) && lean_is_scalar(k_obj) && lean_is_scalar(a_obj) &&
        lean_is_scalar(b_obj)) {
        size_t p = lean_unbox(p_obj), k = lean_unbox(k_obj);
        if (p >= 2 && p < ((size_t)1 << 31) && k <= 32) {
            uint64_t q = 1;
            int fits = 1;
            for (size_t i = 0; i < k; i++) {
                q *= p;
                if (q >= ((uint64_t)1 << 32)) { fits = 0; break; }
            }
            if (fits) {
                uint64_t a = lean_unbox(a_obj), b = lean_unbox(b_obj);
                if (p == 2) return lean_uint64_to_nat((a ^ b) & (q - 1));
                uint64_t result = 0, scale = 1;
                for (size_t i = 0; i < k; i++) {
                    uint64_t s = a % p + b % p;
                    result += (s >= p ? s - p : s) * scale;
                    scale *= p;
                    a /= p;
                    b /= p;
                }
                return lean_uint64_to_nat(result);
            }
        }
    }
    return lean_hex_groebner_digit_add_portable(p_obj, k_obj, a_obj, b_obj);
}
