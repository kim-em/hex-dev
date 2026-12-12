/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Code arithmetic of the extension-field adapters (HexGroebner/FieldCodes.lean).

   Every entry point computes the portable Lean definition it is bound to. On
   its fast range it computes the value directly; everywhere else it passes all
   of its (owned) arguments to the exported portable definition, which is the
   reference.

   Quotient fields F_p[x]/(f) with codes the base-p digits of reduced
   representatives. Arguments: p (Nat), f (FpPoly p: an array of boxed
   uint64 coefficients from the constant term up, with nonzero last entry), and
   the codes. The fast range is scalar 2 <= p < 2^31, 2 <= size f <= 33,
   q = p^(size f - 1) < 2^32, every coefficient below p, an invertible leading
   coefficient, and scalar codes below q. The types guarantee p is prime, so
   the remainder by f is the unique representative of degree below deg f.

   Packed fields F_2[x]/(x^n + (irr mod 2^n)) with codes the bit patterns of
   words. Arguments: n (Nat), irr (uint64) and the codes. The fast range is
   scalar 1 <= n < 64 and scalar codes; a code is read modulo 2^n, as the
   portable decoding does.

   Every result on the fast range is below 2^32 or 2^63 and is returned by
   lean_uint64_to_nat, which allocates only where such a value exceeds the
   runtime's scalar range (32-bit builds). No pointer is retained. */
#include <lean/lean.h>
#include <stdint.h>

#define HEX_GFQ_MAX_DEGREE 32

extern lean_object *lean_hex_groebner_gfq_add_portable(lean_object *, lean_object *,
    lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *);
extern lean_object *lean_hex_groebner_gfq_mul_portable(lean_object *, lean_object *,
    lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *);
extern lean_object *lean_hex_groebner_gfq_neg_portable(lean_object *, lean_object *,
    lean_object *, lean_object *, lean_object *, lean_object *, lean_object *);
extern lean_object *lean_hex_groebner_gf2n_add_portable(lean_object *, uint64_t,
    lean_object *, lean_object *, lean_object *, lean_object *, lean_object *);
extern lean_object *lean_hex_groebner_gf2n_mul_portable(lean_object *, uint64_t,
    lean_object *, lean_object *, lean_object *, lean_object *, lean_object *);
extern lean_object *lean_hex_groebner_gf2n_neg_portable(lean_object *, uint64_t,
    lean_object *, lean_object *, lean_object *, lean_object *);

typedef struct {
    uint64_t p;
    unsigned k;          /* degree of f */
    uint64_t q;          /* p^k */
    uint64_t f[HEX_GFQ_MAX_DEGREE + 1];
    uint64_t lead_inv;   /* inverse of the leading coefficient modulo p */
} hex_gfq_field;

static uint64_t hex_gfq_pow(uint64_t base, uint64_t e, uint64_t p) {
    uint64_t result = 1 % p;
    base %= p;
    while (e) {
        if (e & 1) result = result * base % p;
        base = base * base % p;
        e >>= 1;
    }
    return result;
}

/* Read the field and check the fast range of the field itself. */
static int hex_gfq_read(b_lean_obj_arg p_obj, b_lean_obj_arg f_obj, hex_gfq_field *F) {
    if (!lean_is_scalar(p_obj)) return 0;
    size_t p = lean_unbox(p_obj);
    if (p < 2 || p >= ((size_t)1 << 31)) return 0;
    if (lean_is_scalar(f_obj) || !lean_is_array(f_obj)) return 0;
    size_t size = lean_array_size(f_obj);
    if (size < 2 || size > HEX_GFQ_MAX_DEGREE + 1) return 0;
    F->p = p;
    F->k = (unsigned)(size - 1);
    uint64_t q = 1;
    for (unsigned i = 0; i < F->k; i++) {
        q *= p;
        if (q >= ((uint64_t)1 << 32)) return 0;
    }
    F->q = q;
    for (size_t i = 0; i < size; i++) {
        lean_object *c = lean_array_get_core(f_obj, i);
        if (lean_is_scalar(c)) return 0;
        uint64_t v = lean_unbox_uint64(c);
        if (v >= p) return 0;
        F->f[i] = v;
    }
    uint64_t lead = F->f[F->k];
    if (lead == 0) return 0;
    /* Fermat inversion; p is prime by the types, and the check below keeps
       the fast range exact even if it were not. */
    F->lead_inv = lead == 1 ? 1 : hex_gfq_pow(lead, p - 2, p);
    if (lead * F->lead_inv % p != 1) return 0;
    return 1;
}

static int hex_gfq_code(b_lean_obj_arg c, const hex_gfq_field *F, uint64_t *out) {
    if (!lean_is_scalar(c)) return 0;
    size_t v = lean_unbox(c);
    if (v >= F->q) return 0;
    *out = v;
    return 1;
}

static void hex_gfq_digits(uint64_t code, const hex_gfq_field *F, uint64_t *d) {
    for (unsigned i = 0; i < F->k; i++) {
        d[i] = code % F->p;
        code /= F->p;
    }
}

static uint64_t hex_gfq_undigits(const uint64_t *d, const hex_gfq_field *F) {
    uint64_t code = 0;
    for (unsigned i = F->k; i-- > 0;) code = code * F->p + d[i];
    return code;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_gfq_add(lean_obj_arg p_obj, lean_obj_arg f_obj,
    lean_obj_arg a_obj, lean_obj_arg b_obj) {
    hex_gfq_field F;
    uint64_t a, b;
    if (!hex_gfq_read(p_obj, f_obj, &F) || !hex_gfq_code(a_obj, &F, &a) ||
        !hex_gfq_code(b_obj, &F, &b))
        return lean_hex_groebner_gfq_add_portable(p_obj, lean_box(0), f_obj, lean_box(0),
            lean_box(0), lean_box(0), a_obj, b_obj);
    lean_dec_ref(f_obj);
    uint64_t x[HEX_GFQ_MAX_DEGREE], y[HEX_GFQ_MAX_DEGREE];
    hex_gfq_digits(a, &F, x);
    hex_gfq_digits(b, &F, y);
    for (unsigned i = 0; i < F.k; i++) {
        uint64_t s = x[i] + y[i];
        x[i] = s >= F.p ? s - F.p : s;
    }
    return lean_uint64_to_nat(hex_gfq_undigits(x, &F));
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_gfq_neg(lean_obj_arg p_obj, lean_obj_arg f_obj,
    lean_obj_arg a_obj) {
    hex_gfq_field F;
    uint64_t a;
    if (!hex_gfq_read(p_obj, f_obj, &F) || !hex_gfq_code(a_obj, &F, &a))
        return lean_hex_groebner_gfq_neg_portable(p_obj, lean_box(0), f_obj, lean_box(0),
            lean_box(0), lean_box(0), a_obj);
    lean_dec_ref(f_obj);
    uint64_t x[HEX_GFQ_MAX_DEGREE];
    hex_gfq_digits(a, &F, x);
    for (unsigned i = 0; i < F.k; i++) x[i] = x[i] == 0 ? 0 : F.p - x[i];
    return lean_uint64_to_nat(hex_gfq_undigits(x, &F));
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_gfq_mul(lean_obj_arg p_obj, lean_obj_arg f_obj,
    lean_obj_arg a_obj, lean_obj_arg b_obj) {
    hex_gfq_field F;
    uint64_t a, b;
    if (!hex_gfq_read(p_obj, f_obj, &F) || !hex_gfq_code(a_obj, &F, &a) ||
        !hex_gfq_code(b_obj, &F, &b))
        return lean_hex_groebner_gfq_mul_portable(p_obj, lean_box(0), f_obj, lean_box(0),
            lean_box(0), lean_box(0), a_obj, b_obj);
    lean_dec_ref(f_obj);
    const uint64_t p = F.p;
    const unsigned k = F.k;
    uint64_t x[HEX_GFQ_MAX_DEGREE], y[HEX_GFQ_MAX_DEGREE];
    uint64_t c[2 * HEX_GFQ_MAX_DEGREE];
    hex_gfq_digits(a, &F, x);
    hex_gfq_digits(b, &F, y);
    for (unsigned i = 0; i + 1 < 2 * k; i++) c[i] = 0;
    /* Every summand is below p < 2^31, so each product is below 2^62. */
    for (unsigned i = 0; i < k; i++) {
        if (x[i] == 0) continue;
        for (unsigned j = 0; j < k; j++) c[i + j] = (c[i + j] + x[i] * y[j]) % p;
    }
    /* Remainder by f, from the top coefficient down. */
    for (unsigned d = 2 * k - 1; d-- > k;) {
        uint64_t t = c[d] * F.lead_inv % p;
        if (t == 0) continue;
        for (unsigned j = 0; j < k; j++) {
            uint64_t s = t * F.f[j] % p;
            uint64_t v = c[d - k + j];
            c[d - k + j] = v >= s ? v - s : v + p - s;
        }
        c[d] = 0;
    }
    /* c[0..k) is the remainder; for k = 1 the product already has degree 0. */
    return lean_uint64_to_nat(hex_gfq_undigits(c, &F));
}

/* Packed characteristic-two fields. */

static int hex_gf2n_degree(b_lean_obj_arg n_obj, unsigned *n) {
    if (!lean_is_scalar(n_obj)) return 0;
    size_t v = lean_unbox(n_obj);
    if (v < 1 || v >= 64) return 0;
    *n = (unsigned)v;
    return 1;
}

static int hex_gf2n_code(b_lean_obj_arg c, unsigned n, uint64_t *out) {
    if (!lean_is_scalar(c)) return 0;
    *out = (uint64_t)lean_unbox(c) & ((UINT64_C(1) << n) - 1);
    return 1;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_gf2n_add(lean_obj_arg n_obj, uint64_t irr,
    lean_obj_arg a_obj, lean_obj_arg b_obj) {
    unsigned n;
    uint64_t a, b;
    if (!hex_gf2n_degree(n_obj, &n) || !hex_gf2n_code(a_obj, n, &a) ||
        !hex_gf2n_code(b_obj, n, &b))
        return lean_hex_groebner_gf2n_add_portable(n_obj, irr, lean_box(0), lean_box(0),
            lean_box(0), a_obj, b_obj);
    return lean_uint64_to_nat(a ^ b);
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_gf2n_neg(lean_obj_arg n_obj, uint64_t irr,
    lean_obj_arg a_obj) {
    unsigned n;
    uint64_t a;
    if (!hex_gf2n_degree(n_obj, &n) || !hex_gf2n_code(a_obj, n, &a))
        return lean_hex_groebner_gf2n_neg_portable(n_obj, irr, lean_box(0), lean_box(0),
            lean_box(0), a_obj);
    return lean_uint64_to_nat(a);
}

/* Carry-less 64 x 64 -> 128 product, portable. */
static void hex_gf2n_clmul(uint64_t a, uint64_t b, uint64_t *hi, uint64_t *lo) {
    uint64_t h = 0, l = 0;
    while (b) {
        unsigned i = (unsigned)__builtin_ctzll(b);
        b &= b - 1;
        l ^= a << i;
        if (i) h ^= a >> (64 - i);
    }
    *hi = h;
    *lo = l;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_gf2n_mul(lean_obj_arg n_obj, uint64_t irr,
    lean_obj_arg a_obj, lean_obj_arg b_obj) {
    unsigned n;
    uint64_t a, b;
    if (!hex_gf2n_degree(n_obj, &n) || !hex_gf2n_code(a_obj, n, &a) ||
        !hex_gf2n_code(b_obj, n, &b))
        return lean_hex_groebner_gf2n_mul_portable(n_obj, irr, lean_box(0), lean_box(0),
            lean_box(0), a_obj, b_obj);
    const uint64_t mask = (UINT64_C(1) << n) - 1;
    /* The modulus x^n + (irr mod 2^n), as a 64-bit word plus its top bit. */
    const uint64_t low = irr & mask;
    uint64_t hi, lo;
    hex_gf2n_clmul(a, b, &hi, &lo);
    /* The product has degree at most 2n - 2 < 126; clear bits from the top. */
    for (unsigned d = 2 * n - 1; d-- > n;) {
        int set = d >= 64 ? (int)((hi >> (d - 64)) & 1) : (int)((lo >> d) & 1);
        if (!set) continue;
        unsigned s = d - n;
        /* Subtract x^s * (x^n + low): bit d, and low shifted by s. */
        if (d >= 64) hi ^= UINT64_C(1) << (d - 64); else lo ^= UINT64_C(1) << d;
        lo ^= low << s;
        if (s) hi ^= low >> (64 - s);
    }
    return lean_uint64_to_nat(lo & mask);
}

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
