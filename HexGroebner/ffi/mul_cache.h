/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */

/* Memoized calls of a code product closure `mul : Nat -> Nat -> Nat`.

   Lean closures are pure, so a repeated call returns the value of the first
   one; the cache only avoids repeating the call. Codes are below q < 2^32.
   For q <= 1024 a lazily zeroed q*q table of 16-bit entries stores value + 1 (0 = not yet
   called); otherwise a direct-mapped table of 2^16 (a, b) keys is used. A
   value at or above q is reported as -1 and not stored. */

#ifndef HEX_GROEBNER_MUL_CACHE_H
#define HEX_GROEBNER_MUL_CACHE_H

#include <lean/lean.h>
#include <stdint.h>
#include <stdlib.h>

#define MUL_CACHE_DIRECT 1024
#define MUL_CACHE_BITS 16

typedef struct {
    b_lean_obj_arg mul;
    uint64_t q;
    uint16_t *direct;  /* q * q, value + 1 */
    uint64_t *keys;    /* 2^MUL_CACHE_BITS, (a << 32 | b) + 1, 0 = empty */
    uint32_t *values;
} mul_cache_t;

static void mul_cache_init(mul_cache_t *c, b_lean_obj_arg mul, uint64_t q) {
    c->mul = mul;
    c->q = q;
    c->direct = NULL;
    c->keys = NULL;
    c->values = NULL;
    if (q <= MUL_CACHE_DIRECT) {
        c->direct = calloc((size_t)(q * q + 1), sizeof(uint16_t));
        if (!c->direct) lean_internal_panic_out_of_memory();
    } else {
        c->keys = calloc((size_t)1 << MUL_CACHE_BITS, sizeof(uint64_t));
        c->values = malloc(((size_t)1 << MUL_CACHE_BITS) * sizeof(uint32_t));
        if (!c->keys || !c->values) lean_internal_panic_out_of_memory();
    }
}

static void mul_cache_free(mul_cache_t *c) {
    free(c->direct);
    free(c->keys);
    free(c->values);
}

/* The closure itself: `mul a b` if it is below q, else -1. */
static int64_t mul_cache_call(const mul_cache_t *c, uint64_t a, uint64_t b) {
    lean_inc(c->mul);
    lean_object *r = lean_apply_2(c->mul, lean_uint64_to_nat(a), lean_uint64_to_nat(b));
    int64_t v = -1;
    if (lean_is_scalar(r)) {
        uint64_t x = lean_unbox(r);
        if (x < c->q) v = (int64_t)x;
    } else if (sizeof(size_t) < 8) {
        lean_object *bound = lean_uint64_to_nat(c->q);
        if (lean_nat_lt(r, bound)) v = (int64_t)lean_uint64_of_nat(r);
        lean_dec(bound);
    }
    lean_dec(r);
    return v;
}

/* `mul a b` for codes a, b < q, memoized. */
static inline int64_t mul_cache_get(mul_cache_t *c, uint64_t a, uint64_t b) {
    if (c->direct) {
        uint16_t *slot = &c->direct[a * c->q + b];
        if (*slot) return (int64_t)*slot - 1;
        int64_t v = mul_cache_call(c, a, b);
        if (v >= 0) *slot = (uint16_t)(v + 1);
        return v;
    }
    uint64_t key = ((a << 32) | b) + 1;
    size_t h = (size_t)((key * UINT64_C(0x9e3779b97f4a7c15)) >> (64 - MUL_CACHE_BITS));
    if (c->keys[h] == key) return c->values[h];
    int64_t v = mul_cache_call(c, a, b);
    if (v >= 0) { c->keys[h] = key; c->values[h] = (uint32_t)v; }
    return v;
}

#endif
