/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */

/* Products and negations of codes for the digit-code replay providers, in one
   of two modes.

   Closure mode (`Coefficients.digits p k mul neg`) applies the borrowed Lean
   closures. Lean closures are pure, so a repeated call returns the value of
   the first one, and calls on two codes below q may be memoized: for
   q <= 1024 a lazily zeroed q*q table of 16-bit entries stores value + 1
   (0 = not yet called); otherwise a direct-mapped table of 2^16 (a, b) keys
   is used. `code_mul_plain_init` memoizes nothing.

   Table mode (`Coefficients.logs p k T`) evaluates, for a borrowed
   `Coefficients.Table` T (object fields size, exp, log, zech, negOne) with
   exp.size < 2^31 (`Table.fits`), exactly
     T.mul a b = if a == 0 || b == 0 then 0 else exp.getD (log.getD a 0 + log.getD b 0) 0
     T.neg a   = if a == 0 then 0 else exp.getD (log.getD a 0 + negOne) 0
   on every Nat a, b, by lookups in two copies made at initialization. With
   E = exp.size, `lg` stores min(log[a], E) for a < log.size, and the index of
   a Nat a is E for a = 0, lg[a] for 0 < a < log.size and 0 otherwise (the
   default of `log.getD`); negOne is clamped to E likewise. `ex` holds exp[i]
   for i < E, when it is a code below q, and 0 at every index from E to 2E (the
   default of `exp.getD`). A sum of two clamped indices is at most 2E < 2^32,
   and it reaches E exactly when the unclamped sum does or an operand is 0, so
   `ex` at the sum is the Lean value. An entry exp[i] that is not a code is
   stored as NOT_CODE, so it is reported, as in closure mode, only when a
   product or negation reads it. A Nat that is not a scalar is at least 2^31
   (2^63 on 64-bit builds), above E and log.size, and read exactly when it is
   an entry of exp.

   Every value that is not a code below q is reported as -1 (closure mode) or
   NOT_CODE (table mode), and not stored. Allocation failure aborts through the
   Lean runtime. */

#ifndef HEX_GROEBNER_CODE_MUL_H
#define HEX_GROEBNER_CODE_MUL_H

#include <lean/lean.h>
#include <stdint.h>
#include <stdlib.h>

#define CODE_MUL_DIRECT 1024
#define CODE_MUL_BITS 16
#define NOT_CODE UINT32_MAX

typedef struct {
    int table;
    uint64_t q;
    /* Closure mode. */
    b_lean_obj_arg mul, neg;
    uint16_t *direct;  /* q * q, value + 1 */
    uint64_t *keys;    /* 2^CODE_MUL_BITS, (a << 32 | b) + 1, 0 = empty */
    uint32_t *values;
    /* Table mode. */
    uint32_t E;        /* exp.size */
    size_t L;          /* log.size */
    uint32_t *lg;      /* L clamped logarithms */
    uint32_t *ex;      /* 2E + 1 entries */
    uint32_t neg_one;  /* clamped */
} code_mul_t;

static inline void code_mul_closure_init(code_mul_t *c, b_lean_obj_arg mul, b_lean_obj_arg neg, uint64_t q) {
    c->table = 0;
    c->q = q;
    c->mul = mul;
    c->neg = neg;
    c->direct = NULL;
    c->keys = NULL;
    c->values = NULL;
    c->lg = NULL;
    c->ex = NULL;
    if (q <= CODE_MUL_DIRECT) {
        c->direct = calloc((size_t)(q * q + 1), sizeof(uint16_t));
        if (!c->direct) lean_internal_panic_out_of_memory();
    } else {
        c->keys = calloc((size_t)1 << CODE_MUL_BITS, sizeof(uint64_t));
        c->values = malloc(((size_t)1 << CODE_MUL_BITS) * sizeof(uint32_t));
        if (!c->keys || !c->values) lean_internal_panic_out_of_memory();
    }
}

/* Closure mode without memoization, for providers that form few products. */
static inline void code_mul_plain_init(code_mul_t *c, b_lean_obj_arg mul, b_lean_obj_arg neg, uint64_t q) {
    c->table = 0;
    c->q = q;
    c->mul = mul;
    c->neg = neg;
    c->direct = NULL; c->keys = NULL; c->values = NULL;
    c->lg = NULL; c->ex = NULL;
}

/* Whether the tables fit (`Table.fits`); then initializes table mode. */
static inline int code_mul_table_init(code_mul_t *c, b_lean_obj_arg T, uint64_t q) {
    b_lean_obj_arg exp = lean_ctor_get(T, 1), log = lean_ctor_get(T, 2), neg_one = lean_ctor_get(T, 4);
    size_t E = lean_array_size(exp), L = lean_array_size(log);
    if (E >= UINT64_C(2147483648)) return 0;
    c->table = 1;
    c->q = q;
    c->mul = NULL; c->neg = NULL;
    c->direct = NULL; c->keys = NULL; c->values = NULL;
    c->E = (uint32_t)E;
    c->L = L;
    if (2 * E + 1 > SIZE_MAX / sizeof(uint32_t) || L > SIZE_MAX / sizeof(uint32_t))
        lean_internal_panic_out_of_memory();
    c->ex = malloc((2 * E + 1) * sizeof(uint32_t));
    c->lg = malloc((L ? L : 1) * sizeof(uint32_t));
    if (!c->ex || !c->lg) lean_internal_panic_out_of_memory();
    for (size_t i = 0; i < E; i++) {
        b_lean_obj_arg o = lean_array_get_core(exp, i);
        uint64_t v;
        if (lean_is_scalar(o)) v = lean_unbox(o);
        else if (sizeof(size_t) < 8) {
            /* A heap Nat on a 32-bit build may still be below q < 2^32. */
            lean_object *bound = lean_uint64_to_nat(q);
            v = lean_nat_lt(o, bound) ? lean_uint64_of_nat(o) : q;
            lean_dec(bound);
        } else v = q;
        c->ex[i] = v < q ? (uint32_t)v : NOT_CODE;
    }
    for (size_t i = E; i <= 2 * E; i++) c->ex[i] = 0;
    /* A Nat that is not a scalar exceeds E. */
    for (size_t a = 0; a < L; a++) {
        b_lean_obj_arg o = lean_array_get_core(log, a);
        c->lg[a] = lean_is_scalar(o) && lean_unbox(o) < E ? (uint32_t)lean_unbox(o) : (uint32_t)E;
    }
    c->neg_one = lean_is_scalar(neg_one) && lean_unbox(neg_one) < E ? (uint32_t)lean_unbox(neg_one) : (uint32_t)E;
    return 1;
}

static inline void code_mul_free(code_mul_t *c) {
    free(c->direct);
    free(c->keys);
    free(c->values);
    free(c->lg);
    free(c->ex);
}

/* Table mode: the index of a code below 2^64, and of a borrowed Nat. */
static inline uint32_t code_mul_index(const code_mul_t *c, uint64_t a) {
    if (a == 0) return c->E;
    return a < c->L ? c->lg[a] : 0;
}

static inline uint32_t code_mul_index_obj(const code_mul_t *c, b_lean_obj_arg o) {
    /* A Nat that is not a scalar is nonzero and exceeds log.size. */
    return lean_is_scalar(o) ? code_mul_index(c, lean_unbox(o)) : 0;
}

/* Closure mode: `mul a b` if it is below q, else -1. */
static inline int64_t code_mul_call(const code_mul_t *c, uint64_t a, uint64_t b) {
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

/* `mul a b` for codes a, b < q: the code, or -1 when it is not one. */
static inline int64_t code_mul(code_mul_t *c, uint64_t a, uint64_t b) {
    if (c->table) {
        uint32_t v = c->ex[code_mul_index(c, a) + code_mul_index(c, b)];
        return v == NOT_CODE ? -1 : (int64_t)v;
    }
    if (c->direct) {
        uint16_t *slot = &c->direct[a * c->q + b];
        if (*slot) return (int64_t)*slot - 1;
        int64_t v = code_mul_call(c, a, b);
        if (v >= 0) *slot = (uint16_t)(v + 1);
        return v;
    }
    if (!c->keys) return code_mul_call(c, a, b);
    uint64_t key = ((a << 32) | b) + 1;
    size_t h = (size_t)((key * UINT64_C(0x9e3779b97f4a7c15)) >> (64 - CODE_MUL_BITS));
    if (c->keys[h] == key) return c->values[h];
    int64_t v = code_mul_call(c, a, b);
    if (v >= 0) { c->keys[h] = key; c->values[h] = (uint32_t)v; }
    return v;
}

/* `mul a b` for codes a, b < q where `ia` is `code_mul_index c a` in table
   mode (ignored otherwise), for loops that multiply many codes by one. */
static inline int64_t code_mul_by(code_mul_t *c, uint32_t ia, uint64_t a, uint64_t b) {
    if (c->table) {
        uint32_t v = c->ex[ia + code_mul_index(c, b)];
        return v == NOT_CODE ? -1 : (int64_t)v;
    }
    return code_mul(c, a, b);
}

/* Read a code below q from an owned Nat, consuming it. */
static inline int code_mul_read(lean_object *r, uint64_t q, uint64_t *out) {
    int ok = 0;
    if (lean_is_scalar(r)) {
        uint64_t v = lean_unbox(r);
        if (v < q) { *out = v; ok = 1; }
    } else if (sizeof(size_t) < 8) {
        lean_object *bound = lean_uint64_to_nat(q);
        if (lean_nat_lt(r, bound)) { *out = lean_uint64_of_nat(r); ok = 1; }
        lean_dec(bound);
    }
    lean_dec(r);
    return ok;
}

/* `mul a b` for borrowed Nats: whether it is a code below q, stored in out. */
static inline int code_mul_objs(code_mul_t *c, b_lean_obj_arg a, b_lean_obj_arg b, uint64_t *out) {
    if (c->table) {
        uint32_t v = c->ex[code_mul_index_obj(c, a) + code_mul_index_obj(c, b)];
        if (v == NOT_CODE) return 0;
        *out = v;
        return 1;
    }
    lean_inc(c->mul); lean_inc(a); lean_inc(b);
    return code_mul_read(lean_apply_2(c->mul, (lean_object *)a, (lean_object *)b), c->q, out);
}

/* `neg a` for a code a: whether it is a code below q, stored in out. */
static inline int code_mul_neg(code_mul_t *c, uint64_t a, uint64_t *out) {
    if (c->table) {
        uint32_t v = c->ex[code_mul_index(c, a) + c->neg_one];
        if (v == NOT_CODE) return 0;
        *out = v;
        return 1;
    }
    lean_inc(c->neg);
    return code_mul_read(lean_apply_1(c->neg, lean_uint64_to_nat(a)), c->q, out);
}

#endif
