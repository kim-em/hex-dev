/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */

#include <lean/lean.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "code_mul.h"

/* Implements Certificate.combinationDigitsAttemptPortable
   (CertificateCombination.lean): the quotient identity of
   `combination.c` for `Coefficients.digits p k mul neg`, whose codes are the
   q = p^k base-p digit vectors added digitwise modulo p; and
   combinationLogsAttemptPortable, the same for `Coefficients.logs p k T` with
   the product `T.mul`, on tables that fit (`Table.fits`, otherwise none).

   Arguments are borrowed Lean objects: p k : Nat, mul : Nat -> Nat -> Nat and
   neg (unused), or T : Coefficients.Table, then n : Nat, basis, quotients and
   target as in `combination.c`.
   The result is Option Bool: none outside `combinationDigitsSupported`,
   otherwise some (sum_k q_k * basis[k] == target).

   Validation reproduces `combinationDigitsSupported` exactly: 2 <= p < 2^32,
   p^k < 2^32, n <= 4096, every inspected polynomial canonical with codes in
   [1,q) and exponents < 2^31, every index addressing the basis, and every
   product `mul a b` of a quotient code and a code of its basis member below
   q. Products are those of `code_mul.h`, memoized closure calls or exact
   table lookups, so this file implements no other multiplication. Bounds on Nats are checked exactly (`read_nat`).

   On that range every code lies in [0,q), where digitwise addition is the
   abelian group (Z/p)^k, so the canonical portable sum of the products (which
   drops zero results) equals the target list exactly when, for every
   exponent vector, the group sum of its products minus the target code is
   zero. That is what this provider decides, accumulating in one hash table as
   `combination.c` does (same hashing, probing and growth). Scratch storage is
   freed before return; allocation failure aborts through the Lean runtime. */

/* Whether the Nat `o` is below `bound` (at most 2^63), storing its value in
   `out` when it is. On 64-bit runtimes every Nat below 2^63 is a scalar; on
   narrower ones a smaller Nat may be a bignum, which is compared exactly. */
static int read_nat(b_lean_obj_arg o, uint64_t bound, uint64_t *out) {
    if (lean_is_scalar(o)) {
        uint64_t v = lean_unbox(o);
        if (v >= bound) return 0;
        *out = v;
        return 1;
    }
    if (sizeof(size_t) >= 8) return 0;
    lean_object *b = lean_uint64_to_nat(bound);
    int lt = lean_nat_lt(o, b);
    lean_dec(b);
    if (lt) *out = lean_uint64_of_nat(o);
    return lt;
}

static inline uint64_t digit_add(uint64_t p, size_t k, uint64_t a, uint64_t b) {
    if (p == 2) return a ^ b;
    uint64_t result = 0, scale = 1;
    for (size_t i = 0; i < k; i++) {
        uint64_t s = a % p + b % p;
        result += (s >= p ? s - p : s) * scale;
        scale *= p;
        a /= p;
        b /= p;
    }
    return result;
}

static inline uint64_t digit_neg(uint64_t p, size_t k, uint64_t a) {
    if (p == 2) return a;
    uint64_t result = 0, scale = 1;
    for (size_t i = 0; i < k; i++) {
        uint64_t d = a % p;
        result += (d ? p - d : 0) * scale;
        scale *= p;
        a /= p;
    }
    return result;
}

typedef struct {
    size_t len;
    uint32_t *exps;   /* len * n */
    uint32_t *coeffs; /* len */
    uint64_t *hashes; /* len */
} poly_t;

static void *xmalloc(size_t size) {
    void *r = malloc(size ? size : 1);
    if (!r) lean_internal_panic_out_of_memory();
    return r;
}

static void *xcalloc(size_t count, size_t size) {
    void *r = calloc(count ? count : 1, size ? size : 1);
    if (!r) lean_internal_panic_out_of_memory();
    return r;
}

static void poly_free(poly_t *f) {
    free(f->exps); free(f->coeffs); free(f->hashes);
}

static uint64_t splitmix64(uint64_t z) {
    z += UINT64_C(0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}

/* Per-call seed from address-space layout and clocks. */
static uint64_t call_seed(const void *heap) {
    uint64_t local = 0;
    uint64_t z = (uint64_t)(uintptr_t)&local ^ ((uint64_t)(uintptr_t)heap << 1);
    z = splitmix64(z ^ (uint64_t)clock());
    return splitmix64(z ^ (uint64_t)time(NULL));
}

/* Parse a canonical code list (codes in [1,q)) with exponents < 2^31. Returns 0
   when the list lies outside the supported range; then `out` owns nothing. */
static int parse(b_lean_obj_arg list, uint64_t q, size_t n, const uint64_t *weights, poly_t *out) {
    size_t len = 0;
    for (b_lean_obj_arg l = list; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) len++;
    out->len = len;
    if (len != 0 && n > SIZE_MAX / sizeof(uint32_t) / len) lean_internal_panic_out_of_memory();
    out->exps = xmalloc(len * n * sizeof(uint32_t));
    out->coeffs = xmalloc(len * sizeof(uint32_t));
    out->hashes = xmalloc(len * sizeof(uint64_t));
    size_t i = 0;
    for (b_lean_obj_arg l = list; !lean_is_scalar(l); l = lean_ctor_get(l, 1), i++) {
        b_lean_obj_arg term = lean_ctor_get(l, 0);
        uint64_t cv;
        if (!read_nat(lean_ctor_get(term, 1), q, &cv) || cv == 0) goto fail;
        out->coeffs[i] = (uint32_t)cv;
        uint32_t *e = out->exps + i * n;
        uint64_t h = 0;
        size_t j = 0;
        for (b_lean_obj_arg x = lean_ctor_get(term, 0); !lean_is_scalar(x); x = lean_ctor_get(x, 1), j++) {
            if (j >= n) goto fail;
            uint64_t value;
            if (!read_nat(lean_ctor_get(x, 0), UINT64_C(2147483648), &value)) goto fail;
            e[j] = (uint32_t)value;
            h += (uint64_t)value * weights[j];
        }
        if (j != n) goto fail;
        out->hashes[i] = h;
        if (i > 0) {
            /* Strictly descending lexicographic order. */
            const uint32_t *prev = e - n;
            size_t k = 0;
            while (k < n && prev[k] == e[k]) k++;
            if (k == n || prev[k] < e[k]) goto fail;
        }
    }
    return 1;
fail:
    poly_free(out);
    return 0;
}

typedef struct {
    size_t n;
    uint64_t p;
    size_t k;
    size_t capacity; /* power of two */
    unsigned shift;  /* 64 - log2(capacity): a slot is the hash's top bits */
    size_t count;
    uint64_t *hashes;
    size_t *slots;    /* entry index + 1, or 0 when empty */
    uint32_t *keys;   /* entries * n */
    uint64_t *values; /* entries, codes below p^k */
    size_t entries_capacity;
} table_t;

static void table_init(table_t *t, size_t n, uint64_t p, size_t k, size_t expected) {
    t->n = n; t->p = p; t->k = k; t->count = 0;
    size_t capacity = 64;
    while (capacity < 2 * expected && capacity < (SIZE_MAX >> 2)) capacity <<= 1;
    t->capacity = capacity;
    t->shift = 64;
    for (size_t c = capacity; c > 1; c >>= 1) t->shift--;
    t->slots = xcalloc(capacity, sizeof(size_t));
    t->entries_capacity = capacity / 2;
    t->hashes = xmalloc(t->entries_capacity * sizeof(uint64_t));
    t->values = xmalloc(t->entries_capacity * sizeof(uint64_t));
    if (n != 0 && t->entries_capacity > SIZE_MAX / sizeof(uint32_t) / n) lean_internal_panic_out_of_memory();
    t->keys = xmalloc(t->entries_capacity * n * sizeof(uint32_t));
}

static void table_free(table_t *t) {
    free(t->slots); free(t->hashes); free(t->values); free(t->keys);
}

static void table_grow(table_t *t) {
    if (t->capacity > (SIZE_MAX >> 3)) lean_internal_panic_out_of_memory();
    size_t capacity = t->capacity * 2;
    size_t *slots = xcalloc(capacity, sizeof(size_t));
    for (size_t i = 0; i < t->count; i++) {
        size_t s = (size_t)(t->hashes[i] >> (t->shift - 1));
        while (slots[s]) s = (s + 1) & (capacity - 1);
        slots[s] = i + 1;
    }
    free(t->slots);
    t->slots = slots;
    t->capacity = capacity;
    t->shift--;
    size_t entries = capacity / 2;
    if (t->n != 0 && entries > SIZE_MAX / sizeof(uint32_t) / t->n) lean_internal_panic_out_of_memory();
    uint64_t *hashes = realloc(t->hashes, entries * sizeof(uint64_t));
    if (!hashes) lean_internal_panic_out_of_memory();
    t->hashes = hashes;
    uint64_t *values = realloc(t->values, entries * sizeof(uint64_t));
    if (!values) lean_internal_panic_out_of_memory();
    t->values = values;
    uint32_t *keys = realloc(t->keys, entries * t->n * sizeof(uint32_t) + sizeof(uint32_t));
    if (!keys) lean_internal_panic_out_of_memory();
    t->keys = keys;
    t->entries_capacity = entries;
}

/* Add the code `value` (< p^k) at `key`, digitwise. */
static inline void table_add(table_t *t, const uint32_t *key, uint64_t hash, uint64_t value) {
    size_t n = t->n, mask = t->capacity - 1, s = (size_t)(hash >> t->shift);
    for (;;) {
        size_t slot = t->slots[s];
        if (!slot) break;
        size_t i = slot - 1;
        if (t->hashes[i] == hash && memcmp(t->keys + i * n, key, n * sizeof(uint32_t)) == 0) {
            t->values[i] = digit_add(t->p, t->k, t->values[i], value);
            return;
        }
        s = (s + 1) & mask;
    }
    size_t i = t->count++;
    t->slots[s] = i + 1;
    t->hashes[i] = hash;
    t->values[i] = value;
    if (n) memcpy(t->keys + i * n, key, n * sizeof(uint32_t));
    if (2 * t->count > t->capacity - 1 || t->count == t->entries_capacity) table_grow(t);
}

/* The provider for the closure `mul` (`table` NULL) or for the tables `table`. */
static lean_obj_res combination_check(b_lean_obj_arg p_arg, b_lean_obj_arg k_arg,
        b_lean_obj_arg mul, b_lean_obj_arg table, b_lean_obj_arg n_arg,
        b_lean_obj_arg basis, b_lean_obj_arg quotients, b_lean_obj_arg target) {
    if (table && lean_array_size(lean_ctor_get(table, 1)) >= UINT64_C(2147483648)) return lean_box(0);
    uint64_t p;
    if (!read_nat(p_arg, UINT64_C(4294967296), &p) || p < 2) return lean_box(0);
    if (!lean_is_scalar(k_arg) || !lean_is_scalar(n_arg)) return lean_box(0);
    size_t k = lean_unbox(k_arg);
    size_t n = lean_unbox(n_arg);
    if (k >= 32 || n > 4096) return lean_box(0);
    uint64_t q = 1;
    for (size_t i = 0; i < k; i++) {
        q *= p;
        if (q >= UINT64_C(4294967296)) return lean_box(0);
    }
    size_t basis_size = lean_array_size(basis);

    uint64_t *weights = xmalloc(n * sizeof(uint64_t));
    uint64_t seed = call_seed(weights);
    for (size_t j = 0; j < n; j++) weights[j] = splitmix64(seed + j * UINT64_C(0xd1b54a32d192ed03));

    poly_t goal;
    if (!parse(target, q, n, weights, &goal)) { free(weights); return lean_box(0); }

    size_t entries = 0, products = goal.len;
    int ok = 1;
    for (b_lean_obj_arg l = quotients; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) entries++;
    poly_t *qs = xcalloc(entries, sizeof(poly_t));
    poly_t *members = xcalloc(entries, sizeof(poly_t));
    size_t e = 0;
    for (b_lean_obj_arg l = quotients; !lean_is_scalar(l); l = lean_ctor_get(l, 1), e++) {
        b_lean_obj_arg entry = lean_ctor_get(l, 0);
        if (!parse(lean_ctor_get(entry, 1), q, n, weights, &qs[e])) { ok = 0; break; }
        b_lean_obj_arg idx = lean_ctor_get(entry, 0);
        if (!lean_is_scalar(idx) || lean_unbox(idx) >= basis_size) { poly_free(&qs[e]); ok = 0; break; }
        if (!parse(lean_array_get_core(basis, lean_unbox(idx)), q, n, weights, &members[e])) {
            poly_free(&qs[e]); ok = 0; break;
        }
        size_t product = qs[e].len * members[e].len;
        products = products > SIZE_MAX - product ? SIZE_MAX : products + product;
    }
    size_t valid = e;

    lean_obj_res result = lean_box(0);
    if (ok) {
        table_t t;
        table_init(&t, n, p, k, products < 65536 ? products : 65536);
        for (size_t i = 0; i < goal.len; i++)
            table_add(&t, goal.exps + i * n, goal.hashes[i], digit_neg(p, k, goal.coeffs[i]));
        uint32_t *key = xmalloc(n * sizeof(uint32_t));
        code_mul_t cache = {0};
        if (table) code_mul_table_init(&cache, table, q);
        else code_mul_plain_init(&cache, mul, NULL, q);
        for (size_t r = 0; r < entries && ok; r++) {
            const poly_t *f = &qs[r], *g = &members[r];
            for (size_t a = 0; a < f->len && ok; a++) {
                const uint32_t *fa = f->exps + a * n;
                uint64_t fc = f->coeffs[a], fh = f->hashes[a];
                for (size_t b = 0; b < g->len; b++) {
                    int64_t m = code_mul(&cache, fc, g->coeffs[b]);
                    if (m < 0) { ok = 0; break; }
                    if (m == 0) continue;
                    uint64_t cv = (uint64_t)m;
                    const uint32_t *gb = g->exps + b * n;
                    for (size_t j = 0; j < n; j++) key[j] = fa[j] + gb[j];
                    table_add(&t, key, fh + g->hashes[b], cv);
                }
            }
        }
        free(key);
        code_mul_free(&cache);
        if (ok) {
            uint8_t zero = 1;
            for (size_t i = 0; i < t.count; i++) if (t.values[i]) { zero = 0; break; }
            lean_object *some = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(some, 0, lean_box(zero));
            result = some;
        }
        table_free(&t);
    }

    for (size_t r = 0; r < valid; r++) { poly_free(&qs[r]); poly_free(&members[r]); }
    free(qs); free(members); free(weights);
    poly_free(&goal);
    return result;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_combination_digits(b_lean_obj_arg p_arg,
        b_lean_obj_arg k_arg, b_lean_obj_arg mul, b_lean_obj_arg neg, b_lean_obj_arg n_arg,
        b_lean_obj_arg basis, b_lean_obj_arg quotients, b_lean_obj_arg target) {
    (void)neg;
    return combination_check(p_arg, k_arg, mul, NULL, n_arg, basis, quotients, target);
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_combination_logs(b_lean_obj_arg p_arg,
        b_lean_obj_arg k_arg, b_lean_obj_arg table, b_lean_obj_arg n_arg,
        b_lean_obj_arg basis, b_lean_obj_arg quotients, b_lean_obj_arg target) {
    return combination_check(p_arg, k_arg, NULL, table, n_arg, basis, quotients, target);
}
