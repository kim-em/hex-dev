/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */

#include "monomial_hash.h"
#include <lean/lean.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

/* Implements Certificate.combinationAttemptPortable (CertificateCombination.lean).

   Arguments are borrowed Lean objects: p n : Nat, basis : Array (List (List Nat × Nat)),
   quotients : List (Nat × List (List Nat × Nat)), target : List (List Nat × Nat).
   The result is Option Bool: none outside `combinationSupported`, otherwise
   some (sum_k q_k * basis[k] == target in (Z/p)[x]).

   Validation reproduces `combinationSupported` exactly: 2 <= p < 2^32, n <= 4096,
   every inspected polynomial is canonical (length-n exponent lists, strictly
   descending lex order, coefficients in [1,p)) with exponents < 2^31, every index
   addresses the basis. Any non-scalar Nat lies outside those bounds. On that range
   all lists are canonical, so the portable list equality coincides with equality
   of the accumulated polynomial, which is what this provider decides.

   Accumulation uses one open-addressed table keyed by the exact uint32 exponent
   vector. Hashes are additive (sum of SplitMix64 coordinate weights), so a product
   hash is the sum of its factors' hashes; equality is always decided by a full key
   comparison. Coefficients are reduced below p after every update. All scratch is
   freed before return; allocation failure aborts through the Lean runtime. */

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

/* Parse a canonical residue list with exponents < 2^31. Returns 0 when the list
   lies outside the supported range; then `out` owns nothing. */
static int parse(b_lean_obj_arg list, uint64_t p, size_t n, poly_t *out) {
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
        b_lean_obj_arg c = lean_ctor_get(term, 1);
        if (!lean_is_scalar(c)) goto fail;
        size_t cv = lean_unbox(c);
        if (cv == 0 || (uint64_t)cv >= p) goto fail;
        out->coeffs[i] = (uint32_t)cv;
        uint32_t *e = out->exps + i * n;
        uint64_t h = 0;
        size_t j = 0;
        for (b_lean_obj_arg x = lean_ctor_get(term, 0); !lean_is_scalar(x); x = lean_ctor_get(x, 1), j++) {
            if (j >= n) goto fail;
            b_lean_obj_arg v = lean_ctor_get(x, 0);
            if (!lean_is_scalar(v)) goto fail;
            size_t value = lean_unbox(v);
            if (value >= UINT64_C(2147483648)) goto fail;
            e[j] = (uint32_t)value;
            h += (uint64_t)value * monomial_weight(j);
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
    size_t capacity; /* power of two */
    size_t count;
    uint64_t *hashes;
    size_t *slots;    /* entry index + 1, or 0 when empty */
    uint32_t *keys;   /* entries * n */
    uint64_t *values; /* entries, reduced below p */
    size_t entries_capacity;
} table_t;

static void table_init(table_t *t, size_t n, uint64_t p, size_t expected) {
    t->n = n; t->p = p; t->count = 0;
    size_t capacity = 64;
    while (capacity < 2 * expected && capacity < (SIZE_MAX >> 2)) capacity <<= 1;
    t->capacity = capacity;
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
        size_t s = (size_t)t->hashes[i] & (capacity - 1);
        while (slots[s]) s = (s + 1) & (capacity - 1);
        slots[s] = i + 1;
    }
    free(t->slots);
    t->slots = slots;
    t->capacity = capacity;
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

/* Add `value` (< p) at `key`. */
static inline void table_add(table_t *t, const uint32_t *key, uint64_t hash, uint64_t value) {
    size_t n = t->n, mask = t->capacity - 1, s = (size_t)hash & mask;
    for (;;) {
        size_t slot = t->slots[s];
        if (!slot) break;
        size_t i = slot - 1;
        if (t->hashes[i] == hash && memcmp(t->keys + i * n, key, n * sizeof(uint32_t)) == 0) {
            uint64_t v = t->values[i] + value;
            t->values[i] = v >= t->p ? v - t->p : v;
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

LEAN_EXPORT lean_obj_res lean_hex_groebner_combination(b_lean_obj_arg p_arg, b_lean_obj_arg n_arg,
        b_lean_obj_arg basis, b_lean_obj_arg quotients, b_lean_obj_arg target) {
    if (!lean_is_scalar(p_arg) || !lean_is_scalar(n_arg)) return lean_box(0);
    uint64_t p = lean_unbox(p_arg);
    size_t n = lean_unbox(n_arg);
    if (p < 2 || p >= UINT64_C(4294967296) || n > 4096) return lean_box(0);
    size_t basis_size = lean_array_size(basis);

    poly_t goal;
    if (!parse(target, p, n, &goal)) return lean_box(0);

    /* Validate every entry and lazily parse each referenced basis member once. */
    poly_t *members = xcalloc(basis_size, sizeof(poly_t));
    uint8_t *parsed = xcalloc(basis_size, 1);
    size_t entries = 0, products = goal.len;
    int ok = 1;
    for (b_lean_obj_arg l = quotients; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) entries++;
    poly_t *qs = xcalloc(entries, sizeof(poly_t));
    size_t *index = xcalloc(entries, sizeof(size_t));
    size_t e = 0;
    for (b_lean_obj_arg l = quotients; !lean_is_scalar(l); l = lean_ctor_get(l, 1), e++) {
        b_lean_obj_arg entry = lean_ctor_get(l, 0);
        if (!parse(lean_ctor_get(entry, 1), p, n, &qs[e])) { ok = 0; break; }
        b_lean_obj_arg k = lean_ctor_get(entry, 0);
        if (!lean_is_scalar(k) || lean_unbox(k) >= basis_size) { poly_free(&qs[e]); ok = 0; break; }
        size_t kv = lean_unbox(k);
        index[e] = kv;
        if (!parsed[kv]) {
            if (!parse(lean_array_get_core(basis, kv), p, n, &members[kv])) {
                poly_free(&qs[e]); ok = 0; break;
            }
            parsed[kv] = 1;
        }
        size_t product = qs[e].len * members[kv].len;
        products = products > SIZE_MAX - product ? SIZE_MAX : products + product;
    }
    size_t valid = e;

    lean_obj_res result = lean_box(0);
    if (ok) {
        table_t t;
        table_init(&t, n, p, products < 65536 ? products : 65536);
        for (size_t i = 0; i < goal.len; i++)
            table_add(&t, goal.exps + i * n, goal.hashes[i], p - goal.coeffs[i]);
        uint32_t *key = xmalloc(n * sizeof(uint32_t));
        for (size_t r = 0; r < entries; r++) {
            const poly_t *q = &qs[r], *g = &members[index[r]];
            for (size_t a = 0; a < q->len; a++) {
                const uint32_t *qa = q->exps + a * n;
                uint64_t qc = q->coeffs[a], qh = q->hashes[a];
                for (size_t b = 0; b < g->len; b++) {
                    const uint32_t *gb = g->exps + b * n;
                    for (size_t j = 0; j < n; j++) key[j] = qa[j] + gb[j];
                    table_add(&t, key, qh + g->hashes[b], (qc * g->coeffs[b]) % p);
                }
            }
        }
        free(key);
        uint8_t zero = 1;
        for (size_t i = 0; i < t.count; i++) if (t.values[i]) { zero = 0; break; }
        table_free(&t);
        lean_object *some = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(some, 0, lean_box(zero));
        result = some;
    }

    for (size_t r = 0; r < valid; r++) poly_free(&qs[r]);
    for (size_t k = 0; k < basis_size; k++) if (parsed[k]) poly_free(&members[k]);
    free(qs); free(index); free(members); free(parsed);
    poly_free(&goal);
    return result;
}
