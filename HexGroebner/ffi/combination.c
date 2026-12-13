/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */

#include <lean/lean.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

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
   vector. Hashes are multilinear, sum_j w_j * e_j mod 2^64, so a product hash is
   the sum of its factors' hashes, and a slot is the hash's top bits
   (multiply-shift). The weights are drawn per call from a seed unknown when the
   certificate is written, so for any fixed input two distinct keys share a slot
   with probability O(1/capacity) and the expected probe count per update is
   constant, which is what the caller's linear work reservation assumes. The seed
   only affects time: equality is always decided by a full key comparison, so the
   answer is deterministic. Products are accumulated unreduced in uint64 and
   reduced modulo p only before an addition that could overflow, and finally.
   Each quotient entry parses its own copy of the addressed basis member, so the
   scratch is proportional to the row, never to the basis. All scratch is freed
   before return; allocation failure aborts through the Lean runtime. */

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

static int parse(b_lean_obj_arg list, uint64_t p, size_t n, const uint64_t *weights, poly_t *out) {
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
    size_t capacity; /* power of two */
    unsigned shift;  /* 64 - log2(capacity): a slot is the hash's top bits */
    size_t count;
    uint64_t *hashes;
    size_t *slots;    /* entry index + 1, or 0 when empty */
    uint32_t *keys;   /* entries * n */
    uint64_t *values; /* entries, congruent to the accumulated coefficient */
    size_t entries_capacity;
} table_t;

static void table_init(table_t *t, size_t n, uint64_t p, size_t expected) {
    t->n = n; t->p = p; t->count = 0;
    size_t capacity = 4;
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

/* Add `value` (< p^2) at `key`. Values are reduced modulo p only when the next
   addition could overflow: a reduced value plus a product is below p + p^2 < 2^64. */
static inline void table_add(table_t *t, const uint32_t *key, uint64_t hash, uint64_t value) {
    size_t n = t->n, mask = t->capacity - 1, s = (size_t)(hash >> t->shift);
    for (;;) {
        size_t slot = t->slots[s];
        if (!slot) break;
        size_t i = slot - 1;
        if (t->hashes[i] == hash && memcmp(t->keys + i * n, key, n * sizeof(uint32_t)) == 0) {
            uint64_t v = t->values[i];
            if (v > UINT64_MAX - value) v %= t->p;
            t->values[i] = v + value;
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

/* a * b, saturated at SIZE_MAX, so that a nonzero product count never wraps to 0. */
static inline size_t sat_mul(size_t a, size_t b) {
    return a != 0 && b > SIZE_MAX / a ? SIZE_MAX : a * b;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_combination(b_lean_obj_arg p_arg, b_lean_obj_arg n_arg,
        b_lean_obj_arg basis, b_lean_obj_arg quotients, b_lean_obj_arg target) {
    if (!lean_is_scalar(p_arg) || !lean_is_scalar(n_arg)) return lean_box(0);
    uint64_t p = lean_unbox(p_arg);
    size_t n = lean_unbox(n_arg);
    if (p < 2 || p >= UINT64_C(4294967296) || n > 4096) return lean_box(0);
    size_t basis_size = lean_array_size(basis);

    uint64_t *weights = xmalloc(n * sizeof(uint64_t));
    uint64_t seed = call_seed(weights);
    for (size_t j = 0; j < n; j++) weights[j] = splitmix64(seed + j * UINT64_C(0xd1b54a32d192ed03));

    poly_t goal;
    if (!parse(target, p, n, weights, &goal)) { free(weights); return lean_box(0); }

    /* Validate every entry and parse its addressed basis member. */
    size_t entries = 0, products = goal.len;
    int ok = 1;
    for (b_lean_obj_arg l = quotients; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) entries++;
    poly_t *qs = xcalloc(entries, sizeof(poly_t));
    poly_t *members = xcalloc(entries, sizeof(poly_t));
    size_t e = 0;
    for (b_lean_obj_arg l = quotients; !lean_is_scalar(l); l = lean_ctor_get(l, 1), e++) {
        b_lean_obj_arg entry = lean_ctor_get(l, 0);
        if (!parse(lean_ctor_get(entry, 1), p, n, weights, &qs[e])) { ok = 0; break; }
        b_lean_obj_arg k = lean_ctor_get(entry, 0);
        if (!lean_is_scalar(k) || lean_unbox(k) >= basis_size) { poly_free(&qs[e]); ok = 0; break; }
        if (!parse(lean_array_get_core(basis, lean_unbox(k)), p, n, weights, &members[e])) {
            poly_free(&qs[e]); ok = 0; break;
        }
        size_t product = sat_mul(qs[e].len, members[e].len);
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
            const poly_t *q = &qs[r], *g = &members[r];
            for (size_t a = 0; a < q->len; a++) {
                const uint32_t *qa = q->exps + a * n;
                uint64_t qc = q->coeffs[a], qh = q->hashes[a];
                for (size_t b = 0; b < g->len; b++) {
                    const uint32_t *gb = g->exps + b * n;
                    for (size_t j = 0; j < n; j++) key[j] = qa[j] + gb[j];
                    table_add(&t, key, qh + g->hashes[b], qc * g->coeffs[b]);
                }
            }
        }
        free(key);
        uint8_t zero = 1;
        for (size_t i = 0; i < t.count; i++) if (t.values[i] % p) { zero = 0; break; }
        table_free(&t);
        lean_object *some = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(some, 0, lean_box(zero));
        result = some;
    }

    for (size_t r = 0; r < valid; r++) { poly_free(&qs[r]); poly_free(&members[r]); }
    free(qs); free(members); free(weights);
    poly_free(&goal);
    return result;
}

/* Rows whose exponents fit pack every exponent vector into one word: n fields
   of w = 64 / n bits. Operand exponents are at most 2^(w-1) - 1, so a product's
   field sums stay below 2^w - 1 and a product key is the sum of its factors'
   keys; target exponents are at most 2^w - 2. No key is then all ones, which
   marks an empty slot. Returns 0 (owning nothing) when an exponent is larger. */
static int pack(const poly_t *f, size_t n, uint64_t limit, uint64_t **out) {
    unsigned w = n ? (unsigned)(64 / n) : 64;
    uint64_t *k = xmalloc(f->len * sizeof(uint64_t));
    for (size_t i = 0; i < f->len; i++) {
        uint64_t key = 0;
        for (size_t j = 0; j < n; j++) {
            uint32_t e = f->exps[i * n + j];
            if (e > limit) { free(k); return 0; }
            key = (w == 64 ? 0 : key << w) | e;
        }
        k[i] = key;
    }
    *out = k;
    return 1;
}

#define PACKED_EMPTY UINT64_MAX

/* Open-addressed table of packed keys and unreduced values, at most half full;
   the slot is the top bits of key * mult for a per-call random odd mult. */
typedef struct {
    uint64_t *keys, *values, mult, p;
    size_t capacity, count;
    unsigned shift;
} ptable_t;

static void ptable_alloc(ptable_t *t, size_t capacity) {
    t->capacity = capacity;
    t->shift = 64;
    for (size_t c = capacity; c > 1; c >>= 1) t->shift--;
    t->keys = xmalloc(capacity * sizeof(uint64_t));
    t->values = xmalloc(capacity * sizeof(uint64_t));
    memset(t->keys, 0xff, capacity * sizeof(uint64_t));
    t->count = 0;
}

static void ptable_grow(ptable_t *t) {
    if (t->capacity > (SIZE_MAX >> 5)) lean_internal_panic_out_of_memory();
    uint64_t *keys = t->keys, *values = t->values;
    size_t old = t->capacity;
    ptable_alloc(t, old * 2);
    for (size_t i = 0; i < old; i++) if (keys[i] != PACKED_EMPTY) {
        size_t s = (size_t)((keys[i] * t->mult) >> t->shift);
        while (t->keys[s] != PACKED_EMPTY) s = (s + 1) & (t->capacity - 1);
        t->keys[s] = keys[i]; t->values[s] = values[i]; t->count++;
    }
    free(keys); free(values);
}

static inline void ptable_add(ptable_t *t, uint64_t key, uint64_t value) {
    size_t mask = t->capacity - 1, s = (size_t)((key * t->mult) >> t->shift);
    for (;;) {
        uint64_t k = t->keys[s];
        if (k == key) {
            uint64_t v = t->values[s];
            if (v > UINT64_MAX - value) v %= t->p;
            t->values[s] = v + value;
            return;
        }
        if (k == PACKED_EMPTY) break;
        s = (s + 1) & mask;
    }
    t->keys[s] = key; t->values[s] = value;
    if (2 * ++t->count > t->capacity) ptable_grow(t);
}

/* Implements Certificate.combinationsAttemptPortable (CertificatePairBatch.lean).

   Arguments are borrowed: p n : Nat, basis : Array (List (List Nat × Nat)),
   rows : List (List (Nat × List (List Nat × Nat)) × List (List Nat × Nat)).
   The result is Option (List Bool): none unless every row lies in
   `combinationSupported`, otherwise the answer of `lean_hex_groebner_combination`
   for every row, in order. The rows of a pair check address the same basis, so
   each addressed member is parsed once per call instead of once per entry;
   each row has its own table, sized as in the single-row provider. A row whose
   exponents fit `pack` accumulates one-word keys in `ptable_t`; any other row
   uses the general table. A row outside the range makes the whole result none,
   even after earlier rows were decided; the caller then decides every row
   again through `combination`, repeating the native work of the rows before
   it. Every addressed member and index is checked before any accumulation. The parsed members are at most the
   basis itself; the other scratch is one row's, as for the single-row
   provider. */
LEAN_EXPORT lean_obj_res lean_hex_groebner_combinations(b_lean_obj_arg p_arg, b_lean_obj_arg n_arg,
        b_lean_obj_arg basis, b_lean_obj_arg rows) {
    /* An empty batch is vacuously supported, whatever p and n are. */
    if (lean_is_scalar(rows)) {
        lean_object *some = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(some, 0, lean_box(0));
        return some;
    }
    if (!lean_is_scalar(p_arg) || !lean_is_scalar(n_arg)) return lean_box(0);
    uint64_t p = lean_unbox(p_arg);
    size_t n = lean_unbox(n_arg);
    if (p < 2 || p >= UINT64_C(4294967296) || n > 4096) return lean_box(0);
    size_t basis_size = lean_array_size(basis), row_count = 0;
    for (b_lean_obj_arg l = rows; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) row_count++;

    uint64_t *weights = xmalloc(n * sizeof(uint64_t));
    uint64_t seed = call_seed(weights);
    for (size_t j = 0; j < n; j++) weights[j] = splitmix64(seed + j * UINT64_C(0xd1b54a32d192ed03));
    /* 0: not parsed, 1: parsed into members[k], 2: outside the range. */
    uint8_t *status = xcalloc(basis_size, 1);
    poly_t *members = xcalloc(basis_size, sizeof(poly_t));
    uint8_t *answers = xmalloc(row_count ? row_count : 1);
    uint32_t *key = xmalloc((n ? n : 1) * sizeof(uint32_t));
    /* Packed member keys: 0 not tried, 1 in mpacked[k], 2 too large. */
    unsigned w = n ? (unsigned)(64 / n) : 64;
    int packable = n <= 32;
    uint64_t operand = packable ? (UINT64_C(1) << (w - 1)) - 1 : 0;
    uint64_t target_limit = packable ? (w == 64 ? UINT64_MAX - 1 : (UINT64_C(1) << w) - 2) : 0;
    uint8_t *mstatus = xcalloc(basis_size, 1);
    uint64_t **mpacked = xcalloc(basis_size, sizeof(uint64_t *));
    uint64_t **qpacked = xmalloc(16 * sizeof(uint64_t *));
    uint64_t mult = splitmix64(seed ^ UINT64_C(0x632be59bd9b4e019)) | 1;
    size_t qcap = 16;
    poly_t *qs = xmalloc(qcap * sizeof(poly_t));
    size_t *ms = xmalloc(qcap * sizeof(size_t));
    int ok = 1;
    /* Parse every addressed member, once, before any accumulation, so that a
       member or index outside the range costs no product work. A target or
       quotient outside the range is found when its row is parsed; the native
       work already done is then smaller than the portable rerun it precedes. */
    for (b_lean_obj_arg l = rows; ok && !lean_is_scalar(l); l = lean_ctor_get(l, 1)) {
        b_lean_obj_arg row = lean_ctor_get(l, 0);
        for (b_lean_obj_arg e = lean_ctor_get(row, 0); !lean_is_scalar(e); e = lean_ctor_get(e, 1)) {
            b_lean_obj_arg entry = lean_ctor_get(e, 0);
            b_lean_obj_arg k = lean_ctor_get(entry, 0);
            if (!lean_is_scalar(k) || lean_unbox(k) >= basis_size) { ok = 0; break; }
            size_t m = lean_unbox(k);
            if (status[m] == 0)
                status[m] = parse(lean_array_get_core(basis, m), p, n, weights, &members[m]) ? 1 : 2;
            if (status[m] != 1) { ok = 0; break; }
        }
    }
    size_t r = 0;
    for (b_lean_obj_arg l = rows; ok && !lean_is_scalar(l); l = lean_ctor_get(l, 1), r++) {
        b_lean_obj_arg row = lean_ctor_get(l, 0);
        poly_t goal;
        if (!parse(lean_ctor_get(row, 1), p, n, weights, &goal)) { ok = 0; break; }
        /* Validate and parse the row's entries, sizing its table from its products. */
        size_t entries = 0, products = goal.len;
        for (b_lean_obj_arg e = lean_ctor_get(row, 0); !lean_is_scalar(e); e = lean_ctor_get(e, 1)) {
            b_lean_obj_arg entry = lean_ctor_get(e, 0);
            if (entries == qcap) {
                qcap *= 2;
                poly_t *q2 = realloc(qs, qcap * sizeof(poly_t));
                size_t *m2 = realloc(ms, qcap * sizeof(size_t));
                uint64_t **k2 = realloc(qpacked, qcap * sizeof(uint64_t *));
                if (!q2 || !m2 || !k2) lean_internal_panic_out_of_memory();
                qs = q2; ms = m2; qpacked = k2;
            }
            if (!parse(lean_ctor_get(entry, 1), p, n, weights, &qs[entries])) { ok = 0; break; }
            b_lean_obj_arg k = lean_ctor_get(entry, 0);
            if (!lean_is_scalar(k) || lean_unbox(k) >= basis_size) { poly_free(&qs[entries]); ok = 0; break; }
            size_t m = lean_unbox(k);
            if (status[m] == 0)
                status[m] = parse(lean_array_get_core(basis, m), p, n, weights, &members[m]) ? 1 : 2;
            if (status[m] != 1) { poly_free(&qs[entries]); ok = 0; break; }
            ms[entries] = m;
            size_t product = sat_mul(qs[entries].len, members[m].len);
            products = products > SIZE_MAX - product ? SIZE_MAX : products + product;
            entries++;
        }
        /* Packed keys for the whole row, or the general table. */
        int packed = ok && packable;
        uint64_t *gpacked = NULL;
        size_t qdone = 0;
        if (packed && !pack(&goal, n, target_limit, &gpacked)) packed = 0;
        for (; packed && qdone < entries; qdone++) {
            size_t m = ms[qdone];
            if (mstatus[m] == 0) mstatus[m] = pack(&members[m], n, operand, &mpacked[m]) ? 1 : 2;
            if (mstatus[m] != 1 || !pack(&qs[qdone], n, operand, &qpacked[qdone])) { packed = 0; break; }
        }
        if (ok && products == 0) {
            answers[r] = 1;
            packed = 0;
        } else if (packed) {
            ptable_t t;
            t.mult = mult; t.p = p;
            size_t expected = products < 65536 ? products : 65536, capacity = 4;
            while (capacity < 2 * expected) capacity <<= 1;
            ptable_alloc(&t, capacity);
            for (size_t i = 0; i < goal.len; i++) ptable_add(&t, gpacked[i], p - goal.coeffs[i]);
            for (size_t x = 0; x < entries; x++) {
                const poly_t *q = &qs[x], *g = &members[ms[x]];
                const uint64_t *qk = qpacked[x], *gk = mpacked[ms[x]];
                for (size_t a = 0; a < q->len; a++) {
                    uint64_t qa = qk[a], qc = q->coeffs[a];
                    for (size_t b = 0; b < g->len; b++) ptable_add(&t, qa + gk[b], qc * g->coeffs[b]);
                }
            }
            uint8_t zero = 1;
            for (size_t i = 0; i < t.capacity; i++)
                if (t.keys[i] != PACKED_EMPTY && t.values[i] % p) { zero = 0; break; }
            answers[r] = zero;
            free(t.keys); free(t.values);
        }
        free(gpacked);
        for (size_t x = 0; x < qdone; x++) free(qpacked[x]);
        if (ok && !packed && products != 0) {
            table_t t;
            table_init(&t, n, p, products < 65536 ? products : 65536);
            for (size_t i = 0; i < goal.len; i++)
                table_add(&t, goal.exps + i * n, goal.hashes[i], p - goal.coeffs[i]);
            for (size_t x = 0; x < entries; x++) {
                const poly_t *q = &qs[x], *g = &members[ms[x]];
                for (size_t a = 0; a < q->len; a++) {
                    const uint32_t *qa = q->exps + a * n;
                    uint64_t qc = q->coeffs[a], qh = q->hashes[a];
                    for (size_t b = 0; b < g->len; b++) {
                        const uint32_t *gb = g->exps + b * n;
                        for (size_t j = 0; j < n; j++) key[j] = qa[j] + gb[j];
                        table_add(&t, key, qh + g->hashes[b], qc * g->coeffs[b]);
                    }
                }
            }
            uint8_t zero = 1;
            for (size_t i = 0; i < t.count; i++) if (t.values[i] % p) { zero = 0; break; }
            answers[r] = zero;
            table_free(&t);
        }
        for (size_t x = 0; x < entries; x++) poly_free(&qs[x]);
        poly_free(&goal);
    }
    free(qs); free(ms); free(qpacked);
    for (size_t k = 0; k < basis_size; k++) if (mstatus[k] == 1) free(mpacked[k]);
    free(mstatus); free(mpacked);

    lean_obj_res result = lean_box(0);
    if (ok) {
        lean_object *list = lean_box(0);
        for (size_t i = row_count; i-- > 0;) {
            lean_object *cell = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(cell, 0, lean_box(answers[i]));
            lean_ctor_set(cell, 1, list);
            list = cell;
        }
        result = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(result, 0, list);
    }
    for (size_t k = 0; k < basis_size; k++) if (status[k] == 1) poly_free(&members[k]);
    free(status); free(members); free(answers); free(key); free(weights);
    return result;
}
