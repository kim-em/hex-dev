/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */

/* Parsing, packing and the shared sparse accumulator used by the quotient-identity
   providers (combination.c) and the S-polynomial division provider (divide.c). */

#pragma once

#include <lean/lean.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
    size_t len;
    uint32_t *exps;   /* len * n */
    uint32_t *coeffs; /* len */
    uint64_t *hashes; /* len */
} poly_t;

static inline void *xmalloc(size_t size) {
    void *r = malloc(size ? size : 1);
    if (!r) lean_internal_panic_out_of_memory();
    return r;
}

static inline void *xcalloc(size_t count, size_t size) {
    void *r = calloc(count ? count : 1, size ? size : 1);
    if (!r) lean_internal_panic_out_of_memory();
    return r;
}

static inline void poly_free(poly_t *f) {
    free(f->exps); free(f->coeffs); free(f->hashes);
}

/* Parse a canonical residue list with exponents < 2^31. Returns 0 when the list
   lies outside the supported range; then `out` owns nothing. */
static inline uint64_t splitmix64(uint64_t z) {
    z += UINT64_C(0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}

/* Per-call seed from address-space layout and clocks. */
static inline uint64_t call_seed(const void *heap) {
    uint64_t local = 0;
    uint64_t z = (uint64_t)(uintptr_t)&local ^ ((uint64_t)(uintptr_t)heap << 1);
    z = splitmix64(z ^ (uint64_t)clock());
    return splitmix64(z ^ (uint64_t)time(NULL));
}

static inline int parse(b_lean_obj_arg list, uint64_t p, size_t n, const uint64_t *weights, poly_t *out) {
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

static inline void table_init(table_t *t, size_t n, uint64_t p, size_t expected) {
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

static inline void table_free(table_t *t) {
    free(t->slots); free(t->hashes); free(t->values); free(t->keys);
}

static inline void table_grow(table_t *t) {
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


/* Rows whose exponents fit pack every exponent vector into one word: n fields
   of w = 64 / n bits. Operand exponents are at most 2^(w-1) - 1, so a product's
   field sums stay below 2^w - 1 and a product key is the sum of its factors'
   keys; target exponents are at most 2^w - 2. No key is then all ones, which
   marks an empty slot. Returns 0 (owning nothing) when an exponent is larger. */
static inline int pack(const poly_t *f, size_t n, uint64_t limit, uint64_t **out) {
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

static inline void ptable_alloc(ptable_t *t, size_t capacity) {
    t->capacity = capacity;
    t->shift = 64;
    for (size_t c = capacity; c > 1; c >>= 1) t->shift--;
    t->keys = xmalloc(capacity * sizeof(uint64_t));
    t->values = xmalloc(capacity * sizeof(uint64_t));
    memset(t->keys, 0xff, capacity * sizeof(uint64_t));
    t->count = 0;
}

static inline void ptable_grow(ptable_t *t) {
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

/* Parse a canonical residue list straight into one-word keys, as `parse`
   followed by `pack` with the given limit. Returns 0 outside the supported
   range (as `parse`), 2 when the list is in the range but some exponent exceeds
   `limit` (the caller then parses it in full), and 1 with `keys` and `coeffs`
   filled and owned by the caller. */
static inline int parse_packed(b_lean_obj_arg list, uint64_t p, size_t n, uint64_t limit,
        uint64_t **keys, uint32_t **coeffs, size_t *length) {
    size_t len = 0;
    for (b_lean_obj_arg l = list; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) len++;
    unsigned w = n ? (unsigned)(64 / n) : 64;
    uint64_t *k = xmalloc(len * sizeof(uint64_t));
    uint32_t *c = xmalloc(len * sizeof(uint32_t));
    int status = 1;
    size_t i = 0;
    uint64_t previous = 0;
    for (b_lean_obj_arg l = list; !lean_is_scalar(l); l = lean_ctor_get(l, 1), i++) {
        b_lean_obj_arg term = lean_ctor_get(l, 0);
        b_lean_obj_arg cv = lean_ctor_get(term, 1);
        if (!lean_is_scalar(cv)) goto fail;
        size_t coefficient = lean_unbox(cv);
        if (coefficient == 0 || (uint64_t)coefficient >= p) goto fail;
        c[i] = (uint32_t)coefficient;
        uint64_t key = 0;
        size_t j = 0;
        for (b_lean_obj_arg x = lean_ctor_get(term, 0); !lean_is_scalar(x); x = lean_ctor_get(x, 1), j++) {
            if (j >= n) goto fail;
            b_lean_obj_arg v = lean_ctor_get(x, 0);
            if (!lean_is_scalar(v)) goto fail;
            size_t value = lean_unbox(v);
            if (value >= UINT64_C(2147483648)) goto fail;
            if (value > limit) status = 2;
            /* Fields of w bits; a value above `limit` makes the key meaningless,
               but then only validation continues. */
            key = (w == 64 ? 0 : key << w) | (value & (w == 64 ? UINT64_MAX : (UINT64_C(1) << w) - 1));
        }
        if (j != n) goto fail;
        /* With every field below 2^w, keys compare as the exponent vectors do
           lexicographically. Otherwise the order is checked again by `parse`. */
        if (status == 1 && i > 0 && previous <= key) goto fail;
        previous = key;
        k[i] = key;
    }
    if (status == 2) { free(k); free(c); return 2; }
    *keys = k; *coeffs = c; *length = len;
    return 1;
fail:
    free(k); free(c);
    return 0;
}

/* The shared accumulator of one batch. Every monomial formed by a row whose
   keys fit one word gets a column number in `cols` (keyed by the exact packed
   key, so distinct monomials always get distinct columns). Every shifted
   basis member `x^s · basis[k]` used by a quotient term is translated to its
   columns once, into `entries`, and reused by every later row with the same
   `(k, s)`, as the shared reduction matrix of the producer reuses its rows.
   A row then adds `q_s · c_t` at the stored column of each product term in a
   dense array of `uint64` values, stamped with the row number so that only the
   columns the row touched are inspected and no array is cleared. Equality of
   columns is equality of packed keys, so the row's answer is that of the
   per-row packed table. */
typedef struct {
    /* Column index: open addressing on packed keys, at most half full. */
    uint64_t *ckeys; uint32_t *cids; size_t ccap, ccount; unsigned cshift;
    /* Shifted members: key (member, shift) -> offset of its columns in `entries`. */
    uint64_t *skeys; uint32_t *smember; size_t *soffset; size_t scap, scount; unsigned sshift;
    uint32_t *entries; size_t elen, ecap;
    /* Dense accumulator over columns. */
    uint64_t *acc; uint32_t *stamp; size_t acap;
    uint32_t *touched; size_t tlen, tcap;
    uint32_t generation;
    uint64_t mult, p;
    /* When `mono` is nonnull, the packed monomial of every column. */
    uint64_t *mono;
} shared_t;

/* Shifted members are cached while their columns take at most this many
   entries in total; later ones are translated for each use. */
#define SHARED_ENTRIES_CAP (UINT64_C(1) << 28)

static inline void shared_init(shared_t *t, uint64_t p, uint64_t mult) {
    memset(t, 0, sizeof *t);
    t->p = p; t->mult = mult;
    t->ccap = 1024; t->cshift = 54;
    t->ckeys = xmalloc(t->ccap * sizeof(uint64_t));
    memset(t->ckeys, 0xff, t->ccap * sizeof(uint64_t));
    t->cids = xmalloc(t->ccap * sizeof(uint32_t));
    t->scap = 1024; t->sshift = 54;
    t->skeys = xmalloc(t->scap * sizeof(uint64_t));
    memset(t->skeys, 0xff, t->scap * sizeof(uint64_t));
    t->smember = xmalloc(t->scap * sizeof(uint32_t));
    t->soffset = xmalloc(t->scap * sizeof(size_t));
    t->ecap = 1024; t->entries = xmalloc(t->ecap * sizeof(uint32_t));
    t->acap = 1024;
    t->acc = xmalloc(t->acap * sizeof(uint64_t));
    t->stamp = xcalloc(t->acap, sizeof(uint32_t));
    t->tcap = 1024; t->touched = xmalloc(t->tcap * sizeof(uint32_t));
}

static inline void shared_free(shared_t *t) {
    free(t->ckeys); free(t->cids); free(t->skeys); free(t->smember); free(t->soffset);
    free(t->entries); free(t->acc); free(t->stamp); free(t->touched); free(t->mono);
}

static inline void shared_grow_columns(shared_t *t) {
    if (t->ccap > (SIZE_MAX >> 5)) lean_internal_panic_out_of_memory();
    uint64_t *keys = t->ckeys; uint32_t *ids = t->cids;
    size_t old = t->ccap;
    t->ccap = old * 2; t->cshift--;
    t->ckeys = xmalloc(t->ccap * sizeof(uint64_t));
    memset(t->ckeys, 0xff, t->ccap * sizeof(uint64_t));
    t->cids = xmalloc(t->ccap * sizeof(uint32_t));
    for (size_t i = 0; i < old; i++) if (keys[i] != PACKED_EMPTY) {
        size_t s = (size_t)((keys[i] * t->mult) >> t->cshift);
        while (t->ckeys[s] != PACKED_EMPTY) s = (s + 1) & (t->ccap - 1);
        t->ckeys[s] = keys[i]; t->cids[s] = ids[i];
    }
    free(keys); free(ids);
}

/* The column of a packed monomial, numbering it if new. Returns 0 when the
   index is full (2^32 - 1 columns); the caller then uses the per-row table. */
static inline int shared_column(shared_t *t, uint64_t key, uint32_t *out) {
    size_t mask = t->ccap - 1, s = (size_t)((key * t->mult) >> t->cshift);
    for (;;) {
        uint64_t k = t->ckeys[s];
        if (k == key) { *out = t->cids[s]; return 1; }
        if (k == PACKED_EMPTY) break;
        s = (s + 1) & mask;
    }
    if (t->ccount >= UINT32_MAX) return 0;
    uint32_t id = (uint32_t)t->ccount++;
    t->ckeys[s] = key; t->cids[s] = id;
    if (id >= t->acap) {
        size_t cap = t->acap * 2;
        uint64_t *acc = realloc(t->acc, cap * sizeof(uint64_t));
        uint32_t *stamp = realloc(t->stamp, cap * sizeof(uint32_t));
        if (!acc || !stamp) lean_internal_panic_out_of_memory();
        memset(stamp + t->acap, 0, (cap - t->acap) * sizeof(uint32_t));
        t->acc = acc; t->stamp = stamp;
        if (t->mono) {
            uint64_t *mono = realloc(t->mono, cap * sizeof(uint64_t));
            if (!mono) lean_internal_panic_out_of_memory();
            t->mono = mono;
        }
        t->acap = cap;
    }
    if (t->mono) t->mono[id] = key;
    if (2 * t->ccount > t->ccap) shared_grow_columns(t);
    *out = id;
    return 1;
}

static inline void shared_grow_shifts(shared_t *t) {
    if (t->scap > (SIZE_MAX >> 5)) lean_internal_panic_out_of_memory();
    uint64_t *keys = t->skeys; uint32_t *members = t->smember; size_t *offsets = t->soffset;
    size_t old = t->scap;
    t->scap = old * 2; t->sshift--;
    t->skeys = xmalloc(t->scap * sizeof(uint64_t));
    memset(t->skeys, 0xff, t->scap * sizeof(uint64_t));
    t->smember = xmalloc(t->scap * sizeof(uint32_t));
    t->soffset = xmalloc(t->scap * sizeof(size_t));
    for (size_t i = 0; i < old; i++) if (keys[i] != PACKED_EMPTY) {
        size_t s = (size_t)(((keys[i] + members[i] * UINT64_C(0x9e3779b97f4a7c15)) * t->mult) >> t->sshift);
        while (t->skeys[s] != PACKED_EMPTY) s = (s + 1) & (t->scap - 1);
        t->skeys[s] = keys[i]; t->smember[s] = members[i]; t->soffset[s] = offsets[i];
    }
    free(keys); free(members); free(offsets);
}

static inline void shared_add(shared_t *t, uint32_t col, uint64_t value) {
    if (t->stamp[col] != t->generation) {
        t->stamp[col] = t->generation;
        t->acc[col] = value;
        if (t->tlen == t->tcap) {
            t->tcap *= 2;
            uint32_t *touched = realloc(t->touched, t->tcap * sizeof(uint32_t));
            if (!touched) lean_internal_panic_out_of_memory();
            t->touched = touched;
        }
        t->touched[t->tlen++] = col;
    } else {
        uint64_t v = t->acc[col];
        if (v > UINT64_MAX - value) v %= t->p;
        t->acc[col] = v + value;
    }
}

/* Columns of `x^shift · g` (packed keys `gk`, `len` terms): cached in `entries`
   when stored before or when room remains, otherwise written to `scratch`.
   Returns NULL when the column index is full. */
static inline const uint32_t *shared_shifted(shared_t *t, uint32_t member, uint64_t shift,
        const uint64_t *gk, size_t len, uint32_t *scratch) {
    size_t mask = t->scap - 1;
    size_t s = (size_t)(((shift + member * UINT64_C(0x9e3779b97f4a7c15)) * t->mult) >> t->sshift);
    for (;;) {
        uint64_t k = t->skeys[s];
        if (k == shift && t->smember[s] == member) return t->entries + t->soffset[s];
        if (k == PACKED_EMPTY) break;
        s = (s + 1) & mask;
    }
    int cache = t->elen + len <= SHARED_ENTRIES_CAP;
    uint32_t *out = scratch;
    if (cache) {
        if (t->elen + len > t->ecap) {
            size_t cap = t->ecap;
            while (cap < t->elen + len) cap *= 2;
            uint32_t *entries = realloc(t->entries, cap * sizeof(uint32_t));
            if (!entries) lean_internal_panic_out_of_memory();
            t->entries = entries; t->ecap = cap;
        }
        out = t->entries + t->elen;
    }
    for (size_t b = 0; b < len; b++)
        if (!shared_column(t, shift + gk[b], &out[b])) return NULL;
    if (cache) {
        t->skeys[s] = shift; t->smember[s] = member; t->soffset[s] = t->elen;
        t->elen += len;
        if (2 * ++t->scount > t->scap) shared_grow_shifts(t);
        return t->entries + (t->elen - len);
    }
    return out;
}

/* Start a row: a fresh stamp, so every column reads as untouched. */
static inline void shared_begin(shared_t *t) {
    t->tlen = 0;
    if (++t->generation == 0) {
        memset(t->stamp, 0, t->acap * sizeof(uint32_t));
        t->generation = 1;
    }
}

/* Whether every column the row touched is zero modulo p. */
static inline int shared_zero(const shared_t *t) {
    for (size_t i = 0; i < t->tlen; i++) if (t->acc[t->touched[i]] % t->p) return 0;
    return 1;
}

/* Decide one row through the shared accumulator. Returns -1 when the row lies
   outside `combinationSupported` (the whole batch is then none), 0 or 1 for its
   answer, 2 when some key does not fit one word, and 3 when the column index is
   full; on 2 and 3 the caller decides the row with the per-row tables, which
   validate it again from the start. Validation is that of the per-row path:
   the target, then every entry's quotient, index and addressed member. */
static inline int shared_row(shared_t *t, b_lean_obj_arg row, size_t n, uint64_t operand,
        uint64_t target_limit, b_lean_obj_arg basis, size_t basis_size, uint8_t *status,
        poly_t *members, uint8_t *mstatus, uint64_t **mpacked, const uint64_t *weights,
        uint32_t **scratch, size_t *scratch_cap) {
    uint64_t p = t->p;
    uint64_t *keys; uint32_t *coeffs; size_t len;
    int st = parse_packed(lean_ctor_get(row, 1), p, n, target_limit, &keys, &coeffs, &len);
    if (st != 1) return st == 0 ? -1 : 2;
    shared_begin(t);
    int result = 1;
    for (size_t i = 0; i < len; i++) {
        uint32_t col;
        if (!shared_column(t, keys[i], &col)) { result = 3; break; }
        shared_add(t, col, p - coeffs[i]);
    }
    free(keys); free(coeffs);
    if (result == 3) return 3;
    for (b_lean_obj_arg e = lean_ctor_get(row, 0); !lean_is_scalar(e); e = lean_ctor_get(e, 1)) {
        b_lean_obj_arg entry = lean_ctor_get(e, 0);
        st = parse_packed(lean_ctor_get(entry, 1), p, n, operand, &keys, &coeffs, &len);
        if (st != 1) return st == 0 ? -1 : 2;
        b_lean_obj_arg k = lean_ctor_get(entry, 0);
        int fail = 0;
        size_t m = 0;
        if (!lean_is_scalar(k) || lean_unbox(k) >= basis_size) fail = -1;
        else {
            m = lean_unbox(k);
            if (status[m] == 0)
                status[m] = parse(lean_array_get_core(basis, m), p, n, weights, &members[m]) ? 1 : 2;
            if (status[m] != 1) fail = -1;
            else {
                if (mstatus[m] == 0) mstatus[m] = pack(&members[m], n, operand, &mpacked[m]) ? 1 : 2;
                if (mstatus[m] != 1) fail = 2;
            }
        }
        if (fail) { free(keys); free(coeffs); return fail; }
        const poly_t *g = &members[m];
        const uint64_t *gk = mpacked[m];
        if (g->len > *scratch_cap) {
            free(*scratch);
            *scratch_cap = g->len;
            *scratch = xmalloc(g->len * sizeof(uint32_t));
        }
        for (size_t a = 0; a < len; a++) {
            const uint32_t *cols = shared_shifted(t, (uint32_t)m, keys[a], gk, g->len, *scratch);
            if (!cols) { free(keys); free(coeffs); return 3; }
            uint64_t qc = coeffs[a];
            const uint32_t *gc = g->coeffs;
            for (size_t b = 0; b < g->len; b++) shared_add(t, cols[b], qc * gc[b]);
        }
        free(keys); free(coeffs);
    }
    return shared_zero(t);
}
