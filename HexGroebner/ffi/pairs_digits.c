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

/* Implements Certificate.pairsDigitsAttemptPortable (PairsDigits.lean):
   `checkPairs (Coefficients.digits p k mul neg) n order basis pairs` on the
   range `pairsDigitsFits && pairsDigitsClosed`, none outside it; and
   Certificate.pairsLogsAttemptPortable, the same for
   `Coefficients.logs p k T` with `T.mul` and `T.neg`, on tables that fit
   (`Table.fits`).

   Arguments are borrowed Lean objects: p k : Nat, mul : Nat -> Nat -> Nat
   and neg : Nat -> Nat, or T : Coefficients.Table, then n : Nat,
   order : TermOrder, basis : Array Polynomial, pairs : List Pair. Layouts: TermOrder.lex/grlex/grevlex are the scalars
   0/1/2 and `block` an object; Pair.reduce l r qs has tag 0, Pair.chain
   l r m tag 1 and Pair.divide l r s tag 2, each with three object fields; a quotient entry is a pair
   (index, polynomial); a polynomial is a List of (List Nat × Nat).

   1. Range (`pairsDigitsFits`): 2 <= p < 2^32, q = p^k < 2^32, n <= 4096, a
      non-block order, fewer than 4096 basis members, fewer than 2^24
      exponents in all basis and quotient terms (`pairsTerms * n`), which
      bounds every buffer below, every exponent of the basis and of every
      quotient below 2^31, and no division entry. Bounds on Nats are exact (`read_nat`).
   2. Closure (`pairsDigitsClosed`): for every basis code c, x = mul 1 c < q
      and, when x != 0, neg x < q; for every quotient entry addressing a
      basis member, mul s t < q for every code s of the quotient and t of
      the member. Products and negations are those of `code_mul.h`: the
      closures applied to the original Lean codes, memoized when they are
      codes, or the exact table lookups of `T.mul` and `T.neg`, so this file
      implements no other field arithmetic beyond digitwise addition.
   3. `checkPairs` itself, all of whose operations are pure: canonical basis
      (length-n exponent lists, codes in [1,q), strictly descending lex),
      leading terms in `order` (the first maximum, unique on canonical lists),
      monic heads, then each entry in order against the table of justified
      pairs, then every pair justified (`known`). A `reduce` entry needs
      valid indices, at most as many quotients as basis members, canonical
      quotients whose leading monomial times the addressed head is below the
      pair LCM, valid quotient indices, and the identity
      sum q * basis[k] = S(f, g). S(f, g) = x^(b-a) f * [mul 1] - x^(a-b) g *
      [mul 1] with negation `neg` (heads are monic), so its terms are (e1 + t,
      mul 1 c) for f and (e2 + t, neg (mul 1 c)) for g, zero codes dropped.
      Codes below q under digitwise addition form the group (Z/p)^k, and both
      the S-polynomial and the canonical sum of products are canonical, so
      the identity holds exactly when the group sum of the products minus the
      S-polynomial terms vanishes at every exponent vector. That sum is
      accumulated, after the row's other conditions hold, in one hash table
      keyed by the exact exponent vector: one packed word when every formed
      exponent fits its share of 64 bits, otherwise the vector itself with
      multilinear hashes under per-call random weights and full-key
      comparison on every probe, as in `combination_digits.c`. Codes are
      added in a lane form of the digits (`lanes_t`).
   The range is decided for the whole input before any allocation whose size
   the input does not bound: exponents and term counts first, then the
   closure of the basis. The replay stops at the first failing entry, and
   allocates and accumulates a row only after its count, canonicality, index
   and degree conditions hold, checking its products as they are formed.
   The closure of the remaining entries (every product a quotient entry with
   a valid index forms) is decided from the Lean lists when the answer turns
   false, and before a row whose records could exceed `ROW_BYTES` bytes. Exponents stay below 2^32: every input exponent is below 2^31,
   and every formed exponent is the sum of two of them. Scratch storage is
   freed before return; allocation failure aborts through the Lean runtime. */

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

static size_t checked_mul(size_t a, size_t b) {
    if (a != 0 && b > SIZE_MAX / a) lean_internal_panic_out_of_memory();
    return a * b;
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

/* Accumulation form of codes: for p = 2 the code itself under xor; for odd p
   with q <= 2^16, when k lanes of b = bitlength(p) + 1 bits fit 64 bits, the
   digits one per lane, added lanewise with one conditional subtraction of p
   (lane sums are below 2p <= 2^b, and adding 2^(b-1) - p sets a lane's top
   bit exactly when its sum is at least p); otherwise the code itself under
   `digit_add`. Each form is a bijection fixing 0 that turns digitwise addition
   into its addition, so a sum is zero exactly when its form is. */
typedef struct {
    int mode;           /* 0 xor, 1 lanes, 2 digit_add */
    uint64_t p;
    size_t k;
    unsigned b;
    uint64_t high, offset;
    uint64_t *form;     /* q entries in mode 1 */
} lanes_t;

static void lanes_init(lanes_t *L, uint64_t p, size_t k, uint64_t q) {
    L->p = p; L->k = k; L->form = NULL; L->b = 0; L->high = 0; L->offset = 0;
    if (p == 2) { L->mode = 0; return; }
    unsigned bits = 0;
    while (bits < 64 && (p >> bits)) bits++;
    unsigned b = bits + 1;
    if (q > 65536 || (uint64_t)k * b > 64) { L->mode = 2; return; }
    L->mode = 1;
    L->b = b;
    for (size_t i = 0; i < k; i++) {
        L->high |= (uint64_t)1 << (i * b + b - 1);
        L->offset += (((uint64_t)1 << (b - 1)) - p) << (i * b);
    }
    L->form = xmalloc(checked_mul((size_t)q, sizeof(uint64_t)));
    for (uint64_t c = 0; c < q; c++) {
        uint64_t v = 0, x = c;
        for (size_t i = 0; i < k; i++) { v |= (x % p) << (i * b); x /= p; }
        L->form[c] = v;
    }
}

static inline uint64_t lanes_of(const lanes_t *L, uint64_t code) {
    return L->mode == 1 ? L->form[code] : code;
}

static inline uint64_t lanes_add(const lanes_t *L, uint64_t a, uint64_t b) {
    switch (L->mode) {
    case 0: return a ^ b;
    case 1: {
        uint64_t s = a + b;
        uint64_t m = ((s + L->offset) & L->high) >> (L->b - 1);
        return s - m * L->p;
    }
    default: return digit_add(L->p, L->k, a, b);
    }
}

static uint64_t splitmix64(uint64_t z) {
    z += UINT64_C(0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}

static uint64_t call_seed(const void *heap) {
    uint64_t local = 0;
    uint64_t z = (uint64_t)(uintptr_t)&local ^ ((uint64_t)(uintptr_t)heap << 1);
    z = splitmix64(z ^ (uint64_t)clock());
    return splitmix64(z ^ (uint64_t)time(NULL));
}

/* A parsed polynomial. Exponents and degrees are stored only for terms with
   exactly n exponents; `canonical` is `Coefficients.isCanonical n` with codes
   below q. `objs` are the borrowed Lean codes. The buffers are kept between
   parses into the same polynomial (`cap` terms, `ecap` exponents) and grow
   only when a list needs more. */
typedef struct {
    size_t len;
    int canonical;
    uint32_t *exps;      /* len * n */
    uint64_t *degrees;   /* len */
    uint64_t *hashes;    /* len */
    uint32_t *codes;     /* len, the code when below q, else NO_CODE */
    b_lean_obj_arg *objs; /* len */
    size_t lead;         /* index of the leading term when canonical and len > 0 */
    size_t cap, ecap;
} poly_t;

static void poly_free(poly_t *f) {
    free(f->exps); free(f->degrees); free(f->hashes); free(f->codes); free(f->objs);
    f->exps = NULL; f->degrees = NULL; f->hashes = NULL; f->codes = NULL; f->objs = NULL;
    f->cap = 0; f->ecap = 0;
}

#define NO_CODE UINT32_MAX
/* No lane form is all ones: lanes keep their top bits clear, and codes are below 2^32. */
#define NOT_FORM UINT64_MAX

static void *xrealloc(void *p, size_t size) {
    void *r = realloc(p, size ? size : 1);
    if (!r) lean_internal_panic_out_of_memory();
    return r;
}

/* Room for `len` terms. */
static void poly_reserve(poly_t *f, size_t len) {
    if (len <= f->cap) return;
    size_t cap = f->cap * 2 > len ? f->cap * 2 : len;
    f->degrees = xrealloc(f->degrees, checked_mul(cap, sizeof(uint64_t)));
    f->hashes = xrealloc(f->hashes, checked_mul(cap, sizeof(uint64_t)));
    f->codes = xrealloc(f->codes, checked_mul(cap, sizeof(uint32_t)));
    f->objs = xrealloc(f->objs, checked_mul(cap, sizeof(b_lean_obj_arg)));
    f->cap = cap;
}

/* Room for the exponents of `terms` terms, at most `len` (doubling). The
   buffer is never NULL afterwards, so that exponent pointers are formed in an
   object even when n = 0. */
static void poly_reserve_exps(poly_t *f, size_t terms, size_t len, size_t n) {
    size_t need = checked_mul(terms, n);
    if (need <= f->ecap && f->exps) return;
    size_t want = checked_mul(terms * 2 < len ? terms * 2 : len, n);
    if (want < need) want = need;
    f->exps = xrealloc(f->exps, checked_mul(want, sizeof(uint32_t)));
    f->ecap = want;
}

/* `pairFits` on a Lean list: every exponent below 2^31. Raises `largest` to
   its largest exponent. */
static int fits(b_lean_obj_arg list, uint64_t *largest) {
    for (b_lean_obj_arg l = list; !lean_is_scalar(l); l = lean_ctor_get(l, 1))
        for (b_lean_obj_arg x = lean_ctor_get(lean_ctor_get(l, 0), 0); !lean_is_scalar(x);
                x = lean_ctor_get(x, 1)) {
            uint64_t value;
            if (!read_nat(lean_ctor_get(x, 0), UINT64_C(2147483648), &value)) return 0;
            if (value > *largest) *largest = value;
        }
    return 1;
}

/* Parse a list that `fits` into `out`, reusing its buffers. Codes and their
   Lean objects are kept for every term; exponents only while the terms read
   so far are canonical (n exponents, a nonzero code, strictly decreasing):
   the exponent buffer grows with the terms read, and exponents are no longer
   stored after the first violation. */
static void parse(b_lean_obj_arg list, uint64_t q, size_t n, const uint64_t *weights, poly_t *out) {
    size_t len = 0;
    for (b_lean_obj_arg l = list; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) len++;
    out->len = len;
    out->canonical = 1;
    out->lead = 0;
    poly_reserve(out, len);
    poly_reserve_exps(out, 0, len, n);
    size_t i = 0;
    for (b_lean_obj_arg l = list; !lean_is_scalar(l); l = lean_ctor_get(l, 1), i++) {
        b_lean_obj_arg term = lean_ctor_get(l, 0);
        b_lean_obj_arg code = lean_ctor_get(term, 1);
        out->objs[i] = code;
        uint64_t c;
        out->codes[i] = read_nat(code, q, &c) ? (uint32_t)c : NO_CODE;
        if (out->codes[i] == NO_CODE || c == 0) out->canonical = 0;
        if (!out->canonical) continue;
        poly_reserve_exps(out, i + 1, len, n);
        uint32_t *e = out->exps + i * n;
        uint64_t h = 0, d = 0;
        size_t j = 0;
        b_lean_obj_arg x = lean_ctor_get(term, 0);
        for (; !lean_is_scalar(x) && j < n; x = lean_ctor_get(x, 1), j++) {
            uint64_t value = lean_unbox(lean_ctor_get(x, 0));
            e[j] = (uint32_t)value; h += value * weights[j]; d += value;
        }
        int shaped = j == n && lean_is_scalar(x);
        if (shaped && i > 0) {
            const uint32_t *prev = e - n;
            size_t t = 0;
            while (t < n && prev[t] == e[t]) t++;
            if (t == n || prev[t] < e[t]) shaped = 0;
        }
        if (!shaped) {
            out->canonical = 0;
            continue;
        }
        out->hashes[i] = h;
        out->degrees[i] = d;
    }
}

/* `compare order a b` on length-n exponent vectors with their degrees. */
static int compare(int order, size_t n, const uint32_t *a, uint64_t da, const uint32_t *b, uint64_t db) {
    if (order != 0 && da != db) return da < db ? -1 : 1;
    if (order == 2) {
        for (size_t j = n; j-- > 0;)
            if (a[j] != b[j]) return a[j] < b[j] ? 1 : -1;
        return 0;
    }
    for (size_t j = 0; j < n; j++)
        if (a[j] != b[j]) return a[j] < b[j] ? -1 : 1;
    return 0;
}

/* The first maximum of a canonical nonempty polynomial (`leading`). */
static void find_lead(poly_t *f, int order, size_t n) {
    size_t best = 0;
    for (size_t i = 1; i < f->len; i++)
        if (compare(order, n, f->exps + i * n, f->degrees[i], f->exps + best * n, f->degrees[best]) > 0)
            best = i;
    f->lead = best;
}

/* `mul a b` below q for borrowed Lean codes (`code_mul.h`). */
static int product(code_mul_t *cache, b_lean_obj_arg a, uint32_t ac, b_lean_obj_arg b, uint32_t bc,
        uint64_t *out) {
    if (ac != NO_CODE && bc != NO_CODE) {
        int64_t v = code_mul(cache, ac, bc);
        if (v < 0) return 0;
        *out = (uint64_t)v;
        return 1;
    }
    return code_mul_objs(cache, a, b, out);
}

/* Digitwise accumulation keyed by exponent vectors. Records are stored inline
   (hash, form, generation, exponents), so that a probe reads one record; a
   record is live when its generation is the table's, so clearing is one
   increment, and `nonzero` counts the live records with a nonzero form. */
typedef struct {
    size_t n;
    const lanes_t *lanes;
    size_t capacity;  /* power of two */
    unsigned shift;
    size_t stride;    /* record size in uint64 words */
    size_t count, nonzero;
    uint32_t generation;
    uint64_t *records;
} table_t;

#define REC_HASH(r) ((r)[0])
#define REC_VALUE(r) ((r)[1])
#define REC_GEN(r) (((uint32_t *)((r) + 2))[0])
#define REC_KEY(r) (((uint32_t *)((r) + 2)) + 1)

static void table_alloc(table_t *t, size_t capacity) {
    t->capacity = capacity;
    t->shift = 64;
    for (size_t c = capacity; c > 1; c >>= 1) t->shift--;
    t->records = xcalloc(capacity, checked_mul(t->stride, sizeof(uint64_t)));
}

static void table_init(table_t *t, size_t n, const lanes_t *lanes) {
    t->n = n; t->lanes = lanes; t->count = 0; t->nonzero = 0; t->generation = 1;
    t->stride = 2 + (n + 2) / 2;
    table_alloc(t, 1024);
}

static void table_free(table_t *t) { free(t->records); }

static void table_grow(table_t *t) {
    if (t->capacity > (SIZE_MAX >> 3)) lean_internal_panic_out_of_memory();
    uint64_t *old = t->records;
    size_t capacity = t->capacity, stride = t->stride;
    table_alloc(t, capacity * 2);
    size_t mask = t->capacity - 1;
    for (size_t i = 0; i < capacity; i++) {
        uint64_t *r = old + i * stride;
        if (REC_GEN(r) != t->generation) continue;
        size_t s = (size_t)(REC_HASH(r) >> t->shift);
        while (REC_GEN(t->records + s * stride) == t->generation) s = (s + 1) & mask;
        memcpy(t->records + s * stride, r, stride * sizeof(uint64_t));
    }
    free(old);
}

static inline int same_key(const uint32_t *a, const uint32_t *b, size_t n) {
    for (size_t j = 0; j < n; j++)
        if (a[j] != b[j]) return 0;
    return 1;
}

static inline void table_add(table_t *t, const uint32_t *key, uint64_t hash, uint64_t value) {
    size_t n = t->n, mask = t->capacity - 1, s = (size_t)(hash >> t->shift), stride = t->stride;
    uint32_t generation = t->generation;
    for (;;) {
        uint64_t *r = t->records + s * stride;
        if (REC_GEN(r) != generation) break;
        if (REC_HASH(r) == hash && same_key(REC_KEY(r), key, n)) {
            uint64_t before = REC_VALUE(r), after = lanes_add(t->lanes, before, value);
            REC_VALUE(r) = after;
            t->nonzero += (after != 0) - (before != 0);
            return;
        }
        s = (s + 1) & mask;
    }
    uint64_t *r = t->records + s * stride;
    REC_HASH(r) = hash;
    REC_VALUE(r) = value;
    REC_GEN(r) = generation;
    if (n) memcpy(REC_KEY(r), key, n * sizeof(uint32_t));
    t->count++;
    t->nonzero += value != 0;
    if (2 * t->count > t->capacity) table_grow(t);
}

/* Whether every accumulated code is zero; clears the table. */
static int table_zero_clear(table_t *t) {
    int zero = t->nonzero == 0;
    t->count = 0;
    t->nonzero = 0;
    if (++t->generation == 0) {
        for (size_t i = 0; i < t->capacity; i++) REC_GEN(t->records + i * t->stride) = 0;
        t->generation = 1;
    }
    return zero;
}

/* The same accumulation keyed by packed exponent vectors: when every formed
   exponent is below 2^b and n * b <= 64, the vector packs into one word with
   b bits per variable, sums of packed vectors pack the sums, and equal words
   are equal vectors. */
typedef struct {
    uint64_t key, value, generation;
} prec_t;

typedef struct {
    const lanes_t *lanes;
    size_t capacity;
    unsigned shift;
    size_t count, nonzero;
    uint64_t generation;
    prec_t *records;
} ptable_t;

static void ptable_alloc(ptable_t *t, size_t capacity) {
    t->capacity = capacity;
    t->shift = 64;
    for (size_t c = capacity; c > 1; c >>= 1) t->shift--;
    t->records = xcalloc(capacity, sizeof(prec_t));
}

static void ptable_init(ptable_t *t, const lanes_t *lanes) {
    t->lanes = lanes; t->count = 0; t->nonzero = 0; t->generation = 1;
    ptable_alloc(t, 1024);
}

static inline size_t ptable_home(const ptable_t *t, uint64_t key) {
    return (size_t)((key * UINT64_C(0x9e3779b97f4a7c15)) >> t->shift);
}

static void ptable_grow(ptable_t *t) {
    if (t->capacity > (SIZE_MAX >> 3)) lean_internal_panic_out_of_memory();
    prec_t *old = t->records;
    size_t capacity = t->capacity;
    ptable_alloc(t, capacity * 2);
    size_t mask = t->capacity - 1;
    for (size_t i = 0; i < capacity; i++) {
        if (old[i].generation != t->generation) continue;
        size_t s = ptable_home(t, old[i].key);
        while (t->records[s].generation == t->generation) s = (s + 1) & mask;
        t->records[s] = old[i];
    }
    free(old);
}

static inline void ptable_add(ptable_t *t, uint64_t key, uint64_t value) {
    size_t mask = t->capacity - 1, s = ptable_home(t, key);
    uint64_t generation = t->generation;
    for (;;) {
        prec_t *r = &t->records[s];
        if (r->generation != generation) break;
        if (r->key == key) {
            uint64_t before = r->value, after = lanes_add(t->lanes, before, value);
            r->value = after;
            t->nonzero += (after != 0) - (before != 0);
            return;
        }
        s = (s + 1) & mask;
    }
    prec_t *r = &t->records[s];
    r->key = key;
    r->value = value;
    r->generation = generation;
    t->count++;
    t->nonzero += value != 0;
    if (2 * t->count > t->capacity) ptable_grow(t);
}

static int ptable_zero_clear(ptable_t *t) {
    int zero = t->nonzero == 0;
    t->count = 0;
    t->nonzero = 0;
    t->generation++;
    return zero;
}

static uint64_t pack(const uint32_t *e, size_t n, unsigned b) {
    uint64_t v = 0;
    for (size_t j = 0; j < n; j++) v |= (uint64_t)e[j] << (j * b);
    return v;
}

static int index_of(b_lean_obj_arg o, size_t s, size_t *out) {
    uint64_t v;
    if (!read_nat(o, s, &v)) return 0;
    *out = (size_t)v;
    return 1;
}

/* Scratch state of one call. */
typedef struct {
    size_t n, s;
    int order;
    uint64_t q, p;
    size_t k;
    const uint64_t *weights;
    code_mul_t cache;
    lanes_t lanes;
    uint64_t *exl;         /* table mode: lane forms of the exponential copy, or NOT_FORM */
    uint32_t **mlg;        /* table mode: indices of member codes */
    poly_t *members;
    uint64_t **xs, **ys;   /* forms of -x and -neg(x), 0 where dropped */
    uint64_t **mpacked;    /* packed member exponents, or NULL */
    unsigned pb;
    table_t acc;
    ptable_t pacc;
    uint32_t *key;
    uint64_t *qpacked;
    size_t qcap;
} state_t;

/* A set of nonzero 64-bit keys, open addressing, at most half full. */
typedef struct {
    uint64_t *keys;
    size_t capacity, count;
} seen_t;

static void seen_init(seen_t *t) {
    t->capacity = 1024;
    t->count = 0;
    t->keys = xcalloc(t->capacity, sizeof(uint64_t));
}

static void seen_free(seen_t *t) { free(t->keys); }

static size_t seen_slot(const uint64_t *keys, size_t capacity, uint64_t key) {
    size_t h = (size_t)((key * UINT64_C(0x9e3779b97f4a7c15)) >> 20) & (capacity - 1);
    while (keys[h] && keys[h] != key) h = (h + 1) & (capacity - 1);
    return h;
}

/* Inserts `key`, returning whether it was absent. */
static int seen_insert(seen_t *t, uint64_t key) {
    size_t h = seen_slot(t->keys, t->capacity, key);
    if (t->keys[h]) return 0;
    t->keys[h] = key;
    if (++t->count * 2 > t->capacity) {
        size_t capacity = checked_mul(t->capacity, 2);
        uint64_t *keys = xcalloc(capacity, sizeof(uint64_t));
        for (size_t i = 0; i < t->capacity; i++)
            if (t->keys[i]) keys[seen_slot(keys, capacity, t->keys[i])] = t->keys[i];
        free(t->keys);
        t->keys = keys;
        t->capacity = capacity;
    }
    return 1;
}

/* Bytes of accumulated records in a row above which the closure of the rest
   of the input is decided first. A table at most half full after growth has
   at most four times as many slots as records. */
#define ROW_BYTES (UINT64_C(1) << 28)

#define HEAD(S, i) ((S)->members[i].exps + (S)->members[i].lead * (S)->n)

/* Accumulates the nonzero products of one canonical quotient entry, returning
   0 at the first product that is not a code. */
static int add_products(state_t *S, const poly_t *qp, size_t index) {
    const poly_t *m = &S->members[index];
    size_t n = S->n;
    if (S->mpacked && qp->len > S->qcap) {
        free(S->qpacked);
        S->qcap = qp->len;
        S->qpacked = xmalloc(checked_mul(S->qcap, sizeof(uint64_t)));
    }
    if (S->mpacked)
        for (size_t x = 0; x < qp->len; x++) S->qpacked[x] = pack(qp->exps + x * n, n, S->pb);
    if (S->exl) {
        /* Table mode: the lane form of T.mul s t is exl at the sum of indices. */
        const uint32_t *ml = S->mlg[index];
        for (size_t x = 0; x < qp->len; x++) {
            uint32_t lq = code_mul_index_obj(&S->cache, qp->objs[x]);
            const uint64_t *row = S->exl + lq;
            if (S->mpacked) {
                uint64_t qk = S->qpacked[x];
                const uint64_t *mk = S->mpacked[index];
                for (size_t y = 0; y < m->len; y++) {
                    uint64_t form = row[ml[y]];
                    if (form == NOT_FORM) return 0;
                    if (form) ptable_add(&S->pacc, qk + mk[y], form);
                }
            } else {
                const uint32_t *qe = qp->exps + x * n;
                for (size_t y = 0; y < m->len; y++) {
                    uint64_t form = row[ml[y]];
                    if (form == NOT_FORM) return 0;
                    if (!form) continue;
                    const uint32_t *me = m->exps + y * n;
                    for (size_t u = 0; u < n; u++) S->key[u] = qe[u] + me[u];
                    table_add(&S->acc, S->key, qp->hashes[x] + m->hashes[y], form);
                }
            }
        }
        return 1;
    }
    for (size_t x = 0; x < qp->len; x++)
        for (size_t y = 0; y < m->len; y++) {
            uint64_t c;
            if (!product(&S->cache, qp->objs[x], qp->codes[x], m->objs[y], m->codes[y], &c)) return 0;
            if (!c) continue;
            if (S->mpacked) {
                ptable_add(&S->pacc, S->qpacked[x] + S->mpacked[index][y], lanes_of(&S->lanes, c));
            } else {
                const uint32_t *qe = qp->exps + x * n, *me = m->exps + y * n;
                for (size_t u = 0; u < n; u++) S->key[u] = qe[u] + me[u];
                table_add(&S->acc, S->key, qp->hashes[x] + m->hashes[y], lanes_of(&S->lanes, c));
            }
        }
    return 1;
}

/* Whether every product of a quotient code and a code of the member its
   entry addresses is a code, for the reduce entries from `pairs` on, read
   from the Lean lists once for each distinct (code, member). */
static int close_from(state_t *S, b_lean_obj_arg pairs) {
    seen_t seen;
    seen_init(&seen);
    int closed = 1;
    for (b_lean_obj_arg l = pairs; closed && !lean_is_scalar(l); l = lean_ctor_get(l, 1)) {
        b_lean_obj_arg pair = lean_ctor_get(l, 0);
        if (lean_obj_tag(pair) != 0) continue;
        for (b_lean_obj_arg e = lean_ctor_get(pair, 2); closed && !lean_is_scalar(e); e = lean_ctor_get(e, 1)) {
            b_lean_obj_arg entry = lean_ctor_get(e, 0);
            size_t index;
            if (!index_of(lean_ctor_get(entry, 0), S->s, &index)) continue;
            const poly_t *m = &S->members[index];
            for (b_lean_obj_arg t = lean_ctor_get(entry, 1); closed && !lean_is_scalar(t); t = lean_ctor_get(t, 1)) {
                b_lean_obj_arg code = lean_ctor_get(lean_ctor_get(t, 0), 1);
                uint64_t c;
                uint32_t qc = read_nat(code, S->q, &c) ? (uint32_t)c : NO_CODE;
                if (qc != NO_CODE && !seen_insert(&seen, ((uint64_t)qc << 12 | index) + 1)) continue;
                for (size_t y = 0; y < m->len; y++)
                    if (!product(&S->cache, code, qc, m->objs[y], m->codes[y], &c)) { closed = 0; break; }
            }
        }
    }
    seen_free(&seen);
    return closed;
}

/* Adds -S(f, g) for basis members i, j whose leading monomials have the LCM
   `bound`. */
static void add_spoly(state_t *S, size_t i, size_t j, const uint32_t *bound, uint32_t *shift_f,
        uint32_t *shift_g) {
    size_t n = S->n;
    const uint32_t *a = HEAD(S, i), *b = HEAD(S, j);
    const poly_t *f = &S->members[i], *g = &S->members[j];
    uint64_t hf = 0, hg = 0;
    for (size_t t = 0; t < n; t++) {
        shift_f[t] = bound[t] - a[t];
        shift_g[t] = bound[t] - b[t];
        hf += (uint64_t)shift_f[t] * S->weights[t];
        hg += (uint64_t)shift_g[t] * S->weights[t];
    }
    if (S->mpacked) {
        uint64_t pf = pack(shift_f, n, S->pb), pg = pack(shift_g, n, S->pb);
        for (size_t t = 0; t < f->len; t++)
            if (S->xs[i][t]) ptable_add(&S->pacc, pf + S->mpacked[i][t], S->xs[i][t]);
        for (size_t t = 0; t < g->len; t++)
            if (S->ys[j][t]) ptable_add(&S->pacc, pg + S->mpacked[j][t], S->ys[j][t]);
        return;
    }
    for (size_t t = 0; t < f->len; t++) {
        if (!S->xs[i][t]) continue;
        const uint32_t *e = f->exps + t * n;
        for (size_t u = 0; u < n; u++) S->key[u] = shift_f[u] + e[u];
        table_add(&S->acc, S->key, hf + f->hashes[t], S->xs[i][t]);
    }
    for (size_t t = 0; t < g->len; t++) {
        if (!S->ys[j][t]) continue;
        const uint32_t *e = g->exps + t * n;
        for (size_t u = 0; u < n; u++) S->key[u] = shift_g[u] + e[u];
        table_add(&S->acc, S->key, hg + g->hashes[t], S->ys[j][t]);
    }
}

/* Whether the accumulated identity holds; clears the accumulator. */
static int identity_holds(state_t *S) {
    return S->mpacked ? ptable_zero_clear(&S->pacc) : table_zero_clear(&S->acc);
}

static inline int coprime(const uint32_t *a, const uint32_t *b, size_t n) {
    for (size_t t = 0; t < n; t++)
        if (a[t] && b[t]) return 0;
    return 1;
}

/* The provider for closures `mul`, `neg` (`tables` NULL) or for the tables
   `tables`. */
static lean_obj_res pairs_check(b_lean_obj_arg p_arg, b_lean_obj_arg k_arg, b_lean_obj_arg mul,
        b_lean_obj_arg neg, b_lean_obj_arg tables, b_lean_obj_arg n_arg, b_lean_obj_arg order_arg,
        b_lean_obj_arg basis, b_lean_obj_arg pairs) {
    /* Static range. */
    if (tables && lean_array_size(lean_ctor_get(tables, 1)) >= UINT64_C(2147483648)) return lean_box(0);
    uint64_t p, k64, n64;
    if (!read_nat(p_arg, UINT64_C(4294967296), &p) || p < 2) return lean_box(0);
    /* k >= 64 gives p^k >= 2^64; n > 4096 is outside the range. */
    if (!read_nat(k_arg, 64, &k64) || !read_nat(n_arg, 4097, &n64)) return lean_box(0);
    size_t k = (size_t)k64, n = (size_t)n64;
    uint64_t q = 1;
    for (size_t i = 0; i < k; i++) {
        q *= p;
        if (q >= UINT64_C(4294967296)) return lean_box(0);
    }
    if (!lean_is_scalar(order_arg)) return lean_box(0);
    size_t s = lean_array_size(basis);
    if (s >= 4096) return lean_box(0);
    /* No division entry (`Pair.divide`, tag 2). */
    for (b_lean_obj_arg l = pairs; !lean_is_scalar(l); l = lean_ctor_get(l, 1))
        if (lean_obj_tag(lean_ctor_get(l, 0)) == 2) return lean_box(0);
    /* `pairsTerms * n < 2^24`, then `pairFits` for the basis and every
       quotient, before any allocation. */
    uint64_t terms = 0, limit = n ? UINT64_C(16777216) / n + (UINT64_C(16777216) % n != 0) : 0;
    for (size_t i = 0; i < s && n && terms < limit; i++)
        for (b_lean_obj_arg l = lean_array_get_core(basis, i); !lean_is_scalar(l) && terms < limit;
                l = lean_ctor_get(l, 1))
            terms++;
    for (b_lean_obj_arg l = pairs; n && !lean_is_scalar(l) && terms < limit; l = lean_ctor_get(l, 1)) {
        b_lean_obj_arg pair = lean_ctor_get(l, 0);
        if (lean_obj_tag(pair) != 0) continue;
        for (b_lean_obj_arg e = lean_ctor_get(pair, 2); !lean_is_scalar(e) && terms < limit; e = lean_ctor_get(e, 1))
            for (b_lean_obj_arg t = lean_ctor_get(lean_ctor_get(e, 0), 1); !lean_is_scalar(t) && terms < limit;
                    t = lean_ctor_get(t, 1))
                terms++;
    }
    if (n && terms >= limit) return lean_box(0);
    uint64_t largest = 0;
    for (size_t i = 0; i < s; i++)
        if (!fits(lean_array_get_core(basis, i), &largest)) return lean_box(0);
    for (b_lean_obj_arg l = pairs; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) {
        b_lean_obj_arg pair = lean_ctor_get(l, 0);
        if (lean_obj_tag(pair) != 0) continue;
        for (b_lean_obj_arg e = lean_ctor_get(pair, 2); !lean_is_scalar(e); e = lean_ctor_get(e, 1))
            if (!fits(lean_ctor_get(lean_ctor_get(e, 0), 1), &largest)) return lean_box(0);
    }

    state_t S;
    memset(&S, 0, sizeof S);
    S.n = n; S.s = s; S.order = (int)lean_unbox(order_arg); S.q = q; S.p = p; S.k = k;
    uint64_t *weights = xmalloc(checked_mul(n, sizeof(uint64_t)));
    uint64_t seed = call_seed(weights);
    for (size_t j = 0; j < n; j++) weights[j] = splitmix64(seed + j * UINT64_C(0xd1b54a32d192ed03));
    S.weights = weights;
    if (tables) {
        code_mul_table_init(&S.cache, tables, q);
    } else {
        code_mul_closure_init(&S.cache, mul, neg, q);
    }
    lanes_init(&S.lanes, p, k, q);
    if (S.cache.table) {
        size_t E = S.cache.E;
        S.exl = xmalloc(checked_mul(2 * E + 1, sizeof(uint64_t)));
        for (size_t i = 0; i <= 2 * E; i++)
            S.exl[i] = S.cache.ex[i] == NOT_CODE ? NOT_FORM : lanes_of(&S.lanes, S.cache.ex[i]);
        S.mlg = xcalloc(s, sizeof(uint32_t *));
    }
    S.members = xcalloc(s, sizeof(poly_t));
    S.xs = xcalloc(s, sizeof(uint64_t *));
    S.ys = xcalloc(s, sizeof(uint64_t *));
    table_init(&S.acc, n, &S.lanes);
    ptable_init(&S.pacc, &S.lanes);
    S.key = xmalloc(checked_mul(n, sizeof(uint32_t)));
    uint32_t *bound = xmalloc(checked_mul(n, sizeof(uint32_t)));
    uint32_t *shift_f = xmalloc(checked_mul(n, sizeof(uint32_t)));
    uint32_t *shift_g = xmalloc(checked_mul(n, sizeof(uint32_t)));
    uint8_t *table = xcalloc(checked_mul(s, s), 1);
    /* Quotient slots of a row: a row has at most s entries. */
    poly_t *rows = xcalloc(s, sizeof(poly_t));
    size_t *indices = xmalloc(checked_mul(s, sizeof(size_t)));

    /* The basis: closure of `mul 1 c` and its negation for every code. */
    int range = 1;
    for (size_t i = 0; i < s && range; i++) {
        poly_t *f = &S.members[i];
        parse(lean_array_get_core(basis, i), q, n, weights, f);
        S.xs[i] = xmalloc(checked_mul(f->len, sizeof(uint64_t)));
        S.ys[i] = xmalloc(checked_mul(f->len, sizeof(uint64_t)));
        if (S.mlg) {
            S.mlg[i] = xmalloc(checked_mul(f->len, sizeof(uint32_t)));
            for (size_t t = 0; t < f->len; t++) S.mlg[i][t] = code_mul_index_obj(&S.cache, f->objs[t]);
        }
        for (size_t t = 0; t < f->len; t++) {
            uint64_t x, y = 0;
            if (!product(&S.cache, lean_box(1), q > 1 ? 1 : NO_CODE, f->objs[t], f->codes[t], &x) ||
                    (x != 0 && !code_mul_neg(&S.cache, x, &y))) {
                range = 0;
                break;
            }
            S.xs[i][t] = lanes_of(&S.lanes, digit_neg(p, k, x));
            S.ys[i][t] = x ? lanes_of(&S.lanes, digit_neg(p, k, y)) : 0;
        }
    }

    /* Canonical basis with monic leading terms. */
    uint8_t answer = range;
    for (size_t i = 0; i < s && answer; i++) {
        poly_t *f = &S.members[i];
        if (!f->canonical || f->len == 0) { answer = 0; break; }
        find_lead(f, S.order, n);
        if (f->codes[f->lead] != 1) answer = 0;
    }
    /* Packed keys when every formed exponent, at most twice the largest
       input exponent, fits pb bits. */
    unsigned pb = 1;
    while (pb < 64 && ((2 * largest) >> pb)) pb++;
    if (answer && n > 0 && (uint64_t)n * pb <= 64) {
        S.pb = pb;
        S.mpacked = xcalloc(s, sizeof(uint64_t *));
        for (size_t i = 0; i < s; i++) {
            S.mpacked[i] = xmalloc(checked_mul(S.members[i].len, sizeof(uint64_t)));
            for (size_t t = 0; t < S.members[i].len; t++)
                S.mpacked[i][t] = pack(S.members[i].exps + t * n, n, pb);
        }
    }

    /* `checkPairs`: the entries in order against the table of justified
       pairs, stopping at the first that fails. The products of a live row are
       checked as they are formed; the rest of the closure is decided by
       `close_from` when the answer turns false, and before a row whose
       accumulation could exceed `ROW_BYTES` bytes of records, so that the
       range is always decided before any unbounded allocation. */
    int closed = 0;
    b_lean_obj_arg l = pairs;
    for (; range && answer && !lean_is_scalar(l); l = lean_ctor_get(l, 1)) {
        b_lean_obj_arg pair = lean_ctor_get(l, 0);
        size_t i = 0, j = 0;
        if (!index_of(lean_ctor_get(pair, 0), s, &i) || !index_of(lean_ctor_get(pair, 1), s, &j)) {
            answer = 0;
            break;
        }
        uint64_t bound_degree = 0;
        {
            const uint32_t *a = HEAD(&S, i), *b = HEAD(&S, j);
            for (size_t t = 0; t < n; t++) {
                bound[t] = a[t] > b[t] ? a[t] : b[t];
                bound_degree += bound[t];
            }
        }
        if (lean_obj_tag(pair) != 0) {
            /* chain: lm m divides the LCM and (i, m), (m, j) are known. */
            size_t m;
            if (!index_of(lean_ctor_get(pair, 2), s, &m)) { answer = 0; break; }
            const uint32_t *c = HEAD(&S, m);
            int ok = 1;
            for (size_t t = 0; t < n; t++) if (c[t] > bound[t]) { ok = 0; break; }
            ok = ok && (i == m || table[i * s + m] || coprime(HEAD(&S, i), c, n)) &&
                (m == j || table[m * s + j] || coprime(c, HEAD(&S, j), n));
            if (!ok) { answer = 0; break; }
        } else {
            b_lean_obj_arg qs = lean_ctor_get(pair, 2);
            size_t count = 0;
            for (b_lean_obj_arg e = qs; !lean_is_scalar(e); e = lean_ctor_get(e, 1)) count++;
            if (count > s) { answer = 0; break; }
            /* The row is validated before anything is accumulated. Its
               quotients are parsed into the slots of `rows`, whose buffers
               are reused by later rows, so the storage they hold is at most
               the largest quotient parsed into each slot. */
            poly_t *row = rows;
            size_t parsed = 0;
            int live = 1;
            for (b_lean_obj_arg e = qs; live && !lean_is_scalar(e); e = lean_ctor_get(e, 1), parsed++) {
                b_lean_obj_arg entry = lean_ctor_get(e, 0);
                poly_t *qp = &row[parsed];
                parse(lean_ctor_get(entry, 1), q, n, weights, qp);
                /* Canonical, valid index, product below the LCM. */
                if (!qp->canonical || !index_of(lean_ctor_get(entry, 0), s, &indices[parsed])) { live = 0; continue; }
                if (qp->len == 0) continue;
                find_lead(qp, S.order, n);
                const uint32_t *ql = qp->exps + qp->lead * n, *h = HEAD(&S, indices[parsed]);
                uint64_t d = 0;
                for (size_t t = 0; t < n; t++) { S.key[t] = ql[t] + h[t]; d += S.key[t]; }
                if (compare(S.order, n, S.key, d, bound, bound_degree) >= 0) live = 0;
            }
            if (live && !closed) {
                uint64_t records = S.members[i].len + S.members[j].len;
                for (size_t r = 0; r < count; r++)
                    records += (uint64_t)row[r].len * S.members[indices[r]].len;
                uint64_t size = S.mpacked ? sizeof(prec_t) : S.acc.stride * sizeof(uint64_t);
                if (records > ROW_BYTES / size) {
                    closed = 1;
                    range = close_from(&S, l);
                    live = range;
                }
            }
            if (live) {
                add_spoly(&S, i, j, bound, shift_f, shift_g);
                for (size_t r = 0; r < count && live; r++)
                    if (!add_products(&S, &row[r], indices[r])) range = live = 0;
                /* Clears the accumulator in every case. */
                int holds = identity_holds(&S);
                live = live && holds;
            }
            if (!live) { answer = 0; break; }
        }
        table[i * s + j] = 1;
        table[j * s + i] = 1;
    }
    if (range && !answer && !closed) range = close_from(&S, l);
    for (size_t i = 0; i < s && answer && range; i++)
        for (size_t j = 0; j < s; j++)
            if (!(i == j || table[i * s + j] || coprime(HEAD(&S, i), HEAD(&S, j), n))) { answer = 0; break; }

    lean_obj_res result = lean_box(0);
    if (range) {
        result = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(result, 0, lean_box(answer));
    }
    for (size_t i = 0; i < s; i++) {
        poly_free(&S.members[i]);
        free(S.xs[i]); free(S.ys[i]);
        if (S.mpacked) free(S.mpacked[i]);
        if (S.mlg) free(S.mlg[i]);
    }
    for (size_t r = 0; r < s; r++) poly_free(&rows[r]);
    free(rows); free(indices);
    free(S.members); free(S.xs); free(S.ys); free(S.mpacked); free(S.qpacked);
    free(S.mlg); free(S.exl);
    table_free(&S.acc);
    free(S.pacc.records);
    free(S.key); free(bound); free(shift_f); free(shift_g); free(table); free(weights);
    code_mul_free(&S.cache);
    free(S.lanes.form);
    return result;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_pairs_digits(b_lean_obj_arg p_arg,
        b_lean_obj_arg k_arg, b_lean_obj_arg mul, b_lean_obj_arg neg, b_lean_obj_arg n_arg,
        b_lean_obj_arg order_arg, b_lean_obj_arg basis, b_lean_obj_arg pairs) {
    return pairs_check(p_arg, k_arg, mul, neg, NULL, n_arg, order_arg, basis, pairs);
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_pairs_logs(b_lean_obj_arg p_arg,
        b_lean_obj_arg k_arg, b_lean_obj_arg table, b_lean_obj_arg n_arg,
        b_lean_obj_arg order_arg, b_lean_obj_arg basis, b_lean_obj_arg pairs) {
    return pairs_check(p_arg, k_arg, NULL, NULL, table, n_arg, order_arg, basis, pairs);
}
