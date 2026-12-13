/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */

#include "combination_shared.h"

/* Implements Certificate.dividesAttemptPortable (CertificatePairBatch.lean).

   Arguments are borrowed: p n : Nat, order : TermOrder (lex/grlex/grevlex are
   the scalars 0/1/2, block an object), basis : Array (List (List Nat × Nat)),
   entries : List (Nat × Nat × Nat), caps : DivideCaps (nine Nat fields:
   steps, pushes, work, bytes, stepWork, termWork, pushWork, termBytes,
   pushBytes). The result is
   Option (Except (Nat × DivideCounts) (List Bool × DivideCounts)): none
   outside `divideSupported` or with a rate of 2^48 or more. Otherwise the
   divisions run in list order, counting steps, the terms of their reducers
   and the reducer terms whose monomial the division has not formed before
   (pushes), as `divideStop` counts them. Before each step the counts after it
   are checked against the caps (`DivideCaps.exceeded`: steps, pushes, work,
   bytes, in that order); when one would be exceeded the batch stops with
   Except.error (reason, counts before the step). Otherwise Except.ok of, for
   every entry (i, j, steps), whether dividing S(basis[i], basis[j]) by the
   basis reaches zero in at most `steps` steps, which on that range is
   `divideAnswer` (see the Lean docstring), and the counts. The work of a call
   is linear in the members, the entries and the counts: each step costs one
   reducer's terms, a heap insertion per new monomial and at most one divisor
   search over the basis.

   Range: 2 <= p < 2^32, 1 <= n <= 32, a graded order, fewer than 2^31
   members (so member indices fit the 32-bit shared cache and stay below the
   divisor sentinels), every member canonical
   with exponents below 2^31 (`parse`) and a monic leading term, every entry
   index addressing the basis, and D < 2^(w-1), where w = 64 / n and D is the
   largest total degree of an entry's head LCM. In a graded order every term
   of a remainder is below the LCM, so it has total degree at most D, and so
   does every term `x^s · t` of a reducer whose head `x^s · lm g` is such a
   term. Every exponent formed is therefore at most D and every monomial fits
   one word of n fields of w bits (`pack`). A member whose exponents do not all
   fit has a head of degree above D, so it divides no formed monomial and is
   never a divisor.

   The division is the one of `divideLoop`: the largest remaining monomial in
   the order is reduced by the first member whose head divides it, with the
   remaining coefficient as quotient, and a step is counted for each. The
   remainder is accumulated in the shared dense table of `shared_t`, keyed by
   exact packed monomials; every column the division touches first (a new
   monomial) enters a max-heap on its order key, so the largest nonzero
   remainder monomial is the first heap column with a nonzero value. A reduced
   column is never touched again, since every other term of its reducer is
   smaller. The entry holds when the heap empties within `steps` steps; it
   fails when a step would exceed them or no head divides the largest
   remainder monomial.

   A boxed cap is at least 2^63 and bounds nothing; a boxed `steps` is at
   least 2^63 and is read as SIZE_MAX: no call takes that many steps. The
   shared column index holds fewer than 2^32 monomials. Every column is a
   monomial of total degree at most D; when there are more such monomials, the
   columns of a call are at most the entries' S-polynomial terms, the pushes of
   its steps and the terms of a refused reducer, and the budgeted callers
   choose the pushes cap so that this stays below 2^32 - 1 (`divideColumns`).
   Exceeding it, like an allocation failure, aborts through the Lean runtime. */

typedef unsigned __int128 okey_t;

/* Field j (0 = first variable, most significant) of a packed monomial. */
static inline uint64_t field(uint64_t key, size_t n, unsigned w, size_t j) {
    uint64_t mask = w == 64 ? UINT64_MAX : (UINT64_C(1) << w) - 1;
    return (w == 64 ? key : key >> (w * (n - 1 - j))) & mask;
}

/* A key whose unsigned order is the monomial order on fields below 2^w:
   total degree, then the packed key itself (grlex: lex with the first
   variable most significant), or the fields reversed and complemented
   (grevlex: the last differing exponent smaller means larger). */
static okey_t order_key(uint64_t key, size_t n, unsigned w, int grevlex) {
    uint64_t mask = w == 64 ? UINT64_MAX : (UINT64_C(1) << w) - 1, deg = 0, rev = 0;
    for (size_t j = 0; j < n; j++) deg += field(key, n, w, j);
    if (!grevlex) return ((okey_t)deg << 64) | key;
    for (size_t j = n; j-- > 0;) rev = (w == 64 ? 0 : rev << w) | (mask - field(key, n, w, j));
    return ((okey_t)deg << 64) | rev;
}

/* Graded comparison of unpacked exponent vectors, as `Certificate.compare`. */
static int graded_cmp(const uint32_t *a, const uint32_t *b, size_t n, int grevlex) {
    uint64_t da = 0, db = 0;
    for (size_t j = 0; j < n; j++) { da += a[j]; db += b[j]; }
    if (da != db) return da < db ? -1 : 1;
    if (!grevlex) {
        for (size_t j = 0; j < n; j++) if (a[j] != b[j]) return a[j] < b[j] ? -1 : 1;
    } else {
        for (size_t j = n; j-- > 0;) if (a[j] != b[j]) return a[j] > b[j] ? -1 : 1;
    }
    return 0;
}

typedef struct {
    okey_t *key; uint32_t *divisor; size_t filled, cap;
    uint32_t *heap; size_t hlen, hcap;
} divide_meta_t;

#define DIVISOR_UNKNOWN UINT32_MAX
#define DIVISOR_NONE (UINT32_MAX - 1)

/* Order keys of every column numbered so far. */
static void meta_sync(divide_meta_t *d, const shared_t *t, size_t n, unsigned w, int grevlex) {
    if (t->ccount > d->cap) {
        size_t cap = d->cap ? d->cap : 1024;
        while (cap < t->ccount) cap *= 2;
        okey_t *key = realloc(d->key, cap * sizeof(okey_t));
        uint32_t *divisor = realloc(d->divisor, cap * sizeof(uint32_t));
        if (!key || !divisor) lean_internal_panic_out_of_memory();
        d->key = key; d->divisor = divisor; d->cap = cap;
    }
    for (; d->filled < t->ccount; d->filled++) {
        d->key[d->filled] = order_key(t->mono[d->filled], n, w, grevlex);
        d->divisor[d->filled] = DIVISOR_UNKNOWN;
    }
}

static void heap_push(divide_meta_t *d, uint32_t col) {
    if (d->hlen == d->hcap) {
        d->hcap = d->hcap ? 2 * d->hcap : 1024;
        uint32_t *heap = realloc(d->heap, d->hcap * sizeof(uint32_t));
        if (!heap) lean_internal_panic_out_of_memory();
        d->heap = heap;
    }
    size_t i = d->hlen++;
    okey_t k = d->key[col];
    while (i > 0) {
        size_t up = (i - 1) / 2;
        if (d->key[d->heap[up]] >= k) break;
        d->heap[i] = d->heap[up];
        i = up;
    }
    d->heap[i] = col;
}

static uint32_t heap_pop(divide_meta_t *d) {
    uint32_t top = d->heap[0], last = d->heap[--d->hlen];
    size_t i = 0, len = d->hlen;
    okey_t k = d->key[last];
    for (;;) {
        size_t c = 2 * i + 1;
        if (c >= len) break;
        if (c + 1 < len && d->key[d->heap[c + 1]] > d->key[d->heap[c]]) c++;
        if (d->key[d->heap[c]] <= k) break;
        d->heap[i] = d->heap[c];
        i = c;
    }
    if (len) d->heap[i] = last;
    return top;
}

/* The columns of `x^shift · basis[m]`. */
static const uint32_t *divide_columns(shared_t *t, uint32_t m, uint64_t shift, const poly_t *g,
        const uint64_t *gk, uint32_t *scratch) {
    const uint32_t *cols = shared_shifted(t, m, shift, gk, g->len, scratch);
    if (!cols) lean_internal_panic("divides: shared column index full");
    return cols;
}

/* Add `c · x^shift · basis[m]`, at columns `cols`, to the remainder and queue
   the columns it touches first. */
static void divide_add(shared_t *t, divide_meta_t *d, size_t n, unsigned w, int grevlex,
        const uint32_t *cols, const poly_t *g, uint64_t c) {
    size_t before = t->tlen;
    const uint32_t *gc = g->coeffs;
    for (size_t b = 0; b < g->len; b++) shared_add(t, cols[b], c * gc[b]);
    meta_sync(d, t, n, w, grevlex);
    for (size_t i = before; i < t->tlen; i++) heap_push(d, t->touched[i]);
}

/* A cap: SIZE_MAX-like when boxed (at least 2^63, bounding nothing). */
typedef unsigned __int128 cost_t;
static inline cost_t cap_of(b_lean_obj_arg x) {
    return lean_is_scalar(x) ? (cost_t)lean_unbox(x) : ~(cost_t)0;
}

static inline lean_object *counts_obj(size_t steps, size_t terms, size_t pushes) {
    lean_object *c = lean_alloc_ctor(0, 3, 0);
    lean_ctor_set(c, 0, lean_usize_to_nat(steps));
    lean_ctor_set(c, 1, lean_usize_to_nat(terms));
    lean_ctor_set(c, 2, lean_usize_to_nat(pushes));
    return c;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_divides(b_lean_obj_arg p_arg, b_lean_obj_arg n_arg,
        b_lean_obj_arg order, b_lean_obj_arg basis, b_lean_obj_arg entries, b_lean_obj_arg caps) {
    if (!lean_is_scalar(p_arg) || !lean_is_scalar(n_arg) || !lean_is_scalar(order)) return lean_box(0);
    uint64_t p = lean_unbox(p_arg);
    size_t n = lean_unbox(n_arg), ord = lean_unbox(order);
    if (p < 2 || p >= UINT64_C(4294967296) || n < 1 || n > 32 || (ord != 1 && ord != 2)) return lean_box(0);
    int grevlex = ord == 2;
    unsigned w = (unsigned)(64 / n);
    uint64_t operand = (UINT64_C(1) << (w - 1)) - 1;
    size_t size = lean_array_size(basis), count = 0;
    if (size >= (UINT64_C(1) << 31)) return lean_box(0);
    /* Rates: caps fields 4..8, each below 2^48. */
    cost_t rate[5];
    for (unsigned x = 0; x < 5; x++) {
        b_lean_obj_arg r = lean_ctor_get(caps, 4 + x);
        if (!lean_is_scalar(r) || lean_unbox(r) >= (UINT64_C(1) << 48)) return lean_box(0);
        rate[x] = lean_unbox(r);
    }
    cost_t step_work = rate[0], term_work = rate[1], push_work = rate[2];
    cost_t term_bytes = rate[3], push_bytes = rate[4];
    cost_t steps_cap = cap_of(lean_ctor_get(caps, 0)), pushes_cap = cap_of(lean_ctor_get(caps, 1));
    cost_t work_cap = cap_of(lean_ctor_get(caps, 2)), bytes_cap = cap_of(lean_ctor_get(caps, 3));
    for (b_lean_obj_arg l = entries; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) count++;

    /* Every member canonical, with a monic head in the order. */
    uint64_t *weights = xcalloc(n, sizeof(uint64_t));
    poly_t *members = xcalloc(size ? size : 1, sizeof(poly_t));
    size_t *head = xmalloc((size ? size : 1) * sizeof(size_t));
    size_t parsed = 0;
    int ok = 1;
    for (; parsed < size; parsed++) {
        if (!parse(lean_array_get_core(basis, parsed), p, n, weights, &members[parsed])) { ok = 0; break; }
        const poly_t *g = &members[parsed];
        if (g->len == 0) { parsed++; ok = 0; break; }
        size_t best = 0;
        for (size_t i = 1; i < g->len; i++)
            if (graded_cmp(g->exps + i * n, g->exps + best * n, n, grevlex) > 0) best = i;
        head[parsed] = best;
        if (g->coeffs[best] != 1) { parsed++; ok = 0; break; }
    }
    /* Valid indices and the degree bound. */
    uint64_t degree = 0;
    for (b_lean_obj_arg l = entries; ok && !lean_is_scalar(l); l = lean_ctor_get(l, 1)) {
        b_lean_obj_arg e = lean_ctor_get(l, 0);
        b_lean_obj_arg i = lean_ctor_get(e, 0), j = lean_ctor_get(lean_ctor_get(e, 1), 0);
        if (!lean_is_scalar(i) || !lean_is_scalar(j) || lean_unbox(i) >= size || lean_unbox(j) >= size) {
            ok = 0; break;
        }
        const uint32_t *a = members[lean_unbox(i)].exps + head[lean_unbox(i)] * n;
        const uint32_t *b = members[lean_unbox(j)].exps + head[lean_unbox(j)] * n;
        uint64_t d = 0;
        for (size_t x = 0; x < n; x++) d += a[x] > b[x] ? a[x] : b[x];
        if (d > degree) degree = d;
    }
    if (ok && degree > operand) ok = 0;
    lean_obj_res result = lean_box(0);
    if (ok) {
        /* Packed members, when every exponent fits; heads packed alike. */
        uint64_t **packed = xcalloc(size ? size : 1, sizeof(uint64_t *));
        uint64_t *heads = xmalloc((size ? size : 1) * sizeof(uint64_t));
        uint64_t high = 0;
        for (size_t x = 0; x < n; x++) high = (w == 64 ? 0 : high << w) | (UINT64_C(1) << (w - 1));
        size_t longest = 1;
        for (size_t k = 0; k < size; k++) {
            if (pack(&members[k], n, operand, &packed[k])) heads[k] = packed[k][head[k]];
            else packed[k] = NULL;
            if (members[k].len > longest) longest = members[k].len;
        }
        uint8_t *answers = xmalloc(count ? count : 1);
        uint32_t *scratch = xmalloc(longest * sizeof(uint32_t));
        uint64_t seed = call_seed(answers);
        shared_t t;
        shared_init(&t, p, splitmix64(seed ^ UINT64_C(0x632be59bd9b4e019)) | 1);
        t.mono = xmalloc(t.acap * sizeof(uint64_t));
        divide_meta_t d;
        memset(&d, 0, sizeof d);
        /* Counts so far; every one is below 2^64, so the costs, products of
           a count and a rate below 2^48, fit 128 bits. */
        size_t r = 0, total = 0, terms = 0, pushes = 0;
        int over = 0;
        for (b_lean_obj_arg l = entries; !lean_is_scalar(l); l = lean_ctor_get(l, 1), r++) {
            b_lean_obj_arg e = lean_ctor_get(l, 0);
            size_t i = lean_unbox(lean_ctor_get(e, 0));
            size_t j = lean_unbox(lean_ctor_get(lean_ctor_get(e, 1), 0));
            b_lean_obj_arg s = lean_ctor_get(lean_ctor_get(e, 1), 1);
            size_t steps = lean_is_scalar(s) ? lean_unbox(s) : SIZE_MAX;
            /* The pair members have degree at most D, hence fit. */
            if (!packed[i] || !packed[j]) lean_internal_panic("divides: pair member outside the packed range");
            uint64_t a = heads[i], b = heads[j], lcm = 0;
            for (size_t x = 0; x < n; x++) {
                uint64_t fa = field(a, n, w, x), fb = field(b, n, w, x);
                lcm = (w == 64 ? 0 : lcm << w) | (fa > fb ? fa : fb);
            }
            shared_begin(&t);
            d.hlen = 0;
            divide_add(&t, &d, n, w, grevlex,
                divide_columns(&t, (uint32_t)i, lcm - a, &members[i], packed[i], scratch), &members[i], 1);
            divide_add(&t, &d, n, w, grevlex,
                divide_columns(&t, (uint32_t)j, lcm - b, &members[j], packed[j], scratch), &members[j], p - 1);
            size_t used = 0;
            uint8_t answer = 1;
            while (d.hlen) {
                uint32_t col = heap_pop(&d);
                uint64_t v = t.acc[col] % p;
                if (v == 0) continue;
                if (used == steps) { answer = 0; break; }
                uint32_t k = d.divisor[col];
                if (k == DIVISOR_UNKNOWN) {
                    uint64_t mono = t.mono[col];
                    k = DIVISOR_NONE;
                    for (size_t x = 0; x < size; x++)
                        if (packed[x] && (((mono | high) - heads[x]) & high) == high) { k = (uint32_t)x; break; }
                    d.divisor[col] = k;
                }
                if (k == DIVISOR_NONE) { answer = 0; break; }
                const poly_t *g = &members[k];
                const uint32_t *cols = divide_columns(&t, k, t.mono[col] - heads[k], g, packed[k], scratch);
                size_t fresh = 0;
                for (size_t x = 0; x < g->len; x++) fresh += t.stamp[cols[x]] != t.generation;
                /* The counts after this step, against the caps in order. */
                cost_t s1 = (cost_t)total + 1, t1 = (cost_t)terms + g->len, f1 = (cost_t)pushes + fresh;
                if (s1 > steps_cap) { over = 1; break; }
                if (f1 > pushes_cap) { over = 2; break; }
                if (s1 * step_work + t1 * term_work + f1 * push_work > work_cap) { over = 3; break; }
                if (t1 * term_bytes + f1 * push_bytes > bytes_cap) { over = 4; break; }
                used++;
                total++;
                terms += g->len;
                pushes += fresh;
                divide_add(&t, &d, n, w, grevlex, cols, g, p - v);
            }
            if (over) break;
            answers[r] = answer;
        }
        lean_object *payload;
        if (over) {
            /* Except.error (reason, counts): what was taken before the step
               that would exceed cap `reason`. */
            lean_object *stop = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(stop, 0, lean_box((size_t)(over - 1)));
            lean_ctor_set(stop, 1, counts_obj(total, terms, pushes));
            payload = lean_alloc_ctor(0, 1, 0);
            lean_ctor_set(payload, 0, stop);
        } else {
            lean_object *list = lean_box(0);
            for (size_t x = count; x-- > 0;) {
                lean_object *cell = lean_alloc_ctor(1, 2, 0);
                lean_ctor_set(cell, 0, lean_box(answers[x]));
                lean_ctor_set(cell, 1, list);
                list = cell;
            }
            lean_object *pair = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(pair, 0, list);
            lean_ctor_set(pair, 1, counts_obj(total, terms, pushes));
            payload = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(payload, 0, pair);
        }
        result = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(result, 0, payload);
        shared_free(&t);
        free(d.key); free(d.divisor); free(d.heap);
        for (size_t k = 0; k < size; k++) free(packed[k]);
        free(packed); free(heads); free(answers); free(scratch);
    }
    for (size_t k = 0; k < parsed && k < size; k++) poly_free(&members[k]);
    free(members); free(head); free(weights);
    return result;
}
