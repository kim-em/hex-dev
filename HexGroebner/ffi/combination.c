/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */

#include "combination_shared.h"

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

/* Implements Certificate.combinationsAttemptPortable (CertificatePairBatch.lean).

   Arguments are borrowed: p n : Nat, basis : Array (List (List Nat × Nat)),
   rows : List (List (Nat × List (List Nat × Nat)) × List (List Nat × Nat)).
   The result is Option (List Bool): none unless every row lies in
   `combinationSupported`, otherwise the answer of `lean_hex_groebner_combination`
   for every row, in order. The rows of a pair check address the same basis, so
   each addressed member is parsed once per call instead of once per entry. A
   row whose exponents fit `pack` is decided in the shared accumulator
   (`shared_t`), whose columns and translated shifted members persist across the
   rows of the call; any other row, and every row once the shared column index
   is full, has its own table, sized as in the single-row provider, of one-word
   keys (`ptable_t`) when they fit and of exponent vectors otherwise. The shared
   accumulator holds at most the distinct monomials and cached shifted members
   of the rows, each at most once, which the caller's per-product reservations
   cover. A row outside the range makes the whole result none,
   even after earlier rows were decided; the caller then decides every row
   again through `combination`, repeating the native work of the rows before
   it. Every addressed member and index is checked before any accumulation. The
   parsed members are at most the basis itself; the per-row scratch is one
   row's, as for the single-row provider. */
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
    shared_t shared;
    shared_init(&shared, p, mult);
    /* The shared cache keys members by 32-bit index. */
    int shared_open = packable && basis_size <= UINT32_MAX;
    uint32_t *scratch = NULL;
    size_t scratch_cap = 0;
    for (b_lean_obj_arg l = rows; ok && !lean_is_scalar(l); l = lean_ctor_get(l, 1), r++) {
        b_lean_obj_arg row = lean_ctor_get(l, 0);
        if (shared_open) {
            int a = shared_row(&shared, row, n, operand, target_limit, basis, basis_size, status, members,
                mstatus, mpacked, weights, &scratch, &scratch_cap);
            if (a < 0) { ok = 0; break; }
            if (a <= 1) { answers[r] = (uint8_t)a; continue; }
            if (a == 3) shared_open = 0;
        }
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
    free(qs); free(ms); free(qpacked); free(scratch);
    shared_free(&shared);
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
