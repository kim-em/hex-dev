/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Grouped packed GF(2^n) elimination returns exactly the result of the
   sequential elimination, the path `Elimination.attemptPackedPortable` is
   checked against in conformance: the same option, rows, targets, work and
   completeness, at every row update level this machine has, in both modes,
   over binary tables and carry-less fields of several degrees, codes of every
   width, and budgets on either side of the work. Link against the Lean
   runtime. */
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
void lean_initialize_runtime_module(void);
#define HEX_GROEBNER_EXTENSION_SELFTEST 1
static int xg_forced = -1;
#include "extension_eliminate.c"

static uint64_t rng = UINT64_C(0x9e3779b97f4a7c15);
static uint64_t random64(void) {
    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
    return rng;
}
static uint64_t below(uint64_t n) { return random64() % n; }

static lean_object *nat_array_of(const uint64_t *xs, size_t len) {
    lean_object *a = lean_alloc_array(len, len);
    for (size_t k = 0; k < len; k++) lean_array_set_core(a, k, lean_uint64_to_nat(xs[k]));
    return a;
}

/* `Field.table` of GF(2^bits) with primitive polynomial `poly`. */
static lean_object *table_field(unsigned bits, unsigned poly) {
    uint64_t q = UINT64_C(1) << bits, m = q - 1;
    uint64_t *exp = malloc(2 * m * sizeof(uint64_t)), *log = calloc(q, sizeof(uint64_t));
    uint64_t *zech = malloc(m * sizeof(uint64_t));
    uint64_t x = 1;
    for (uint64_t i = 0; i < m; i++) {
        exp[i] = exp[i + m] = x;
        log[x] = i;
        x <<= 1;
        if (x & q) x ^= poly;
    }
    for (uint64_t d = 0; d < m; d++) zech[d] = (exp[d] ^ 1) == 0 ? m : log[exp[d] ^ 1];
    lean_object *T = lean_alloc_ctor(0, 5, 0);
    lean_ctor_set(T, 0, lean_uint64_to_nat(q));
    lean_ctor_set(T, 1, nat_array_of(exp, 2 * m));
    lean_ctor_set(T, 2, nat_array_of(log, q));
    lean_ctor_set(T, 3, nat_array_of(zech, m));
    lean_ctor_set(T, 4, lean_uint64_to_nat(0));
    free(exp); free(log); free(zech);
    lean_object *F = lean_alloc_ctor(0, 1, 1);
    lean_ctor_set(F, 0, T);
    lean_ctor_set_uint8(F, sizeof(void *), 1);
    return F;
}

static lean_object *binary_field(unsigned n, uint64_t irr) {
    lean_object *F = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(F, 0, lean_uint64_to_nat(n));
    lean_ctor_set(F, 1, lean_uint64_to_nat(irr));
    return F;
}

static lean_object *row(const uint32_t *cols, const uint64_t *vals, size_t len, unsigned width) {
    lean_object *cs = lean_alloc_sarray(1, 4 * len, 4 * len);
    lean_object *vs = lean_alloc_sarray(1, width * len, width * len);
    for (size_t k = 0; k < len; k++) {
        write_le(lean_sarray_cptr(cs) + 4 * k, cols[k], 4);
        write_le(lean_sarray_cptr(vs) + width * k, vals[k], width);
    }
    lean_object *r = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(r, 0, cs);
    lean_ctor_set(r, 1, vs);
    return r;
}

/* A row with entries among columns (from, columns), and the column `lead`
   with coefficient 1 first when `lead` is below `columns`. */
static lean_object *random_row(uint64_t from, uint64_t columns, uint64_t lead, uint64_t q,
                               unsigned density, unsigned width) {
    uint32_t cols[512];
    uint64_t vals[512];
    size_t len = 0;
    if (lead < columns) { cols[len] = (uint32_t)lead; vals[len] = 1; len++; }
    for (uint64_t c = from; c < columns && len < 512; c++)
        if (below(100) < density) { cols[len] = (uint32_t)c; vals[len] = 1 + below(q - 1); len++; }
    return row(cols, vals, len, width);
}

static int same_bytes(b_lean_obj_arg a, b_lean_obj_arg b) {
    return lean_sarray_size(a) == lean_sarray_size(b) &&
           memcmp(lean_sarray_cptr(a), lean_sarray_cptr(b), lean_sarray_size(a)) == 0;
}

static int same(b_lean_obj_arg a, b_lean_obj_arg b) {
    if (lean_is_scalar(a) || lean_is_scalar(b)) return lean_is_scalar(a) && lean_is_scalar(b);
    b_lean_obj_arg x = lean_ctor_get(a, 0), y = lean_ctor_get(b, 0);
    if (!lean_nat_eq(lean_ctor_get(x, 1), lean_ctor_get(y, 1))) return 0;
    if (lean_ctor_get_uint8(x, 2 * sizeof(void *)) != lean_ctor_get_uint8(y, 2 * sizeof(void *)))
        return 0;
    b_lean_obj_arg rx = lean_ctor_get(x, 0), ry = lean_ctor_get(y, 0);
    if (lean_array_size(rx) != lean_array_size(ry)) return 0;
    for (size_t i = 0; i < lean_array_size(rx); i++) {
        b_lean_obj_arg p = lean_array_get_core(rx, i), r = lean_array_get_core(ry, i);
        if (!lean_nat_eq(lean_ctor_get(p, 1), lean_ctor_get(r, 1))) return 0;
        b_lean_obj_arg u = lean_ctor_get(p, 0), v = lean_ctor_get(r, 0);
        if (!same_bytes(lean_ctor_get(u, 0), lean_ctor_get(v, 0)) ||
            !same_bytes(lean_ctor_get(u, 1), lean_ctor_get(v, 1)))
            return 0;
    }
    return 1;
}

static lean_object *eliminate(b_lean_obj_arg F, unsigned tag, uint64_t columns, b_lean_obj_arg rs,
                              b_lean_obj_arg ts, uint64_t budget, int independent, int level) {
    xg_forced = level;
    lean_object *c = lean_uint64_to_nat(columns), *b = lean_uint64_to_nat(budget);
    lean_object *r = lean_hex_groebner_extension_eliminate_packed(F, (uint8_t)tag, c, rs, ts, b,
                                                                  (uint8_t)independent);
    lean_dec(c); lean_dec(b);
    return r;
}

static unsigned checked = 0, grouped_rows = 0;

static void check(lean_object *F, uint64_t q, unsigned tag, int byte_lanes) {
    unsigned width = tag == 0 ? 1 : tag == 1 ? 2 : 4;
    int levels = byte_lanes ? xg_byte_level() : xg_word_level();
    for (unsigned trial = 0; trial < 40; trial++) {
        uint64_t columns = 8 + below(300);
        unsigned density = 2 + (unsigned)below(20);
        lean_object *rs = lean_mk_empty_array(), *ts = lean_mk_empty_array();
        for (uint64_t c = 0; c < columns; c++)
            if (below(100) < 45) rs = lean_array_push(rs, random_row(c + 1, columns, c, q, density, width));
        size_t nt = 1 + below(trial % 4 == 0 ? 150 : 40);
        for (size_t i = 0; i < nt; i++) {
            uint64_t from = below(columns);
            ts = lean_array_push(ts, below(10) == 0 ? row(NULL, NULL, 0, width)
                                                    : random_row(from, columns, columns, q,
                                                                 density + 10, width));
        }
        int independent = (int)below(2);
        lean_object *reference = eliminate(F, tag, columns, rs, ts, UINT64_MAX, independent, 0);
        assert(!lean_is_scalar(reference));
        uint64_t work = lean_uint64_of_nat(lean_ctor_get(lean_ctor_get(reference, 0), 1));
        grouped_rows += (unsigned)lean_array_size(lean_ctor_get(lean_ctor_get(reference, 0), 0));
        uint64_t budgets[] = {UINT64_MAX, work, work ? work - 1 : 0, work / 2};
        for (unsigned bi = 0; bi < 4; bi++) {
            lean_object *expected = bi == 0 ? (lean_inc(reference), reference)
                : eliminate(F, tag, columns, rs, ts, budgets[bi], independent, 0);
            for (int level = 1; level <= levels; level++) {
                lean_object *got = eliminate(F, tag, columns, rs, ts, budgets[bi], independent, level);
                if (!same(expected, got)) {
                    fprintf(stderr, "mismatch: q=%llu tag=%u level=%d trial=%u budget=%u\n",
                            (unsigned long long)q, tag, level, trial, bi);
                    exit(1);
                }
                lean_dec(got);
                checked++;
            }
            lean_dec(expected);
        }
        lean_dec(reference); lean_dec(rs); lean_dec(ts);
    }
}

/* The residue row update against 128-bit reference arithmetic: from cells
   anywhere in [0, 2p), including 0, p - 1, p and 2p - 1, every updated cell is
   again in [0, 2p) and congruent to the cell plus c * v, at primes from 3 to
   the largest below 2^62, with multipliers and row codes at the extremes. */
static unsigned prime_checks = 0;
static uint64_t edge(uint64_t p, uint64_t top) {
    switch (below(6)) {
    case 0: return 1 % top;
    case 1: return top - 1;
    case 2: return top > 2 ? top - 2 : 0;
    case 3: return p < top ? p : 0;
    default: return below(top);
    }
}
static void check_prime_update(void) {
    static const uint64_t primes[] = {2, 3, 65537, UINT64_C(2147483659), UINT64_C(4294967311),
        UINT64_C(2305843009213693951), UINT64_C(4611686018427387847)};
    enum { COLS = 48 };
    uint64_t acc[COLS], base[COLS], vals[COLS];
    uint32_t cols[COLS];
    for (unsigned i = 0; i < sizeof(primes) / sizeof(primes[0]); i++) {
        uint64_t p = primes[i];
        for (unsigned round = 0; round < 20000; round++) {
            size_t len = 1;
            for (uint32_t col = (uint32_t)below(3); col < COLS && len < COLS; col += 1 + (uint32_t)below(3)) {
                cols[len] = col;
                uint64_t v = edge(p, p);
                vals[len++] = v ? v : 1;
            }
            for (unsigned k = 0; k < COLS; k++) base[k] = acc[k] = edge(p, 2 * p);
            uint64_t c = edge(p, p);
            if (!c) c = p - 1;
            prime_update(acc, cols, vals, len, c, p);
            for (unsigned k = 0; k < COLS; k++) {
                uint64_t want = base[k];
                int hit = 0;
                for (size_t j = 1; j < len; j++)
                    if (cols[j] == k) { want = (uint64_t)(((u128)base[k] + (u128)c * vals[j]) % p); hit = 1; }
                if (!hit) { assert(acc[k] == base[k]); continue; }
                assert(acc[k] < 2 * p && acc[k] % p == want);
            }
            prime_checks++;
        }
        /* Inversion is a^(p-2) mod p. */
        for (uint64_t a = 1; a < 50 && a < p; a++) assert(prime_mul(prime_inv(a, p), a, p) == 1);
        assert(prime_mul(prime_inv(p - 1, p), p - 1, p) == 1);
    }
}

int main(void) {
    lean_initialize_runtime_module();
    check_prime_update();
    static const unsigned polys[] = {0, 0x3, 0x7, 0xb, 0x13, 0x25, 0x43, 0x83, 0x11d};
    for (unsigned bits = 1; bits <= 8; bits++) {
        lean_object *F = table_field(bits, polys[bits]);
        check(F, UINT64_C(1) << bits, 0, 1);
        check(F, UINT64_C(1) << bits, 1, 1);
        lean_dec(F);
    }
    /* Tables above 256 codes keep the sequential path. */
    lean_object *F9 = table_field(9, 0x211);
    check(F9, 512, 1, 1);
    lean_dec(F9);
    static const struct { unsigned n; uint64_t irr; unsigned tag; } words[] = {
        {1, 1, 0}, {8, 0x1b, 0}, {13, 0x1b, 1}, {16, 0x2b, 1}, {16, 0x2b, 2}, {24, 0x87, 2},
        {32, 0x8d, 2}};
    for (unsigned i = 0; i < sizeof(words) / sizeof(words[0]); i++) {
        lean_object *F = binary_field(words[i].n, words[i].irr);
        check(F, UINT64_C(1) << words[i].n, words[i].tag, 0);
        lean_dec(F);
    }
    printf("residue updates: %u checks\n", prime_checks);
    printf("extension group: %u comparisons over %u rows, byte level %d, word level %d\n",
           checked, grouped_rows, xg_byte_level(), xg_word_level());
    return 0;
}
