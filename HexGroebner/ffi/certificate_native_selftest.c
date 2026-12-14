/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Certificate replay (`replay.c`), quotient combination (`combination.c`) and
   S-polynomial division (`divide.c`) against a dense reference, linked to the
   Lean runtime so that the entry points parse real Lean lists, arrays and
   natural numbers. Random derivations
   and combinations over small boxes of exponents must give the dense answer
   and term counts; perturbed targets must be rejected; every cap below a
   call's exact cost must refuse and every cap from it on must succeed, which
   exercises every early exit; malformed inputs (noncanonical or reordered
   terms, residues at or above p, wrong arities, exponents at 2^31, products
   past 2^31, bad references and big natural numbers) must give none. Build
   under ASan/UBSan to check scratch ownership and bounds. The Lean
   conformance modules check agreement with the Lean specifications. */
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <assert.h>
#include <lean/lean.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
void lean_initialize_runtime_module(void);
lean_obj_res lean_hex_groebner_replay(b_lean_obj_arg p, b_lean_obj_arg n, b_lean_obj_arg generators,
    b_lean_obj_arg nodes, b_lean_obj_arg roots, b_lean_obj_arg targets, b_lean_obj_arg cap);
lean_obj_res lean_hex_groebner_combination(b_lean_obj_arg p, b_lean_obj_arg n, b_lean_obj_arg basis,
    b_lean_obj_arg quotients, b_lean_obj_arg target);
lean_obj_res lean_hex_groebner_combinations(b_lean_obj_arg p, b_lean_obj_arg n, b_lean_obj_arg basis,
    b_lean_obj_arg rows);
lean_obj_res lean_hex_groebner_divides(b_lean_obj_arg p, b_lean_obj_arg n, b_lean_obj_arg order,
    b_lean_obj_arg basis, b_lean_obj_arg entries, b_lean_obj_arg caps);

static uint64_t state = UINT64_C(0x9e3779b97f4a7c15);
static uint64_t next(void) {
    state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state;
}

/* Dense polynomials in at most three variables, every exponent below B. */
#define B 8
#define CELLS (B * B * B)
typedef struct { uint64_t c[CELLS]; unsigned deg[3]; } dense_t;
static size_t cells(size_t n) { size_t k = 1; for (size_t j = 0; j < n; j++) k *= B; return k; }
static void exps_of(size_t n, size_t i, unsigned *e) {
    for (size_t j = n; j-- > 0;) { e[j] = i % B; i /= B; }
}
static size_t terms(const dense_t *f, size_t n) {
    size_t t = 0; for (size_t i = 0; i < cells(n); i++) t += f->c[i] != 0; return t;
}

static lean_object *cons(lean_object *h, lean_object *t) {
    lean_object *o = lean_alloc_ctor(1, 2, 0); lean_ctor_set(o, 0, h); lean_ctor_set(o, 1, t); return o;
}
static lean_object *pair(lean_object *a, lean_object *b) {
    lean_object *o = lean_alloc_ctor(0, 2, 0); lean_ctor_set(o, 0, a); lean_ctor_set(o, 1, b); return o;
}
static lean_object *exps(size_t n, const unsigned *e) {
    lean_object *l = lean_box(0);
    for (size_t j = n; j-- > 0;) l = cons(lean_box(e[j]), l);
    return l;
}
/* Canonical descending-lex term list, every exponent raised by `offset`;
ascending cells consed onto the front. */
static lean_object *poly_at(const dense_t *f, size_t n, unsigned offset) {
    lean_object *l = lean_box(0); unsigned e[3];
    for (size_t i = 0; i < cells(n); i++) if (f->c[i]) {
        exps_of(n, i, e); for (size_t j = 0; j < n; j++) e[j] += offset;
        l = cons(pair(exps(n, e), lean_box(f->c[i])), l);
    }
    return l;
}
static lean_object *poly(const dense_t *f, size_t n) { return poly_at(f, n, 0); }
static lean_object *node(unsigned tag, lean_object *a, lean_object *b) {
    if (tag == 0) return lean_box(0);
    lean_object *o = lean_alloc_ctor(tag, tag == 1 ? 1 : 2, 0);
    lean_ctor_set(o, 0, a); if (tag != 1) lean_ctor_set(o, 1, b);
    return o;
}
static lean_object *reverse(lean_object *l) {
    lean_object *r = lean_box(0);
    while (!lean_is_scalar(l)) {
        lean_object *h = lean_ctor_get(l, 0), *t = lean_ctor_get(l, 1);
        lean_inc(h); lean_inc(t); lean_dec(l); r = cons(h, r); l = t;
    }
    return r;
}

static void random_dense(dense_t *f, size_t n, uint64_t p, unsigned maxdeg, unsigned density) {
    memset(f, 0, sizeof *f); unsigned e[3];
    for (size_t i = 0; i < cells(n); i++) {
        exps_of(n, i, e); int fits = 1;
        for (size_t j = 0; j < n; j++) fits &= e[j] <= maxdeg;
        if (fits && next() % density == 0) f->c[i] = next() % (p - 1) + 1;
    }
    for (size_t j = 0; j < 3; j++) f->deg[j] = j < n ? maxdeg : 0;
}
static void dense_add(dense_t *r, const dense_t *a, const dense_t *b, size_t n, uint64_t p) {
    for (size_t i = 0; i < cells(n); i++) r->c[i] = (a->c[i] + b->c[i]) % p;
    for (size_t j = 0; j < 3; j++) r->deg[j] = a->deg[j] > b->deg[j] ? a->deg[j] : b->deg[j];
}
static void dense_mul(dense_t *r, const dense_t *a, const dense_t *b, size_t n, uint64_t p) {
    dense_t t; memset(&t, 0, sizeof t); unsigned ea[3], eb[3];
    for (size_t i = 0; i < cells(n); i++) if (a->c[i]) for (size_t k = 0; k < cells(n); k++) if (b->c[k]) {
        exps_of(n, i, ea); exps_of(n, k, eb); size_t idx = 0;
        for (size_t j = 0; j < n; j++) { assert(ea[j] + eb[j] < B); idx = idx * B + ea[j] + eb[j]; }
        t.c[idx] = (t.c[idx] + a->c[i] * b->c[k]) % p;
    }
    for (size_t j = 0; j < 3; j++) t.deg[j] = a->deg[j] + b->deg[j];
    *r = t;
}

typedef struct { lean_object *gens, *nodes, *roots, *targets; size_t count; } derivation_t;

/* Returns the answer, or -1 for none; fills the term counts on success. */
static int replay(uint64_t p, size_t n, const derivation_t *d, lean_object *cap, size_t *lens) {
    lean_object *pn = lean_box(p), *nn = lean_box(n);
    lean_object *r = lean_hex_groebner_replay(pn, nn, d->gens, d->nodes, d->roots, d->targets, cap);
    int answer = -1;
    if (!lean_is_scalar(r)) {
        lean_object *t = lean_ctor_get(r, 0), *arrays = lean_ctor_get(t, 1);
        answer = (int)lean_unbox(lean_ctor_get(t, 0));
        lean_object *sizes = lean_ctor_get(arrays, 0), *widths = lean_ctor_get(arrays, 1);
        assert(lean_array_size(sizes) == d->count && lean_array_size(widths) == d->count);
        if (lens) for (size_t k = 0; k < d->count; k++) lens[k] = lean_unbox(lean_array_get_core(sizes, k));
    }
    lean_dec(r); return answer;
}
static int replay_cap(uint64_t p, size_t n, const derivation_t *d, uint64_t cap) {
    lean_object *c = lean_uint64_to_nat(cap); int a = replay(p, n, d, c, NULL); lean_dec(c); return a;
}
/* Smallest cap with an answer; every cap below refuses and every cap above agrees. */
static uint64_t exact_cost(uint64_t p, size_t n, const derivation_t *d, int answer) {
    uint64_t lo = 0, hi = UINT64_C(1) << 40;
    assert(replay_cap(p, n, d, hi) == answer);
    while (lo < hi) { uint64_t mid = lo + (hi - lo) / 2; if (replay_cap(p, n, d, mid) >= 0) hi = mid; else lo = mid + 1; }
    assert(lo > 0 && replay_cap(p, n, d, lo - 1) == -1 && replay_cap(p, n, d, lo) == answer);
    for (unsigned i = 0; i < 8; i++) {
        uint64_t c = next() % (2 * lo + 1);
        assert(replay_cap(p, n, d, c) == (c >= lo ? answer : -1));
    }
    return lo;
}

static uint64_t checks = 0;
static void replay_trial(uint64_t p, size_t n) {
    size_t gc = 1 + next() % 3, count = 1 + next() % 24;
    dense_t *vals = malloc(count * sizeof(dense_t)), gens[3];
    lean_object *ga = lean_alloc_array(0, gc);
    for (size_t i = 0; i < gc; i++) {
        random_dense(&gens[i], n, p, next() % 3, 1 + next() % 4); ga = lean_array_push(ga, poly(&gens[i], n));
    }
    lean_object *nodes = lean_box(0);
    for (size_t k = 0; k < count; k++) {
        unsigned kind = k == 0 ? 1 : next() % 5;
        size_t a = k ? next() % k : 0, b = k ? next() % k : 0;
        if (kind == 4) {
            dense_t f; random_dense(&f, n, p, next() % 2, 2);
            int fits = 1; for (size_t j = 0; j < n; j++) fits &= vals[a].deg[j] + f.deg[j] < B;
            if (!fits) kind = 2; else {
                dense_mul(&vals[k], &f, &vals[a], n, p);
                nodes = cons(node(4, poly(&f, n), lean_box(a)), nodes); continue;
            }
        }
        if (kind == 0) { memset(&vals[k], 0, sizeof(dense_t)); nodes = cons(node(0, NULL, NULL), nodes); }
        else if (kind == 1) { size_t g = next() % gc; vals[k] = gens[g]; nodes = cons(node(1, lean_box(g), NULL), nodes); }
        else if (kind == 2) { dense_add(&vals[k], &vals[a], &vals[b], n, p); nodes = cons(node(2, lean_box(a), lean_box(b)), nodes); }
        else {
            uint64_t c = next() % p; dense_t z; memset(&z, 0, sizeof z);
            for (size_t i = 0; i < cells(n); i++) z.c[i] = vals[a].c[i] * c % p;
            memcpy(z.deg, vals[a].deg, sizeof z.deg); vals[k] = z;
            nodes = cons(node(3, lean_box(c), lean_box(a)), nodes);
        }
    }
    nodes = reverse(nodes);
    size_t tc = next() % 4;
    lean_object *roots = lean_alloc_array(0, tc), *targets = lean_alloc_array(0, tc);
    size_t chosen[4];
    for (size_t i = 0; i < tc; i++) {
        chosen[i] = next() % count;
        roots = lean_array_push(roots, lean_box(chosen[i]));
        targets = lean_array_push(targets, poly(&vals[chosen[i]], n));
    }
    derivation_t d = { ga, nodes, roots, targets, count };
    size_t *lens = malloc(count * sizeof(size_t));
    lean_object *big = lean_uint64_to_nat(UINT64_MAX);
    assert(replay(p, n, &d, big, lens) == 1);
    for (size_t k = 0; k < count; k++) assert(lens[k] == terms(&vals[k], n));
    exact_cost(p, n, &d, 1);
    checks++;
    /* A perturbed target is a definite rejection at the same cost. */
    if (tc) {
        dense_t w = vals[chosen[0]]; w.c[next() % cells(n)] = next() % p;
        int differs = memcmp(w.c, vals[chosen[0]].c, sizeof w.c) != 0;
        lean_object *t2 = lean_alloc_array(0, tc);
        t2 = lean_array_push(t2, poly(&w, n));
        for (size_t i = 1; i < tc; i++) t2 = lean_array_push(t2, poly(&vals[chosen[i]], n));
        derivation_t e = { ga, nodes, roots, t2, count };
        assert(replay(p, n, &e, big, NULL) == !differs); checks++;
        lean_dec(t2);
        /* A root past the last node is a definite rejection. */
        lean_object *r2 = lean_alloc_array(0, tc);
        r2 = lean_array_push(r2, lean_box(count));
        for (size_t i = 1; i < tc; i++) r2 = lean_array_push(r2, lean_box(chosen[i]));
        derivation_t f = { ga, nodes, r2, targets, count };
        assert(replay(p, n, &f, big, NULL) == 0); checks++;
        lean_dec(r2);
    }
    /* A forward reference is unsupported. */
    lean_inc(nodes);
    lean_object *bad = reverse(cons(node(2, lean_box(count), lean_box(0)), reverse(nodes)));
    derivation_t g = { ga, bad, roots, targets, count + 1 };
    assert(replay(p, n, &g, big, NULL) == -1); checks++;
    lean_dec(bad);
    lean_dec(big); free(lens); free(vals);
    lean_dec(ga); lean_dec(nodes); lean_dec(roots); lean_dec(targets);
}

/* One-node derivations returning none for malformed data. */
static void expect_none(uint64_t p, size_t n, lean_object *gen, lean_object *nd) {
    lean_object *ga = lean_array_push(lean_alloc_array(0, 1), gen);
    lean_object *nodes = cons(node(1, lean_box(0), NULL), cons(nd, lean_box(0)));
    lean_object *roots = lean_alloc_array(0, 0), *targets = lean_alloc_array(0, 0);
    derivation_t d = { ga, nodes, roots, targets, 2 };
    lean_object *big = lean_uint64_to_nat(UINT64_MAX);
    assert(replay(p, n, &d, big, NULL) == -1); checks++;
    lean_dec(big); lean_dec(ga); lean_dec(nodes); lean_dec(roots); lean_dec(targets);
}
static lean_object *term(unsigned e0, unsigned e1, lean_object *c) {
    unsigned e[2] = { e0, e1 }; return pair(exps(2, e), c);
}
static lean_object *one_term(unsigned e0, unsigned e1, uint64_t c) {
    return cons(term(e0, e1, lean_box(c)), lean_box(0));
}
static void malformed(void) {
    uint64_t p = 7; lean_object *x = one_term(1, 0, 1);
    /* Noncanonical generators: ascending order, zero and residue p, wrong arity, big exponent. */
    expect_none(p, 2, cons(term(0, 1, lean_box(1)), one_term(1, 0, 1)), lean_box(0));
    expect_none(p, 2, one_term(1, 0, 0), lean_box(0));
    expect_none(p, 2, one_term(1, 0, 7), lean_box(0));
    { unsigned e[3] = { 1, 0, 0 };
      expect_none(p, 2, cons(pair(exps(3, e), lean_box(1)), lean_box(0)), lean_box(0)); }
    expect_none(p, 2, one_term(UINT32_C(2147483648), 0, 1), lean_box(0));
    expect_none(p, 2, cons(term(1, 0, lean_uint64_to_nat(UINT64_MAX)), lean_box(0)), lean_box(0));
    { lean_object *e = cons(lean_uint64_to_nat(UINT64_MAX), cons(lean_box(0), lean_box(0)));
      expect_none(p, 2, cons(pair(e, lean_box(1)), lean_box(0)), lean_box(0)); }
    /* Bad nodes: scalar at p or big, references to the current node or big, a generator past the array. */
    lean_inc(x); expect_none(p, 2, x, node(3, lean_box(7), lean_box(0)));
    lean_inc(x); expect_none(p, 2, x, node(3, lean_uint64_to_nat(UINT64_MAX), lean_box(0)));
    lean_inc(x); expect_none(p, 2, x, node(2, lean_box(0), lean_box(1)));
    lean_inc(x); expect_none(p, 2, x, node(2, lean_box(0), lean_uint64_to_nat(UINT64_MAX)));
    lean_inc(x); expect_none(p, 2, x, node(1, lean_box(1), NULL));
    lean_inc(x); expect_none(p, 2, x, node(4, one_term(1, 0, 8), lean_box(0)));
    /* A product exponent past 2^31 - 1. */
    expect_none(p, 2, one_term(UINT32_C(1) << 30, 0, 1), node(4, one_term(UINT32_C(1) << 30, 0, 1), lean_box(0)));
    /* Unsupported moduli and arities. */
    lean_inc(x); expect_none(1, 2, x, lean_box(0));
    lean_inc(x); expect_none(UINT64_C(4294967296), 2, x, lean_box(0));
    lean_dec(x);
    /* Root and target counts differ. */
    lean_object *ga = lean_alloc_array(0, 0), *nodes = cons(lean_box(0), lean_box(0));
    lean_object *roots = lean_array_push(lean_alloc_array(0, 1), lean_box(0)), *targets = lean_alloc_array(0, 0);
    derivation_t d = { ga, nodes, roots, targets, 1 };
    lean_object *big = lean_uint64_to_nat(UINT64_MAX);
    assert(replay(p, 2, &d, big, NULL) == -1); checks++;
    lean_dec(big); lean_dec(ga); lean_dec(nodes); lean_dec(roots); lean_dec(targets);
}

/* Combination: answer, or -1 for none. */
static int combination(uint64_t p, size_t n, b_lean_obj_arg basis, b_lean_obj_arg quotients, b_lean_obj_arg target) {
    lean_object *r = lean_hex_groebner_combination(lean_box(p), lean_box(n), basis, quotients, target);
    int a = lean_is_scalar(r) ? -1 : (int)lean_unbox(lean_ctor_get(r, 0));
    lean_dec(r); return a;
}
static void combination_trial(uint64_t p, size_t n) {
    size_t bc = 1 + next() % 4, qc = next() % 5;
    dense_t basis[4], sum; memset(&sum, 0, sizeof sum);
    lean_object *ba = lean_alloc_array(0, bc), *qs = lean_box(0);
    for (size_t i = 0; i < bc; i++) { random_dense(&basis[i], n, p, next() % 4, 1 + next() % 3); ba = lean_array_push(ba, poly(&basis[i], n)); }
    for (size_t e = 0; e < qc; e++) {
        size_t k = next() % bc; dense_t q, prod; random_dense(&q, n, p, next() % 4, 1 + next() % 3);
        dense_mul(&prod, &q, &basis[k], n, p); dense_add(&sum, &sum, &prod, n, p);
        qs = cons(pair(lean_box(k), poly(&q, n)), qs);
    }
    lean_object *t = poly(&sum, n);
    assert(combination(p, n, ba, qs, t) == 1); checks++;
    dense_t w = sum; w.c[next() % cells(n)] = next() % p;
    int differs = memcmp(w.c, sum.c, sizeof w.c) != 0;
    lean_object *t2 = poly(&w, n);
    assert(combination(p, n, ba, qs, t2) == !differs); checks++;
    lean_object *bad = cons(pair(lean_box(bc), lean_box(0)), qs);
    lean_inc(qs);
    assert(combination(p, n, ba, bad, t) == -1); checks++;
    lean_object *noncanon = cons(term(0, 0, lean_box(p)), lean_box(0));
    if (n == 2) { assert(combination(p, n, ba, qs, noncanon) == -1); checks++; }
    lean_dec(noncanon); lean_dec(bad); lean_dec(t2); lean_dec(t); lean_dec(qs); lean_dec(ba);
}

/* Batched rows over one basis against the single-row provider and the dense
answer. With n = 3, an offset of 2^20 on every operand exponent leaves the
packed range (21-bit fields), so those batches use the general table; one
extra row's target always leaves it. Any malformed row makes the batch none. */
static lean_object *combinations(uint64_t p, size_t n, b_lean_obj_arg basis, b_lean_obj_arg rows) {
    return lean_hex_groebner_combinations(lean_box(p), lean_box(n), basis, rows);
}
static void batch_trial(uint64_t p, size_t n) {
    size_t bc = 1 + next() % 4, rc = next() % 6;
    unsigned offset = n == 3 && next() % 2 ? 1u << 20 : 0;
    dense_t basis[4];
    lean_object *ba = lean_alloc_array(0, bc), *rows = lean_box(0);
    for (size_t i = 0; i < bc; i++) {
        random_dense(&basis[i], n, p, next() % 4, 1 + next() % 3); ba = lean_array_push(ba, poly_at(&basis[i], n, offset));
    }
    int expected[8];
    for (size_t r = 0; r < rc; r++) {
        size_t qc = next() % 5; dense_t sum; memset(&sum, 0, sizeof sum);
        lean_object *qs = lean_box(0);
        for (size_t e = 0; e < qc; e++) {
            size_t k = next() % bc; dense_t q, prod; random_dense(&q, n, p, next() % 4, 1 + next() % 3);
            dense_mul(&prod, &q, &basis[k], n, p); dense_add(&sum, &sum, &prod, n, p);
            qs = cons(pair(lean_box(k), poly_at(&q, n, offset)), qs);
        }
        dense_t w = sum;
        if (next() % 2) w.c[next() % cells(n)] = next() % p;
        expected[r] = memcmp(w.c, sum.c, sizeof w.c) == 0;
        rows = cons(pair(qs, poly_at(&w, n, 2 * offset)), rows);
    }
    if (n >= 1 && next() % 2) {
        /* A target term beyond every packed field: never matched. */
        unsigned e[3] = { (1u << 30) + 7, 0, 0 };
        lean_object *t = cons(pair(exps(n, e), lean_box(1)), lean_box(0));
        rows = cons(pair(lean_box(0), t), rows);
        expected[rc++] = 0;
    }
    /* Rows were consed in reverse; restore the generation order, extra row last. */
    rows = reverse(rows);
    lean_object *res = combinations(p, n, ba, rows);
    assert(!lean_is_scalar(res)); checks++;
    lean_object *l = lean_ctor_get(res, 0), *row = rows;
    for (size_t r = 0; r < rc; r++, l = lean_ctor_get(l, 1), row = lean_ctor_get(row, 1)) {
        assert(!lean_is_scalar(l));
        int answer = (int)lean_unbox(lean_ctor_get(l, 0));
        b_lean_obj_arg cell = lean_ctor_get(row, 0);
        assert(answer == expected[r]);
        assert(answer == combination(p, n, ba, lean_ctor_get(cell, 0), lean_ctor_get(cell, 1)));
        checks++;
    }
    assert(lean_is_scalar(l));
    lean_dec(res);
    /* One malformed row anywhere makes the batch none. */
    lean_object *bad = cons(pair(cons(pair(lean_box(bc), lean_box(0)), lean_box(0)), lean_box(0)), lean_box(0));
    lean_inc(rows);
    lean_object *mixed = next() % 2 ? cons(lean_ctor_get(bad, 0), rows) : reverse(cons(lean_ctor_get(bad, 0), reverse(rows)));
    lean_inc(lean_ctor_get(bad, 0));
    lean_object *res2 = combinations(p, n, ba, mixed);
    assert(lean_is_scalar(res2)); checks++;
    lean_dec(mixed); lean_dec(bad); lean_dec(rows); lean_dec(ba);
}

/* Every answer of a batch, or -1 for none. */
static void batch_answers(uint64_t p, size_t n, b_lean_obj_arg basis, b_lean_obj_arg rows, int *out, size_t count) {
    lean_object *res = combinations(p, n, basis, rows);
    if (lean_is_scalar(res)) { for (size_t i = 0; i < count; i++) out[i] = -1; return; }
    lean_object *l = lean_ctor_get(res, 0);
    for (size_t i = 0; i < count; i++, l = lean_ctor_get(l, 1)) { assert(!lean_is_scalar(l)); out[i] = (int)lean_unbox(lean_ctor_get(l, 0)); }
    assert(lean_is_scalar(l));
    lean_dec(res);
}
static lean_object *term_n(size_t n, const unsigned *e, uint64_t c) { return pair(exps(n, e), lean_uint64_to_nat(c)); }

/* Boundaries: table growth past the 65536-product sizing, more entries than
   the initial entry buffer, lazy reduction near 2^32, the 32/33-variable
   packing boundary and empty batches outside the supported moduli. */
static void batch_boundaries(void) {
    /* x-only q times y-only g: 360 * 360 distinct products, in both paths. */
    for (int general = 0; general < 2; general++) {
        size_t n = general ? 3 : 2; unsigned off = general ? 1u << 20 : 0;
        uint64_t p = 32003; size_t m = 360;
        lean_object *g = lean_box(0), *q = lean_box(0), *t = lean_box(0);
        for (size_t b = 0; b < m; b++) { unsigned e[3] = { off, (unsigned)b + off, off }; g = cons(term_n(n, e, b % 7 + 1), g); }
        for (size_t a = 0; a < m; a++) { unsigned e[3] = { (unsigned)a + off, off, off }; q = cons(term_n(n, e, a % 5 + 1), q); }
        for (size_t a = 0; a < m; a++) for (size_t b = 0; b < m; b++) {
            unsigned e[3] = { (unsigned)a + 2 * off, (unsigned)b + 2 * off, 2 * off };
            t = cons(term_n(n, e, (uint64_t)(a % 5 + 1) * (b % 7 + 1) % p), t);
        }
        /* Lists were consed ascending, so they are descending lex. */
        lean_object *basis = lean_array_push(lean_alloc_array(0, 1), g);
        lean_object *qs = cons(pair(lean_box(0), q), lean_box(0));
        lean_inc(qs); lean_inc(t);
        lean_object *rows = cons(pair(qs, t), lean_box(0));
        lean_object *t2 = cons(pair(exps(n, (unsigned[]){ (1u << 30), 0, 0 }), lean_box(1)), t);
        rows = cons(pair(qs, t2), rows);
        int ans[2]; batch_answers(p, n, basis, rows, ans, 2);
        assert(ans[0] == 0 && ans[1] == 1); checks++;
        lean_dec(rows); lean_dec(basis);
    }
    /* Forty entries in one row, and five products (p-1)^2 at one key. */
    {
        uint64_t p = UINT64_C(4294967291); size_t n = 1; unsigned z[1] = { 0 };
        lean_object *basis = lean_array_push(lean_alloc_array(0, 1), cons(term_n(n, z, p - 1), lean_box(0)));
        for (size_t count = 5; count <= 40; count += 35) {
            lean_object *qs = lean_box(0);
            for (size_t i = 0; i < count; i++) qs = cons(pair(lean_box(0), cons(term_n(n, z, p - 1), lean_box(0))), qs);
            lean_inc(qs);
            lean_object *good = cons(term_n(n, z, count % p), lean_box(0));
            lean_object *rows = cons(pair(qs, good), cons(pair(qs, cons(term_n(n, z, count + 1), lean_box(0))), lean_box(0)));
            int ans[2]; batch_answers(p, n, basis, rows, ans, 2);
            assert(ans[0] == 1 && ans[1] == 0); checks++;
            b_lean_obj_arg r0 = lean_ctor_get(rows, 0);
            assert(combination(p, n, basis, lean_ctor_get(r0, 0), lean_ctor_get(r0, 1)) == 1); checks++;
            lean_dec(rows);
        }
        lean_dec(basis);
    }
    /* 32 variables pack 2-bit fields (operands at most 1, targets at most 2); 33 do not. */
    for (size_t n = 32; n <= 33; n++) for (unsigned e = 1; e <= 2; e++) {
        unsigned ex[33], ex2[33]; for (size_t j = 0; j < 33; j++) { ex[j] = j % 2 ? e : 0; ex2[j] = 2 * ex[j]; }
        uint64_t p = 7;
        lean_object *basis = lean_array_push(lean_alloc_array(0, 1), cons(term_n(n, ex, 3), lean_box(0)));
        lean_object *qs = cons(pair(lean_box(0), cons(term_n(n, ex, 2), lean_box(0))), lean_box(0));
        lean_inc(qs);
        lean_object *rows = cons(pair(qs, cons(term_n(n, ex2, 6), lean_box(0))),
            cons(pair(qs, cons(term_n(n, ex2, 5), lean_box(0))), lean_box(0)));
        int ans[2]; batch_answers(p, n, basis, rows, ans, 2);
        assert(ans[0] == 1 && ans[1] == 0); checks++;
        lean_dec(rows); lean_dec(basis);
    }
    /* Empty batches are supported for every modulus and arity. */
    lean_object *empty = lean_alloc_array(0, 0);
    uint64_t moduli[] = { 0, 1, UINT64_C(4294967296) };
    for (unsigned i = 0; i < 3; i++) {
        lean_object *r = combinations(moduli[i], 2, empty, lean_box(0));
        assert(!lean_is_scalar(r) && lean_is_scalar(lean_ctor_get(r, 0))); lean_dec(r); checks++;
    }
    lean_object *big = lean_uint64_to_nat(UINT64_MAX);
    lean_object *r = lean_hex_groebner_combinations(big, lean_box(5000), empty, lean_box(0));
    assert(!lean_is_scalar(r)); lean_dec(r); lean_dec(big); lean_dec(empty); checks++;
}

/* Refusals after partial work: a member failing after another member parsed;
   a decided row followed by a row whose twenty-first entry is malformed; and a
   row switching from packed to general keys after one quotient packed. */
static void batch_refusals(void) {
    uint64_t p = 7; size_t n = 1; unsigned z[1] = { 0 }, x[1] = { 1 };
    {
        lean_object *basis = lean_array_push(lean_alloc_array(0, 2), cons(term_n(n, x, 1), lean_box(0)));
        basis = lean_array_push(basis, cons(term_n(n, x, 7), lean_box(0)));
        lean_object *row0 = pair(cons(pair(lean_box(0), cons(term_n(n, z, 2), lean_box(0))), lean_box(0)),
            cons(term_n(n, x, 2), lean_box(0)));
        lean_object *row1 = pair(cons(pair(lean_box(1), cons(term_n(n, z, 1), lean_box(0))), lean_box(0)), lean_box(0));
        lean_object *rows = cons(row0, cons(row1, lean_box(0)));
        lean_object *r = combinations(p, n, basis, rows);
        assert(lean_is_scalar(r)); checks++;
        lean_dec(rows); lean_dec(basis);
    }
    {
        lean_object *basis = lean_array_push(lean_alloc_array(0, 1), cons(term_n(n, x, 1), lean_box(0)));
        lean_object *qs = cons(pair(lean_box(0), cons(term_n(n, z, 7), lean_box(0))), lean_box(0));
        for (unsigned i = 0; i < 20; i++) qs = cons(pair(lean_box(0), cons(term_n(n, z, 1), lean_box(0))), qs);
        lean_object *row0 = pair(cons(pair(lean_box(0), cons(term_n(n, z, 3), lean_box(0))), lean_box(0)),
            cons(term_n(n, x, 3), lean_box(0)));
        lean_object *rows = cons(row0, cons(pair(qs, lean_box(0)), lean_box(0)));
        lean_object *r = combinations(p, n, basis, rows);
        assert(lean_is_scalar(r)); checks++;
        lean_dec(rows); lean_dec(basis);
    }
    {
        /* n = 3 packs 21-bit fields, operands below 2^20. */
        size_t m = 3; unsigned g[3] = { 1, 0, 0 }, q1[3] = { 0, 1, 0 }, q2[3] = { 1u << 20, 0, 0 };
        unsigned t1[3] = { (1u << 20) + 1, 0, 0 }, t2[3] = { 1, 1, 0 };
        lean_object *basis = lean_array_push(lean_alloc_array(0, 1), cons(term_n(m, g, 1), lean_box(0)));
        lean_object *qs = cons(pair(lean_box(0), cons(term_n(m, q1, 2), lean_box(0))),
            cons(pair(lean_box(0), cons(term_n(m, q2, 3), lean_box(0))), lean_box(0)));
        lean_inc(qs);
        lean_object *good = cons(term_n(m, t1, 3), cons(term_n(m, t2, 2), lean_box(0)));
        lean_object *bad = cons(term_n(m, t1, 3), cons(term_n(m, t2, 4), lean_box(0)));
        lean_object *rows = cons(pair(qs, good), cons(pair(qs, bad), lean_box(0)));
        int ans[2]; batch_answers(p, m, basis, rows, ans, 2);
        assert(ans[0] == 1 && ans[1] == 0); checks++;
        b_lean_obj_arg r0 = lean_ctor_get(rows, 0);
        assert(combination(p, m, basis, lean_ctor_get(r0, 0), lean_ctor_get(r0, 1)) == 1); checks++;
        lean_dec(rows); lean_dec(basis);
    }
}

/* Divisions against a dense reference: graded comparison of cells, the
largest nonzero cell reduced by the first member whose head divides it. Members
have total degree at most 3, so every formed monomial stays in the box. */
static int graded_cmp_cells(size_t n, size_t a, size_t b, int grevlex) {
    unsigned ea[3], eb[3]; exps_of(n, a, ea); exps_of(n, b, eb);
    unsigned da = 0, db = 0; for (size_t j = 0; j < n; j++) { da += ea[j]; db += eb[j]; }
    if (da != db) return da < db ? -1 : 1;
    if (!grevlex) { for (size_t j = 0; j < n; j++) if (ea[j] != eb[j]) return ea[j] < eb[j] ? -1 : 1; }
    else { for (size_t j = n; j-- > 0;) if (ea[j] != eb[j]) return ea[j] > eb[j] ? -1 : 1; }
    return 0;
}
static long dense_lead(const dense_t *f, size_t n, int grevlex) {
    long best = -1;
    for (size_t i = 0; i < cells(n); i++) if (f->c[i] && (best < 0 || graded_cmp_cells(n, i, (size_t)best, grevlex) > 0)) best = (long)i;
    return best;
}
static uint64_t inverse(uint64_t c, uint64_t p) {
    uint64_t r = 1, b = c % p, e = p - 2;
    while (e) { if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; }
    return r;
}
static size_t dense_terms(const dense_t *f, size_t n) {
    size_t t = 0;
    for (size_t c = 0; c < cells(n); c++) t += f->c[c] != 0;
    return t;
}
#define MAX_STEPS 4096
/* Whether S(i, j) divides to zero within `fuel` steps; `used` counts the
   steps, `touched` the terms of their reducers, `lens` records each and
   `fresh` the reducer terms at a monomial the division had not formed. */
static int divide_reference(const dense_t *g, size_t bc, size_t n, uint64_t p, int grevlex, size_t i, size_t j,
        size_t fuel, size_t *used, size_t *touched, size_t *lens, size_t *fresh) {
    static unsigned char seen[B * B * B];
    memset(seen, 0, sizeof seen);
    unsigned a[3], b[3], l[3], e[3], h[3];
    exps_of(n, (size_t)dense_lead(&g[i], n, grevlex), a); exps_of(n, (size_t)dense_lead(&g[j], n, grevlex), b);
    for (size_t x = 0; x < n; x++) l[x] = a[x] > b[x] ? a[x] : b[x];
    dense_t r; memset(&r, 0, sizeof r);
    for (size_t c = 0; c < cells(n); c++) {
        exps_of(n, c, e); size_t ia = 0, ib = 0;
        for (size_t x = 0; x < n; x++) { ia = ia * B + e[x] + l[x] - a[x]; ib = ib * B + e[x] + l[x] - b[x]; }
        if (g[i].c[c]) { r.c[ia] = (r.c[ia] + g[i].c[c]) % p; seen[ia] = 1; }
        if (g[j].c[c]) { r.c[ib] = (r.c[ib] + (p - g[j].c[c])) % p; seen[ib] = 1; }
    }
    *used = 0; *touched = 0;
    for (;;) {
        long m = dense_lead(&r, n, grevlex);
        if (m < 0) return 1;
        if (*used == fuel) return 0;
        exps_of(n, (size_t)m, e);
        size_t k = bc;
        for (size_t y = 0; y < bc && k == bc; y++) {
            exps_of(n, (size_t)dense_lead(&g[y], n, grevlex), h); int d = 1;
            for (size_t x = 0; x < n; x++) d &= h[x] <= e[x];
            if (d) k = y;
        }
        if (k == bc) return 0;
        assert(*used < MAX_STEPS);
        lens[*used] = dense_terms(&g[k], n);
        fresh[*used] = 0;
        *touched += lens[*used];
        exps_of(n, (size_t)dense_lead(&g[k], n, grevlex), h);
        uint64_t v = r.c[m];
        for (size_t c = 0; c < cells(n); c++) if (g[k].c[c]) {
            unsigned t[3]; exps_of(n, c, t); size_t idx = 0;
            for (size_t x = 0; x < n; x++) { assert(t[x] + e[x] - h[x] < B); idx = idx * B + t[x] + e[x] - h[x]; }
            r.c[idx] = (r.c[idx] + (p - v) * g[k].c[c]) % p;
            if (!seen[idx]) { seen[idx] = 1; fresh[*used]++; }
        }
        (*used)++;
        assert(r.c[m] == 0);
    }
}
/* `DivideCaps` from steps, pushes, work, bytes, stepWork, termWork,
   pushWork, termBytes, pushBytes. */
static lean_object *divides_caps(uint64_t p, size_t n, unsigned order, b_lean_obj_arg basis,
        b_lean_obj_arg entries, const uint64_t caps[9]) {
    lean_object *c = lean_alloc_ctor(0, 9, 0);
    for (unsigned x = 0; x < 9; x++) lean_ctor_set(c, x, lean_uint64_to_nat(caps[x]));
    lean_object *r = lean_hex_groebner_divides(lean_box(p), lean_box(n), lean_box(order), basis, entries, c);
    lean_dec(c);
    return r;
}
static lean_object *divides(uint64_t p, size_t n, unsigned order, b_lean_obj_arg basis, b_lean_obj_arg entries,
        uint64_t cap) {
    const uint64_t caps[9] = { cap, cap, UINT64_MAX, UINT64_MAX, 0, 0, 0, 0, 0 };
    return divides_caps(p, n, order, basis, entries, caps);
}
static void divide_trial(uint64_t p, size_t n, int grevlex) {
    size_t bc = 1 + next() % 4;
    dense_t g[4];
    lean_object *basis = lean_alloc_array(0, bc);
    for (size_t k = 0; k < bc; k++) {
        do {
            memset(&g[k], 0, sizeof g[k]); unsigned e[3];
            for (size_t c = 0; c < cells(n); c++) {
                exps_of(n, c, e); unsigned d = 0; for (size_t x = 0; x < n; x++) d += e[x];
                if (d <= 3 && next() % 3 == 0) g[k].c[c] = next() % (p - 1) + 1;
            }
        } while (dense_lead(&g[k], n, grevlex) < 0);
        uint64_t inv = inverse(g[k].c[dense_lead(&g[k], n, grevlex)], p);
        for (size_t c = 0; c < cells(n); c++) g[k].c[c] = g[k].c[c] * inv % p;
        basis = lean_array_push(basis, poly(&g[k], n));
    }
    lean_object *entries = lean_box(0);
    size_t count = 0, total = 0, terms = 0, pushes = 0; int expected[16];
    static size_t lens[16][MAX_STEPS], fresh[16][MAX_STEPS]; size_t steps_of[16];
    for (size_t i = bc; i-- > 0;) for (size_t j = bc; j-- > 0;) {
        size_t fuel = (size_t[]){ 0, 1, 2, 3, 10, 1000 }[next() % 6], used, touched;
        expected[count] = divide_reference(g, bc, n, p, grevlex, i, j, fuel, &used, &touched, lens[count],
            fresh[count]);
        for (size_t y = 0; y < used; y++) pushes += fresh[count][y];
        steps_of[count++] = used;
        total += used;
        terms += touched;
        entries = cons(pair(lean_box(i), pair(lean_box(j), lean_box(fuel))), entries);
    }
    /* Entries were consed in reverse, so the expected answers run backwards. */
    lean_object *r0;
    /* Every step, push, work and byte cap around the totals, at rates 5 per
       step, 3 per term and 7 per push of work and 2 per term and 11 per push
       of bytes: a cap exceeded stops the batch before the step that would
       exceed it, reporting the counts taken (entries run in list order, the
       reverse of `expected`). */
    uint64_t cost = 5 * total + 3 * terms + 7 * pushes, bytes = 2 * terms + 11 * pushes;
    for (uint64_t cap = total ? total - 1 : 0; cap <= total + 1; cap++)
    for (uint64_t pcap = pushes ? pushes - 1 : 0; pcap <= pushes + 1; pcap++)
    for (uint64_t work = cost ? cost - 1 : 0; work <= cost + 1; work++)
    for (uint64_t bcap = bytes ? bytes - 1 : 0; bcap <= bytes + 1; bcap++) {
        const uint64_t caps[9] = { cap, pcap, work, bcap, 5, 3, 7, 2, 11 };
        lean_object *r = divides_caps(p, n, 1 + grevlex, basis, entries, caps);
        assert(!lean_is_scalar(r));
        lean_object *payload = lean_ctor_get(r, 0);
        if (cap < total || pcap < pushes || work < cost || bcap < bytes) {
            size_t s = 0, t = 0, f = 0, reason = 4;
            for (size_t x = count; x-- > 0 && reason == 4;)
                for (size_t y = 0; y < steps_of[x]; y++) {
                    size_t s1 = s + 1, t1 = t + lens[x][y], f1 = f + fresh[x][y];
                    if (s1 > cap) { reason = 0; break; }
                    if (f1 > pcap) { reason = 1; break; }
                    if (5 * s1 + 3 * t1 + 7 * f1 > work) { reason = 2; break; }
                    if (2 * t1 + 11 * f1 > bcap) { reason = 3; break; }
                    s = s1; t = t1; f = f1;
                }
            assert(reason < 4 && lean_ptr_tag(payload) == 0);
            lean_object *stop = lean_ctor_get(payload, 0), *got = lean_ctor_get(stop, 1);
            assert(lean_unbox(lean_ctor_get(stop, 0)) == reason);
            assert(lean_unbox(lean_ctor_get(got, 0)) == s);
            assert(lean_unbox(lean_ctor_get(got, 1)) == t);
            assert(lean_unbox(lean_ctor_get(got, 2)) == f);
            checks++;
            lean_dec(r);
            continue;
        }
        assert(lean_ptr_tag(payload) == 1);
        lean_object *pr = lean_ctor_get(payload, 0), *l = lean_ctor_get(pr, 0), *got = lean_ctor_get(pr, 1);
        assert(lean_unbox(lean_ctor_get(got, 0)) == total);
        assert(lean_unbox(lean_ctor_get(got, 1)) == terms);
        assert(lean_unbox(lean_ctor_get(got, 2)) == pushes);
        for (size_t x = count; x-- > 0; l = lean_ctor_get(l, 1)) {
            assert(lean_unbox(lean_ctor_get(l, 0)) == (size_t)expected[x]); checks++;
        }
        assert(lean_is_scalar(l));
        lean_dec(r);
    }
    /* Rates of 2^48 are outside the range. */
    for (unsigned x = 4; x < 9; x++) {
        uint64_t caps[9] = { total, pushes, UINT64_MAX, UINT64_MAX, 0, 0, 0, 0, 0 };
        caps[x] = UINT64_C(1) << 48;
        r0 = divides_caps(p, n, 1 + grevlex, basis, entries, caps);
        assert(lean_is_scalar(r0)); checks++;
    }
    /* Outside the range: lex and block orders, no variables, a non-monic or
       zero member, a bad index, a large modulus. */
    lean_object *r = divides(p, n, 0, basis, entries, 1000000); assert(lean_is_scalar(r)); checks++;
    lean_object *block = lean_alloc_ctor(0, 2, 0); lean_ctor_set(block, 0, lean_box(0)); lean_ctor_set(block, 1, lean_box(2));
    lean_object *c = lean_alloc_ctor(0, 9, 0);
    for (unsigned x = 0; x < 9; x++) lean_ctor_set(c, x, lean_box(x < 4 ? 1000000 : 0));
    r = lean_hex_groebner_divides(lean_box(p), lean_box(n), block, basis, entries, c);
    assert(lean_is_scalar(r)); checks++;
    lean_dec(block); lean_dec(c);
    r = divides(p, 0, 1 + grevlex, basis, entries, 1000000); assert(lean_is_scalar(r)); checks++;
    r = divides(UINT64_C(4294967296), n, 1 + grevlex, basis, entries, 1000000); assert(lean_is_scalar(r)); checks++;
    lean_inc(entries);
    lean_object *bad = cons(pair(lean_box(bc), pair(lean_box(0), lean_box(3))), entries);
    r = divides(p, n, 1 + grevlex, basis, bad, 1000000); assert(lean_is_scalar(r)); checks++;
    lean_dec(bad);
    if (p > 2) {
        dense_t h = g[0]; long m = dense_lead(&h, n, grevlex); h.c[m] = 2;
        lean_inc(basis);
        lean_object *nonmonic = lean_array_push(basis, poly(&h, n));
        r = divides(p, n, 1 + grevlex, nonmonic, entries, 1000000); assert(lean_is_scalar(r)); checks++;
        lean_dec(nonmonic);
    }
    lean_inc(basis);
    lean_object *zero = lean_array_push(basis, lean_box(0));
    r = divides(p, n, 1 + grevlex, zero, entries, 1000000); assert(lean_is_scalar(r)); checks++;
    lean_dec(zero);
    lean_dec(entries); lean_dec(basis);
}

int main(void) {
    lean_initialize_runtime_module();
    const uint64_t primes[] = { 2, 3, 7, 32003, UINT64_C(2147483647), UINT64_C(4294967291) };
    for (unsigned trial = 0; trial < 600; trial++) {
        uint64_t p = primes[trial % 6]; size_t n = trial % 4;
        replay_trial(p, n);
        combination_trial(p, n);
        batch_trial(p, n);
        if (n >= 1 && p < UINT64_C(2147483647)) divide_trial(p, n, trial % 2);
    }
    malformed();
    batch_boundaries();
    batch_refusals();
    printf("PASS %llu certificate replay, combination and division cases\n", (unsigned long long)checks);
    return 0;
}
