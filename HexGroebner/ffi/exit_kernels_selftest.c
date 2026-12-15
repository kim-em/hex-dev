/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* The certified-exit kernels (`exit_kernels.c`) against direct transcriptions
   of their Lean references (`HexGroebner.ExitKernel`), linked to the Lean
   runtime so that the entry points read real Lean arrays and natural numbers.
   `mulReduce` runs on random normalized residue polynomials over prime and
   composite moduli below 2^31, with right and wrong Barrett inverses and
   every quotient branch; `krylov` runs on random forms, both on its dense
   path and on inputs that leave it (moduli 0, 1, 2^32 and above, iterates of
   another length or with words of 2^32 and above, repeated, missing and big
   positions, and value arrays of another length). Build under ASan/UBSan to
   check scratch ownership and bounds, and with HEX_GROEBNER_NO_AVX2 for the
   scalar dot product. The Lean conformance module checks agreement with the
   Lean references themselves. */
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
lean_obj_res lean_hex_exit_mul_reduce(b_lean_obj_arg p, b_lean_obj_arg M, b_lean_obj_arg I,
    b_lean_obj_arg a, b_lean_obj_arg b);
lean_obj_res lean_hex_exit_krylov(uint64_t p, b_lean_obj_arg next, b_lean_obj_arg vars,
    b_lean_obj_arg forms, b_lean_obj_arg u);
lean_obj_res lean_hex_exit_heads(uint64_t p, b_lean_obj_arg c, b_lean_obj_arg s, b_lean_obj_arg N);
lean_obj_res lean_hex_exit_invert(uint64_t p, b_lean_obj_arg a, b_lean_obj_arg m);

static uint64_t state = UINT64_C(0x9e3779b97f4a7c15);
static uint64_t rnd(void) {
    state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state;
}
static uint64_t below(uint64_t n) { return n ? rnd() % n : 0; }

typedef struct { size_t n; uint64_t c[2048]; } poly_t;

static void trim(poly_t *a) { while (a->n > 0 && a->c[a->n - 1] == 0) a->n--; }
static uint64_t coeff(const poly_t *a, size_t k) { return k < a->n ? a->c[k] : 0; }

static void mul(const poly_t *a, const poly_t *b, uint64_t p, poly_t *out) {
    out->n = a->n && b->n ? a->n + b->n - 1 : 0;
    for (size_t k = 0; k < out->n; ++k) out->c[k] = 0;
    for (size_t i = 0; i < a->n; ++i)
        for (size_t j = 0; j < b->n; ++j)
            out->c[i + j] = (out->c[i + j] + a->c[i] * b->c[j] % p) % p;
    trim(out);
}

/* `Exit.reduce M I (a * b)`, transcribed. */
static void mul_reduce(const poly_t *M, const poly_t *I, const poly_t *a, const poly_t *b,
        uint64_t p, poly_t *out) {
    static poly_t prod, top, low, product, q, qm;
    mul(a, b, p, &prod);
    *out = prod;
    size_t n = M->n == 0 ? 0 : M->n - 1;
    if (prod.n <= n || n == 0) return;
    size_t d = prod.n - 1, m = d - n;
    if (m >= n) return;
    top.n = low.n = q.n = m + 1;
    for (size_t k = 0; k <= m; ++k) { top.c[k] = coeff(&prod, d - k); low.c[k] = coeff(I, k); }
    trim(&top); trim(&low);
    mul(&top, &low, p, &product);
    for (size_t k = 0; k <= m; ++k) q.c[k] = coeff(&product, m - k);
    trim(&q);
    mul(&q, M, p, &qm);
    for (size_t k = 0; k < qm.n; ++k) out->c[k] = (out->c[k] + p - qm.c[k]) % p;
    trim(out);
}

static lean_object *words(const uint64_t *c, size_t n) {
    lean_object *a = lean_alloc_array(n, n);
    for (size_t k = 0; k < n; ++k) lean_array_set_core(a, k, lean_box_uint64(c[k]));
    return a;
}
static lean_object *poly_obj(const poly_t *a) { return words(a->c, a->n); }

static void random_poly(poly_t *a, size_t n, uint64_t p) {
    a->n = n;
    for (size_t k = 0; k < n; ++k) a->c[k] = below(p);
    if (n > 0 && p > 1) a->c[n - 1] = 1 + below(p - 1);
    trim(a);
}

/* rev(M)^-1 mod t^n for monic M of degree n over a prime field. */
static void barrett(const poly_t *M, uint64_t p, poly_t *I) {
    size_t n = M->n - 1;
    I->n = n;
    I->c[0] = 1;
    for (size_t k = 1; k < n; ++k) {
        uint64_t acc = 0;
        for (size_t j = 1; j <= k; ++j) acc = (acc + coeff(M, n - j) * I->c[k - j]) % p;
        I->c[k] = (p - acc) % p;
    }
    trim(I);
}

static void check_mul_reduce(const poly_t *M, const poly_t *I, const poly_t *a, const poly_t *b,
        uint64_t p) {
    static poly_t want;
    mul_reduce(M, I, a, b, p, &want);
    lean_object *Mo = poly_obj(M), *Io = poly_obj(I), *ao = poly_obj(a), *bo = poly_obj(b);
    lean_object *got = lean_hex_exit_mul_reduce(lean_box(p), Mo, Io, ao, bo);
    assert(lean_array_size(got) == want.n);
    for (size_t k = 0; k < want.n; ++k)
        assert(lean_unbox_uint64(lean_array_get_core(got, k)) == want.c[k]);
    lean_dec(got); lean_dec(Mo); lean_dec(Io); lean_dec(ao); lean_dec(bo);
}

static void test_mul_reduce(void) {
    static const uint64_t primes[] = {2, 3, 5, 7, 65521, 2147483629, 2147483647};
    static const uint64_t composite[] = {1, 4, 6, 15, 65536, 2147483646};
    static poly_t M, I, a, b;
    for (unsigned t = 0; t < 4000; ++t) {
        int prime = t % 3 != 0;
        uint64_t p = prime ? primes[below(7)] : composite[below(6)];
        size_t n = t % 50 == 0 ? below(3) : 1 + below(t % 7 == 0 ? 300 : 40);
        random_poly(&M, n + 1, p);
        if (p > 1 && t % 4 != 0) { M.c[n] = 1; M.n = n + 1; }
        if (prime && M.n > 1 && M.c[M.n - 1] == 1 && t % 5 != 0) barrett(&M, p, &I);
        else random_poly(&I, below(n + 3), p);
        size_t na = below(n + 2), nb = below(n + 2);
        if (t % 11 == 0) na += n;
        random_poly(&a, na, p);
        random_poly(&b, nb, p);
        check_mul_reduce(&M, &I, &a, &b, p);
    }
}

/* Sparse forms and the transcribed `Exit.krylov`. */
#define MAXN 160
#define MAXF 200
#define MAXT 400
typedef struct { size_t n, nv; uint64_t pos[MAXT]; int big[MAXT]; uint64_t val[MAXT]; } form_t;

static uint64_t sparse_dot(uint64_t p, const form_t *f, const uint64_t *u, size_t size) {
    uint64_t acc = 0;
    for (size_t k = 0; k < f->n; ++k) {
        uint64_t a = k < f->nv ? f->val[k] : 0;
        uint64_t x = !f->big[k] && f->pos[k] < size ? u[f->pos[k]] : 0;
        if (p == 0) acc += a * x;
        else acc = (uint64_t)(((unsigned __int128)acc + (unsigned __int128)a * x) % p);
    }
    return acc;
}

static uint64_t entry(uint64_t p, size_t N, const form_t *forms, size_t nforms, const uint64_t *u,
        size_t size, uint64_t j, int big) {
    if (!big && j < N) return j < size ? u[j] : 0;
    if (big || j - N >= nforms) return 0;
    return sparse_dot(p, &forms[j - N], u, size);
}

static lean_object *nat(uint64_t j, int big) {
    return big ? lean_uint64_to_nat(UINT64_MAX - j) : lean_usize_to_nat(j);
}

static void test_krylov_case(uint64_t p, size_t N, size_t size, size_t nvars, size_t nforms,
        uint64_t wordcap, int wild) {
    static form_t forms[MAXF];
    static uint64_t next[MAXN], vars[16], u[MAXN + 8], w[MAXN + 8], s[2 * MAXN], sx[16][MAXN];
    static int nextbig[MAXN], varbig[16];
    for (size_t r = 0; r < nforms; ++r) {
        form_t *f = &forms[r];
        f->n = below(wild ? 40 : N + 1);
        if (!wild && below(4) == 0) f->n = N + below(N + 1);
        f->nv = wild && below(3) == 0 ? below(f->n + 3) : f->n;
        for (size_t k = 0; k < f->n; ++k) {
            f->big[k] = wild && below(20) == 0;
            f->pos[k] = wild && below(10) == 0 ? N + below(5) : below(N ? N : 1);
            if (!wild && below(3) == 0) f->pos[k] = k % (N ? N : 1);
        }
        for (size_t k = 0; k < MAXT; ++k)
            f->val[k] = wild && below(4) == 0 ? rnd() : below(p && p <= wordcap ? p : wordcap);
    }
    for (size_t b = 0; b < N; ++b) {
        nextbig[b] = wild && below(30) == 0;
        uint64_t r = below(4);
        next[b] = r == 0 ? below(N) : N + below(nforms + (wild ? 3 : 0) + (nforms == 0));
    }
    for (size_t i = 0; i < nvars; ++i) {
        varbig[i] = wild && below(10) == 0;
        vars[i] = below(2) ? below(N ? N : 1) : N + below(nforms + 2);
    }
    for (size_t k = 0; k < size; ++k) u[k] = below(wordcap);
    lean_object *next_o = lean_alloc_array(N, N), *vars_o = lean_alloc_array(nvars, nvars);
    for (size_t b = 0; b < N; ++b) lean_array_set_core(next_o, b, nat(next[b], nextbig[b]));
    for (size_t i = 0; i < nvars; ++i) lean_array_set_core(vars_o, i, nat(vars[i], varbig[i]));
    lean_object *forms_o = lean_alloc_array(nforms, nforms);
    for (size_t r = 0; r < nforms; ++r) {
        lean_object *pos = lean_alloc_array(forms[r].n, forms[r].n);
        for (size_t k = 0; k < forms[r].n; ++k)
            lean_array_set_core(pos, k, nat(forms[r].pos[k], forms[r].big[k]));
        lean_object *pair = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(pair, 0, pos);
        lean_ctor_set(pair, 1, words(forms[r].val, forms[r].nv));
        lean_array_set_core(forms_o, r, pair);
    }
    lean_object *u_o = words(u, size);
    lean_object *got = lean_hex_exit_krylov(p, next_o, vars_o, forms_o, u_o);
    size_t cur = size;
    for (size_t k = 0; k < 2 * N; ++k) {
        s[k] = cur > 0 ? u[0] : 0;
        if (k < N)
            for (size_t i = 0; i < nvars; ++i)
                sx[i][k] = entry(p, N, forms, nforms, u, cur, vars[i], varbig[i]);
        for (size_t b = 0; b < N; ++b) w[b] = entry(p, N, forms, nforms, u, cur, next[b], nextbig[b]);
        memcpy(u, w, sizeof(uint64_t) * N);
        cur = N;
    }
    lean_object *gs = lean_ctor_get(got, 0), *gsx = lean_ctor_get(got, 1);
    assert(lean_array_size(gs) == 2 * N);
    for (size_t k = 0; k < 2 * N; ++k) assert(lean_unbox_uint64(lean_array_get_core(gs, k)) == s[k]);
    assert(lean_array_size(gsx) == nvars);
    for (size_t i = 0; i < nvars; ++i) {
        lean_object *row = lean_array_get_core(gsx, i);
        assert(lean_array_size(row) == N);
        for (size_t k = 0; k < N; ++k) assert(lean_unbox_uint64(lean_array_get_core(row, k)) == sx[i][k]);
    }
    lean_dec(got); lean_dec(next_o); lean_dec(vars_o); lean_dec(forms_o); lean_dec(u_o);
}

static void test_krylov(void) {
    static const uint64_t small[] = {2, 3, 32003, 32768, 65521, 2147483647, UINT64_C(4294967291),
        UINT64_C(1) << 32};
    static const uint64_t wild[] = {0, 1, (UINT64_C(1) << 32) + 15, (UINT64_C(1) << 33) - 9,
        UINT64_C(0xffffffffffffffc5), UINT64_MAX, 7};
    for (unsigned t = 0; t < 1500; ++t) {
        int odd = t % 3 == 0;
        uint64_t p = odd ? wild[below(7)] : small[below(8)];
        size_t N = t % 40 == 0 ? below(2) : 1 + below(t % 9 == 0 ? MAXN : 24);
        size_t size = odd && below(2) ? below(N + 6) : N;
        uint64_t cap = odd && below(2) ? (below(3) == 0 ? UINT64_MAX : below(2) ? UINT64_C(1) << 33 : UINT64_C(1) << 16)
            : UINT64_C(1) << 32;
        if (!odd) cap = below(4) ? p : below(2) ? 2 * p : 32768;
        test_krylov_case(p, N, size, below(10), below(N + 4 < MAXF ? N + 4 : MAXF), cap, odd);
    }
    /* Narrow moduli with iterate words just above 2^15, and moduli just above
       2^15 with narrow iterates, on lengths that reach the vector loops. */
    static const uint64_t narrow[] = {7, 32003, 32768, 32771, 65521};
    for (unsigned t = 0; t < 200; ++t) {
        uint64_t p = narrow[below(5)];
        size_t N = 40 + below(MAXN - 40);
        test_krylov_case(p, N, N, below(10), below(N + 4 < MAXF ? N + 4 : MAXF),
            below(2) ? UINT64_C(1) << 16 : 32768, 0);
    }
}

/* `Exit.heads`, transcribed. */
static void test_heads(void) {
    static uint64_t c[300], sq[700], want[300];
    static const uint64_t moduli[] = {0, 1, 2, 32003, 2147483647, UINT64_C(4294967296),
        UINT64_C(4294967311), UINT64_C(8589934583), UINT64_MAX};
    for (unsigned t = 0; t < 2000; ++t) {
        uint64_t p = moduli[below(9)];
        size_t N = below(t % 10 == 0 ? 280 : 30), nc = below(N + 4), ns = below(2 * N + 3);
        uint64_t cap = below(3) == 0 ? UINT64_MAX : below(2) ? (UINT64_C(1) << 32) : (p ? p : 7);
        for (size_t k = 0; k < nc; ++k) c[k] = below(cap);
        for (size_t k = 0; k < ns; ++k) sq[k] = below(cap);
        for (size_t j = 0; j < N; ++j) {
            unsigned __int128 acc = 0;
            uint64_t wrap = 0;
            for (size_t k = 0; k < N - j; ++k) {
                uint64_t x = j + k + 1 < nc ? c[j + k + 1] : 0, y = k < ns ? sq[k] : 0;
                wrap += x * y;
                if (p) acc = (acc + (unsigned __int128)x * y % p) % p;
            }
            want[j] = p ? (uint64_t)acc : wrap;
        }
        lean_object *co = words(c, nc), *so = words(sq, ns);
        lean_object *got = lean_hex_exit_heads(p, co, so, lean_box(N));
        assert(lean_array_size(got) == N);
        for (size_t j = 0; j < N; ++j) assert(lean_unbox_uint64(lean_array_get_core(got, j)) == want[j]);
        lean_dec(got); lean_dec(co); lean_dec(so);
    }
}

/* `Exit.invert`, transcribed on word polynomials modulo q. */
typedef struct { size_t n; uint64_t c[700]; } wpoly;
static void wtrim(wpoly *a) { while (a->n > 0 && a->c[a->n - 1] == 0) a->n--; }
static uint64_t wfermat(uint64_t q, uint64_t c) {
    uint64_t r = 1 % q, b = c % q, e = q - 2;
    for (int i = 0; i < 64; ++i) { if (e % 2 == 1) r = r * b % q; b = b * b % q; e /= 2; }
    return r;
}
static void wsub(uint64_t q, const wpoly *a, const wpoly *b, wpoly *out) {
    wpoly r; r.n = a->n > b->n ? a->n : b->n;
    for (size_t k = 0; k < r.n; ++k)
        r.c[k] = ((k < a->n ? a->c[k] : 0) + q - (k < b->n ? b->c[k] : 0)) % q;
    wtrim(&r); *out = r;
}
static void wmul(uint64_t q, const wpoly *a, const wpoly *b, wpoly *out) {
    wpoly r; r.n = a->n && b->n ? a->n + b->n - 1 : 0;
    for (size_t k = 0; k < r.n; ++k) {
        uint64_t acc = 0;
        for (size_t i = 0; i < a->n; ++i)
            if (i <= k && k - i < b->n) acc = (acc + a->c[i] * b->c[k - i]) % q;
        r.c[k] = acc;
    }
    wtrim(&r); *out = r;
}
static void wdivide(uint64_t q, const wpoly *a, const wpoly *b, wpoly *quo, wpoly *rem) {
    size_t db = b->n;
    uint64_t lead = wfermat(q, b->c[db - 1]);
    wpoly r = *a, Q;
    Q.n = a->n + 1 >= db ? a->n + 1 - db : 0;
    for (size_t k = 0; k < Q.n; ++k) Q.c[k] = 0;
    size_t top = r.n;
    for (size_t i = 0; i < a->n + 1; ++i) {
        if (top < db) break;
        uint64_t c = r.c[top - 1] * lead % q;
        size_t shift = top - db;
        Q.c[shift] = c;
        for (size_t j = 0; j < db; ++j) r.c[shift + j] = (r.c[shift + j] + q - c * b->c[j] % q) % q;
        top--;
    }
    wtrim(&Q); *quo = Q;
    rem->n = db - 1 < r.n ? db - 1 : r.n;
    memcpy(rem->c, r.c, rem->n * sizeof(uint64_t));
    wtrim(rem);
}
static size_t winvert(uint64_t p, const uint64_t *a, size_t na, const uint64_t *m, size_t nm, uint64_t *out) {
    if (p < 2 || p > (UINT64_C(1) << 32)) return 0;
    static wpoly M, r0, r1, s0, s1, quo, rem, prod, s2;
    M.n = nm; for (size_t k = 0; k < nm; ++k) M.c[k] = m[k] % p; wtrim(&M);
    r0 = M;
    r1.n = na; for (size_t k = 0; k < na; ++k) r1.c[k] = a[k] % p; wtrim(&r1);
    s0.n = 0; s1.n = 1; s1.c[0] = 1;
    for (size_t it = 0; it < M.n + 2; ++it) {
        if (r1.n == 0) break;
        wdivide(p, &r0, &r1, &quo, &rem);
        r0 = r1; r1 = rem;
        wmul(p, &quo, &s1, &prod);
        wsub(p, &s0, &prod, &s2);
        s0 = s1; s1 = s2;
    }
    if (r0.n != 1) return 0;
    uint64_t c = wfermat(p, r0.c[0]);
    size_t n = s0.n;
    for (size_t k = 0; k < n; ++k) out[k] = s0.c[k] * c % p;
    while (n > 0 && out[n - 1] == 0) n--;
    return n;
}

static void test_invert(void) {
    static uint64_t a[350], m[350], want[700];
    static const uint64_t moduli[] = {0, 1, 2, 3, 6, 32003, 65536, 2147483647,
        UINT64_C(4294967291), UINT64_C(4294967296), UINT64_C(4294967311), UINT64_C(8589934583)};
    for (unsigned t = 0; t < 3000; ++t) {
        uint64_t p = moduli[below(12)];
        size_t nm = below(t % 10 == 0 ? 300 : 25), na = below(t % 7 == 0 ? nm + 20 : nm + 2);
        uint64_t cap = below(4) == 0 ? UINT64_MAX : (p >= 2 ? p : 5);
        for (size_t k = 0; k < nm; ++k) m[k] = below(cap);
        for (size_t k = 0; k < na; ++k) a[k] = below(cap);
        if (nm > 0 && below(2)) m[nm - 1] = 1;
        size_t n = winvert(p, a, na, m, nm, want);
        lean_object *ao = words(a, na), *mo = words(m, nm);
        lean_object *got = lean_hex_exit_invert(p, ao, mo);
        assert(lean_array_size(got) == n);
        for (size_t k = 0; k < n; ++k) assert(lean_unbox_uint64(lean_array_get_core(got, k)) == want[k]);
        lean_dec(got); lean_dec(ao); lean_dec(mo);
    }
}

int main(void) {
    lean_initialize_runtime_module();
    test_mul_reduce();
    test_krylov();
    test_heads();
    test_invert();
    printf("exit kernels: ok\n");
    return 0;
}
