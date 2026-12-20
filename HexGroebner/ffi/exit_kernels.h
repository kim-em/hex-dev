/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Word kernels of the certified exit (`HexGroebner.ExitKernel`), on plain
   buffers with no Lean runtime: dot products and convolutions modulo
   1 <= p <= 2^32 of words below 2^32, the Barrett product reduction of
   `Exit.mulReduce`, and the dense transposed Krylov step of `Exit.krylov`.
   A dot product sums each 64-bit product as its low and high 32-bit halves,
   so lengths below 2^32 accumulate exactly; one reduction per output. */
#ifndef HEX_GROEBNER_EXIT_KERNELS_H
#define HEX_GROEBNER_EXIT_KERNELS_H
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include "matrix_simd.h"

static void exit_dot_scalar(const uint32_t *x, const uint32_t *y, size_t len,
        uint64_t *rlo, uint64_t *rhi) {
    uint64_t lo = 0, hi = 0;
    for (size_t i = 0; i < len; ++i) {
        uint64_t t = (uint64_t)x[i] * y[i];
        lo += t & 0xffffffffu;
        hi += t >> 32;
    }
    *rlo = lo;
    *rhi = hi;
}

#if HEX_GROEBNER_AVX2
__attribute__((target("avx2")))
static void exit_dot_avx2(const uint32_t *x, const uint32_t *y, size_t len,
        uint64_t *rlo, uint64_t *rhi) {
    __m256i lo = _mm256_setzero_si256(), hi = _mm256_setzero_si256();
    const __m256i mask = _mm256_set1_epi64x(0xffffffffLL);
    size_t i = 0;
    for (; i + 8 <= len; i += 8) {
        __m256i a = _mm256_loadu_si256((const __m256i_u *)(x + i));
        __m256i b = _mm256_loadu_si256((const __m256i_u *)(y + i));
        __m256i even = _mm256_mul_epu32(a, b);
        __m256i odd = _mm256_mul_epu32(_mm256_srli_epi64(a, 32), _mm256_srli_epi64(b, 32));
        lo = _mm256_add_epi64(lo, _mm256_and_si256(even, mask));
        hi = _mm256_add_epi64(hi, _mm256_srli_epi64(even, 32));
        lo = _mm256_add_epi64(lo, _mm256_and_si256(odd, mask));
        hi = _mm256_add_epi64(hi, _mm256_srli_epi64(odd, 32));
    }
    uint64_t l[4], h[4];
    _mm256_storeu_si256((__m256i_u *)l, lo);
    _mm256_storeu_si256((__m256i_u *)h, hi);
    uint64_t tl, th;
    exit_dot_scalar(x + i, y + i, len - i, &tl, &th);
    *rlo = l[0] + l[1] + l[2] + l[3] + tl;
    *rhi = h[0] + h[1] + h[2] + h[3] + th;
}
#endif

/* 1 to use the AVX2 dot product; HEX_GROEBNER_NO_AVX2 disables it. */
static inline int exit_simd(void) {
#if HEX_GROEBNER_AVX2
    return hex_avx2_available();
#else
    return 0;
#endif
}

/* (hi * 2^32 + lo) mod p, for 1 <= p <= 2^32. */
static inline uint64_t exit_fold(uint64_t lo, uint64_t hi, uint64_t p) {
    return ((((hi % p) << 32) % p) + lo % p) % p;
}

/* sum_i x[i] y[i] mod p. */
static inline uint64_t exit_dot(const uint32_t *x, const uint32_t *y, size_t len, uint64_t p,
        int simd) {
    uint64_t lo, hi;
#if HEX_GROEBNER_AVX2
    if (simd) exit_dot_avx2(x, y, len, &lo, &hi);
    else
#endif
    exit_dot_scalar(x, y, len, &lo, &hi);
    (void)simd;
    return exit_fold(lo, hi, p);
}

/* The narrow dot product, for words below 2^15: each `madd` pair sum is
   below 2^31, two of them below 2^32, and the total is exact in 64 bits for
   lengths below 2^33. */
#define EXIT_NARROW 32768u
static uint64_t exit_dot16_scalar(const uint16_t *x, const uint16_t *y, size_t len) {
    uint64_t sum = 0;
    for (size_t i = 0; i < len; ++i) sum += (uint32_t)x[i] * y[i];
    return sum;
}

#if HEX_GROEBNER_AVX2
__attribute__((target("avx2")))
static uint64_t exit_dot16_avx2(const uint16_t *x, const uint16_t *y, size_t len) {
    __m256i acc = _mm256_setzero_si256();
    const __m256i zero = _mm256_setzero_si256();
    size_t i = 0;
    for (; i + 32 <= len; i += 32) {
        __m256i m1 = _mm256_madd_epi16(_mm256_loadu_si256((const __m256i_u *)(x + i)),
            _mm256_loadu_si256((const __m256i_u *)(y + i)));
        __m256i m2 = _mm256_madd_epi16(_mm256_loadu_si256((const __m256i_u *)(x + i + 16)),
            _mm256_loadu_si256((const __m256i_u *)(y + i + 16)));
        __m256i sum = _mm256_add_epi32(m1, m2);
        acc = _mm256_add_epi64(acc, _mm256_unpacklo_epi32(sum, zero));
        acc = _mm256_add_epi64(acc, _mm256_unpackhi_epi32(sum, zero));
    }
    uint64_t l[4];
    _mm256_storeu_si256((__m256i_u *)l, acc);
    return l[0] + l[1] + l[2] + l[3] + exit_dot16_scalar(x + i, y + i, len - i);
}
#endif

/* sum_i x[i] y[i] mod p, for words below 2^15. */
static inline uint64_t exit_dot16(const uint16_t *x, const uint16_t *y, size_t len, uint64_t p,
        int simd) {
#if HEX_GROEBNER_AVX2
    if (simd) return exit_dot16_avx2(x, y, len) % p;
#endif
    (void)simd;
    return exit_dot16_scalar(x, y, len) % p;
}

/* out[k] = sum_{i+j=k} a[i] b[j] mod p for k < count <= na + nb - 1, with
   na, nb >= 1, words below p and `reversed` scratch for nb words; narrow
   words when p <= 2^15 and the scratch allocation succeeds. */
static void exit_convolve(const uint32_t *a, size_t na, const uint32_t *b, size_t nb,
        uint64_t p, uint32_t *out, size_t count, uint32_t *reversed, int simd) {
    if (p <= EXIT_NARROW) {
        uint16_t *a16 = (uint16_t *)malloc(sizeof(uint16_t) * (na + nb));
        if (a16) {
            uint16_t *r16 = a16 + na;
            for (size_t i = 0; i < na; ++i) a16[i] = (uint16_t)a[i];
            for (size_t j = 0; j < nb; ++j) r16[nb - 1 - j] = (uint16_t)b[j];
            for (size_t k = 0; k < count; ++k) {
                size_t lo = k + 1 > nb ? k + 1 - nb : 0;
                size_t hi = k < na ? k : na - 1;
                out[k] = (uint32_t)exit_dot16(a16 + lo, r16 + (nb - 1 - k + lo), hi + 1 - lo, p, simd);
            }
            free(a16);
            return;
        }
    }
    for (size_t j = 0; j < nb; ++j) reversed[nb - 1 - j] = b[j];
    for (size_t k = 0; k < count; ++k) {
        size_t lo = k + 1 > nb ? k + 1 - nb : 0;
        size_t hi = k < na ? k : na - 1;
        out[k] = (uint32_t)exit_dot(a + lo, reversed + (nb - 1 - k + lo), hi + 1 - lo, p, simd);
    }
}

static inline size_t exit_trim(const uint32_t *a, size_t n) {
    while (n > 0 && a[n - 1] == 0) --n;
    return n;
}

/* `Exit.mulReduce`: writes the coefficients of `reduce M I (a * b)` to
   `result` (capacity na + nb) and returns their number, or SIZE_MAX when
   scratch allocation fails. Coefficients are below 1 <= p <= 2^31. With
   n = deg M, prod = a * b of degree d and m = d - n, the Barrett quotient is
   zero unless n < d + 1, n > 0 and m < n; otherwise Q[k] is coefficient m - k
   of top * low for top[k] = prod[d - k] and low[k] = I[k], k <= m. */
static size_t exit_mul_reduce(const uint32_t *M, size_t nM, const uint32_t *I, size_t nI,
        const uint32_t *a, size_t na, const uint32_t *b, size_t nb, uint64_t p,
        uint32_t *result) {
    if (na == 0 || nb == 0) return 0;
    int simd = exit_simd();
    size_t lp = na + nb - 1;
    size_t scratch = nb > nM ? nb : nM;
    if (lp > scratch) scratch = lp;
    uint32_t *work = (uint32_t *)malloc(sizeof(uint32_t) * 4 * scratch);
    if (!work) return SIZE_MAX;
    uint32_t *reversed = work, *top = work + scratch, *low = work + 2 * scratch,
        *product = work + 3 * scratch;
    exit_convolve(a, na, b, nb, p, result, lp, reversed, simd);
    lp = exit_trim(result, lp);
    size_t n = nM == 0 ? 0 : nM - 1;
    if (lp <= n || n == 0) { free(work); return lp; }
    size_t d = lp - 1, m = d - n;
    if (m >= n) { free(work); return lp; }
    for (size_t k = 0; k <= m; ++k) {
        top[k] = result[d - k];
        low[k] = k < nI ? I[k] : 0;
    }
    exit_convolve(top, m + 1, low, m + 1, p, product, m + 1, reversed, simd);
    uint32_t *quotient = top;
    for (size_t k = 0; k <= m; ++k) quotient[k] = product[m - k];
    size_t nq = exit_trim(quotient, m + 1);
    if (nq == 0) { free(work); return lp; }
    size_t nqm = nq + nM - 1;
    exit_convolve(quotient, nq, M, nM, p, product, nqm, reversed, simd);
    for (size_t k = 0; k < nqm; ++k)
        result[k] = (uint32_t)(((uint64_t)result[k] + p - product[k]) % p);
    free(work);
    return exit_trim(result, lp);
}

/* The dense Krylov run, the fast path of `Exit.krylov`: `rows` holds dense
   forms of length N, and an entry index `j` reads `u[j]` for j < N, zero for
   EXIT_ZERO, and dense row j - N otherwise. Words of `u` and `rows` are below
   2^32 and 1 <= p <= 2^32 (`exit_krylov_dense`), or below 2^15 with
   p <= 2^15 (`exit_krylov_narrow`). `s` receives 2N values and
   `sx[i * N + k]` the entry `vars[i]` before step k < N. `u` and `w` hold N
   words each and are overwritten. */
#define EXIT_ZERO SIZE_MAX
static inline uint32_t exit_entry(uint64_t p, size_t N, const uint32_t *rows,
        const uint32_t *u, size_t j, int simd) {
    if (j < N) return u[j];
    if (j == EXIT_ZERO) return 0;
    return (uint32_t)exit_dot(rows + (j - N) * N, u, N, p, simd);
}

static void exit_krylov_dense(uint64_t p, size_t N, const size_t *next, const size_t *vars,
        size_t nvars, const uint32_t *rows, uint32_t *u, uint32_t *w, uint32_t *s, uint32_t *sx) {
    int simd = exit_simd();
    for (size_t k = 0; k < 2 * N; ++k) {
        s[k] = u[0];
        if (k < N)
            for (size_t i = 0; i < nvars; ++i) sx[i * N + k] = exit_entry(p, N, rows, u, vars[i], simd);
        for (size_t b = 0; b < N; ++b) w[b] = exit_entry(p, N, rows, u, next[b], simd);
        uint32_t *t = u; u = w; w = t;
    }
}

static inline uint16_t exit_entry16(uint64_t p, size_t N, const uint16_t *rows,
        const uint16_t *u, size_t j, int simd) {
    if (j < N) return u[j];
    if (j == EXIT_ZERO) return 0;
    return (uint16_t)exit_dot16(rows + (j - N) * N, u, N, p, simd);
}

static void exit_krylov_narrow(uint64_t p, size_t N, const size_t *next, const size_t *vars,
        size_t nvars, const uint16_t *rows, uint16_t *u, uint16_t *w, uint32_t *s, uint32_t *sx) {
    int simd = exit_simd();
    for (size_t k = 0; k < 2 * N; ++k) {
        s[k] = u[0];
        if (k < N)
            for (size_t i = 0; i < nvars; ++i) sx[i * N + k] = exit_entry16(p, N, rows, u, vars[i], simd);
        for (size_t b = 0; b < N; ++b) w[b] = exit_entry16(p, N, rows, u, next[b], simd);
        uint16_t *t = u; u = w; w = t;
    }
}

/* `Exit.heads`, fast path: words below 2^32 and 1 <= p <= 2^32. */
static void exit_heads(uint64_t p, const uint32_t *c, size_t nc, const uint32_t *s, size_t ns,
        size_t N, uint64_t *out) {
    int simd = exit_simd();
    for (size_t j = 0; j < N; ++j) {
        size_t len = N - j;
        size_t avail = nc > j + 1 ? nc - (j + 1) : 0;
        if (len > avail) len = avail;
        if (len > ns) len = ns;
        out[j] = exit_dot(c + j + 1, s, len, p, simd);
    }
}

/* Word polynomials modulo 2 <= q <= 2^32 for `Exit.invert`, with canonical
   coefficients, low degree first. */
static size_t exit_trim64(const uint64_t *a, size_t n) {
    while (n > 0 && a[n - 1] == 0) --n;
    return n;
}

static uint64_t exit_fermat(uint64_t q, uint64_t c) {
    uint64_t result = 1 % q, base = c % q, e = q - 2;
    for (unsigned i = 0; i < 64; ++i) {
        if (e & 1) result = result * base % q;
        base = base * base % q;
        e >>= 1;
    }
    return result;
}

/* `Exit.invert` on canonical inputs `a`, `m` (trimmed); writes the inverse to
   `out` (capacity na + nm + 2) and returns its length, 0 for none, SIZE_MAX when
   allocation fails. */
static size_t exit_invert(uint64_t q, const uint64_t *a, size_t na, const uint64_t *m, size_t nm,
        uint64_t *out) {
    size_t cap = na + nm + 2;
    uint64_t *buf = (uint64_t *)calloc(7 * cap, sizeof(uint64_t));
    if (!buf) return SIZE_MAX;
    uint64_t *r0 = buf, *r1 = buf + cap, *s0 = buf + 2 * cap, *s1 = buf + 3 * cap,
        *rem = buf + 4 * cap, *quo = buf + 5 * cap, *s2 = buf + 6 * cap;
    size_t n0 = nm, n1 = na, ns0 = 0, ns1 = 1;
    memcpy(r0, m, nm * sizeof(uint64_t));
    memcpy(r1, a, na * sizeof(uint64_t));
    s1[0] = 1;
    for (size_t it = 0; it < nm + 2; ++it) {
        if (n1 == 0) break;
        /* divide r0 by r1 */
        size_t db = n1;
        uint64_t lead = exit_fermat(q, r1[db - 1]);
        memcpy(rem, r0, n0 * sizeof(uint64_t));
        size_t nq = n0 + 1 >= db ? n0 + 1 - db : 0;
        for (size_t k = 0; k < nq; ++k) quo[k] = 0;
        size_t top = n0;
        for (size_t step = 0; step < n0 + 1; ++step) {
            if (top < db) break;
            uint64_t c = rem[top - 1] * lead % q;
            size_t shift = top - db;
            quo[shift] = c;
            for (size_t j = 0; j < db; ++j)
                rem[shift + j] = (rem[shift + j] + q - c * r1[j] % q) % q;
            top--;
        }
        nq = exit_trim64(quo, nq);
        size_t nr = db - 1 < n0 ? db - 1 : n0;
        nr = exit_trim64(rem, nr);
        /* s2 = s0 - quo * s1 */
        size_t np = nq && ns1 ? nq + ns1 - 1 : 0;
        size_t n2 = ns0 > np ? ns0 : np;
        for (size_t k = 0; k < n2; ++k) s2[k] = k < ns0 ? s0[k] : 0;
        for (size_t i = 0; i < nq; ++i)
            for (size_t j = 0; j < ns1 && i + j < n2; ++j)
                s2[i + j] = (s2[i + j] + q - quo[i] * s1[j] % q) % q;
        n2 = exit_trim64(s2, n2);
        memcpy(r0, r1, n1 * sizeof(uint64_t)); n0 = n1;
        memcpy(r1, rem, nr * sizeof(uint64_t)); n1 = nr;
        memcpy(s0, s1, ns1 * sizeof(uint64_t)); ns0 = ns1;
        memcpy(s1, s2, n2 * sizeof(uint64_t)); ns1 = n2;
    }
    size_t n = 0;
    if (n0 == 1) {
        uint64_t c = exit_fermat(q, r0[0]);
        for (size_t k = 0; k < ns0; ++k) out[k] = s0[k] * c % q;
        n = exit_trim64(out, ns0);
    }
    free(buf);
    return n;
}

#endif
