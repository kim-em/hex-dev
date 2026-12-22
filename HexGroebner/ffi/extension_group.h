/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
#ifndef HEX_GROEBNER_EXTENSION_GROUP_H
#define HEX_GROEBNER_EXTENSION_GROUP_H

/* Row updates of grouped GF(2^n) elimination (extension_eliminate.c).

   A group holds the accumulators of several target rows side by side: column
   `c` of lane `l` is `acc[c * lanes + l]`. Subtracting a pivot row from every
   lane at once is `acc[cols[k]] ^= x * vals[k]` for the vector `x` of lane
   multipliers, since subtraction is exclusive or in characteristic 2.

   - Byte lanes (64 per group) hold codes of a binary table field with at most
     256 codes. Exclusive or is the field's addition, so multiplication by a
     fixed `v` is linear over GF(2) on the bits of a code: an 8 x 8 bit matrix
     for GF2P8AFFINEQB, or two 16-entry tables of the low and high nibble for
     VPSHUFB. Both are indexed by the logarithm of `v`, which is what pivot
     rows store.
   - Word lanes (16 per group) hold unreduced carry-less sums for GF(2^n),
     n <= 32. Multipliers and row codes are below 2^n, so every product and sum
     stays below 2^(2n-1) <= 2^63, and reduction is left to the reader.
   - The wide update (one lane, sequential elimination only) holds unreduced
     128-bit carry-less sums for GF(2^n), 32 < n <= 63, as `lo, hi` word pairs.

   Each update has a portable version, the reference the self-test compares
   the vector versions against. The vector versions are compiled with target
   attributes and chosen at run time from CPUID and XGETBV, so a build for a
   generic x86-64 target uses them on machines that have them. */

#include <stdint.h>
#include <stddef.h>
#include <string.h>

#define XG_BYTE_LANES 64
#define XG_WORD_LANES 16

enum { XG_PORTABLE = 0, XG_NIBBLE = 1, XG_AFFINE = 2 };   /* byte lanes */
enum { XG_CLMUL_PORTABLE = 0, XG_PCLMUL = 1, XG_VPCLMUL = 2 };   /* word lanes */

/* Multiplication tables for byte lanes, by logarithm `l < m` of the factor. */
typedef struct {
    uint64_t affine[255];      /* GF2P8AFFINEQB matrix of exp[l] */
    uint8_t low[255][16];      /* exp[l] * i */
    uint8_t high[255][16];     /* exp[l] * (i << 4) */
    const uint32_t *exp, *log; /* the field's tables, for the portable update */
    unsigned bits;             /* codes are below 2^bits */
} xg_tables;

/* `mul(x, exp[l])` for `x` below 2^bits, from the field's tables. */
static inline uint8_t xg_mul(const xg_tables *t, unsigned x, unsigned l) {
    return x == 0 ? 0 : (uint8_t)t->exp[t->log[x] + l];
}

/* Tables of a binary table field with `m + 1 <= 256` codes, `m + 1 = 2^bits`. */
static void xg_tables_init(xg_tables *t, const uint32_t *exp, const uint32_t *log,
                           unsigned m, unsigned bits) {
    memset(t, 0, sizeof(*t));
    t->exp = exp; t->log = log; t->bits = bits;
    for (unsigned l = 0; l < m; l++) {
        uint64_t a = 0;
        /* Bit i of byte 7 - i of the matrix row selects input bit j into
           output bit i. */
        for (unsigned i = 0; i < 8; i++) {
            unsigned row = 0;
            for (unsigned j = 0; j < bits; j++)
                if ((xg_mul(t, 1u << j, l) >> i) & 1) row |= 1u << j;
            a |= (uint64_t)row << (8 * (7 - i));
        }
        t->affine[l] = a;
        for (unsigned i = 0; i < 16; i++) {
            t->low[l][i] = i < (1u << bits) ? xg_mul(t, i, l) : 0;
            t->high[l][i] = bits > 4 && (i << 4) < (1u << bits) ? xg_mul(t, i << 4, l) : 0;
        }
    }
}

/* acc[cols[k]] ^= x * exp[logs[k]] for 1 <= k < len, over 64 byte lanes. */
static void xg_bytes_portable(uint8_t *restrict acc, const uint32_t *cols, const uint32_t *logs,
                              size_t len, const uint8_t *x, const xg_tables *t) {
    for (size_t k = 1; k < len; k++) {
        uint8_t *d = acc + (size_t)cols[k] * XG_BYTE_LANES;
        for (unsigned l = 0; l < XG_BYTE_LANES; l++) d[l] ^= xg_mul(t, x[l], logs[k]);
    }
}

/* acc[cols[k]] ^= x * vals[k] for 1 <= k < len, over 16 word lanes. */
static void xg_words_portable(uint64_t *restrict acc, const uint32_t *cols, const uint32_t *vals,
                              size_t len, const uint64_t *x) {
    for (size_t k = 1; k < len; k++) {
        uint64_t *d = acc + (size_t)cols[k] * XG_WORD_LANES;
        uint64_t b = vals[k];
        for (unsigned l = 0; l < XG_WORD_LANES; l++) {
            uint64_t a = x[l], r = 0;
            for (unsigned i = 0; i < 32; i++)
                if ((b >> i) & 1) r ^= a << i;
            d[l] ^= r;
        }
    }
}

/* acc[cols[k]] ^= c * vals[k] for 1 <= k < len, one lane, by a table of the
   multiples of `c` by 4-bit polynomials. */
static void xg_word_portable(uint64_t *restrict acc, const uint32_t *cols, const uint32_t *vals,
                             size_t len, uint64_t c) {
    uint64_t mult[16];
    mult[0] = 0;
    for (unsigned v = 1; v < 16; v++)
        mult[v] = (v & 1 ? c : 0) ^ (v & 2 ? c << 1 : 0) ^ (v & 4 ? c << 2 : 0) ^
            (v & 8 ? c << 3 : 0);
    for (size_t k = 1; k < len; k++) {
        uint64_t b = vals[k], prod = 0;
        for (unsigned s = 0; b; s += 4, b >>= 4) prod ^= mult[b & 15] << s;
        acc[cols[k]] ^= prod;
    }
}

/* Unreduced carry-less product of two 64-bit words: `lo` and `hi` halves. */
static inline void xg_clmul128(uint64_t a, uint64_t b, uint64_t *lo, uint64_t *hi) {
    uint64_t l = 0, h = 0;
    for (unsigned i = 0; i < 64; i++)
        if ((b >> i) & 1) { l ^= a << i; h ^= i ? a >> (64 - i) : 0; }
    *lo = l; *hi = h;
}

/* acc[2 cols[k]], acc[2 cols[k] + 1] ^= c * vals[k] for 1 <= k < len: one lane
   of unreduced 128-bit carry-less sums, for GF(2^n) with 32 < n <= 63. Every
   product and sum stays below 2^(2n-1) <= 2^125. */
__attribute__((noinline, aligned(64)))
static void xg_wide_portable(uint64_t *restrict acc, const uint32_t *cols, const uint64_t *vals,
                             size_t len, uint64_t c) {
    for (size_t k = 1; k < len; k++) {
        uint64_t lo, hi;
        xg_clmul128(c, vals[k], &lo, &hi);
        acc[2 * (size_t)cols[k]] ^= lo;
        acc[2 * (size_t)cols[k] + 1] ^= hi;
    }
}

#if (defined(__x86_64__) || defined(__i386__)) && defined(__GNUC__) && \
    !defined(HEX_GROEBNER_NO_EXTENSION_SIMD)
#define XG_X86 1
#include <immintrin.h>
#include <cpuid.h>
#include <stdatomic.h>

__attribute__((target("avx2")))
static void xg_bytes_nibble(uint8_t *restrict acc, const uint32_t *cols, const uint32_t *logs,
                            size_t len, const uint8_t *x, const xg_tables *t) {
    const __m256i nibble = _mm256_set1_epi8(0x0f);
    __m256i x0 = _mm256_loadu_si256((const __m256i *)x);
    __m256i x1 = _mm256_loadu_si256((const __m256i *)(x + 32));
    __m256i l0 = _mm256_and_si256(x0, nibble), l1 = _mm256_and_si256(x1, nibble);
    __m256i h0 = _mm256_and_si256(_mm256_srli_epi16(x0, 4), nibble);
    __m256i h1 = _mm256_and_si256(_mm256_srli_epi16(x1, 4), nibble);
    int high = t->bits > 4;
    for (size_t k = 1; k < len; k++) {
        uint8_t *d = acc + (size_t)cols[k] * XG_BYTE_LANES;
        __m256i lo = _mm256_broadcastsi128_si256(_mm_loadu_si128((const __m128i *)t->low[logs[k]]));
        __m256i p0 = _mm256_shuffle_epi8(lo, l0), p1 = _mm256_shuffle_epi8(lo, l1);
        if (high) {
            __m256i hi = _mm256_broadcastsi128_si256(
                _mm_loadu_si128((const __m128i *)t->high[logs[k]]));
            p0 = _mm256_xor_si256(p0, _mm256_shuffle_epi8(hi, h0));
            p1 = _mm256_xor_si256(p1, _mm256_shuffle_epi8(hi, h1));
        }
        _mm256_storeu_si256((__m256i *)d,
            _mm256_xor_si256(_mm256_loadu_si256((const __m256i *)d), p0));
        _mm256_storeu_si256((__m256i *)(d + 32),
            _mm256_xor_si256(_mm256_loadu_si256((const __m256i *)(d + 32)), p1));
    }
}

__attribute__((target("avx512f,avx512bw,gfni")))
static void xg_bytes_affine(uint8_t *restrict acc, const uint32_t *cols, const uint32_t *logs,
                            size_t len, const uint8_t *x, const xg_tables *t) {
    __m512i v = _mm512_loadu_si512((const void *)x);
    for (size_t k = 1; k < len; k++) {
        uint8_t *d = acc + (size_t)cols[k] * XG_BYTE_LANES;
        __m512i a = _mm512_set1_epi64((long long)t->affine[logs[k]]);
        __m512i p = _mm512_gf2p8affine_epi64_epi8(v, a, 0);
        _mm512_storeu_si512((void *)d, _mm512_xor_si512(_mm512_loadu_si512((const void *)d), p));
    }
}

/* Each 128-bit lane holds two multipliers; selector 0x00 multiplies the low
   one and 0x01 the high one, each product landing in the low half, and
   UNPCKLQDQ puts the two products back in their lanes. */
__attribute__((target("pclmul,sse2")))
static void xg_words_pclmul(uint64_t *restrict acc, const uint32_t *cols, const uint32_t *vals,
                            size_t len, const uint64_t *x) {
    __m128i v[8];
    for (unsigned i = 0; i < 8; i++) v[i] = _mm_loadu_si128((const __m128i *)(x + 2 * i));
    for (size_t k = 1; k < len; k++) {
        uint64_t *d = acc + (size_t)cols[k] * XG_WORD_LANES;
        __m128i b = _mm_set1_epi64x((long long)vals[k]);
        for (unsigned i = 0; i < 8; i++) {
            __m128i p = _mm_unpacklo_epi64(_mm_clmulepi64_si128(v[i], b, 0x00),
                                           _mm_clmulepi64_si128(v[i], b, 0x01));
            __m128i *q = (__m128i *)(d + 2 * i);
            _mm_storeu_si128(q, _mm_xor_si128(_mm_loadu_si128(q), p));
        }
    }
}

__attribute__((target("pclmul,sse2")))
static void xg_word_pclmul(uint64_t *restrict acc, const uint32_t *cols, const uint32_t *vals,
                           size_t len, uint64_t c) {
    __m128i a = _mm_cvtsi64_si128((long long)c);
    for (size_t k = 1; k < len; k++) {
        __m128i p = _mm_clmulepi64_si128(a, _mm_cvtsi64_si128((long long)vals[k]), 0x00);
        acc[cols[k]] ^= (uint64_t)_mm_cvtsi128_si64(p);
    }
}

__attribute__((target("avx512f,vpclmulqdq")))
static void xg_words_vpclmul(uint64_t *restrict acc, const uint32_t *cols, const uint32_t *vals,
                             size_t len, const uint64_t *x) {
    __m512i v0 = _mm512_loadu_si512((const void *)x);
    __m512i v1 = _mm512_loadu_si512((const void *)(x + 8));
    for (size_t k = 1; k < len; k++) {
        uint64_t *d = acc + (size_t)cols[k] * XG_WORD_LANES;
        __m512i b = _mm512_set1_epi64((long long)vals[k]);
        __m512i p0 = _mm512_unpacklo_epi64(_mm512_clmulepi64_epi128(v0, b, 0x00),
                                           _mm512_clmulepi64_epi128(v0, b, 0x01));
        __m512i p1 = _mm512_unpacklo_epi64(_mm512_clmulepi64_epi128(v1, b, 0x00),
                                           _mm512_clmulepi64_epi128(v1, b, 0x01));
        _mm512_storeu_si512((void *)d, _mm512_xor_si512(_mm512_loadu_si512((const void *)d), p0));
        _mm512_storeu_si512((void *)(d + 8),
            _mm512_xor_si512(_mm512_loadu_si512((const void *)(d + 8)), p1));
    }
}

/* One PCLMULQDQ per entry gives the whole 128-bit product. */
__attribute__((target("pclmul,sse2"), noinline))
__attribute__((aligned(64)))
static void xg_wide_pclmul(uint64_t *restrict acc, const uint32_t *cols, const uint64_t *vals,
                           size_t len, uint64_t c) {
    __m128i a = _mm_cvtsi64_si128((long long)c);
    for (size_t k = 1; k < len; k++) {
        __m128i p = _mm_clmulepi64_si128(a, _mm_cvtsi64_si128((long long)vals[k]), 0x00);
        __m128i *q = (__m128i *)(acc + 2 * (size_t)cols[k]);
        _mm_storeu_si128(q, _mm_xor_si128(_mm_loadu_si128(q), p));
    }
}

/* The 128-bit product of `a` and `b` by PCLMULQDQ. */
__attribute__((target("pclmul,sse2")))
static void xg_clmul128_pclmul(uint64_t a, uint64_t b, uint64_t *lo, uint64_t *hi) {
    __m128i p = _mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)a),
                                     _mm_cvtsi64_si128((long long)b), 0x00);
    *lo = (uint64_t)_mm_cvtsi128_si64(p);
    *hi = (uint64_t)_mm_cvtsi128_si64(_mm_unpackhi_epi64(p, p));
}

/* CPUID leaf 1 ECX: PCLMULQDQ 1, OSXSAVE 27, AVX 28. Leaf 7 EBX: AVX2 5,
   AVX512F 16, AVX512BW 30; ECX: GFNI 8, VPCLMULQDQ 10. XCR0 bits 1-2 are the
   SSE and AVX state, 5-7 the AVX-512 state. XGETBV runs only once OSXSAVE is
   established. The result is a pure function of the machine, so a race
   between first callers stores the same value. */
static unsigned xg_features(void) {
    static atomic_uint cached = 0;
    unsigned known = atomic_load_explicit(&cached, memory_order_relaxed);
    if (known) return known;
    unsigned a, b, c, d, xcr = 0, r = 1;
    if (__get_cpuid(1, &a, &b, &c, &d)) {
        int pclmul = (c >> 1) & 1;
        if (pclmul) r |= 2;
        if (((c >> 27) & 1) && ((c >> 28) & 1)) {
            unsigned hi;
            __asm__ volatile("xgetbv" : "=a"(xcr), "=d"(hi) : "c"(0));
            (void)hi;
        }
        if ((xcr & 6) == 6 && __get_cpuid_count(7, 0, &a, &b, &c, &d)) {
            if ((b >> 5) & 1) r |= 4;                                    /* AVX2 */
            if ((xcr & 0xe6) == 0xe6 && ((b >> 16) & 1) && ((b >> 30) & 1)) {
                if ((c >> 8) & 1) r |= 8;                                /* GFNI */
                if ((c >> 10) & 1) r |= 16;                              /* VPCLMULQDQ */
            }
        }
    }
    atomic_store_explicit(&cached, r, memory_order_relaxed);
    return r;
}

static int xg_byte_level(void) {
    unsigned f = xg_features();
    return f & 8 ? XG_AFFINE : f & 4 ? XG_NIBBLE : XG_PORTABLE;
}

static int xg_word_level(void) {
    unsigned f = xg_features();
    return f & 16 ? XG_VPCLMUL : f & 2 ? XG_PCLMUL : XG_CLMUL_PORTABLE;
}
#else
#define XG_X86 0
static int xg_byte_level(void) { return XG_PORTABLE; }
static int xg_word_level(void) { return XG_CLMUL_PORTABLE; }
#endif

static inline void xg_bytes(int level, uint8_t *restrict acc, const uint32_t *cols,
                            const uint32_t *logs, size_t len, const uint8_t *x,
                            const xg_tables *t) {
#if XG_X86
    if (level == XG_AFFINE) { xg_bytes_affine(acc, cols, logs, len, x, t); return; }
    if (level == XG_NIBBLE) { xg_bytes_nibble(acc, cols, logs, len, x, t); return; }
#endif
    (void)level;
    xg_bytes_portable(acc, cols, logs, len, x, t);
}

static inline void xg_words(int level, uint64_t *restrict acc, const uint32_t *cols,
                            const uint32_t *vals, size_t len, const uint64_t *x) {
#if XG_X86
    if (level == XG_VPCLMUL) { xg_words_vpclmul(acc, cols, vals, len, x); return; }
    if (level == XG_PCLMUL) { xg_words_pclmul(acc, cols, vals, len, x); return; }
#endif
    (void)level;
    xg_words_portable(acc, cols, vals, len, x);
}

static inline void xg_word(int level, uint64_t *restrict acc, const uint32_t *cols,
                           const uint32_t *vals, size_t len, uint64_t c) {
#if XG_X86
    if (level >= XG_PCLMUL) { xg_word_pclmul(acc, cols, vals, len, c); return; }
#endif
    (void)level;
    xg_word_portable(acc, cols, vals, len, c);
}


static inline void xg_wide(int level, uint64_t *restrict acc, const uint32_t *cols,
                           const uint64_t *vals, size_t len, uint64_t c) {
#if XG_X86
    if (level >= XG_PCLMUL) { xg_wide_pclmul(acc, cols, vals, len, c); return; }
#endif
    (void)level;
    xg_wide_portable(acc, cols, vals, len, c);
}

static inline void xg_mul128(int level, uint64_t a, uint64_t b, uint64_t *lo, uint64_t *hi) {
#if XG_X86
    if (level >= XG_PCLMUL) { xg_clmul128_pclmul(a, b, lo, hi); return; }
#endif
    (void)level;
    xg_clmul128(a, b, lo, hi);
}

#endif
