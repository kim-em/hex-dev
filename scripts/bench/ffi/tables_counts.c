/* Diagnostic counts only; never link this observer into a timed executable.

   The tower-table observer: the entry counters of `meti_counts.c`, plus the
   bit sizes of the integer operands of the wrapped GMP arithmetic and
   comparison calls inside the counted region, including their machine-word
   operands. Lean keeps natural numbers below 2^63 and integers from -2^31
   to 2^31 - 1 as unboxed scalars, and most scalar arithmetic never reaches GMP,
   so these sizes cover only the wrapped calls. Each wrapper reads its
   operands before forwarding every argument once, since an output may alias
   an input. The record is printed at exit, after the region has closed. */

#define __wrap___gmpz_gcd hex_meti_wrap_gmpz_gcd
#define __wrap___gmpz_gcdext hex_meti_wrap_gmpz_gcdext
#include "meti_counts.c"
#undef __wrap___gmpz_gcd
#undef __wrap___gmpz_gcdext

#include <gmp.h>
#include <stdlib.h>

enum { ADD, MUL, DIV, SHIFT, GCD, POW, BITWISE, CMP, FAMILIES };
static const char *families[FAMILIES] =
    {"add", "mul", "div", "shift", "gcd", "pow", "bitwise", "cmp"};
#define BUCKETS 40
static uint64_t calls[FAMILIES], operands[FAMILIES], histogram[FAMILIES][BUCKETS];
static uint64_t max_bits[FAMILIES];

/* The wrappers receive the runtime's `mpz_t` operands; GMP's own header
   gives their type. */
_Static_assert(GMP_LIMB_BITS == 64 && GMP_NAIL_BITS == 0 &&
               sizeof(mp_limb_t) == sizeof(unsigned long),
               "64-bit GMP limbs without nail bits");

static uint64_t bits(const void *value) {
    const __mpz_struct *z = value;
    uint64_t n = (uint64_t)(z->_mp_size < 0 ? -(int64_t)z->_mp_size : z->_mp_size);
    if (n == 0) return 0;
    return (n - 1) * 64 + (64 - (uint64_t)__builtin_clzl(z->_mp_d[n - 1]));
}

/* Bucket 0 holds zero. Bucket `b >= 1` holds the sizes whose least power of
   two bound, at least 2, is `2^b` bits. */
static unsigned bucket(uint64_t size) {
    if (size == 0) return 0;
    unsigned b = 1;
    while (b + 1 < BUCKETS && ((uint64_t)1 << b) < size) b++;
    return b;
}

static void record(unsigned family, uint64_t size) {
    increment(&operands[family]);
    increment(&histogram[family][bucket(size)]);
    if (size > max_bits[family]) max_bits[family] = size;
}

static void operand(unsigned family, const void *value) { record(family, bits(value)); }

static uint64_t word_bits(unsigned long w) { return w ? 64 - (uint64_t)__builtin_clzl(w) : 0; }

static uint64_t magnitude(long w) {
    return word_bits(w < 0 ? -(unsigned long)w : (unsigned long)w);
}

static void call1(unsigned family, const void *a) {
    if (!active) return;
    increment(&calls[family]);
    operand(family, a);
}

/* An integer operand and a machine-word integer operand. */
static void call_word(unsigned family, const void *a, uint64_t word) {
    if (!active) return;
    increment(&calls[family]);
    operand(family, a);
    record(family, word);
}

static void call2(unsigned family, const void *a, const void *b) {
    if (!active) return;
    increment(&calls[family]);
    operand(family, a);
    operand(family, b);
}

#define WRAP2(name, family) \
    extern void __real___gmpz_##name(void *, const void *, const void *); \
    void __wrap___gmpz_##name(void *r, const void *a, const void *b) { \
        call2(family, a, b); \
        __real___gmpz_##name(r, a, b); \
    }
/* A shift: the count is a bit count, not an integer operand. */
#define WRAP_SHIFT(name) \
    extern void __real___gmpz_##name(void *, const void *, unsigned long); \
    void __wrap___gmpz_##name(void *r, const void *a, unsigned long b) { \
        call1(SHIFT, a); \
        __real___gmpz_##name(r, a, b); \
    }
/* An integer operand and a word operand; `size` gives the word's bit size. */
#define WRAP_WORD(name, family, type, size) \
    extern void __real___gmpz_##name(void *, const void *, type); \
    void __wrap___gmpz_##name(void *r, const void *a, type b) { \
        call_word(family, a, size(b)); \
        __real___gmpz_##name(r, a, b); \
    }

WRAP2(add, ADD)
WRAP2(sub, ADD)
WRAP_WORD(add_ui, ADD, unsigned long, word_bits)
WRAP_WORD(sub_ui, ADD, unsigned long, word_bits)
WRAP2(mul, MUL)
WRAP_WORD(mul_si, MUL, long, magnitude)
WRAP_WORD(mul_ui, MUL, unsigned long, word_bits)
WRAP2(divexact, DIV)
WRAP2(tdiv_q, DIV)
WRAP2(tdiv_r, DIV)
WRAP_SHIFT(mul_2exp)
WRAP_SHIFT(tdiv_q_2exp)
WRAP_SHIFT(fdiv_q_2exp)
WRAP_SHIFT(fdiv_r_2exp)
WRAP_WORD(pow_ui, POW, unsigned long, word_bits)
WRAP2(and, BITWISE)
WRAP2(ior, BITWISE)
WRAP2(xor, BITWISE)

/* Returns the absolute value of the remainder. */
extern unsigned long __real___gmpz_tdiv_q_ui(void *, const void *, unsigned long);
unsigned long __wrap___gmpz_tdiv_q_ui(void *q, const void *a, unsigned long b) {
    call_word(DIV, a, word_bits(b));
    return __real___gmpz_tdiv_q_ui(q, a, b);
}

extern int __real___gmpz_cmp(const void *, const void *);
int __wrap___gmpz_cmp(const void *a, const void *b) {
    call2(CMP, a, b);
    return __real___gmpz_cmp(a, b);
}

extern int __real___gmpz_cmp_si(const void *, long);
int __wrap___gmpz_cmp_si(const void *a, long b) {
    call_word(CMP, a, magnitude(b));
    return __real___gmpz_cmp_si(a, b);
}

extern int __real___gmpz_cmp_ui(const void *, unsigned long);
int __wrap___gmpz_cmp_ui(const void *a, unsigned long b) {
    call_word(CMP, a, word_bits(b));
    return __real___gmpz_cmp_ui(a, b);
}

extern void __real___gmpz_tdiv_qr(void *, void *, const void *, const void *);
void __wrap___gmpz_tdiv_qr(void *q, void *r, const void *a, const void *b) {
    call2(DIV, a, b);
    __real___gmpz_tdiv_qr(q, r, a, b);
}

extern void __real___gmpz_powm(void *, const void *, const void *, const void *);
void __wrap___gmpz_powm(void *r, const void *a, const void *e, const void *m) {
    if (active) {
        increment(&calls[POW]);
        operand(POW, a);
        operand(POW, e);
        operand(POW, m);
    }
    __real___gmpz_powm(r, a, e, m);
}

void __wrap___gmpz_gcd(void *g, const void *a, const void *b) {
    call2(GCD, a, b);
    hex_meti_wrap_gmpz_gcd(g, a, b);
}

void __wrap___gmpz_gcdext(void *g, void *s, void *t, const void *a, const void *b) {
    call2(GCD, a, b);
    hex_meti_wrap_gmpz_gcdext(g, s, t, a, b);
}

static void report(void) {
    if (begins != 1 || ends != 1) return;
    fprintf(stderr, "METI OPERANDS {\"schema\":1,\"valid\":%s,\"families\":{",
            !invalid && !overflow ? "true" : "false");
    for (unsigned f = 0; f < FAMILIES; f++) {
        fprintf(stderr, "%s\"%s\":{\"calls\":%llu,\"operands\":%llu,\"max_bits\":%llu,"
                "\"histogram\":{", f ? "," : "", families[f], (unsigned long long)calls[f],
                (unsigned long long)operands[f], (unsigned long long)max_bits[f]);
        int first = 1;
        for (unsigned b = 0; b < BUCKETS; b++) {
            if (!histogram[f][b]) continue;
            unsigned long long upper = b == 0 ? 0 : (unsigned long long)1 << b;
            fprintf(stderr, "%s\"%llu\":%llu", first ? "" : ",", upper,
                    (unsigned long long)histogram[f][b]);
            first = 0;
        }
        fprintf(stderr, "}}");
    }
    fprintf(stderr, "}}\n");
    fflush(stderr);
}

__attribute__((constructor)) static void register_report(void) { atexit(report); }
