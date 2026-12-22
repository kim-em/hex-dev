/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */

#include <lean/lean.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include "extension_group.h"

/* Implements Extension.Elimination.attemptPortable
   (HexGroebner/ExtensionMatrix.lean): `eliminateWith` in a `Field`'s code
   arithmetic when `Elimination.fits` holds, `none` otherwise.

   Arguments: F : @& Field, columns : @& Nat, reducers targets : @& Array Row,
   provenance : Bool, budget : @& Nat, independent : Bool. Result: Option Echelon.

   Lean layouts (all fields boxed objects unless noted):
     Field.table T binary   tag 0, 1 object, uint8 `binary`
     Field.binary n irr     tag 1, 2 objects
     Field.prime p          tag 2, 1 object
     Table                  size exp log zech negOne
     Row                    columns coefficients
     RowOp.addScaled l r c  tag 0, 3 objects; RowOp.scale r c tag 1, 2 objects
     Pivot                  row target derivation multiplier
     Echelon                rows trace work, uint8 `complete`

   The elimination follows `eliminateWith` step for step, with the same work
   units and the same allowance checks, so the work, the rows and the trace
   agree. Packed calls (`attemptPackedPortable`) check the allowance once,
   after the elimination, and reduce targets in groups where the field and the
   machine allow it (see "Grouped reduction" below). Arithmetic:
   - tables: `mul x y = exp[log x + log y]`, `neg x = exp[log x + negOne]`,
     `inv x = exp[(m - log x) % m]`, `add` by Zech logarithms, or exclusive or
     for binary tables. `Field.valid` bounds every table entry, so every index
     is in range and agrees with the `getD` reads of the model; exponentials
     are nonzero, so products and negations of nonzero codes are nonzero, and
     binary tables have power-of-two size, so exclusive or stays a code.
     Pivot rows keep the logarithms of their codes.
   - GF(2^n), n <= 32: the accumulator holds unreduced carry-less sums, below
     2^(2n-1) <= 2^63. For 32 < n <= 63, `run_wide` keeps 64-bit codes and
     128-bit unreduced sums, on Lean rows only. A column is reduced once, when
     it is read; reduction is linear, so this is the model's reduced sum. Products use PCLMULQDQ when
     the machine has it, or a 16-entry multiple table of the row multiplier
     (`extension_group.h`); reduction folds the bits above n by
     4-bit tables of `v * x^(n + 4i) mod (x^n + irr)`.
   - residues modulo p < 2^62 (`run_prime`): 64-bit codes, with the
     accumulator cells lazy in [0, 2p) and reduced once, when a column is
     read. Products are exact through 128-bit arithmetic, so every result is
     the model's residue whether or not p is prime.
   Scratch storage is freed before return; allocation failure aborts through
   the Lean runtime. */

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

/* Whether the Nat `o` is below `bound` (at most 2^63), storing it in `out`. */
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

static inline lean_object *box_u64(uint64_t v) { return lean_uint64_to_nat(v); }

enum { TABLE, BINARY_TABLE, CLMUL, PRIME, CLMUL_WIDE };

typedef struct {
    int kind;
    uint64_t q, m;            /* codes, m = q - 1 for tables */
    uint32_t *exp, *log, *zech;
    uint64_t neg_one;
    unsigned n;               /* CLMUL degree */
    uint64_t irr;
    uint64_t fold[8][16];     /* CLMUL: v * x^(n + 4i) mod f */
    uint64_t wfold[16][16];   /* CLMUL_WIDE: v * x^(n + 4i) mod f */
} field_t;

static void field_free(field_t *f) {
    free(f->exp); free(f->log); free(f->zech);
}

static size_t checked_mul(size_t a, size_t b) {
    if (a != 0 && b > SIZE_MAX / a) lean_internal_panic_out_of_memory();
    return a * b;
}

/* Read an `Array Nat` into uint32 entries in [low, bound). */
static int read_array(b_lean_obj_arg a, size_t size, uint64_t low, uint64_t bound, uint32_t **out) {
    if (lean_array_size(a) != size) return 0;
    uint32_t *r = xmalloc(checked_mul(size, sizeof(uint32_t)));
    for (size_t i = 0; i < size; i++) {
        uint64_t v;
        if (!read_nat(lean_array_get_core(a, i), bound, &v) || v < low) { free(r); return 0; }
        r[i] = (uint32_t)v;
    }
    *out = r;
    return 1;
}

/* Unreduced carry-less product of codes below 2^32. */
static inline uint64_t clmul_slow(uint64_t a, uint64_t b) {
    uint64_t r = 0;
    for (unsigned i = 0; i < 32; i++)
        if ((b >> i) & 1) r ^= a << i;
    return r;
}

static inline uint64_t clmul_reduce(const field_t *f, uint64_t x) {
    uint64_t high = x >> f->n;
    x &= (UINT64_C(1) << f->n) - 1;
    for (unsigned i = 0; high; i++, high >>= 4) x ^= f->fold[i][high & 15];
    return x;
}

static uint64_t slow_reduce(unsigned n, uint64_t irr, uint64_t x) {
    for (int j = 63 - (int)n; j >= 0; j--)
        if ((x >> (n + (unsigned)j)) & 1) x ^= (UINT64_C(1) << (n + (unsigned)j)) ^ (irr << j);
    return x;
}

/* `x = lo + 2^64 hi` reduced by `x^n = irr`, from the top bit, for 32 < n <= 63. */
static uint64_t slow_reduce128(unsigned n, uint64_t irr, uint64_t lo, uint64_t hi) {
    for (int j = 127; j >= (int)n; j--) {
        int set = j >= 64 ? (int)((hi >> (j - 64)) & 1) : (int)((lo >> j) & 1);
        if (!set) continue;
        /* Clear bit j and add irr * x^(j - n). */
        if (j >= 64) hi ^= UINT64_C(1) << (j - 64); else lo ^= UINT64_C(1) << j;
        unsigned s = (unsigned)j - n;
        lo ^= s < 64 ? irr << s : 0;
        hi ^= s == 0 ? 0 : s < 64 ? irr >> (64 - s) : irr << (s - 64);
    }
    return lo;
}

/* An unreduced carry-less sum below 2^(2n-1) reduced by folding the bits above
   `n` four at a time. */
static inline uint64_t wide_reduce(const field_t *f, uint64_t lo, uint64_t hi) {
    uint64_t high = (lo >> f->n) | (hi << (64 - f->n));
    uint64_t x = lo & ((UINT64_C(1) << f->n) - 1);
    for (unsigned i = 0; high; i++, high >>= 4) x ^= f->wfold[i][high & 15];
    return x;
}

/* `Field.valid` and the arithmetic tables. */
static int field_read(b_lean_obj_arg F, field_t *f) {
    memset(f, 0, sizeof(*f));
    if (lean_obj_tag(F) == 0) {
        b_lean_obj_arg T = lean_ctor_get(F, 0);
        int binary = lean_ctor_get_uint8(F, sizeof(void *));
        uint64_t q;
        if (!read_nat(lean_ctor_get(T, 0), 65537, &q) || q < 2) return 0;
        uint64_t m = q - 1, neg_one;
        f->kind = binary ? BINARY_TABLE : TABLE;
        f->q = q; f->m = m;
        if (binary && (q & m) != 0) return 0;
        if (!read_nat(lean_ctor_get(T, 4), m, &neg_one)) return 0;
        f->neg_one = neg_one;
        if (!read_array(lean_ctor_get(T, 1), 2 * m, 1, q, &f->exp)) return 0;
        if (!read_array(lean_ctor_get(T, 2), q, 0, m, &f->log)) { field_free(f); return 0; }
        if (!read_array(lean_ctor_get(T, 3), m, 0, m + 1, &f->zech)) { field_free(f); return 0; }
        return 1;
    }
    if (lean_obj_tag(F) == 2) {
        uint64_t p;
        if (!read_nat(lean_ctor_get(F, 0), UINT64_C(1) << 62, &p) || p < 2) return 0;
        f->kind = PRIME; f->q = p;
        return 1;
    }
    uint64_t n, irr;
    if (!read_nat(lean_ctor_get(F, 0), 64, &n) || n < 1) return 0;
    if (!read_nat(lean_ctor_get(F, 1), UINT64_C(1) << n, &irr)) return 0;
    f->n = (unsigned)n; f->irr = irr; f->q = UINT64_C(1) << n;
    if (n > 32) {
        f->kind = CLMUL_WIDE;
        for (unsigned i = 0; i < 16; i++)
            for (uint64_t v = 0; v < 16; v++) {
                unsigned shift = f->n + 4 * i;
                uint64_t lo = shift < 64 ? v << shift : 0;
                uint64_t hi = shift < 64 ? (shift ? v >> (64 - shift) : 0) : v << (shift - 64);
                f->wfold[i][v] = shift + 4 <= 128 ? slow_reduce128(f->n, irr, lo, hi) : 0;
            }
        return 1;
    }
    f->kind = CLMUL;
    for (unsigned i = 0; i < 8; i++)
        for (uint64_t v = 0; v < 16; v++) {
            unsigned shift = f->n + 4 * i;
            f->fold[i][v] = shift + 4 <= 64 ? slow_reduce(f->n, irr, v << shift) : 0;
        }
    return 1;
}

static inline uint64_t field_mul(const field_t *f, uint64_t a, uint64_t b) {
    if (f->kind == CLMUL) return clmul_reduce(f, clmul_slow(a, b));
    if (f->kind == CLMUL_WIDE) {
        uint64_t lo, hi;
        xg_clmul128(a, b, &lo, &hi);
        return wide_reduce(f, lo, hi);
    }
    if (a == 0 || b == 0) return 0;
    return f->exp[f->log[a] + f->log[b]];
}

static inline uint64_t zech_add(const field_t *f, uint64_t a, uint64_t b) {
    if (a == 0) return b;
    if (b == 0) return a;
    uint64_t la = f->log[a], lb = f->log[b], m = f->m;
    uint64_t d = la <= lb ? lb - la : lb + m - la;
    uint64_t z = f->zech[d];
    return z == m ? 0 : f->exp[la + z];
}

static inline uint64_t field_neg(const field_t *f, uint64_t a) {
    if (f->kind != TABLE || a == 0) return a;
    return f->exp[f->log[a] + f->neg_one];
}

static uint64_t field_inv(const field_t *f, uint64_t a) {
    if (f->kind != CLMUL && f->kind != CLMUL_WIDE) return f->exp[(f->m - f->log[a]) % f->m];
    /* binaryPower n irr n 1 a (2^n - 2) */
    uint64_t acc = 1, e = f->q - 2;
    for (unsigned i = 0; i < f->n; i++) {
        if (e & 1) acc = field_mul(f, acc, a);
        a = field_mul(f, a, a);
        e >>= 1;
    }
    return acc;
}

typedef struct {
    size_t len;
    uint32_t *cols;
    uint32_t *vals;   /* logarithms for table fields, codes otherwise */
} row_t;

/* `Elimination.rowFits`; stores the row when it fits. */
static int row_read(b_lean_obj_arg row, const field_t *f, uint64_t columns, row_t *out) {
    b_lean_obj_arg cs = lean_ctor_get(row, 0), vs = lean_ctor_get(row, 1);
    size_t len = lean_array_size(cs);
    if (lean_array_size(vs) != len) return 0;
    out->len = len;
    out->cols = xmalloc(checked_mul(len, sizeof(uint32_t)));
    out->vals = xmalloc(checked_mul(len, sizeof(uint32_t)));
    uint64_t prev = 0;
    for (size_t k = 0; k < len; k++) {
        uint64_t c, v;
        if (!read_nat(lean_array_get_core(cs, k), columns, &c) ||
            !read_nat(lean_array_get_core(vs, k), f->q, &v) || v == 0 ||
            (k > 0 && prev >= c)) {
            free(out->cols); free(out->vals);
            return 0;
        }
        prev = c;
        out->cols[k] = (uint32_t)c;
        out->vals[k] = (uint32_t)v;
    }
    return 1;
}

static void row_logs(row_t *r, const field_t *f) {
    if (f->kind == CLMUL) return;
    for (size_t k = 0; k < r->len; k++) r->vals[k] = f->log[r->vals[k]];
}

/* Entries may reach 2^32 - 1, beyond the scalar range of 32-bit runtimes. */
static lean_object *nat_array(const uint32_t *xs, size_t len) {
    lean_object *a = lean_alloc_array(len, len);
    for (size_t k = 0; k < len; k++) lean_array_set_core(a, k, lean_uint64_to_nat(xs[k]));
    return a;
}

static lean_object *lean_row(const uint32_t *cols, const uint32_t *vals, size_t len) {
    lean_object *r = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(r, 0, nat_array(cols, len));
    lean_ctor_set(r, 1, nat_array(vals, len));
    return r;
}

static lean_object *echelon(lean_object *rows, lean_object *trace, uint64_t work, int complete) {
    lean_object *e = lean_alloc_ctor(0, 3, 1);
    lean_ctor_set(e, 0, rows);
    lean_ctor_set(e, 1, trace);
    lean_ctor_set(e, 2, box_u64(work));
    lean_ctor_set_uint8(e, 3 * sizeof(void *), (uint8_t)complete);
    return e;
}

static lean_object *some(lean_object *x) {
    lean_object *r = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(r, 0, x);
    return r;
}

/* Packed storage (`Row.ofPacked`): u32 little-endian columns and codes of
   `width` bytes, the same whole number of entries in both buffers. */
static inline uint64_t read_le(const uint8_t *p, unsigned width) {
    uint64_t v = 0;
    for (unsigned b = 0; b < width; b++) v |= (uint64_t)p[b] << (8 * b);
    return v;
}

static inline void write_le(uint8_t *p, uint64_t v, unsigned width) {
    for (unsigned b = 0; b < width; b++) p[b] = (uint8_t)(v >> (8 * b));
}

/* `Row.ofPacked` followed by `Elimination.rowFits`; stores the row when it fits. */
static int row_read_packed(b_lean_obj_arg row, const field_t *f, uint64_t columns,
                           unsigned width, row_t *out) {
    b_lean_obj_arg cs = lean_ctor_get(row, 0), vs = lean_ctor_get(row, 1);
    size_t cbytes = lean_sarray_size(cs), vbytes = lean_sarray_size(vs);
    size_t len = cbytes / 4;
    if (cbytes != 4 * len || vbytes != (size_t)width * len) return 0;
    const uint8_t *cp = lean_sarray_cptr(cs), *vp = lean_sarray_cptr(vs);
    out->len = len;
    out->cols = xmalloc(checked_mul(len, sizeof(uint32_t)));
    out->vals = xmalloc(checked_mul(len, sizeof(uint32_t)));
    uint64_t prev = 0;
    for (size_t k = 0; k < len; k++) {
        uint64_t c = read_le(cp + 4 * k, 4), v = read_le(vp + (size_t)width * k, width);
        if (c >= columns || v == 0 || v >= f->q || (k > 0 && prev >= c)) {
            free(out->cols); free(out->vals);
            return 0;
        }
        prev = c;
        out->cols[k] = (uint32_t)c;
        out->vals[k] = (uint32_t)v;
    }
    return 1;
}

static lean_object *packed_bytes(const uint32_t *xs, size_t len, unsigned width) {
    lean_object *a = lean_alloc_sarray(1, len * width, len * width);
    uint8_t *p = lean_sarray_cptr(a);
    for (size_t k = 0; k < len; k++) write_le(p + (size_t)width * k, xs[k], width);
    return a;
}

/* `SparseRow` of `Row.toPacked`. */
static lean_object *packed_row(const uint32_t *cols, const uint32_t *vals, size_t len,
                               unsigned width) {
    lean_object *r = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(r, 0, packed_bytes(cols, len, 4));
    lean_ctor_set(r, 1, packed_bytes(vals, len, width));
    return r;
}

/* A new pivot or independent remainder: `Pivot`, or `PackedPivot` (row target)
   when `width` is nonzero. */
static lean_object *pivot_object(const uint32_t *keys, const uint32_t *values, size_t len,
                                 uint64_t target, int provenance, uint64_t node, uint64_t m,
                                 unsigned width) {
    if (width) {
        lean_object *pivot = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(pivot, 0, packed_row(keys, values, len, width));
        lean_ctor_set(pivot, 1, box_u64(target));
        return pivot;
    }
    lean_object *pivot = lean_alloc_ctor(0, 4, 0);
    lean_ctor_set(pivot, 0, lean_row(keys, values, len));
    lean_ctor_set(pivot, 1, box_u64(target));
    lean_ctor_set(pivot, 2, provenance ? some(box_u64(node)) : lean_box(0));
    lean_ctor_set(pivot, 3, box_u64(m));
    return pivot;
}

/* `PackedEchelon`: rows work, uint8 `complete`. */
static lean_object *packed_echelon(lean_object *rows, uint64_t work, int complete) {
    lean_object *e = lean_alloc_ctor(0, 2, 1);
    lean_ctor_set(e, 0, rows);
    lean_ctor_set(e, 1, box_u64(work));
    lean_ctor_set_uint8(e, 2 * sizeof(void *), (uint8_t)complete);
    return e;
}

/* Grouped reduction (packed calls only).

   The remainder of a row by a set of pivots with distinct leading columns,
   each zero before its leading column, is the unique row with zeros at every
   leading column that differs from the row by a combination of the pivots,
   and the pivots `eliminateWith` applies, with their coefficients, are
   exactly that combination's nonzero terms. Each group of targets is
   therefore first reduced, all lanes at once, by every pivot made before the
   group starts, and then one target at a time by the pivots made from earlier
   targets of the group: a new pivot has zeros at the leading columns of every
   pivot it was reduced by, so this gives the rows of `eliminateWith`. The
   work of a target is also order-independent: one unit per column from its
   first column to the last column of it or of any pivot applied to it, plus
   the lengths of the applied pivots and of the scaling. `lane_t` keeps the
   grouped share of it. */
typedef struct {
    uint64_t first, last, applied;
    int live;
} lane_t;

typedef struct {
    int bytes, level;
    unsigned lanes;
    size_t stride;
    xg_tables *tables;
    uint8_t *block, *acc;
} group_t;

static void row_push(row_t *r, size_t *cap, uint32_t col, uint32_t val) {
    if (r->len == *cap) {
        size_t next = *cap ? 2 * *cap : 8;
        r->cols = realloc(r->cols, checked_mul(next, sizeof(uint32_t)));
        r->vals = realloc(r->vals, checked_mul(next, sizeof(uint32_t)));
        if (!r->cols || !r->vals) lean_internal_panic_out_of_memory();
        *cap = next;
    }
    r->cols[r->len] = col;
    r->vals[r->len] = val;
    r->len++;
}

static inline int bytes_zero(const uint8_t *p) {
    uint64_t w[XG_BYTE_LANES / 8];
    memcpy(w, p, sizeof(w));
    uint64_t any = 0;
    for (unsigned i = 0; i < XG_BYTE_LANES / 8; i++) any |= w[i];
    return any == 0;
}

/* Whether the field and the machine have a grouped row update; prepares it. */
static int group_init(group_t *g, const field_t *f, uint64_t columns) {
    memset(g, 0, sizeof(*g));
    g->bytes = f->kind == BINARY_TABLE && f->q <= 256;
    g->level = g->bytes ? xg_byte_level() : f->kind == CLMUL ? xg_word_level() : 0;
#ifdef HEX_GROEBNER_EXTENSION_SELFTEST
    if (xg_forced >= 0 && g->level > 0) g->level = xg_forced;
#endif
    if (g->level == 0) return 0;
    g->lanes = g->bytes ? XG_BYTE_LANES : XG_WORD_LANES;
    g->stride = g->bytes ? XG_BYTE_LANES : XG_WORD_LANES * sizeof(uint64_t);
    if (g->bytes) {
        unsigned bits = 0;
        while ((UINT64_C(1) << bits) < f->q) bits++;
        g->tables = xmalloc(sizeof(xg_tables));
        xg_tables_init(g->tables, f->exp, f->log, (unsigned)f->m, bits);
    }
    g->block = xcalloc(checked_mul((size_t)columns, g->stride) + 64, 1);
    g->acc = g->block + ((64 - ((uintptr_t)g->block & 63)) & 63);
    return 1;
}

static void group_free(group_t *g) { free(g->block); free(g->tables); }

/* Reduce `count <= lanes` targets by the pivots (codes as logarithms for
   tables) indexed by `pivot_of`, replacing each by its remainder. The
   accumulators are zero before and after. */
static void group_reduce(const group_t *g, const field_t *f, const row_t *pivots,
                         const uint32_t *pivot_of, row_t *targets, size_t count, lane_t *info) {
    uint8_t *acc = g->acc;
    size_t stride = g->stride;
    uint64_t lo = UINT64_MAX, hi = 0;
    for (size_t l = 0; l < count; l++) {
        row_t *t = &targets[l];
        lane_t *e = &info[l];
        e->applied = 0;
        e->live = t->len != 0;
        if (!e->live) continue;
        e->first = t->cols[0];
        e->last = t->cols[t->len - 1];
        if (e->first < lo) lo = e->first;
        if (e->last > hi) hi = e->last;
        for (size_t k = 0; k < t->len; k++) {
            uint8_t *p = acc + (size_t)t->cols[k] * stride;
            if (g->bytes) p[l] = (uint8_t)t->vals[k];
            else ((uint64_t *)p)[l] = t->vals[k];
        }
    }
    if (lo == UINT64_MAX) return;
    row_t rem[XG_BYTE_LANES];
    size_t cap[XG_BYTE_LANES];
    memset(rem, 0, sizeof(rem));
    memset(cap, 0, sizeof(cap));
    uint8_t xb[XG_BYTE_LANES];
    uint64_t xw[XG_WORD_LANES];
    /* Every pivot applied at a column has its leading column there, so the
       column is final once reached. */
    for (uint64_t col = lo; col <= hi; col++) {
        uint8_t *p = acc + (size_t)col * stride;
        uint64_t mask = 0;
        if (g->bytes) {
            if (bytes_zero(p)) continue;
            memcpy(xb, p, XG_BYTE_LANES);
            memset(p, 0, XG_BYTE_LANES);
            for (unsigned l = 0; l < count; l++)
                if (xb[l]) mask |= UINT64_C(1) << l;
        } else {
            uint64_t *w = (uint64_t *)p, any = 0;
            for (unsigned l = 0; l < XG_WORD_LANES; l++) any |= w[l];
            if (any == 0) continue;
            for (unsigned l = 0; l < XG_WORD_LANES; l++) {
                xw[l] = w[l] ? clmul_reduce(f, w[l]) : 0;
                w[l] = 0;
                if (xw[l]) mask |= UINT64_C(1) << l;
            }
        }
        uint32_t pv = pivot_of[col];
        if (pv == 0) {
            while (mask) {
                unsigned l = (unsigned)__builtin_ctzll(mask);
                mask &= mask - 1;
                row_push(&rem[l], &cap[l], (uint32_t)col,
                         g->bytes ? xb[l] : (uint32_t)xw[l]);
            }
            continue;
        }
        if (mask == 0) continue;
        const row_t *r = &pivots[pv - 1];
        if (g->bytes) xg_bytes(g->level, acc, r->cols, r->vals, r->len, xb, g->tables);
        else xg_words(g->level, (uint64_t *)acc, r->cols, r->vals, r->len, xw);
        uint64_t rl = r->cols[r->len - 1];
        if (rl > hi) hi = rl;
        while (mask) {
            lane_t *e = &info[__builtin_ctzll(mask)];
            mask &= mask - 1;
            e->applied += r->len;
            if (rl > e->last) e->last = rl;
        }
    }
    for (size_t l = 0; l < count; l++) {
        row_t *t = &targets[l];
        if (!info[l].live) continue;
        free(t->cols); free(t->vals);
        if (rem[l].len == 0) {
            t->len = 0;
            t->cols = xmalloc(sizeof(uint32_t));
            t->vals = xmalloc(sizeof(uint32_t));
        } else {
            *t = rem[l];
        }
    }
}

/* The elimination of `eliminateWith` on Lean rows (`width == 0`) or on packed
   rows of `width` bytes per code. Takes ownership of `f`'s tables. */
static lean_object *run(field_t *fp, b_lean_obj_arg columns_arg, b_lean_obj_arg reducers,
                        b_lean_obj_arg targets, int provenance, b_lean_obj_arg budget_arg,
                        int independent, unsigned width) {
    field_t f = *fp;
    uint64_t columns, budget;
    size_t nr = lean_array_size(reducers), nt = lean_array_size(targets);
    if (!read_nat(columns_arg, UINT64_C(2147483648), &columns) ||
        (uint64_t)nr + nt >= UINT64_C(2147483648)) {
        field_free(&f);
        return lean_box(0);
    }
    /* `fits`: nt * (columns^2 + 2 columns + 1) < 2^63, the bound on the work
       of the targets, so `work` never overflows and every budget at or above
       2^63 is never exceeded. columns < 2^31 keeps `per` below 2^63. */
    uint64_t per = columns * columns + 2 * columns + 1;
    if ((uint64_t)nt > ((UINT64_C(1) << 63) - 1) / per) {
        field_free(&f);
        return lean_box(0);
    }
    if (!read_nat(budget_arg, UINT64_C(1) << 63, &budget)) budget = UINT64_MAX;
    /* Packed calls check the budget once, at the end. */
    uint64_t limit = width ? UINT64_MAX : budget;
    /* Pivots: reducers first, then new rows. */
    row_t *pivots = xmalloc(checked_mul(nr + nt, sizeof(row_t)));
    size_t np = 0;
    uint32_t *pivot_of = xcalloc((size_t)columns, sizeof(uint32_t));
    uint64_t *nodes = xmalloc(checked_mul(nr + nt, sizeof(uint64_t)));
    row_t *rows_t = xmalloc(checked_mul(nt, sizeof(row_t)));
    size_t nread = 0;
    int ok = 1;
    for (size_t i = 0; i < nr && ok; i++) {
        int read = width ? row_read_packed(lean_array_get_core(reducers, i), &f, columns, width,
                                           &pivots[np])
                         : row_read(lean_array_get_core(reducers, i), &f, columns, &pivots[np]);
        if (!read) { ok = 0; break; }
        np++;
        if (pivots[i].len == 0 || pivots[i].vals[0] != 1 || pivot_of[pivots[i].cols[0]] != 0) ok = 0;
        else pivot_of[pivots[i].cols[0]] = (uint32_t)(i + 1);
    }
    for (size_t i = 0; i < nt && ok; i++) {
        int read = width ? row_read_packed(lean_array_get_core(targets, i), &f, columns, width,
                                           &rows_t[i])
                         : row_read(lean_array_get_core(targets, i), &f, columns, &rows_t[i]);
        if (!read) ok = 0;
        else nread++;
    }
    lean_object *result = lean_box(0);
    if (ok) {
        for (size_t i = 0; i < nr; i++) { row_logs(&pivots[i], &f); nodes[i] = i; }
        group_t group;
        int grouped = width && nt > 1 && group_init(&group, &f, columns);
        lane_t *info = grouped ? xmalloc(checked_mul(nt, sizeof(lane_t))) : NULL;
        uint64_t base = nr + nt;
        uint64_t *acc = xcalloc((size_t)columns, sizeof(uint64_t));
        uint32_t *keys = xmalloc(checked_mul((size_t)columns, sizeof(uint32_t)));
        uint32_t *values = xmalloc(checked_mul((size_t)columns, sizeof(uint32_t)));
        lean_object *rows = lean_mk_empty_array();
        lean_object *trace = lean_mk_empty_array();
        uint64_t work = 0;
        size_t ntrace = 0;
        int complete = 1;
        int word_level = f.kind == CLMUL ? xg_word_level() : 0;
#ifdef HEX_GROEBNER_EXTENSION_SELFTEST
        if (xg_forced >= 0 && word_level > 0) word_level = xg_forced;
#endif
        for (size_t ti = 0; ti < nt && complete; ti++) {
            if (grouped && ti % group.lanes == 0)
                group_reduce(&group, &f, pivots, pivot_of, rows_t + ti,
                             nt - ti < group.lanes ? nt - ti : group.lanes, info + ti);
            row_t *t = &rows_t[ti];
            if (t->len == 0) {
                if (grouped && info[ti].live)
                    work += info[ti].last - info[ti].first + 1 + info[ti].applied;
                continue;
            }
            for (size_t k = 0; k < t->len; k++) acc[t->cols[k]] = t->vals[k];
            uint64_t node = nr + ti;
            uint64_t last = t->cols[t->len - 1];
            size_t len = 0;
            for (uint64_t col = t->cols[0]; col <= last; col++) {
                work++;
                uint64_t a = acc[col];
                if (f.kind == CLMUL) a = clmul_reduce(&f, a);
                if (a == 0) { acc[col] = 0; continue; }
                acc[col] = 0;
                uint32_t p = pivot_of[col];
                if (p == 0) {
                    keys[len] = (uint32_t)col;
                    values[len] = (uint32_t)a;
                    len++;
                    continue;
                }
                const row_t *r = &pivots[p - 1];
                uint64_t c = field_neg(&f, a);
                if (f.kind == CLMUL) {
                    xg_word(word_level, acc, r->cols, r->vals, r->len, c);
                } else {
                    uint64_t lc = f.log[c];
                    if (f.kind == BINARY_TABLE) {
                        for (size_t k = 1; k < r->len; k++)
                            acc[r->cols[k]] ^= f.exp[lc + r->vals[k]];
                    } else {
                        for (size_t k = 1; k < r->len; k++) {
                            uint64_t *x = &acc[r->cols[k]];
                            *x = zech_add(&f, *x, f.exp[lc + r->vals[k]]);
                        }
                    }
                }
                work += r->len;
                if (r->cols[r->len - 1] > last) last = r->cols[r->len - 1];
                if (provenance) {
                    lean_object *op = lean_alloc_ctor(0, 3, 0);
                    lean_ctor_set(op, 0, box_u64(node));
                    lean_ctor_set(op, 1, box_u64(nodes[p - 1]));
                    lean_ctor_set(op, 2, box_u64(c));
                    trace = lean_array_push(trace, op);
                    node = base + ntrace++;
                }
                if (work > limit) { complete = 0; break; }
            }
            if (!complete) break;
            if (grouped) {
                /* The reducers' share, and the columns from the target's first
                   to its remainder's. */
                uint64_t end = info[ti].last > last ? info[ti].last : last;
                work += (end - info[ti].first + 1) + info[ti].applied - (last - t->cols[0] + 1);
            }
            if (len != 0 && independent) {
                /* The remainder by the reducers alone: unscaled, not a pivot. */
                rows = lean_array_push(rows,
                    pivot_object(keys, values, len, ti, provenance, node, 1, width));
            } else if (len != 0) {
                uint64_t lead = values[0];
                uint64_t m = lead == 1 ? 1 : field_inv(&f, lead);
                if (m != 1) {
                    for (size_t k = 0; k < len; k++) values[k] = (uint32_t)field_mul(&f, m, values[k]);
                    work += len;
                    if (provenance) {
                        lean_object *op = lean_alloc_ctor(1, 2, 0);
                        lean_ctor_set(op, 0, box_u64(node));
                        lean_ctor_set(op, 1, box_u64(m));
                        trace = lean_array_push(trace, op);
                        node = base + ntrace++;
                    }
                }
                row_t *r = &pivots[np];
                r->len = len;
                r->cols = xmalloc(len * sizeof(uint32_t));
                r->vals = xmalloc(len * sizeof(uint32_t));
                memcpy(r->cols, keys, len * sizeof(uint32_t));
                memcpy(r->vals, values, len * sizeof(uint32_t));
                pivot_of[keys[0]] = (uint32_t)(np + 1);
                nodes[np] = node;
                rows = lean_array_push(rows,
                    pivot_object(keys, values, len, ti, provenance, node, m, width));
                row_logs(r, &f);
                np++;
            }
            if (work > limit) complete = 0;
        }
        if (width && work > budget) complete = 0;
        if (grouped) { free(info); group_free(&group); }
        if (!complete) {
            lean_dec(rows); lean_dec(trace);
            rows = lean_mk_empty_array();
            trace = lean_mk_empty_array();
        }
        if (width) {
            lean_dec(trace);
            result = some(packed_echelon(rows, work, complete));
        } else {
            result = some(echelon(rows, trace, work, complete));
        }
        free(acc); free(keys); free(values);
    }
    for (size_t i = 0; i < np; i++) { free(pivots[i].cols); free(pivots[i].vals); }
    for (size_t i = 0; i < nread; i++) { free(rows_t[i].cols); free(rows_t[i].vals); }
    free(pivots); free(pivot_of); free(nodes); free(rows_t);
    field_free(&f);
    return result;
}

/* Residues modulo p < 2^62 (`Field.prime`). */
typedef unsigned __int128 u128;

static inline uint64_t prime_mul(uint64_t a, uint64_t b, uint64_t p) {
    return (uint64_t)((u128)a * b % p);
}

/* `primePower p 62 1 a (p - 2)`: a^(p-2) mod p. */
static uint64_t prime_inv(uint64_t a, uint64_t p) {
    uint64_t acc = 1, e = p - 2;
    for (unsigned i = 0; i < 62; i++) {
        if (e & 1) acc = prime_mul(acc, a, p);
        a = prime_mul(a, a, p);
        e >>= 1;
    }
    return acc;
}

/* acc[cols[k]] += c * vals[k] mod p for 1 <= k < len, on cells in [0, 2p).
   Shoup's method with the multiplier c < p: for cs = floor(c * 2^64 / p) and
   q = floor(v * cs / 2^64), v * c - q * p lies in [0, 2p) for v < p, so its
   wrapping 64-bit value is exact. A cell plus it is below 4p < 2^64, and one
   conditional subtraction of 2p returns it to [0, 2p). */
__attribute__((noinline))
static void prime_update(uint64_t *restrict acc, const uint32_t *cols, const uint64_t *vals,
                         size_t len, uint64_t c, uint64_t p) {
    uint64_t cs = (uint64_t)(((u128)c << 64) / p), p2 = 2 * p;
    for (size_t k = 1; k < len; k++) {
        uint64_t v = vals[k];
        uint64_t q = (uint64_t)(((u128)v * cs) >> 64);
        uint64_t x = acc[cols[k]] + (v * c - q * p);
        acc[cols[k]] = x >= p2 ? x - p2 : x;
    }
}

typedef struct {
    size_t len;
    uint32_t *cols;
    uint64_t *vals;
} prow_t;

/* `Elimination.rowFits` (Lean rows, `width == 0`) or `Row.ofPacked` followed by
   it (packed rows of `width` bytes per code); stores the row when it fits. */
static int prow_read(b_lean_obj_arg row, uint64_t p, uint64_t columns, unsigned width,
                     prow_t *out) {
    b_lean_obj_arg cs = lean_ctor_get(row, 0), vs = lean_ctor_get(row, 1);
    size_t len;
    const uint8_t *cp = NULL, *vp = NULL;
    if (width) {
        size_t cbytes = lean_sarray_size(cs), vbytes = lean_sarray_size(vs);
        len = cbytes / 4;
        if (cbytes != 4 * len || vbytes != (size_t)width * len) return 0;
        cp = lean_sarray_cptr(cs); vp = lean_sarray_cptr(vs);
    } else {
        len = lean_array_size(cs);
        if (lean_array_size(vs) != len) return 0;
    }
    out->len = len;
    out->cols = xmalloc(checked_mul(len, sizeof(uint32_t)));
    out->vals = xmalloc(checked_mul(len, sizeof(uint64_t)));
    uint64_t prev = 0;
    for (size_t k = 0; k < len; k++) {
        uint64_t c, v;
        int ok;
        if (width) {
            c = read_le(cp + 4 * k, 4); v = read_le(vp + (size_t)width * k, width);
            ok = c < columns && v < p;
        } else {
            ok = read_nat(lean_array_get_core(cs, k), columns, &c) &&
                 read_nat(lean_array_get_core(vs, k), p, &v);
        }
        if (!ok || v == 0 || (k > 0 && prev >= c)) {
            free(out->cols); free(out->vals);
            return 0;
        }
        prev = c;
        out->cols[k] = (uint32_t)c;
        out->vals[k] = v;
    }
    return 1;
}

static lean_object *nat_array64(const uint64_t *xs, size_t len) {
    lean_object *a = lean_alloc_array(len, len);
    for (size_t k = 0; k < len; k++) lean_array_set_core(a, k, lean_uint64_to_nat(xs[k]));
    return a;
}

/* `pivot_object` with 64-bit codes. */
static lean_object *prime_pivot(const uint32_t *keys, const uint64_t *values, size_t len,
                                uint64_t target, int provenance, uint64_t node, uint64_t m,
                                unsigned width) {
    lean_object *r = lean_alloc_ctor(0, 2, 0);
    if (width) {
        lean_ctor_set(r, 0, packed_bytes(keys, len, 4));
        lean_object *a = lean_alloc_sarray(1, len * width, len * width);
        uint8_t *bytes = lean_sarray_cptr(a);
        for (size_t k = 0; k < len; k++) write_le(bytes + (size_t)width * k, values[k], width);
        lean_ctor_set(r, 1, a);
        lean_object *pivot = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(pivot, 0, r);
        lean_ctor_set(pivot, 1, box_u64(target));
        return pivot;
    }
    lean_ctor_set(r, 0, nat_array(keys, len));
    lean_ctor_set(r, 1, nat_array64(values, len));
    lean_object *pivot = lean_alloc_ctor(0, 4, 0);
    lean_ctor_set(pivot, 0, r);
    lean_ctor_set(pivot, 1, box_u64(target));
    lean_ctor_set(pivot, 2, provenance ? some(box_u64(node)) : lean_box(0));
    lean_ctor_set(pivot, 3, box_u64(m));
    return pivot;
}

/* `run` for `Field.prime p`: the same steps, work units and allowance checks
   as `eliminateWith`, one target at a time. */
static lean_object *run_prime(uint64_t p, b_lean_obj_arg columns_arg, b_lean_obj_arg reducers,
                              b_lean_obj_arg targets, int provenance, b_lean_obj_arg budget_arg,
                              int independent, unsigned width) {
    uint64_t columns, budget;
    size_t nr = lean_array_size(reducers), nt = lean_array_size(targets);
    if (!read_nat(columns_arg, UINT64_C(2147483648), &columns) ||
        (uint64_t)nr + nt >= UINT64_C(2147483648))
        return lean_box(0);
    uint64_t per = columns * columns + 2 * columns + 1;
    if ((uint64_t)nt > ((UINT64_C(1) << 63) - 1) / per) return lean_box(0);
    if (!read_nat(budget_arg, UINT64_C(1) << 63, &budget)) budget = UINT64_MAX;
    uint64_t limit = width ? UINT64_MAX : budget;
    prow_t *pivots = xmalloc(checked_mul(nr + nt, sizeof(prow_t)));
    size_t np = 0;
    uint32_t *pivot_of = xcalloc((size_t)columns, sizeof(uint32_t));
    uint64_t *nodes = xmalloc(checked_mul(nr + nt, sizeof(uint64_t)));
    prow_t *rows_t = xmalloc(checked_mul(nt, sizeof(prow_t)));
    size_t nread = 0;
    int ok = 1;
    for (size_t i = 0; i < nr && ok; i++) {
        if (!prow_read(lean_array_get_core(reducers, i), p, columns, width, &pivots[np])) {
            ok = 0;
            break;
        }
        np++;
        if (pivots[i].len == 0 || pivots[i].vals[0] != 1 || pivot_of[pivots[i].cols[0]] != 0) ok = 0;
        else pivot_of[pivots[i].cols[0]] = (uint32_t)(i + 1);
    }
    for (size_t i = 0; i < nt && ok; i++) {
        if (!prow_read(lean_array_get_core(targets, i), p, columns, width, &rows_t[i])) ok = 0;
        else nread++;
    }
    lean_object *result = lean_box(0);
    if (ok) {
        for (size_t i = 0; i < nr; i++) nodes[i] = i;
        uint64_t base = nr + nt;
        uint64_t *acc = xcalloc((size_t)columns, sizeof(uint64_t));
        uint32_t *keys = xmalloc(checked_mul((size_t)columns, sizeof(uint32_t)));
        uint64_t *values = xmalloc(checked_mul((size_t)columns, sizeof(uint64_t)));
        lean_object *rows = lean_mk_empty_array();
        lean_object *trace = lean_mk_empty_array();
        uint64_t work = 0;
        size_t ntrace = 0;
        int complete = 1;
        for (size_t ti = 0; ti < nt && complete; ti++) {
            prow_t *t = &rows_t[ti];
            if (t->len == 0) continue;
            for (size_t k = 0; k < t->len; k++) acc[t->cols[k]] = t->vals[k];
            uint64_t node = nr + ti;
            uint64_t last = t->cols[t->len - 1];
            size_t len = 0;
            for (uint64_t col = t->cols[0]; col <= last; col++) {
                work++;
                uint64_t a = acc[col];
                if (a >= p) a -= p;
                acc[col] = 0;
                if (a == 0) continue;
                uint32_t pv = pivot_of[col];
                if (pv == 0) {
                    keys[len] = (uint32_t)col;
                    values[len] = a;
                    len++;
                    continue;
                }
                const prow_t *r = &pivots[pv - 1];
                uint64_t c = p - a;
                prime_update(acc, r->cols, r->vals, r->len, c, p);
                work += r->len;
                if (r->cols[r->len - 1] > last) last = r->cols[r->len - 1];
                if (provenance) {
                    lean_object *op = lean_alloc_ctor(0, 3, 0);
                    lean_ctor_set(op, 0, box_u64(node));
                    lean_ctor_set(op, 1, box_u64(nodes[pv - 1]));
                    lean_ctor_set(op, 2, box_u64(c));
                    trace = lean_array_push(trace, op);
                    node = base + ntrace++;
                }
                if (work > limit) { complete = 0; break; }
            }
            if (!complete) break;
            if (len != 0 && independent) {
                rows = lean_array_push(rows,
                    prime_pivot(keys, values, len, ti, provenance, node, 1, width));
            } else if (len != 0) {
                uint64_t lead = values[0];
                uint64_t m = lead == 1 ? 1 : prime_inv(lead, p);
                if (m != 1) {
                    for (size_t k = 0; k < len; k++) values[k] = prime_mul(m, values[k], p);
                    work += len;
                    if (provenance) {
                        lean_object *op = lean_alloc_ctor(1, 2, 0);
                        lean_ctor_set(op, 0, box_u64(node));
                        lean_ctor_set(op, 1, box_u64(m));
                        trace = lean_array_push(trace, op);
                        node = base + ntrace++;
                    }
                }
                prow_t *r = &pivots[np];
                r->len = len;
                r->cols = xmalloc(len * sizeof(uint32_t));
                r->vals = xmalloc(len * sizeof(uint64_t));
                memcpy(r->cols, keys, len * sizeof(uint32_t));
                memcpy(r->vals, values, len * sizeof(uint64_t));
                pivot_of[keys[0]] = (uint32_t)(np + 1);
                nodes[np] = node;
                rows = lean_array_push(rows,
                    prime_pivot(keys, values, len, ti, provenance, node, m, width));
                np++;
            }
            if (work > limit) complete = 0;
        }
        if (width && work > budget) complete = 0;
        if (!complete) {
            lean_dec(rows); lean_dec(trace);
            rows = lean_mk_empty_array();
            trace = lean_mk_empty_array();
        }
        if (width) {
            lean_dec(trace);
            result = some(packed_echelon(rows, work, complete));
        } else {
            result = some(echelon(rows, trace, work, complete));
        }
        free(acc); free(keys); free(values);
    }
    for (size_t i = 0; i < np; i++) { free(pivots[i].cols); free(pivots[i].vals); }
    for (size_t i = 0; i < nread; i++) { free(rows_t[i].cols); free(rows_t[i].vals); }
    free(pivots); free(pivot_of); free(nodes); free(rows_t);
    return result;
}

/* `run` on Lean rows over GF(2^n), 32 < n <= 63, with the rows of
   `run_prime`. The accumulator holds unreduced 128-bit carry-less sums, below
   2^(2n-1) <= 2^125, as `lo, hi` word pairs; a column is reduced once, when it
   is read. The work units, allowance checks, trace and results are those of
   `run`. Packed rows never reach it: their codes have at most 32 bits. */
__attribute__((noinline))
static lean_object *run_wide(const field_t *fp, b_lean_obj_arg columns_arg, b_lean_obj_arg reducers,
                             b_lean_obj_arg targets, int provenance, b_lean_obj_arg budget_arg,
                             int independent) {
    field_t f = *fp;
    uint64_t columns, budget;
    size_t nr = lean_array_size(reducers), nt = lean_array_size(targets);
    if (!read_nat(columns_arg, UINT64_C(2147483648), &columns) ||
        (uint64_t)nr + nt >= UINT64_C(2147483648))
        return lean_box(0);
    uint64_t per = columns * columns + 2 * columns + 1;
    if ((uint64_t)nt > ((UINT64_C(1) << 63) - 1) / per) return lean_box(0);
    if (!read_nat(budget_arg, UINT64_C(1) << 63, &budget)) budget = UINT64_MAX;
    prow_t *pivots = xmalloc(checked_mul(nr + nt, sizeof(prow_t)));
    size_t np = 0;
    uint32_t *pivot_of = xcalloc((size_t)columns, sizeof(uint32_t));
    uint64_t *nodes = xmalloc(checked_mul(nr + nt, sizeof(uint64_t)));
    prow_t *rows_t = xmalloc(checked_mul(nt, sizeof(prow_t)));
    size_t nread = 0;
    int ok = 1;
    for (size_t i = 0; i < nr && ok; i++) {
        if (!prow_read(lean_array_get_core(reducers, i), f.q, columns, 0, &pivots[np])) {
            ok = 0;
            break;
        }
        np++;
        if (pivots[i].len == 0 || pivots[i].vals[0] != 1 || pivot_of[pivots[i].cols[0]] != 0) ok = 0;
        else pivot_of[pivots[i].cols[0]] = (uint32_t)(i + 1);
    }
    for (size_t i = 0; i < nt && ok; i++) {
        if (!prow_read(lean_array_get_core(targets, i), f.q, columns, 0, &rows_t[i])) ok = 0;
        else nread++;
    }
    lean_object *result = lean_box(0);
    if (ok) {
        for (size_t i = 0; i < nr; i++) nodes[i] = i;
        uint64_t base = nr + nt;
        uint64_t *acc = xcalloc(checked_mul((size_t)columns, 2), sizeof(uint64_t));
        uint32_t *keys = xmalloc(checked_mul((size_t)columns, sizeof(uint32_t)));
        uint64_t *values = xmalloc(checked_mul((size_t)columns, sizeof(uint64_t)));
        lean_object *rows = lean_mk_empty_array();
        lean_object *trace = lean_mk_empty_array();
        uint64_t work = 0;
        size_t ntrace = 0;
        int complete = 1;
        int level = xg_word_level();
#ifdef HEX_GROEBNER_EXTENSION_SELFTEST
        if (xg_forced >= 0 && level > 0) level = xg_forced;
#endif
        for (size_t ti = 0; ti < nt && complete; ti++) {
            prow_t *t = &rows_t[ti];
            if (t->len == 0) continue;
            for (size_t k = 0; k < t->len; k++) acc[2 * (size_t)t->cols[k]] = t->vals[k];
            uint64_t node = nr + ti;
            uint64_t last = t->cols[t->len - 1];
            size_t len = 0;
            for (uint64_t col = t->cols[0]; col <= last; col++) {
                work++;
                uint64_t a = wide_reduce(&f, acc[2 * col], acc[2 * col + 1]);
                acc[2 * col] = 0; acc[2 * col + 1] = 0;
                if (a == 0) continue;
                uint32_t pv = pivot_of[col];
                if (pv == 0) {
                    keys[len] = (uint32_t)col;
                    values[len] = a;
                    len++;
                    continue;
                }
                const prow_t *r = &pivots[pv - 1];
                /* Negation is the identity in characteristic two. */
                uint64_t c = a;
                xg_wide(level, acc, r->cols, r->vals, r->len, c);
                work += r->len;
                if (r->cols[r->len - 1] > last) last = r->cols[r->len - 1];
                if (provenance) {
                    lean_object *op = lean_alloc_ctor(0, 3, 0);
                    lean_ctor_set(op, 0, box_u64(node));
                    lean_ctor_set(op, 1, box_u64(nodes[pv - 1]));
                    lean_ctor_set(op, 2, box_u64(c));
                    trace = lean_array_push(trace, op);
                    node = base + ntrace++;
                }
                if (work > budget) { complete = 0; break; }
            }
            if (!complete) break;
            if (len != 0 && independent) {
                rows = lean_array_push(rows,
                    prime_pivot(keys, values, len, ti, provenance, node, 1, 0));
            } else if (len != 0) {
                uint64_t lead = values[0];
                uint64_t m = lead == 1 ? 1 : field_inv(&f, lead);
                if (m != 1) {
                    for (size_t k = 0; k < len; k++) values[k] = field_mul(&f, m, values[k]);
                    work += len;
                    if (provenance) {
                        lean_object *op = lean_alloc_ctor(1, 2, 0);
                        lean_ctor_set(op, 0, box_u64(node));
                        lean_ctor_set(op, 1, box_u64(m));
                        trace = lean_array_push(trace, op);
                        node = base + ntrace++;
                    }
                }
                prow_t *r = &pivots[np];
                r->len = len;
                r->cols = xmalloc(len * sizeof(uint32_t));
                r->vals = xmalloc(len * sizeof(uint64_t));
                memcpy(r->cols, keys, len * sizeof(uint32_t));
                memcpy(r->vals, values, len * sizeof(uint64_t));
                pivot_of[keys[0]] = (uint32_t)(np + 1);
                nodes[np] = node;
                rows = lean_array_push(rows,
                    prime_pivot(keys, values, len, ti, provenance, node, m, 0));
                np++;
            }
            if (work > budget) complete = 0;
        }
        if (!complete) {
            lean_dec(rows); lean_dec(trace);
            rows = lean_mk_empty_array();
            trace = lean_mk_empty_array();
        }
        result = some(echelon(rows, trace, work, complete));
        free(acc); free(keys); free(values);
    }
    for (size_t i = 0; i < np; i++) { free(pivots[i].cols); free(pivots[i].vals); }
    for (size_t i = 0; i < nread; i++) { free(rows_t[i].cols); free(rows_t[i].vals); }
    free(pivots); free(pivot_of); free(nodes); free(rows_t);
    return result;
}

LEAN_EXPORT lean_object *lean_hex_groebner_extension_eliminate(
        b_lean_obj_arg F, b_lean_obj_arg columns, b_lean_obj_arg reducers,
        b_lean_obj_arg targets, uint8_t provenance, b_lean_obj_arg budget,
        uint8_t independent) {
    field_t f;
    if (!field_read(F, &f)) return lean_box(0);
    if (f.kind == PRIME) return run_prime(f.q, columns, reducers, targets, provenance, budget,
                                          independent, 0);
    if (f.kind == CLMUL_WIDE)
        return run_wide(&f, columns, reducers, targets, provenance, budget, independent);
    return run(&f, columns, reducers, targets, provenance, budget, independent, 0);
}

/* Implements Extension.Elimination.attemptPackedPortable: `width` is the
   `Width` tag (u8, u16, u32), and every code of the field must fit it. */
LEAN_EXPORT lean_object *lean_hex_groebner_extension_eliminate_packed(
        b_lean_obj_arg F, uint8_t width_tag, b_lean_obj_arg columns,
        b_lean_obj_arg reducers, b_lean_obj_arg targets, b_lean_obj_arg budget,
        uint8_t independent) {
    field_t f;
    if (width_tag > 2) return lean_box(0);
    unsigned width = width_tag == 0 ? 1 : width_tag == 1 ? 2 : 4;
    if (!field_read(F, &f)) return lean_box(0);
    if (f.q > (UINT64_C(1) << (8 * width))) { field_free(&f); return lean_box(0); }
    if (f.kind == PRIME) return run_prime(f.q, columns, reducers, targets, 0, budget,
                                          independent, width);
    return run(&f, columns, reducers, targets, 0, budget, independent, width);
}
