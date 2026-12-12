/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>

/* Implements Native.Signature.syzygyShift and Native.Signature.find
   (Signature/Native.lean). Every argument is borrowed; nothing is allocated or
   retained. The MonomialTable has eight object fields (arity, exponents,
   metadata, count, workspace, index, hashBits, work) and then its Width byte
   (0, 1, 2 for 1, 2, 4 bytes). All words are little-endian. Each result is
   `hits<<32 | visited<<1 | found`, or DECLINED exactly when the Lean body's
   admission test fails. */

#define DECLINED UINT64_MAX

typedef struct {
    const uint8_t *exponents, *metadata;
    size_t arity, width, bytes, meta, count;
    int ok;
} table_t;

static table_t table_view(b_lean_obj_arg table) {
    table_t t = {0};
    lean_object *arity = lean_ctor_get(table, 0), *count = lean_ctor_get(table, 3);
    uint8_t tag = lean_ctor_get_uint8(table, 8 * sizeof(void *));
    if (!lean_is_scalar(arity) || tag > 2) return t;
    t.arity = lean_unbox(arity);
    t.width = tag == 0 ? 1 : tag == 1 ? 2 : 4;
    t.exponents = lean_sarray_cptr(lean_ctor_get(table, 1));
    t.bytes = lean_sarray_size(lean_ctor_get(table, 1));
    t.metadata = lean_sarray_cptr(lean_ctor_get(table, 2));
    t.meta = lean_sarray_size(lean_ctor_get(table, 2));
    /* A count beyond the scalar range exceeds every admitted bound. */
    t.count = lean_is_scalar(count) ? lean_unbox(count) : SIZE_MAX;
    t.ok = t.arity <= 4096;
    return t;
}

static inline uint64_t word(const uint8_t *p, size_t width) {
    uint64_t x = p[0];
    if (width > 1) x |= (uint64_t)p[1] << 8;
    if (width > 2) x |= (uint64_t)p[2] << 16 | (uint64_t)p[3] << 24;
    return x;
}

static inline uint64_t word64(const uint8_t *p) {
    return word(p, 4) | word(p + 4, 4) << 32;
}

/* (id+1)*arity*width <= bytes, without overflow: ids are below 2^64 and
   arity*width is at most 16384. */
static inline int fits(const table_t *t, uint64_t id) {
    size_t row = t->arity * t->width;
    if (row == 0) return 1;
    return id < t->bytes / row;
}

static inline uint64_t exponent(const table_t *t, uint64_t id, size_t i) {
    return word(t->exponents + ((size_t)id * t->arity + i) * t->width, t->width);
}

static inline uint64_t mask_bits(size_t width, size_t i, uint64_t e) {
    uint64_t m = e < width ? e : width;
    if (m == 0) return 0;
    uint64_t run = m >= 64 ? UINT64_MAX : ((uint64_t)1 << m) - 1;
    return run << (i * width);
}

static uint64_t scan_shift(const table_t *t, b_lean_obj_arg ids, b_lean_obj_arg masks,
        uint64_t a, uint64_t b, uint64_t c) {
    size_t k = lean_sarray_size(ids) / 4;
    if (!t->ok || k >= 2147483648u || lean_sarray_size(masks) / 8 < k ||
        !fits(t, a) || !fits(t, b) || !fits(t, c)) return DECLINED;
    size_t n = t->arity;
    uint64_t shift[4096];
    uint64_t mask = 0;
    for (size_t i = 0; i < n; ++i) {
        uint64_t x = exponent(t, a, i), y = exponent(t, b, i);
        shift[i] = exponent(t, c, i) + (x > y ? x : y) - x;
    }
    if (n > 64) {
        for (size_t i = 0; i < n; ++i)
            if (shift[i] != 0) mask |= (uint64_t)1 << (i % 64);
    } else if (n != 0) {
        size_t width = 64 / n;
        for (size_t i = 0; i < n; ++i) mask |= mask_bits(width, i, shift[i]);
    }
    const uint8_t *id_bytes = lean_sarray_cptr(ids), *mask_bytes = lean_sarray_cptr(masks);
    uint64_t hits = 0;
    for (size_t j = 0; j < k; ++j) {
        uint64_t m = word64(mask_bytes + 8 * j);
        if ((m & mask) != m) continue;
        ++hits;
        uint64_t id = word(id_bytes + 4 * j, 4);
        if (!fits(t, id)) return DECLINED;
        const uint8_t *row = t->exponents + (size_t)id * n * t->width;
        size_t i = 0;
        for (; i < n; ++i)
            if (word(row + i * t->width, t->width) > shift[i]) break;
        if (i == n) return hits << 32 | (uint64_t)(j + 1) << 1 | 1;
    }
    return hits << 32 | (uint64_t)k << 1;
}

LEAN_EXPORT uint64_t lean_hex_groebner_signature_syzygy(b_lean_obj_arg table, b_lean_obj_arg ids,
        b_lean_obj_arg masks, uint64_t a, uint64_t b, uint64_t c) {
    table_t t = table_view(table);
    return scan_shift(&t, ids, masks, a, b, c);
}

LEAN_EXPORT uint64_t lean_hex_groebner_signature_find(b_lean_obj_arg table, b_lean_obj_arg leads,
        b_lean_obj_arg masks, uint64_t monomial) {
    table_t t = table_view(table);
    size_t k = lean_sarray_size(leads) / 4;
    if (!t.ok || k >= 2147483648u || lean_sarray_size(masks) / 8 < k || t.count >= 4294967296u ||
        monomial >= t.count) return DECLINED;
    /* count*arity*width <= bytes and 24*count <= meta; count < 2^32. */
    size_t n = t.arity, row = n * t.width;
    if ((row != 0 && t.count > t.bytes / row) || t.count > t.meta / 24) return DECLINED;
    const uint8_t *lead_bytes = lean_sarray_cptr(leads), *mask_bytes = lean_sarray_cptr(masks);
    const uint8_t *right = t.exponents + (size_t)monomial * row;
    uint64_t degree = word64(t.metadata + 24 * monomial);
    uint64_t support = word64(t.metadata + 24 * monomial + 8);
    uint64_t mask = 0;
    if (n > 64) {
        for (size_t i = 0; i < n; ++i)
            if (word(right + i * t.width, t.width) != 0) mask |= (uint64_t)1 << (i % 64);
    } else if (n != 0) {
        size_t width = 64 / n;
        for (size_t i = 0; i < n; ++i) mask |= mask_bits(width, i, word(right + i * t.width, t.width));
    }
    uint64_t hits = 0;
    for (size_t j = 0; j < k; ++j) {
        uint64_t m = word64(mask_bytes + 8 * j);
        if ((m & mask) != m) continue;
        ++hits;
        uint64_t lead = word(lead_bytes + 4 * j, 4);
        if (lead >= t.count) continue;
        const uint8_t *meta = t.metadata + 24 * lead;
        uint64_t s = word64(meta + 8);
        if (word64(meta) > degree || (s & support) != s) continue;
        const uint8_t *left = t.exponents + (size_t)lead * row;
        size_t i = 0;
        for (; i < n; ++i)
            if (word(left + i * t.width, t.width) > word(right + i * t.width, t.width)) break;
        if (i == n) return hits << 32 | (uint64_t)(j + 1) << 1 | 1;
    }
    return hits << 32 | (uint64_t)k << 1;
}

static lean_obj_res plan_object(lean_object *stop, uint64_t event, uint64_t singular, uint64_t syzygy,
        uint64_t visited, uint64_t hits, uint64_t event_visited, uint64_t event_hits) {
    lean_object *r = lean_alloc_ctor(0, 8, 0);
    lean_ctor_set(r, 0, stop);
    lean_ctor_set(r, 1, lean_box(event));
    lean_ctor_set(r, 2, lean_box(singular));
    lean_ctor_set(r, 3, lean_box(syzygy));
    lean_ctor_set(r, 4, lean_box(visited));
    lean_ctor_set(r, 5, lean_box(hits));
    lean_ctor_set(r, 6, lean_box(event_visited));
    lean_ctor_set(r, 7, lean_box(event_hits));
    return r;
}

static lean_obj_res plan_result(uint64_t stop, uint64_t event, uint64_t singular, uint64_t syzygy,
        uint64_t visited, uint64_t hits, uint64_t event_visited, uint64_t event_hits) {
    return plan_object(lean_box(stop), event, singular, syzygy, visited, hits, event_visited, event_hits);
}

/* (lx, ly) share a variable unless their cached support masks are disjoint. */
static int coprime(const table_t *t, uint64_t a, uint64_t b) {
    uint64_t ma = word64(t->metadata + 24 * a + 8), mb = word64(t->metadata + 24 * b + 8);
    if ((ma & mb) == 0) return 1;
    for (size_t i = 0; i < t->arity; ++i)
        if (exponent(t, a, i) != 0 && exponent(t, b, i) != 0) return 0;
    return 1;
}

/* Implements Native.Signature.plan. `rank` is an Array Nat, `syzygies` an
   Array of Syzygies (two ByteArray fields: ids, masks); `n` and `start` are
   borrowed Nats. Every counter is below n*2^31 < 2^62, so each fits a scalar
   Nat. The result is a Plan with eight Nat fields. */
LEAN_EXPORT lean_obj_res lean_hex_groebner_signature_plan(b_lean_obj_arg table, b_lean_obj_arg rank,
        b_lean_obj_arg leads, b_lean_obj_arg index, b_lean_obj_arg schreyer,
        b_lean_obj_arg syzygies, b_lean_obj_arg n_arg, b_lean_obj_arg start_arg,
        b_lean_obj_arg bound_arg, b_lean_obj_arg budget_arg) {
    table_t t = table_view(table);
    uint64_t n = lean_is_scalar(n_arg) ? lean_unbox(n_arg) : UINT64_MAX;
    uint64_t start = lean_is_scalar(start_arg) ? lean_unbox(start_arg) : UINT64_MAX;
    uint64_t bound = lean_is_scalar(bound_arg) ? lean_unbox(bound_arg) : UINT64_MAX;
    if (sizeof(void *) != 8 || !t.ok || n >= 2147483648u || lean_array_size(rank) <= n ||
        lean_sarray_size(leads) / 4 <= n || lean_sarray_size(index) / 4 <= n ||
        lean_sarray_size(schreyer) / 4 <= n)
    {
        lean_inc(start_arg);
        return plan_object(start_arg, 3, 0, 0, 0, 0, 0, 0);
    }
    const uint8_t *lb = lean_sarray_cptr(leads), *ib = lean_sarray_cptr(index),
                  *sb = lean_sarray_cptr(schreyer);
    lean_object *rn_obj = lean_array_get_core(rank, n);
    size_t sets = lean_array_size(syzygies);
    uint64_t singular = 0, syzygy = 0, visited = 0, hits = 0;
    uint64_t last = n < bound ? n : bound;
    /* min(budget, 2^63 - 1): charges stay below 2^63 + 2^45, so nothing wraps and every
       returned counter is a scalar. */
    uint64_t cap = lean_is_scalar(budget_arg) ? lean_unbox(budget_arg) : UINT64_MAX;
    if (cap > INT64_MAX) cap = INT64_MAX;
    uint64_t a = t.arity;
    for (uint64_t i = start; i < last; ++i) {
        lean_object *ri_obj = lean_array_get_core(rank, i);
        if (!lean_is_scalar(ri_obj) || !lean_is_scalar(rn_obj))
            return plan_result(i, 3, singular, syzygy, visited, hits, 0, 0);
        size_t ri = lean_unbox(ri_obj), rn = lean_unbox(rn_obj);
        if (ri == rn) {
            if ((i + 1 - start) * (a + 1) + visited + a * hits > cap)
                return plan_result(i, 0, singular, syzygy, visited, hits, 0, 0);
            ++singular;
            continue;
        }
        uint64_t x = ri > rn ? i : n, y = ri > rn ? n : i;
        uint64_t lx = word(lb + 4 * x, 4), ly = word(lb + 4 * y, 4), sx = word(sb + 4 * x, 4);
        uint64_t top = lx > ly ? lx : ly;
        if (!fits(&t, lx) || !fits(&t, ly) || !fits(&t, sx) || t.meta / 24 <= top)
            return plan_result(i, 3, singular, syzygy, visited, hits, 0, 0);
        if (coprime(&t, lx, ly)) return plan_result(i, 1, singular, syzygy, visited, hits, 0, 0);
        uint64_t k = word(ib + 4 * x, 4);
        if (k >= sets) return plan_result(i, 2, singular, syzygy, visited, hits, 0, 0);
        lean_object *set = lean_array_get_core(syzygies, k);
        uint64_t r = scan_shift(&t, lean_ctor_get(set, 0), lean_ctor_get(set, 1), lx, ly, sx);
        if (r == DECLINED) return plan_result(i, 3, singular, syzygy, visited, hits, 0, 0);
        uint64_t v = (r >> 1) & 0x7fffffff, h = r >> 32;
        if (!(r & 1)) return plan_result(i, 2, singular, syzygy, visited, hits, v, h);
        if ((i + 1 - start) * (a + 1) + (visited + v) + a * (hits + h) > cap)
            return plan_result(i, 0, singular, syzygy, visited, hits, 0, 0);
        ++syzygy; visited += v; hits += h;
    }
    /* max(start, last): an empty range still reports its start, which is below 2^31 here
       unless start itself is not a scalar. */
    if (!lean_is_scalar(start_arg) || start > last) {
        lean_inc(start_arg);
        return plan_object(start_arg, 0, singular, syzygy, visited, hits, 0, 0);
    }
    return plan_result(last, 0, singular, syzygy, visited, hits, 0, 0);
}
