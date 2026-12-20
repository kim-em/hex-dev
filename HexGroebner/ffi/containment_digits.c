/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */

#include <lean/lean.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#include "code_mul.h"

/* Implements Certificate.containmentDigitsAttemptPortable
   (HexGroebner/ContainmentDigits.lean): `checkContainment` over
   `Coefficients.digits p k mul neg`, whose q = p^k codes are base-p digit
   vectors added digitwise modulo p; and containmentLogsAttemptPortable, the
   same over `Coefficients.logs p k T` with the product `T.mul`, on tables
   that fit (`Table.fits`, otherwise none).

   Arguments are borrowed Lean objects: p k : Nat, mul : Nat -> Nat -> Nat
   and neg (unused), or T : Coefficients.Table, then n : Nat,
   generators targets : Array (List (List Nat × Nat)),
   certificate : Containment (nodes : List Node, roots : Array Nat).
   The result is Option Bool.

   The steps follow the model exactly.
   1. `containmentDigitsFits`: 2 <= p < 2^32, p^k < 2^32, n <= 4096, fewer
      than 2^31 nodes, every exponent of the generators, targets and
      multiplication factors below 2^32. Otherwise none. Bounds on Nats are
      checked exactly (`read_nat`), also on runtimes with 32-bit scalars.
   2. Canonical generators and targets (length-n exponent lists, strictly
      descending lex order, codes in [1,q)) and as many roots as targets.
      Otherwise some false.
   3. The nodes in order, as `evaluateDigits`: an invalid reference, a
      scaling code at or above q or a noncanonical factor is a rejection
      (some false); a value of `mul` that is not below q is unsupported
      (none).
   4. Each root compared with its target term by term.

   Values are stored with uint64 exponents. Inputs are below 2^32 and each of
   fewer than 2^31 nodes adds at most 2^32 to an exponent, so no exponent
   overflows. When n >= 2 and every input exponent is below 2^(b-1) for
   b = 64 / n, a vector is first stored as one word of b-bit fields, which
   compares and adds as the vector does; a product reaching 2^(b-1) in some
   field restarts the replay with full vectors. Products are those of
   `code_mul.h`, memoized closure calls or exact table lookups, and a value is
   freed once no later node or root reads it. Every value is canonical with codes in [0,q), where digitwise
   addition is the group (Z/p)^k. A sum merges two descending lists, adding
   codes at equal exponents and dropping zero codes, which is `Kernel.add` on
   canonical lists. A scaling maps the codes through `mul c`, dropping zeros,
   which is `mapCoeffs`. A product forms one descending row per factor term,
   with codes `mul s t` and zeros dropped, and merges the rows; the result is
   the canonical list of the group sum of the products at each exponent, which
   is the unique canonical list `Kernel.mul` also produces. Scratch storage is
   freed before return; allocation failure aborts through the Lean runtime. */

/* Whether the Nat `o` is below `bound` (at most 2^63), storing its value in
   `out` when it is. On 64-bit runtimes every Nat below 2^63 is a scalar; on
   narrower ones a smaller Nat may be a bignum, which is compared exactly. */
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

static inline uint64_t digit_add(uint64_t p, size_t k, uint64_t a, uint64_t b) {
    if (p == 2) return a ^ b;
    uint64_t result = 0, scale = 1;
    for (size_t i = 0; i < k; i++) {
        uint64_t s = a % p + b % p;
        result += (s >= p ? s - p : s) * scale;
        scale *= p;
        a /= p;
        b /= p;
    }
    return result;
}

static void *xmalloc(size_t size) {
    void *r = malloc(size ? size : 1);
    if (!r) lean_internal_panic_out_of_memory();
    return r;
}

static size_t checked_mul(size_t a, size_t b) {
    if (a != 0 && b > SIZE_MAX / a) lean_internal_panic_out_of_memory();
    return a * b;
}

typedef struct {
    size_t len;
    uint64_t *exps;   /* len * n */
    uint32_t *coeffs; /* len */
    int owned;
} poly_t;

static void poly_alloc(poly_t *f, size_t len, size_t n) {
    f->len = len;
    f->exps = xmalloc(checked_mul(checked_mul(len, n), sizeof(uint64_t)));
    f->coeffs = xmalloc(checked_mul(len, sizeof(uint32_t)));
    f->owned = 1;
}

static void poly_free(poly_t *f) {
    if (f->owned) { free(f->exps); free(f->coeffs); }
    f->exps = NULL; f->coeffs = NULL; f->len = 0; f->owned = 0;
}

static size_t list_length(b_lean_obj_arg l) {
    size_t len = 0;
    for (; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) len++;
    return len;
}

/* `replayFits`: every exponent below 2^32; raises `largest` to the largest. */
static int fits(b_lean_obj_arg list, uint64_t *largest) {
    for (b_lean_obj_arg l = list; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) {
        b_lean_obj_arg term = lean_ctor_get(l, 0);
        for (b_lean_obj_arg x = lean_ctor_get(term, 0); !lean_is_scalar(x); x = lean_ctor_get(x, 1)) {
            uint64_t v;
            if (!read_nat(lean_ctor_get(x, 0), UINT64_C(4294967296), &v)) return 0;
            if (v > *largest) *largest = v;
        }
    }
    return 1;
}

/* Lexicographic comparison of exponent vectors. */
static inline int exp_cmp(const uint64_t *a, const uint64_t *b, size_t n) {
    for (size_t j = 0; j < n; j++)
        if (a[j] != b[j]) return a[j] < b[j] ? -1 : 1;
    return 0;
}

/* Parse a list that already `fits`, checking `isCanonical n` with codes below
   q. Returns 0 when it is not canonical; then `out` owns nothing. Exponent
   vectors are stored in `w` words: `w = n` words of one exponent each, or, when
   `w = 1`, one word with `b` bits per exponent, variable 0 in the top bits.
   Every exponent the replay meets is then below 2^b, so the packed word of a
   vector is exact, comparing words is comparing vectors lexicographically and
   adding words adds vectors. */
static int parse(b_lean_obj_arg list, uint64_t q, size_t n, size_t w, unsigned b, poly_t *out) {
    size_t len = list_length(list);
    poly_alloc(out, len, w);
    uint64_t scratch[1];
    uint64_t *full = w == n ? NULL : xmalloc(checked_mul(n ? n : 1, sizeof(uint64_t)));
    size_t i = 0;
    for (b_lean_obj_arg l = list; !lean_is_scalar(l); l = lean_ctor_get(l, 1), i++) {
        b_lean_obj_arg term = lean_ctor_get(l, 0);
        uint64_t cv;
        if (!read_nat(lean_ctor_get(term, 1), q, &cv) || cv == 0) goto fail;
        out->coeffs[i] = (uint32_t)cv;
        uint64_t *e = out->exps + i * w;
        uint64_t *row = full ? full : e;
        size_t j = 0;
        for (b_lean_obj_arg x = lean_ctor_get(term, 0); !lean_is_scalar(x); x = lean_ctor_get(x, 1), j++) {
            if (j >= n) goto fail;
            if (!read_nat(lean_ctor_get(x, 0), UINT64_C(4294967296), &row[j])) goto fail;
        }
        if (j != n) goto fail;
        if (full) {
            scratch[0] = 0;
            for (size_t t = 0; t < n; t++) scratch[0] = (scratch[0] << b) | full[t];
            e[0] = scratch[0];
        }
        if (i > 0 && exp_cmp(e - w, e, w) <= 0) goto fail;
    }
    free(full);
    return 1;
fail:
    free(full);
    poly_free(out);
    return 0;
}

/* `merge` on packed one-word exponents. */
static void merge1(const poly_t *a, const poly_t *b, uint64_t p, size_t k, poly_t *out) {
    const uint64_t *ae = a->exps, *be = b->exps;
    const uint32_t *ac = a->coeffs, *bc = b->coeffs;
    uint64_t *oe = out->exps;
    uint32_t *oc = out->coeffs;
    size_t i = 0, j = 0, r = 0, na = a->len, nb = b->len;
    while (i < na && j < nb) {
        uint64_t x = ae[i], y = be[j];
        if (x > y) {
            oe[r] = x; oc[r++] = ac[i++];
        } else if (x < y) {
            oe[r] = y; oc[r++] = bc[j++];
        } else {
            uint64_t sum = digit_add(p, k, ac[i], bc[j]);
            if (sum) { oe[r] = x; oc[r++] = (uint32_t)sum; }
            i++; j++;
        }
    }
    for (; i < na; i++) { oe[r] = ae[i]; oc[r++] = ac[i]; }
    for (; j < nb; j++) { oe[r] = be[j]; oc[r++] = bc[j]; }
    out->len = r;
}

/* Merge two canonical lists, adding codes at equal exponents. */
static void merge(const poly_t *a, const poly_t *b, uint64_t p, size_t k, size_t w, poly_t *out) {
    size_t len = a->len + b->len;
    if (len < a->len) lean_internal_panic_out_of_memory();
    poly_alloc(out, len, w);
    if (w == 1) { merge1(a, b, p, k, out); return; }
    size_t i = 0, j = 0, r = 0;
    while (i < a->len || j < b->len) {
        int c;
        if (i == a->len) c = -1;
        else if (j == b->len) c = 1;
        else c = exp_cmp(a->exps + i * w, b->exps + j * w, w);
        if (c > 0) {
            if (w) memcpy(out->exps + r * w, a->exps + i * w, w * sizeof(uint64_t));
            out->coeffs[r++] = a->coeffs[i++];
        } else if (c < 0) {
            if (w) memcpy(out->exps + r * w, b->exps + j * w, w * sizeof(uint64_t));
            out->coeffs[r++] = b->coeffs[j++];
        } else {
            uint64_t s = digit_add(p, k, a->coeffs[i], b->coeffs[j]);
            if (s) {
                if (w) memcpy(out->exps + r * w, a->exps + i * w, w * sizeof(uint64_t));
                out->coeffs[r++] = (uint32_t)s;
            }
            i++; j++;
        }
    }
    out->len = r;
}


typedef struct {
    poly_t *items;
    size_t count;
} values_t;

static void values_free(values_t *v) {
    for (size_t i = 0; i < v->count; i++) poly_free(&v->items[i]);
    free(v->items);
}

/* Status of one node: 1 evaluated, 0 rejected, -1 unsupported. */
static int evaluate(b_lean_obj_arg node, const poly_t *gens, size_t gens_size, values_t *values,
        code_mul_t *mul, uint64_t p, size_t k, uint64_t q, size_t n, size_t w, unsigned b,
        uint64_t guard, poly_t *out) {
    size_t count = values->count;
    switch (lean_obj_tag(node)) {
    case 0: /* zero */
        poly_alloc(out, 0, w);
        return 1;
    case 1: { /* generator */
        b_lean_obj_arg i = lean_ctor_get(node, 0);
        if (!lean_is_scalar(i) || lean_unbox(i) >= gens_size) return 0;
        *out = gens[lean_unbox(i)];
        out->owned = 0;
        return 1;
    }
    case 2: { /* add */
        b_lean_obj_arg l = lean_ctor_get(node, 0), r = lean_ctor_get(node, 1);
        if (!lean_is_scalar(l) || lean_unbox(l) >= count) return 0;
        if (!lean_is_scalar(r) || lean_unbox(r) >= count) return 0;
        merge(&values->items[lean_unbox(l)], &values->items[lean_unbox(r)], p, k, w, out);
        return 1;
    }
    case 3: { /* scale */
        b_lean_obj_arg s = lean_ctor_get(node, 1);
        uint64_t cv;
        if (!read_nat(lean_ctor_get(node, 0), q, &cv)) return 0;
        if (!lean_is_scalar(s) || lean_unbox(s) >= count) return 0;
        const poly_t *a = &values->items[lean_unbox(s)];
        poly_alloc(out, a->len, w);
        size_t r = 0;
        uint32_t ic = mul->table ? code_mul_index(mul, cv) : 0;
        for (size_t i = 0; i < a->len; i++) {
            int64_t m = code_mul_by(mul, ic, cv, a->coeffs[i]);
            if (m < 0) { poly_free(out); return -1; }
            if (m == 0) continue;
            if (w == 1) out->exps[r] = a->exps[i];
            else if (w) memcpy(out->exps + r * w, a->exps + i * w, w * sizeof(uint64_t));
            out->coeffs[r++] = (uint32_t)m;
        }
        out->len = r;
        return 1;
    }
    case 4: { /* multiply */
        b_lean_obj_arg s = lean_ctor_get(node, 1);
        poly_t f;
        if (!parse(lean_ctor_get(node, 0), q, n, w, b, &f)) return 0;
        if (!lean_is_scalar(s) || lean_unbox(s) >= count) { poly_free(&f); return 0; }
        const poly_t *a = &values->items[lean_unbox(s)];
        /* One descending row per factor term. */
        poly_t *rows = xmalloc(checked_mul(f.len ? f.len : 1, sizeof(poly_t)));
        size_t built = 0;
        for (size_t i = 0; i < f.len; i++, built++) {
            poly_t *row = &rows[i];
            poly_alloc(row, a->len, w);
            const uint64_t *fe = f.exps + i * w;
            size_t r = 0;
            uint32_t ic = mul->table ? code_mul_index(mul, f.coeffs[i]) : 0;
            for (size_t j = 0; j < a->len; j++) {
                int64_t m = code_mul_by(mul, ic, f.coeffs[i], a->coeffs[j]);
                if (m < 0) {
                    poly_free(row);
                    for (size_t t = 0; t < built; t++) poly_free(&rows[t]);
                    free(rows); poly_free(&f);
                    return -1;
                }
                if (m == 0) continue;
                const uint64_t *ae = a->exps + j * w;
                uint64_t *e = row->exps + r * w;
                if (w == 1) e[0] = fe[0] + ae[0];
                else for (size_t t = 0; t < w; t++) e[t] = fe[t] + ae[t];
                if (guard && (e[0] & guard)) {
                    /* A packed exponent reached 2^(b-1): replay unpacked. */
                    row->len = r;
                    poly_free(row);
                    for (size_t t = 0; t < built; t++) poly_free(&rows[t]);
                    free(rows); poly_free(&f);
                    return -2;
                }
                row->coeffs[r++] = (uint32_t)m;
            }
            row->len = r;
        }
        poly_free(&f);
        /* Balanced merge rounds. */
        size_t live = built;
        if (live == 0) { free(rows); poly_alloc(out, 0, w); return 1; }
        while (live > 1) {
            size_t next = 0;
            for (size_t i = 0; i + 1 < live; i += 2) {
                poly_t m;
                merge(&rows[i], &rows[i + 1], p, k, w, &m);
                poly_free(&rows[i]); poly_free(&rows[i + 1]);
                rows[next++] = m;
            }
            if (live % 2) rows[next++] = rows[live - 1];
            live = next;
        }
        *out = rows[0];
        free(rows);
        return 1;
    }
    default:
        return 0;
    }
}

/* The value operands of a node: up to two node indices, or SIZE_MAX. */
static void operands(b_lean_obj_arg node, size_t ops[2]) {
    ops[0] = ops[1] = SIZE_MAX;
    unsigned tag = lean_obj_tag(node);
    if (tag == 2) {
        b_lean_obj_arg l = lean_ctor_get(node, 0), r = lean_ctor_get(node, 1);
        if (lean_is_scalar(l)) ops[0] = lean_unbox(l);
        if (lean_is_scalar(r)) ops[1] = lean_unbox(r);
    } else if (tag == 3 || tag == 4) {
        b_lean_obj_arg s = lean_ctor_get(node, 1);
        if (lean_is_scalar(s)) ops[0] = lean_unbox(s);
    }
}

static lean_obj_res some_bool(int b) {
    lean_object *r = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(r, 0, lean_box(b ? 1 : 0));
    return r;
}

/* Parse the inputs and replay the nodes in the exponent layout `w`, `b`
   (`parse`): 1 or 0 for the answer, -1 unsupported, -2 a packed exponent
   reached 2^(b-1). */
static int replay_all(b_lean_obj_arg generators, b_lean_obj_arg targets, b_lean_obj_arg nodes,
        b_lean_obj_arg roots, size_t node_count, b_lean_obj_arg mul, b_lean_obj_arg table, uint64_t p, size_t k,
        uint64_t q, size_t n, size_t w, unsigned b, uint64_t guard) {
    size_t gens_size = lean_array_size(generators), targets_size = lean_array_size(targets);
    /* 2. Canonical inputs and the root count. */
    poly_t *gens = xmalloc(checked_mul(gens_size ? gens_size : 1, sizeof(poly_t)));
    poly_t *goals = xmalloc(checked_mul(targets_size ? targets_size : 1, sizeof(poly_t)));
    size_t gens_parsed = 0, goals_parsed = 0;
    int canonical = 1;
    for (; gens_parsed < gens_size; gens_parsed++)
        if (!parse(lean_array_get_core(generators, gens_parsed), q, n, w, b, &gens[gens_parsed])) { canonical = 0; break; }
    if (canonical)
        for (; goals_parsed < targets_size; goals_parsed++)
            if (!parse(lean_array_get_core(targets, goals_parsed), q, n, w, b, &goals[goals_parsed])) { canonical = 0; break; }
    if (lean_array_size(roots) != targets_size) canonical = 0;

    int result;
    values_t values = { xmalloc(checked_mul(node_count ? node_count : 1, sizeof(poly_t))), 0 };
    if (!canonical) {
        result = 0;
    } else {
        /* 3. Replay. A value is freed after the last node that reads it, or
           at once when none does, unless a root reads it; freeing changes no
           result. */
        size_t *last = xmalloc(checked_mul(node_count ? node_count : 1, sizeof(size_t)));
        for (size_t i = 0; i < node_count; i++) last[i] = 0;
        size_t index = 0;
        for (b_lean_obj_arg l = nodes; !lean_is_scalar(l); l = lean_ctor_get(l, 1), index++) {
            size_t ops[2];
            operands(lean_ctor_get(l, 0), ops);
            for (int t = 0; t < 2; t++)
                if (ops[t] < index) last[ops[t]] = index;
        }
        for (size_t i = 0; i < targets_size; i++) {
            b_lean_obj_arg r = lean_array_get_core(roots, i);
            if (lean_is_scalar(r) && lean_unbox(r) < node_count) last[lean_unbox(r)] = SIZE_MAX;
        }
        code_mul_t cache = {0};
        if (table) code_mul_table_init(&cache, table, q);
        else code_mul_closure_init(&cache, mul, NULL, q);
        int status = 1;
        index = 0;
        for (b_lean_obj_arg l = nodes; !lean_is_scalar(l); l = lean_ctor_get(l, 1), index++) {
            poly_t value;
            b_lean_obj_arg node = lean_ctor_get(l, 0);
            status = evaluate(node, gens, gens_size, &values, &cache, p, k, q, n, w, b, guard, &value);
            if (status != 1) break;
            values.items[values.count++] = value;
            /* A value no later node or root reads is not kept. */
            if (last[index] == 0) poly_free(&values.items[index]);
            size_t ops[2];
            operands(node, ops);
            for (int t = 0; t < 2; t++)
                if (ops[t] < index && last[ops[t]] == index) poly_free(&values.items[ops[t]]);
        }
        code_mul_free(&cache);
        free(last);
        if (status < 0) {
            result = status;
        } else if (status == 0) {
            result = 0;
        } else {
            /* 4. Roots. */
            int ok = 1;
            for (size_t i = 0; i < targets_size && ok; i++) {
                b_lean_obj_arg r = lean_array_get_core(roots, i);
                if (!lean_is_scalar(r) || lean_unbox(r) >= values.count) { ok = 0; break; }
                const poly_t *v = &values.items[lean_unbox(r)], *t = &goals[i];
                if (v->len != t->len) { ok = 0; break; }
                if (v->len && (memcmp(v->coeffs, t->coeffs, v->len * sizeof(uint32_t)) != 0 ||
                        (w && memcmp(v->exps, t->exps, v->len * w * sizeof(uint64_t)) != 0))) ok = 0;
            }
            result = ok;
        }
    }

    values_free(&values);
    for (size_t i = 0; i < gens_parsed; i++) poly_free(&gens[i]);
    for (size_t i = 0; i < goals_parsed; i++) poly_free(&goals[i]);
    free(gens); free(goals);
    return result;
}

/* The provider for the closure `mul` (`table` NULL) or for the tables `table`. */
static lean_obj_res containment_check(b_lean_obj_arg p_arg, b_lean_obj_arg k_arg,
        b_lean_obj_arg mul, b_lean_obj_arg table, b_lean_obj_arg n_arg,
        b_lean_obj_arg generators, b_lean_obj_arg targets, b_lean_obj_arg certificate) {
    if (table && lean_array_size(lean_ctor_get(table, 1)) >= UINT64_C(2147483648)) return lean_box(0);
    /* 1. Static range. */
    uint64_t p;
    if (!read_nat(p_arg, UINT64_C(4294967296), &p) || p < 2) return lean_box(0);
    if (!lean_is_scalar(k_arg) || !lean_is_scalar(n_arg)) return lean_box(0);
    size_t k = lean_unbox(k_arg), n = lean_unbox(n_arg);
    if (k >= 32 || n > 4096) return lean_box(0);
    uint64_t q = 1;
    for (size_t i = 0; i < k; i++) {
        q *= p;
        if (q >= UINT64_C(4294967296)) return lean_box(0);
    }
    b_lean_obj_arg nodes = lean_ctor_get(certificate, 0);
    b_lean_obj_arg roots = lean_ctor_get(certificate, 1);
    size_t node_count = list_length(nodes);
    if (node_count >= UINT64_C(2147483648)) return lean_box(0);
    size_t gens_size = lean_array_size(generators), targets_size = lean_array_size(targets);
    uint64_t largest = 0;
    for (size_t i = 0; i < gens_size; i++)
        if (!fits(lean_array_get_core(generators, i), &largest)) return lean_box(0);
    for (size_t i = 0; i < targets_size; i++)
        if (!fits(lean_array_get_core(targets, i), &largest)) return lean_box(0);
    for (b_lean_obj_arg l = nodes; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) {
        b_lean_obj_arg node = lean_ctor_get(l, 0);
        if (lean_obj_tag(node) == 4 && !fits(lean_ctor_get(node, 0), &largest)) return lean_box(0);
    }

    /* Packed exponents with b = 64 / n bits each when every input exponent is
       below 2^(b-1); a product reaching 2^(b-1) in some exponent restarts the
       replay unpacked, which the pure replay answers identically. */
    unsigned b = n >= 2 ? (unsigned)(64 / n) : 0;
    int code = -2;
    if (b >= 2 && largest < ((uint64_t)1 << (b - 1))) {
        uint64_t guard = 0;
        for (size_t t = 0; t < n; t++) guard |= (uint64_t)1 << (t * b + b - 1);
        code = replay_all(generators, targets, nodes, roots, node_count, mul, table, p, k, q, n, 1, b, guard);
    }
    if (code == -2)
        code = replay_all(generators, targets, nodes, roots, node_count, mul, table, p, k, q, n, n, 0, 0);
    return code < 0 ? lean_box(0) : some_bool(code);
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_containment_digits(b_lean_obj_arg p_arg,
        b_lean_obj_arg k_arg, b_lean_obj_arg mul, b_lean_obj_arg neg, b_lean_obj_arg n_arg,
        b_lean_obj_arg generators, b_lean_obj_arg targets, b_lean_obj_arg certificate) {
    (void)neg;
    return containment_check(p_arg, k_arg, mul, NULL, n_arg, generators, targets, certificate);
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_containment_logs(b_lean_obj_arg p_arg,
        b_lean_obj_arg k_arg, b_lean_obj_arg table, b_lean_obj_arg n_arg,
        b_lean_obj_arg generators, b_lean_obj_arg targets, b_lean_obj_arg certificate) {
    return containment_check(p_arg, k_arg, NULL, table, n_arg, generators, targets, certificate);
}
