/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */

#include <lean/lean.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

/* Implements Certificate.replayAttemptPortable (CertificateReplayNative.lean).

   Arguments are borrowed Lean objects: p n : Nat, generators : Array Polynomial,
   nodes : List Node, roots : Array Nat, targets : Array Polynomial, cap : Nat,
   where Polynomial = List (List Nat × Nat). The result is
   Option (Bool × Array Nat × Array Nat).

   The result is none unless `replaySupported` holds (2 <= p < 2^32, n <= 4096,
   equal root and target counts, every generator, target and multiplication
   factor canonical with exponents below 2^31), the derivation replays
   (every reference addresses an earlier node or a generator, every scalar is
   below p), every replayed exponent stays below 2^31, and the replay cost
   `replayCost` is at most `min cap 2^62`. The cost counts words: 8 per
   generator and target, n + 1 per generator, target and factor term, 32 per
   node (its scratch and result entries), and n + 1 times
   l + r per addition, s per scaling and x * y * (log2 x + 4) per
   multiplication by an x-term factor of an y-term value.
   Otherwise it is some (whether every target equals the value at its root,
   the term count of every value, the largest exponent bit length of every
   multiplication value and 0 for every other node).

   Values are packed rows of `n` uint32 exponents followed by a uint32 residue,
   in the same strictly descending lex order as the Lean lists. On the supported
   range every replayed value is canonical, so each operation computes the
   unique canonical list of the portable replay: addition is the linear merge
   dropping zero sums, scaling and translation preserve the order, and a
   product is the balanced merge of its translated rows. The input part of the
   cost is checked by walking the lists before anything is allocated, and each
   node's part before the node is evaluated, so the work and storage of a call
   are linear in `cap`. A value is freed after its last reference, or at once
   when it has none, unless it is a root. All scratch is freed before return; allocation failure
   aborts through the Lean runtime. */

typedef struct {
    size_t len;
    uint32_t *d;  /* len * (n + 1) words: n exponents, then the residue */
    int owned;
} val_t;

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

static uint32_t *words(size_t len, size_t w) {
    if (len != 0 && w > SIZE_MAX / sizeof(uint32_t) / len) lean_internal_panic_out_of_memory();
    return xmalloc(len * w * sizeof(uint32_t));
}

static void val_free(val_t *v) {
    if (v->owned) free(v->d);
    v->d = NULL; v->len = 0; v->owned = 0;
}

/* Parse a canonical residue list with exponents below 2^31 (`combinationFits`). */
static int parse(b_lean_obj_arg list, uint64_t p, size_t n, val_t *out) {
    size_t len = 0, w = n + 1;
    for (b_lean_obj_arg l = list; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) len++;
    out->len = len;
    out->owned = 1;
    out->d = words(len, w);
    size_t i = 0;
    for (b_lean_obj_arg l = list; !lean_is_scalar(l); l = lean_ctor_get(l, 1), i++) {
        b_lean_obj_arg term = lean_ctor_get(l, 0);
        b_lean_obj_arg c = lean_ctor_get(term, 1);
        if (!lean_is_scalar(c)) goto fail;
        size_t cv = lean_unbox(c);
        if (cv == 0 || (uint64_t)cv >= p) goto fail;
        uint32_t *e = out->d + i * w;
        e[n] = (uint32_t)cv;
        size_t j = 0;
        for (b_lean_obj_arg x = lean_ctor_get(term, 0); !lean_is_scalar(x); x = lean_ctor_get(x, 1), j++) {
            if (j >= n) goto fail;
            b_lean_obj_arg v = lean_ctor_get(x, 0);
            if (!lean_is_scalar(v)) goto fail;
            size_t value = lean_unbox(v);
            if (value >= UINT64_C(2147483648)) goto fail;
            e[j] = (uint32_t)value;
        }
        if (j != n) goto fail;
        if (i > 0) {
            const uint32_t *prev = e - w;
            size_t k = 0;
            while (k < n && prev[k] == e[k]) k++;
            if (k == n || prev[k] < e[k]) goto fail;
        }
    }
    return 1;
fail:
    val_free(out);
    return 0;
}

static inline int cmp(const uint32_t *a, const uint32_t *b, size_t n) {
    for (size_t j = 0; j < n; j++)
        if (a[j] != b[j]) return a[j] > b[j] ? 1 : -1;
    return 0;
}

/* Linear merge of two canonical rows, dropping zero sums. */
static val_t merge(const val_t *a, const val_t *b, size_t n, uint64_t p) {
    size_t w = n + 1;
    val_t out = { 0, words(a->len + b->len, w), 1 };
    size_t i = 0, j = 0, k = 0;
    while (i < a->len && j < b->len) {
        const uint32_t *x = a->d + i * w, *y = b->d + j * w;
        int c = cmp(x, y, n);
        if (c > 0) { memcpy(out.d + k * w, x, w * sizeof(uint32_t)); k++; i++; }
        else if (c < 0) { memcpy(out.d + k * w, y, w * sizeof(uint32_t)); k++; j++; }
        else {
            uint64_t s = (uint64_t)x[n] + y[n];
            if (s >= p) s -= p;
            if (s) { memcpy(out.d + k * w, x, n * sizeof(uint32_t)); out.d[k * w + n] = (uint32_t)s; k++; }
            i++; j++;
        }
    }
    if (i < a->len) { memcpy(out.d + k * w, a->d + i * w, (a->len - i) * w * sizeof(uint32_t)); k += a->len - i; }
    if (j < b->len) { memcpy(out.d + k * w, b->d + j * w, (b->len - j) * w * sizeof(uint32_t)); k += b->len - j; }
    out.len = k;
    return out;
}

/* Multiply every residue by c < p, dropping zero products. */
static val_t scale(const val_t *a, uint64_t c, size_t n, uint64_t p) {
    size_t w = n + 1;
    val_t out = { 0, words(c ? a->len : 0, w), 1 };
    if (!c) return out;
    size_t k = 0;
    for (size_t i = 0; i < a->len; i++) {
        const uint32_t *x = a->d + i * w;
        uint64_t r = (c * x[n]) % p;
        if (!r) continue;
        memcpy(out.d + k * w, x, n * sizeof(uint32_t));
        out.d[k * w + n] = (uint32_t)r;
        k++;
    }
    out.len = k;
    return out;
}

/* The product of a canonical factor and a canonical value: the translated rows
   merged in balanced rounds. Both inputs have exponents below 2^31, so every
   translated exponent fits in 32 bits; the caller checks the 31-bit bound on
   the product, after cancellation, as the portable body does. */
static val_t multiply(const val_t *f, const val_t *a, size_t n, uint64_t p) {
    size_t w = n + 1, rows = f->len;
    if (rows == 0 || a->len == 0) return (val_t){ 0, words(0, w), 1 };
    val_t *row = xcalloc(rows, sizeof(val_t));
    for (size_t t = 0; t < rows; t++) {
        const uint32_t *ft = f->d + t * w;
        val_t r = { 0, words(a->len, w), 1 };
        size_t k = 0;
        for (size_t i = 0; i < a->len; i++) {
            const uint32_t *x = a->d + i * w;
            uint64_t c = ((uint64_t)ft[n] * x[n]) % p;
            if (!c) continue;
            uint32_t *y = r.d + k * w;
            for (size_t j = 0; j < n; j++) y[j] = ft[j] + x[j];
            y[n] = (uint32_t)c;
            k++;
        }
        r.len = k;
        row[t] = r;
    }
    while (rows > 1) {
        size_t next = 0;
        for (size_t t = 0; t + 1 < rows; t += 2) {
            val_t m = merge(&row[t], &row[t + 1], n, p);
            val_free(&row[t]); val_free(&row[t + 1]);
            row[next++] = m;
        }
        if (rows % 2) row[next++] = row[rows - 1];
        rows = next;
    }
    val_t result = row[0];
    free(row);
    return result;
}

/* Bit length of the largest exponent: that of the union of all exponents. */
static uint32_t max_bits(const val_t *v, size_t n) {
    uint32_t m = 0;
    size_t w = n + 1;
    for (size_t i = 0; i < v->len; i++)
        for (size_t j = 0; j < n; j++) m |= v->d[i * w + j];
    uint32_t bits = 0;
    while (m) { bits++; m >>= 1; }
    return bits;
}

static int index_of(b_lean_obj_arg x, size_t bound, size_t *out) {
    if (!lean_is_scalar(x)) return 0;
    size_t v = lean_unbox(x);
    if (v >= bound) return 0;
    *out = v;
    return 1;
}

static unsigned log2_floor(uint64_t x) {
    unsigned r = 0;
    while (x > 1) { x >>= 1; r++; }
    return r;
}

/* Match `replayCeiling`, `nodeWords` and `entryWords`. */
#define CEILING ((unsigned __int128)1 << 62)
#define NODE_WORDS 32
#define ENTRY_WORDS 8

/* Add `entry` plus `w` per term of `list` to the cost, stopping as soon as it
   exceeds the cap. */
static int admit(b_lean_obj_arg list, size_t w, unsigned entry, unsigned __int128 *cost,
                 unsigned __int128 cap) {
    *cost += entry;
    if (*cost > cap) return 0;
    for (b_lean_obj_arg l = list; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) {
        *cost += w;
        if (*cost > cap) return 0;
    }
    return 1;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_replay(b_lean_obj_arg p_arg, b_lean_obj_arg n_arg,
        b_lean_obj_arg generators, b_lean_obj_arg nodes, b_lean_obj_arg roots,
        b_lean_obj_arg targets, b_lean_obj_arg cap_arg) {
    if (!lean_is_scalar(p_arg) || !lean_is_scalar(n_arg)) return lean_box(0);
    uint64_t p = lean_unbox(p_arg);
    size_t n = lean_unbox(n_arg);
    if (p < 2 || p >= UINT64_C(4294967296) || n > 4096) return lean_box(0);
    size_t root_count = lean_array_size(roots), target_count = lean_array_size(targets);
    if (root_count != target_count) return lean_box(0);
    unsigned __int128 cap = CEILING;
    if (lean_is_scalar(cap_arg) && (unsigned __int128)lean_unbox(cap_arg) < cap) cap = lean_unbox(cap_arg);
    size_t w = n + 1;
    size_t gen_count = lean_array_size(generators);

    /* Admission before any allocation, stopping at the first word over the
       cap: input entries and terms, nodes, then each factor's terms. */
    unsigned __int128 cost = 0;
    for (size_t i = 0; i < gen_count; i++)
        if (!admit(lean_array_get_core(generators, i), w, ENTRY_WORDS, &cost, cap)) return lean_box(0);
    for (size_t i = 0; i < target_count; i++)
        if (!admit(lean_array_get_core(targets, i), w, ENTRY_WORDS, &cost, cap)) return lean_box(0);
    size_t node_count = 0;
    for (b_lean_obj_arg l = nodes; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) {
        node_count++;
        cost += NODE_WORDS;
        if (cost > cap) return lean_box(0);
    }
    for (b_lean_obj_arg l = nodes; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) {
        b_lean_obj_arg node = lean_ctor_get(l, 0);
        if (lean_is_scalar(node) || lean_ptr_tag(node) != 4) continue;
        if (!admit(lean_ctor_get(node, 0), w, 0, &cost, cap)) return lean_box(0);
    }

    val_t *gens = xcalloc(gen_count, sizeof(val_t));
    val_t *goals = xcalloc(target_count, sizeof(val_t));
    val_t *values = xcalloc(node_count, sizeof(val_t));
    val_t *factors = xcalloc(node_count, sizeof(val_t));
    size_t *last = xcalloc(node_count, sizeof(size_t));
    uint8_t *keep = xcalloc(node_count, 1);
    uint32_t *bits = xcalloc(node_count, sizeof(uint32_t));
    size_t *lens = xcalloc(node_count, sizeof(size_t));
    size_t parsed_gens = 0, parsed_goals = 0, evaluated = 0;
    lean_obj_res result = lean_box(0);
    int ok = 1;

    for (; parsed_gens < gen_count; parsed_gens++)
        if (!parse(lean_array_get_core(generators, parsed_gens), p, n, &gens[parsed_gens])) { ok = 0; break; }
    if (ok) for (; parsed_goals < target_count; parsed_goals++)
        if (!parse(lean_array_get_core(targets, parsed_goals), p, n, &goals[parsed_goals])) { ok = 0; break; }

    /* Every factor is part of `replaySupported`; parse them all, and record
       each value's last reference so dead values can be freed. A consumer
       follows its operand, so `last[k] == 0` means that node k is unused. */
    if (ok) {
        size_t k = 0;
        for (b_lean_obj_arg l = nodes; !lean_is_scalar(l); l = lean_ctor_get(l, 1), k++) {
            b_lean_obj_arg node = lean_ctor_get(l, 0);
            if (lean_is_scalar(node)) continue;
            size_t a, b;
            switch (lean_ptr_tag(node)) {
            case 2:
                if (index_of(lean_ctor_get(node, 0), k, &a)) last[a] = k;
                if (index_of(lean_ctor_get(node, 1), k, &b)) last[b] = k;
                break;
            case 3:
                if (index_of(lean_ctor_get(node, 1), k, &a)) last[a] = k;
                break;
            case 4:
                if (!parse(lean_ctor_get(node, 0), p, n, &factors[k])) ok = 0;
                else if (index_of(lean_ctor_get(node, 1), k, &a)) last[a] = k;
                break;
            default: break;
            }
            if (!ok) break;
        }
    }
    for (size_t i = 0; ok && i < root_count; i++) {
        size_t r;
        if (index_of(lean_array_get_core(roots, i), node_count, &r)) keep[r] = 1;
    }

    if (ok) {
        size_t k = 0;
        for (b_lean_obj_arg l = nodes; !lean_is_scalar(l); l = lean_ctor_get(l, 1), k++) {
            b_lean_obj_arg node = lean_ctor_get(l, 0);
            val_t v;
            size_t a = 0, b = 0;
            unsigned tag = lean_is_scalar(node) ? 0 : lean_ptr_tag(node);
            switch (tag) {
            case 0:
                v = (val_t){ 0, words(0, w), 1 };
                break;
            case 1:
                if (!index_of(lean_ctor_get(node, 0), gen_count, &a)) { ok = 0; break; }
                v = (val_t){ gens[a].len, gens[a].d, 0 };
                break;
            case 2:
                if (!index_of(lean_ctor_get(node, 0), k, &a) || !index_of(lean_ctor_get(node, 1), k, &b)) { ok = 0; break; }
                cost += (unsigned __int128)w * (values[a].len + values[b].len);
                if (cost > cap) { ok = 0; break; }
                v = merge(&values[a], &values[b], n, p);
                break;
            case 3: {
                b_lean_obj_arg c = lean_ctor_get(node, 0);
                if (!lean_is_scalar(c) || (uint64_t)lean_unbox(c) >= p) { ok = 0; break; }
                if (!index_of(lean_ctor_get(node, 1), k, &a)) { ok = 0; break; }
                cost += (unsigned __int128)w * values[a].len;
                if (cost > cap) { ok = 0; break; }
                v = scale(&values[a], lean_unbox(c), n, p);
                break;
            }
            case 4: {
                if (!index_of(lean_ctor_get(node, 1), k, &a)) { ok = 0; break; }
                uint64_t x = factors[k].len;
                cost += (unsigned __int128)w * x * values[a].len * (log2_floor(x) + 4);
                if (cost > cap) { ok = 0; break; }
                v = multiply(&factors[k], &values[a], n, p);
                val_free(&factors[k]);
                bits[k] = max_bits(&v, n);
                if (bits[k] > 31) { val_free(&v); ok = 0; break; }
                break;
            }
            default: ok = 0; break;
            }
            if (!ok) break;
            values[k] = v;
            lens[k] = v.len;
            evaluated = k + 1;
            /* Free operands at their last reference, and unused values at once. */
            if (tag == 2) {
                if (last[a] == k && !keep[a]) val_free(&values[a]);
                if (last[b] == k && !keep[b]) val_free(&values[b]);
            } else if (tag == 3 || tag == 4) {
                if (last[a] == k && !keep[a]) val_free(&values[a]);
            }
            if (last[k] == 0 && !keep[k]) val_free(&values[k]);
        }
    }

    if (ok) {
        uint8_t equal = 1;
        for (size_t i = 0; i < root_count && equal; i++) {
            size_t r;
            if (!index_of(lean_array_get_core(roots, i), node_count, &r)) { equal = 0; break; }
            const val_t *v = &values[r], *g = &goals[i];
            if (v->len != g->len || (v->len && memcmp(v->d, g->d, v->len * w * sizeof(uint32_t)) != 0)) equal = 0;
        }
        lean_object *sizes = lean_alloc_array(node_count, node_count);
        lean_object *widths = lean_alloc_array(node_count, node_count);
        for (size_t k = 0; k < node_count; k++) {
            lean_array_set_core(sizes, k, lean_box(lens[k]));
            lean_array_set_core(widths, k, lean_box(bits[k]));
        }
        lean_object *arrays = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(arrays, 0, sizes);
        lean_ctor_set(arrays, 1, widths);
        lean_object *triple = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(triple, 0, lean_box(equal));
        lean_ctor_set(triple, 1, arrays);
        result = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(result, 0, triple);
    }

    for (size_t k = 0; k < evaluated; k++) val_free(&values[k]);
    for (size_t k = 0; k < node_count; k++) val_free(&factors[k]);
    for (size_t i = 0; i < parsed_gens; i++) val_free(&gens[i]);
    for (size_t i = 0; i < parsed_goals; i++) val_free(&goals[i]);
    free(values); free(factors); free(last); free(keep); free(bits); free(lens); free(gens); free(goals);
    return result;
}
