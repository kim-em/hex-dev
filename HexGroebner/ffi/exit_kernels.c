/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Lean entry points of the certified-exit kernels (`HexGroebner.ExitKernel`).
   Each returns the value of its Lean reference for every argument. */
#include <lean/lean.h>
#include "exit_kernels.h"

static void *exit_alloc(size_t count, size_t size) {
    void *data = calloc(count ? count : 1, size);
    if (!data) lean_internal_panic_out_of_memory();
    return data;
}

static uint32_t *exit_words(b_lean_obj_arg a, size_t *size) {
    size_t n = lean_array_size(a);
    uint32_t *words = (uint32_t *)exit_alloc(n, sizeof(uint32_t));
    for (size_t k = 0; k < n; ++k) words[k] = (uint32_t)lean_unbox_uint64(lean_array_get_core(a, k));
    *size = n;
    return words;
}

static lean_obj_res exit_array(const uint64_t *values, size_t n) {
    lean_object *out = lean_alloc_array(n, n);
    for (size_t k = 0; k < n; ++k) lean_array_set_core(out, k, lean_box_uint64(values[k]));
    return out;
}

static lean_obj_res exit_array32(const uint32_t *values, size_t n) {
    lean_object *out = lean_alloc_array(n, n);
    for (size_t k = 0; k < n; ++k) lean_array_set_core(out, k, lean_box_uint64(values[k]));
    return out;
}

/* `Exit.mulReduce`. An `FpPoly p` is its coefficient array of boxed residues
   below `p`, and `ZMod64.Bounds p` gives 0 < p < 2^31. */
LEAN_EXPORT lean_obj_res lean_hex_exit_mul_reduce(b_lean_obj_arg p_obj, b_lean_obj_arg M_obj,
        b_lean_obj_arg I_obj, b_lean_obj_arg a_obj, b_lean_obj_arg b_obj) {
    uint64_t p = lean_unbox(p_obj);
    size_t nM, nI, na, nb;
    uint32_t *M = exit_words(M_obj, &nM), *I = exit_words(I_obj, &nI),
        *a = exit_words(a_obj, &na), *b = exit_words(b_obj, &nb);
    uint32_t *result = (uint32_t *)exit_alloc(na + nb, sizeof(uint32_t));
    size_t n = exit_mul_reduce(M, nM, I, nI, a, na, b, nb, p, result);
    if (n == SIZE_MAX) lean_internal_panic_out_of_memory();
    lean_obj_res out = exit_array32(result, n);
    free(M); free(I); free(a); free(b); free(result);
    return out;
}

/* A `Nat` index, with every big number read as SIZE_MAX. */
static inline size_t exit_index(b_lean_obj_arg n) {
    return lean_is_scalar(n) ? lean_unbox(n) : SIZE_MAX;
}

/* `Exit.sparseDot p form u` on the words `u[0..size)`, for any `p`. */
static uint64_t exit_sparse_dot(uint64_t p, b_lean_obj_arg form, const uint64_t *u, size_t size) {
    b_lean_obj_arg positions = lean_ctor_get(form, 0), values = lean_ctor_get(form, 1);
    size_t n = lean_array_size(positions), nv = lean_array_size(values);
    uint64_t acc = 0;
    for (size_t k = 0; k < n; ++k) {
        size_t j = exit_index(lean_array_get_core(positions, k));
        uint64_t a = k < nv ? lean_unbox_uint64(lean_array_get_core(values, k)) : 0;
        uint64_t x = j < size ? u[j] : 0;
        if (p == 0) acc += a * x;
        else acc = (uint64_t)(((unsigned __int128)acc + (unsigned __int128)a * x % p) % p);
    }
    return acc;
}

/* `Exit.entry` on the words `u[0..size)`. */
static uint64_t exit_entry_any(uint64_t p, size_t N, b_lean_obj_arg forms, const uint64_t *u,
        size_t size, size_t j) {
    if (j < N) return j < size ? u[j] : 0;
    if (j - N >= lean_array_size(forms)) return 0;
    return exit_sparse_dot(p, lean_array_get_core(forms, j - N), u, size);
}

/* Densify the referenced forms when the fast path applies: 1 <= p <= 2^32,
   `u` of size N with words below 2^32, and at most 2^27 dense words. Writes
   the dense entry indices and returns the rows, or NULL. */
static uint32_t *exit_densify(uint64_t p, size_t N, b_lean_obj_arg next, b_lean_obj_arg vars,
        b_lean_obj_arg forms, b_lean_obj_arg u, size_t *dense_next, size_t *dense_vars) {
    if (p == 0 || p > ((uint64_t)1 << 32) || lean_array_size(u) != N) return NULL;
    for (size_t k = 0; k < N; ++k)
        if (lean_unbox_uint64(lean_array_get_core(u, k)) >> 32) return NULL;
    size_t nforms = lean_array_size(forms), nvars = lean_array_size(vars), count = 0;
    size_t *row = (size_t *)exit_alloc(nforms, sizeof(size_t));
    for (size_t r = 0; r < nforms; ++r) row[r] = EXIT_ZERO;
    for (size_t k = 0; k < N + nvars; ++k) {
        size_t j = exit_index(lean_array_get_core(k < N ? next : vars, k < N ? k : k - N));
        size_t e;
        if (j < N) e = j;
        else if (j - N >= nforms) e = EXIT_ZERO;
        else {
            if (row[j - N] == EXIT_ZERO) row[j - N] = count++;
            e = N + row[j - N];
        }
        if (k < N) dense_next[k] = e; else dense_vars[k - N] = e;
    }
    if (count != 0 && N > ((size_t)1 << 27) / count) { free(row); return NULL; }
    uint32_t *rows = (uint32_t *)exit_alloc(count * N, sizeof(uint32_t));
    for (size_t r = 0; r < nforms; ++r) {
        if (row[r] == EXIT_ZERO) continue;
        uint32_t *dense = rows + row[r] * N;
        b_lean_obj_arg form = lean_array_get_core(forms, r);
        b_lean_obj_arg positions = lean_ctor_get(form, 0), values = lean_ctor_get(form, 1);
        size_t n = lean_array_size(positions), nv = lean_array_size(values);
        for (size_t k = 0; k < n; ++k) {
            size_t j = exit_index(lean_array_get_core(positions, k));
            if (j >= N) continue;
            uint64_t a = k < nv ? lean_unbox_uint64(lean_array_get_core(values, k)) % p : 0;
            dense[j] = (uint32_t)(((uint64_t)dense[j] + a) % p);
        }
    }
    free(row);
    return rows;
}

/* `Exit.krylov`. */
LEAN_EXPORT lean_obj_res lean_hex_exit_krylov(uint64_t p, b_lean_obj_arg next,
        b_lean_obj_arg vars, b_lean_obj_arg forms, b_lean_obj_arg u_obj) {
    size_t N = lean_array_size(next), nvars = lean_array_size(vars);
    uint64_t *s = (uint64_t *)exit_alloc(2 * N, sizeof(uint64_t));
    uint64_t *sx = (uint64_t *)exit_alloc(nvars * N, sizeof(uint64_t));
    size_t *dense_next = (size_t *)exit_alloc(N, sizeof(size_t));
    size_t *dense_vars = (size_t *)exit_alloc(nvars, sizeof(size_t));
    uint32_t *rows = exit_densify(p, N, next, vars, forms, u_obj, dense_next, dense_vars);
    if (rows) {
        uint32_t *s32 = (uint32_t *)exit_alloc(2 * N, sizeof(uint32_t));
        uint32_t *sx32 = (uint32_t *)exit_alloc(nvars * N, sizeof(uint32_t));
        int narrow = p <= EXIT_NARROW;
        for (size_t k = 0; narrow && k < N; ++k)
            narrow = lean_unbox_uint64(lean_array_get_core(u_obj, k)) < EXIT_NARROW;
        if (narrow) {
            /* Every word is now below 2^15: rows are below p <= 2^15. */
            size_t count = 0;
            for (size_t k = 0; k < N + nvars; ++k) {
                size_t j = k < N ? dense_next[k] : dense_vars[k - N];
                if (j != EXIT_ZERO && j >= N && j - N + 1 > count) count = j - N + 1;
            }
            uint16_t *rows16 = (uint16_t *)exit_alloc(count * N, sizeof(uint16_t));
            for (size_t k = 0; k < count * N; ++k) rows16[k] = (uint16_t)rows[k];
            uint16_t *u = (uint16_t *)exit_alloc(N, sizeof(uint16_t));
            uint16_t *w = (uint16_t *)exit_alloc(N, sizeof(uint16_t));
            for (size_t k = 0; k < N; ++k) u[k] = (uint16_t)lean_unbox_uint64(lean_array_get_core(u_obj, k));
            exit_krylov_narrow(p, N, dense_next, dense_vars, nvars, rows16, u, w, s32, sx32);
            free(rows16); free(u); free(w);
        } else {
            uint32_t *u = (uint32_t *)exit_alloc(N, sizeof(uint32_t));
            uint32_t *w = (uint32_t *)exit_alloc(N, sizeof(uint32_t));
            for (size_t k = 0; k < N; ++k) u[k] = (uint32_t)lean_unbox_uint64(lean_array_get_core(u_obj, k));
            exit_krylov_dense(p, N, dense_next, dense_vars, nvars, rows, u, w, s32, sx32);
            free(u); free(w);
        }
        for (size_t k = 0; k < 2 * N; ++k) s[k] = s32[k];
        for (size_t k = 0; k < nvars * N; ++k) sx[k] = sx32[k];
        free(s32); free(sx32); free(rows);
    } else {
        size_t size = lean_array_size(u_obj);
        size_t cap = size > N ? size : N;
        uint64_t *u = (uint64_t *)exit_alloc(cap, sizeof(uint64_t));
        uint64_t *w = (uint64_t *)exit_alloc(cap, sizeof(uint64_t));
        for (size_t k = 0; k < size; ++k) u[k] = lean_unbox_uint64(lean_array_get_core(u_obj, k));
        for (size_t k = 0; k < 2 * N; ++k) {
            s[k] = size > 0 ? u[0] : 0;
            if (k < N)
                for (size_t i = 0; i < nvars; ++i)
                    sx[i * N + k] = exit_entry_any(p, N, forms, u, size,
                        exit_index(lean_array_get_core(vars, i)));
            for (size_t b = 0; b < N; ++b)
                w[b] = exit_entry_any(p, N, forms, u, size, exit_index(lean_array_get_core(next, b)));
            uint64_t *t = u; u = w; w = t;
            size = N;
        }
        free(u); free(w);
    }
    lean_object *sx_obj = lean_alloc_array(nvars, nvars);
    for (size_t i = 0; i < nvars; ++i) lean_array_set_core(sx_obj, i, exit_array(sx + i * N, N));
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, exit_array(s, 2 * N));
    lean_ctor_set(pair, 1, sx_obj);
    free(s); free(sx); free(dense_next); free(dense_vars);
    return pair;
}

/* `Exit.heads`. */
LEAN_EXPORT lean_obj_res lean_hex_exit_heads(uint64_t p, b_lean_obj_arg c_obj, b_lean_obj_arg s_obj,
        b_lean_obj_arg N_obj) {
    if (!lean_is_scalar(N_obj)) lean_internal_panic_out_of_memory();
    size_t N = lean_unbox(N_obj), nc = lean_array_size(c_obj), ns = lean_array_size(s_obj);
    uint64_t *out = (uint64_t *)exit_alloc(N, sizeof(uint64_t));
    int fast = p != 0 && p <= ((uint64_t)1 << 32);
    for (size_t k = 0; fast && k < nc; ++k) fast = !(lean_unbox_uint64(lean_array_get_core(c_obj, k)) >> 32);
    for (size_t k = 0; fast && k < ns; ++k) fast = !(lean_unbox_uint64(lean_array_get_core(s_obj, k)) >> 32);
    if (fast) {
        size_t n;
        uint32_t *c = exit_words(c_obj, &n), *s = exit_words(s_obj, &n);
        exit_heads(p, c, nc, s, ns, N, out);
        free(c); free(s);
    } else {
        for (size_t j = 0; j < N; ++j) {
            uint64_t acc = 0;
            for (size_t k = 0; k < N - j; ++k) {
                uint64_t x = j + k + 1 < nc ? lean_unbox_uint64(lean_array_get_core(c_obj, j + k + 1)) : 0;
                uint64_t y = k < ns ? lean_unbox_uint64(lean_array_get_core(s_obj, k)) : 0;
                if (p == 0) acc += x * y;
                else acc = (uint64_t)(((unsigned __int128)acc + (unsigned __int128)x * y % p) % p);
            }
            out[j] = acc;
        }
    }
    lean_obj_res result = exit_array(out, N);
    free(out);
    return result;
}

/* Canonical residues of `a` modulo q, trimmed. */
static uint64_t *exit_residues(b_lean_obj_arg a, uint64_t q, size_t *size) {
    size_t n = lean_array_size(a);
    uint64_t *words = (uint64_t *)exit_alloc(n, sizeof(uint64_t));
    for (size_t k = 0; k < n; ++k) words[k] = lean_unbox_uint64(lean_array_get_core(a, k)) % q;
    *size = exit_trim64(words, n);
    return words;
}

/* `Exit.invert`. */
LEAN_EXPORT lean_obj_res lean_hex_exit_invert(uint64_t p, b_lean_obj_arg a_obj, b_lean_obj_arg m_obj) {
    if (p < 2 || p > ((uint64_t)1 << 32)) return lean_alloc_array(0, 0);
    size_t na, nm;
    uint64_t *a = exit_residues(a_obj, p, &na), *m = exit_residues(m_obj, p, &nm);
    uint64_t *out = (uint64_t *)exit_alloc(na + nm + 2, sizeof(uint64_t));
    size_t n = exit_invert(p, a, na, m, nm, out);
    if (n == SIZE_MAX) lean_internal_panic_out_of_memory();
    lean_obj_res result = exit_array(out, n);
    free(a); free(m); free(out);
    return result;
}
