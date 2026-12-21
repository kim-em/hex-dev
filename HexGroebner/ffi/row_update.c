/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */

#include "monomial_hash.h"
#ifndef HEX_GROEBNER_NO_LEAN
#include <lean/lean.h>
#endif
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

/* Implements Native.subtractPortable exactly. Logical arrays are byte arrays,
   with explicit little-endian u32 columns and 1/2/4-byte modular residues.
   All sizes/offsets are checked before access. The public matrix boundary
   already validates complete rows; these checks also protect direct calls.
   `dense` is owned; columns and coefficients are borrowed and may alias it.
   No retained pointer outlives this call. Invalid input returns Option.none;
   no partially updated buffer is returned. Calls process <=4096 entries. */

static inline uint64_t read_le(const uint8_t *p, unsigned width) {
    if (width == 1) return p[0];
    uint64_t value = (uint64_t)p[0] | ((uint64_t)p[1] << 8);
    if (width == 4) value |= ((uint64_t)p[2] << 16) | ((uint64_t)p[3] << 24);
    return value;
}

static inline void write_le(uint8_t *p, unsigned width, uint64_t value) {
    p[0] = (uint8_t)value;
    if (width != 1) p[1] = (uint8_t)(value >> 8);
    if (width == 4) {
        p[2] = (uint8_t)(value >> 16);
        p[3] = (uint8_t)(value >> 24);
    }
}

/* Geometry validation is shared by the Lean wrapper and the standalone probe. */
static inline unsigned row_shape(uint64_t modulus, size_t dense_bytes, size_t column_bytes,
                          size_t coefficient_bytes, size_t start, size_t count,
                          uint64_t factor) {
    if (modulus < 2 || modulus >= UINT64_C(2147483648) ||
        factor >= modulus || count > 4096) return 0;
    unsigned width = modulus <= 256 ? 1 : modulus <= 65536 ? 2 : 4;
    size_t rows = column_bytes / 4;
    /* rows*width cannot overflow: width<=4 and rows=floor(column_bytes/4). */
    if (column_bytes % 4 || coefficient_bytes != rows * width ||
        dense_bytes % width || start > rows || count > rows - start) return 0;
    return width;
}

/* Buffers have the validated geometry and out does not alias either input.
   A failed residue/index check may leave partial internal work in out; callers
   discard it and never return a partial buffer as a successful result. */
static inline int update_bytes(uint64_t modulus, unsigned width, uint8_t *out,
                        size_t dense_bytes, const uint8_t *cols, const uint8_t *coeffs,
                        size_t start, size_t count, uint64_t factor) {
    size_t dense_elements = dense_bytes / width;
#if defined(__SIZEOF_INT128__) && !defined(HEX_GROEBNER_NO_UINT128)
    uint64_t reciprocal;
    if (width < 4) {
        /* factor*b < 2^32, so a 32-bit Barrett reciprocal is sufficient. */
        reciprocal = UINT64_C(4294967296) / modulus;
    } else {
        reciprocal = UINT64_MAX / modulus;
        if (UINT64_MAX % modulus == modulus - 1) ++reciprocal;
    }
#endif
    for (size_t k = 0; k < count; ++k) {
        size_t i = start + k;
        uint64_t column = read_le(cols + 4 * i, 4);
        if (column >= dense_elements) return 0;
        size_t offset = (size_t)column * width;
        uint64_t b = read_le(coeffs + i * width, width);
        uint64_t a = read_le(out + offset, width);
        if (a >= modulus || b >= modulus) return 0;
        uint64_t product = factor * b;
#if defined(__SIZEOF_INT128__) && !defined(HEX_GROEBNER_NO_UINT128)
        uint64_t quotient = width < 4 ? (product * reciprocal) >> 32 :
            (uint64_t)(((__uint128_t)product * reciprocal) >> 64);
        product -= quotient * modulus;
        if (product >= modulus) product -= modulus;
#else
        product %= modulus;
#endif
        /* a and product are canonical and below 2^31. Unsigned subtraction
           wraps precisely when a < product; only that case has its top bit
           set. Adding p under this mask gives the canonical difference. */
        uint64_t difference = a - product;
        difference += modulus & (UINT64_C(0) - (difference >> 63));
        write_le(out + offset, width, difference);
    }
    return 1;
}

/* Monomial preparation uses one reusable, owned buffer. The trailing metadata
   is degree:u64, support-mask:u64, additive-hash:u64, maximum-coordinate:u32. */
static inline int monomial_shape(unsigned operation, unsigned width, uint64_t arity,
        uint64_t count, uint64_t left, uint64_t right, size_t source_bytes,
        size_t workspace_bytes) {
    if (operation > 2 || (width != 1 && width != 2 && width != 4) ||
        arity == 0 || arity > 4096 || left >= count || right >= count) return 0;
    if (count > SIZE_MAX / arity / width) return 0;
    return source_bytes == (size_t)count * (size_t)arity * width &&
        workspace_bytes == (size_t)arity * 4 + 28;
}

static inline int prepare_monomial(unsigned operation, unsigned width, uint64_t arity,
        uint64_t count, uint64_t left, uint64_t right, const uint8_t *source,
        size_t source_bytes, uint8_t *workspace, size_t workspace_bytes) {
    if (!monomial_shape(operation, width, arity, count, left, right,
                        source_bytes, workspace_bytes)) return 0;
    uint64_t degree = 0, mask = 0, hash = 0, largest = 0;
    for (size_t i = 0; i < (size_t)arity; ++i) {
        uint64_t x = read_le(source + ((size_t)left * (size_t)arity + i) * width, width);
        uint64_t y = read_le(source + ((size_t)right * (size_t)arity + i) * width, width);
        if ((operation == 1 && x + y > UINT32_MAX) || (operation == 2 && y > x)) return 0;
        uint64_t z = operation == 0 ? (x > y ? x : y) : operation == 1 ? x + y : x - y;
        write_le(workspace + 4 * i, 4, z);
        degree += z;
        if (z) mask |= UINT64_C(1) << (i % 64);
        hash += z * monomial_weight(i);
        if (z > largest) largest = z;
    }
    size_t offset = (size_t)arity * 4;
    write_le(workspace + offset, 4, degree);
    write_le(workspace + offset + 4, 4, degree >> 32);
    write_le(workspace + offset + 8, 4, mask);
    write_le(workspace + offset + 12, 4, mask >> 32);
    write_le(workspace + offset + 16, 4, hash);
    write_le(workspace + offset + 20, 4, hash >> 32);
    write_le(workspace + offset + 24, 4, largest);
    return 1;
}

static inline int equal_monomial(unsigned width, uint64_t arity, uint64_t id,
        const uint8_t *source, size_t source_bytes, const uint8_t *candidate,
        size_t candidate_bytes) {
    if ((width != 1 && width != 2 && width != 4) || arity == 0 || arity > 4096) return 0;
    size_t stride = (size_t)arity * width;
    if (source_bytes % stride || id >= source_bytes / stride ||
        candidate_bytes != (size_t)arity * 4 + 28) return 0;
    for (size_t i = 0; i < (size_t)arity; ++i)
        if (read_le(source + (size_t)id * stride + i * width, width) !=
            read_le(candidate + i * 4, 4)) return 0;
    return 1;
}


/* Exact bounded comparison. Subtraction-based checks avoid start+count wrap. */
static inline int equal_bytes(const uint8_t *left,size_t left_size,const uint8_t *right,
        size_t right_size,size_t start,size_t count) {
    if(count>4096 || start>left_size || start>right_size ||
       count>left_size-start || count>right_size-start) return 0;
    if(!count || left==right) return 1;
    return memcmp(left+start,right+start,count)==0;
}

/* Exact cached-product validation against the current arena, independent of
   hash values and insertion history. All inputs are borrowed and may alias. */
static inline int equal_products(unsigned width,uint64_t arity,uint64_t count,
        uint64_t multiplier,uint64_t start,uint64_t terms,const uint8_t *arena,
        size_t arena_bytes,const uint8_t *base,size_t base_bytes,
        const uint8_t *result,size_t result_bytes) {
    if((width!=1 && width!=2 && width!=4) || !arity || arity>4096 ||
       terms>4096/arity || multiplier>=count || base_bytes%4 ||
       result_bytes!=base_bytes || start>base_bytes/4 || terms>base_bytes/4-start)
        return 0;
    size_t stride=(size_t)arity*width;
    if(count>SIZE_MAX/stride || arena_bytes!=(size_t)count*stride) return 0;
    /* Byte rows: sums are formed in unsigned int, so they cannot wrap. */
    if(width==1) {
        const uint8_t *y=arena+(size_t)multiplier*stride;
        for(size_t i=(size_t)start;i<(size_t)(start+terms);++i) {
            uint64_t a=read_le(base+4*i,4),b=read_le(result+4*i,4);
            if(a>=count || b>=count) return 0;
            const uint8_t *x=arena+(size_t)a*stride,*z=arena+(size_t)b*stride;
            unsigned differ=0;
            for(size_t j=0;j<(size_t)arity;++j) differ|=((unsigned)x[j]+y[j])^z[j];
            if(differ) return 0;
        }
        return 1;
    }
    for(size_t i=(size_t)start;i<(size_t)(start+terms);++i) {
        uint64_t a=read_le(base+4*i,4),b=read_le(result+4*i,4);
        if(a>=count || b>=count) return 0;
        for(size_t j=0;j<(size_t)arity;++j) {
            uint64_t x=read_le(arena+(size_t)a*stride+j*width,width);
            uint64_t y=read_le(arena+(size_t)multiplier*stride+j*width,width);
            uint64_t z=read_le(arena+(size_t)b*stride+j*width,width);
            if(x+y!=z) return 0;
        }
    }
    return 1;
}

/* Read-only comparisons share the packed representation and a bounded call.
   Result 3 declines unsupported geometry without touching any source byte. */
static inline uint8_t compare_monomials(unsigned op,unsigned w,uint64_t n,uint64_t left,uint64_t right,
        const uint8_t *arena,size_t bytes) {
    if(op>2 || (w!=1 && w!=2 && w!=4) || n>4096 ||
       left>UINT32_MAX || right>UINT32_MAX) return 3;
    if(!n) return 1;
    /* At most 2^32 rows of at most 16384 bytes: this product fits u64
       even on a 32-bit host. Only accessed complete row spans are required. */
    uint64_t row_bytes=n*w,stop=((left>right?left:right)+1)*row_bytes;
    if(stop>bytes) return 3;
    const uint8_t *a=arena+left*row_bytes,*b=arena+right*row_bytes;
    if(op==0 && w==1) {int c=memcmp(a,b,n);return c<0?0:c>0?2:1;}
    for(size_t k=0;k<n;++k) {
        size_t i=op==1?n-1-k:k;
        uint64_t x=read_le(a+i*w,w),y=read_le(b+i*w,w);
        if(op==2) {if(x>y) return 0;}
        else if(x!=y) return op==1?(y<x?0:2):(x<y?0:2);
    }
    return 1;
}

#ifndef HEX_GROEBNER_NO_LEAN
static inline lean_object *some_buffer(lean_object *data) {
    lean_object *result = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(result, 0, data);
    return result;
}


LEAN_EXPORT uint8_t lean_hex_groebner_equal_products(uint8_t width,
        uint64_t arity,uint64_t count,uint64_t multiplier,uint64_t start,uint64_t terms,
        b_lean_obj_arg arena,b_lean_obj_arg base,b_lean_obj_arg result) {
    return (uint8_t)equal_products(width,arity,count,multiplier,start,terms,
        lean_sarray_cptr(arena),lean_sarray_size(arena),
        lean_sarray_cptr(base),lean_sarray_size(base),
        lean_sarray_cptr(result),lean_sarray_size(result));
}

LEAN_EXPORT uint8_t lean_hex_groebner_equal_bytes(b_lean_obj_arg left,
        b_lean_obj_arg right,b_lean_obj_arg start_arg,b_lean_obj_arg count_arg) {
    if(!lean_is_scalar(count_arg)) return 0;
    size_t count=lean_unbox(count_arg);
    if(count>4096) return 0;
    size_t left_size=lean_sarray_size(left),right_size=lean_sarray_size(right),start;
    if(lean_is_scalar(start_arg)) start=lean_unbox(start_arg);
    else {
        lean_object *limit=lean_usize_to_nat(left_size<right_size?left_size:right_size);
        int valid=lean_nat_dec_le(start_arg,limit);lean_dec(limit);
        if(!valid) return 0;
        start=lean_usize_of_nat(start_arg);
    }
    return (uint8_t)equal_bytes(lean_sarray_cptr(left),left_size,
        lean_sarray_cptr(right),right_size,start,count);
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_subtract_row(
        uint64_t modulus, lean_obj_arg dense,
        b_lean_obj_arg columns, b_lean_obj_arg coefficients,
        b_lean_obj_arg start_arg, b_lean_obj_arg count_arg, uint64_t factor) {
    /* Admissible starts are <=floor(SIZE_MAX/4), hence scalar Nats on both
       word sizes. Non-scalar counts exceed the 4096-entry call bound. */
    if (!lean_is_scalar(start_arg) || !lean_is_scalar(count_arg)) {
        lean_dec(dense);
        return lean_box(0);
    }
    size_t start = lean_unbox(start_arg);
    size_t count = lean_unbox(count_arg);
    size_t dense_bytes = lean_sarray_size(dense);
    unsigned width = row_shape(modulus, dense_bytes, lean_sarray_size(columns),
                               lean_sarray_size(coefficients), start, count, factor);
    if (!width) {
        lean_dec(dense);
        return lean_box(0);
    }
    if (count == 0) return some_buffer(dense);
    /* Retain a borrowed alias before requesting unique storage. That keeps
       original row reads stable even for an exclusively owned aliased input. */
    lean_object *alias = NULL;
    if (dense == columns || dense == coefficients) {
        alias = dense;
        lean_inc(alias);
    }
    dense = lean_sarray_ensure_exclusive(dense);
    int ok = update_bytes(modulus, width, lean_sarray_cptr(dense), dense_bytes,
                           lean_sarray_cptr(columns), lean_sarray_cptr(coefficients),
                           start, count, factor);
    if (alias) lean_dec(alias);
    if (!ok) {
        lean_dec(dense);
        return lean_box(0);
    }
    return some_buffer(dense);
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_prepare_monomial(
        uint8_t operation, uint8_t width, uint64_t arity, uint64_t count,
        uint64_t left, uint64_t right, b_lean_obj_arg source, lean_obj_arg workspace) {
    size_t source_bytes = lean_sarray_size(source), workspace_bytes = lean_sarray_size(workspace);
    if (!monomial_shape(operation, width, arity, count, left, right, source_bytes, workspace_bytes)) {
        lean_dec(workspace);
        return lean_box(0);
    }
    lean_object *alias = NULL;
    if (source == workspace) {
        alias = workspace;
        lean_inc(alias);
    }
    workspace = lean_sarray_ensure_exclusive(workspace);
    int ok = prepare_monomial(operation, width, arity, count, left, right,
        lean_sarray_cptr(source), source_bytes, lean_sarray_cptr(workspace), workspace_bytes);
    if (alias) lean_dec(alias);
    if (!ok) {
        lean_dec(workspace);
        return lean_box(0);
    }
    return some_buffer(workspace);
}

LEAN_EXPORT uint8_t lean_hex_groebner_equal_monomial(
        uint8_t width, uint64_t arity, uint64_t id,
        b_lean_obj_arg source, b_lean_obj_arg candidate) {
    return (uint8_t)equal_monomial(width, arity, id,
        lean_sarray_cptr(source), lean_sarray_size(source),
        lean_sarray_cptr(candidate), lean_sarray_size(candidate));
}

LEAN_EXPORT uint8_t lean_hex_groebner_compare_monomials(uint8_t operation,uint8_t width,
        uint64_t arity,uint64_t left,uint64_t right,b_lean_obj_arg arena) {
    return compare_monomials(operation,width,arity,left,right,
        lean_sarray_cptr(arena),lean_sarray_size(arena));
}

static lean_obj_res monomial_search_result(uint64_t id,uint64_t pos,uint64_t work,uint8_t status) {
    lean_object *r=lean_alloc_ctor(0,3,1);
    lean_ctor_set(r,0,lean_uint64_to_nat(id));lean_ctor_set(r,1,lean_uint64_to_nat(pos));
    lean_ctor_set(r,2,lean_uint64_to_nat(work));lean_ctor_set_uint8(r,3*sizeof(void*),status);
    return r;
}
/* `Native.Monomial.searchPortable`: probe at most `quantum` slots of an
   open-addressed index from `pos`. A slot is (identifier+1, tag) as two
   little-endian u32 words; zero ends the probe sequence. */
LEAN_EXPORT lean_obj_res lean_hex_groebner_search_monomial(uint8_t width,
        uint64_t arity,uint64_t count,uint64_t tag,uint64_t pos,uint64_t quantum,
        b_lean_obj_arg exponents,b_lean_obj_arg slots,
        b_lean_obj_arg candidate,b_lean_obj_arg allowance) {
    size_t slot_bytes=lean_sarray_size(slots),capacity=slot_bytes/8;
    if((width!=1 && width!=2 && width!=4) || !arity || arity>4096 || count>UINT32_MAX ||
       slot_bytes%8 || pos>=capacity || quantum>4096 || quantum*arity>4096 ||
       lean_sarray_size(exponents)!=count*arity*width || lean_sarray_size(candidate)!=arity*4+28)
        return monomial_search_result(0,pos,0,4);
    uint64_t allowed=8193;
    if(lean_is_scalar(allowance)) {uint64_t n=lean_unbox(allowance);if(n<allowed) allowed=n;}
    uint64_t work=0;
    const uint8_t *es=lean_sarray_cptr(exponents),*ss=lean_sarray_cptr(slots);
    const uint8_t *cs=lean_sarray_cptr(candidate);
    for(uint64_t i=0;i<quantum;++i) {
        uint64_t link=read_le(ss+(size_t)pos*8,4);
        if(!link) return monomial_search_result(0,pos,work,2);
        if(work+1>allowed) return monomial_search_result(0,pos,work,3);
        ++work;
        uint64_t id=link-1;
        if(id>=count) return monomial_search_result(0,pos,work,4);
        uint64_t stored=read_le(ss+(size_t)pos*8+4,4);
        pos=pos+1==capacity?0:pos+1;
        if(stored!=tag) continue;
        if(work+arity>allowed) return monomial_search_result(0,pos,work,3);
        work+=arity;
        if(equal_monomial(width,arity,id,es,lean_sarray_size(exponents),cs,lean_sarray_size(candidate)))
            return monomial_search_result(id,pos,work,1);
    }
    return monomial_search_result(0,pos,work,0);
}

#endif

#include "trie_lookup.h"
#include "pair_install.h"
#include "signature.h"

/* Support marking, shared by the symbolic closure (`close_attempt.c`) and
   `Native.Support.queuePortable`. `support_scan` returns a position p in
   [i,n] such that every identifier of ids[i..p) is below `limit` and already
   marked in `bits`, and p is at most the first identifier that is not (n if
   none). A caller that handles ids[p] as its scalar loop would and resumes
   after it therefore visits every identifier in order exactly as that loop
   does. Every identifier below `limit` has its bit within `bits`. With
   AVX-512F, sixteen identifiers are tested per step by gathering their
   aligned bitmap words; `words` is the number of whole 32-bit words readable
   at `bits` (from the buffer's capacity, which may exceed its logical size),
   and the scan stops at an identifier whose word lies beyond it rather than
   read it. The scalar scan returns exactly the first identifier that is not
   in range and marked. */
static size_t support_scan_scalar(const uint8_t *bits,const uint8_t *ids,size_t i,size_t n,
        uint64_t limit) {
    for(;i<n;++i) {
        uint64_t id=read_le(ids+i*4,4);
        if(id>=limit || !(bits[id/8]&(1u<<(id%8)))) return i;
    }
    return n;
}
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) && !defined(HEX_GROEBNER_NO_AVX512) && \
    defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
#include <immintrin.h>
__attribute__((target("avx512f"),noinline,aligned(64)))
static size_t support_scan_avx512(const uint8_t *bits,size_t words,const uint8_t *ids,size_t i,
        size_t n,uint64_t limit) {
    uint64_t gathered=limit;
    if(gathered>32*(uint64_t)words) gathered=32*(uint64_t)words;
    if(gathered>UINT32_MAX) gathered=UINT32_MAX;
    const __m512i bound=_mm512_set1_epi32((int)(uint32_t)gathered);
    const __m512i low=_mm512_set1_epi32(31),one=_mm512_set1_epi32(1),zero=_mm512_setzero_si512();
    for(;i+16<=n;i+=16) {
        __m512i v=_mm512_loadu_si512((const void *)(ids+i*4));
        __mmask16 inside=_mm512_cmplt_epu32_mask(v,bound);
        __m512i w=_mm512_mask_i32gather_epi32(zero,inside,_mm512_srli_epi32(v,5),(const void *)bits,4);
        __mmask16 set=_mm512_mask_test_epi32_mask(inside,_mm512_srlv_epi32(w,_mm512_and_si512(v,low)),one);
        if(set!=0xffff) return i+(size_t)__builtin_ctz(~(unsigned)set&0xffffu);
    }
    return support_scan_scalar(bits,ids,i,n,limit);
}
static int support_scan_vector(void) {
    static int known=0;
    if(!known) known=__builtin_cpu_supports("avx512f")?2:1;
    return known==2;
}
#else
static size_t support_scan_avx512(const uint8_t *bits,size_t words,const uint8_t *ids,size_t i,
        size_t n,uint64_t limit) {
    (void)words;return support_scan_scalar(bits,ids,i,n,limit);
}
static int support_scan_vector(void) {return 0;}
#endif
static inline size_t support_scan(const uint8_t *bits,size_t words,const uint8_t *ids,size_t i,
        size_t n,uint64_t limit) {
    return support_scan_vector()?support_scan_avx512(bits,words,ids,i,n,limit):
        support_scan_scalar(bits,ids,i,n,limit);
}

/* Whether each of the n u32 identifiers at ids is below `limit`. */
static int support_below_scalar(const uint8_t *ids,size_t n,uint64_t limit) {
    for(size_t i=0;i<n;++i) if(read_le(ids+i*4,4)>=limit) return 0;
    return 1;
}
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) && !defined(HEX_GROEBNER_NO_AVX512) && \
    defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
__attribute__((target("avx512f"),noinline,aligned(64)))
static int support_below_avx512(const uint8_t *ids,size_t n,uint64_t limit) {
    if(!n || limit>UINT32_MAX) return 1;
    __m512i high=_mm512_setzero_si512();
    size_t i=0;
    for(;i+16<=n;i+=16) high=_mm512_max_epu32(high,_mm512_loadu_si512((const void *)(ids+i*4)));
    if(i<n) high=_mm512_max_epu32(high,
        _mm512_maskz_loadu_epi32((__mmask16)((1u<<(n-i))-1),(const void *)(ids+i*4)));
    return _mm512_reduce_max_epu32(high)<limit;
}
#else
static int support_below_avx512(const uint8_t *ids,size_t n,uint64_t limit) {
    return support_below_scalar(ids,n,limit);
}
#endif
static inline int support_below(const uint8_t *ids,size_t n,uint64_t limit) {
    return support_scan_vector()?support_below_avx512(ids,n,limit):support_below_scalar(ids,n,limit);
}

#ifndef HEX_GROEBNER_NO_LEAN
/* Reserve once, preserving marked-linear ownership on exclusive growth or an
   explicitly supported borrowed/output alias. Other sharing uses ordinary COW. */
static lean_object *remap_reserve(lean_obj_arg bytes,size_t size,int alias) {
    size_t old=lean_sarray_size(bytes);
    if(!alias && lean_is_exclusive(bytes) && lean_sarray_capacity(bytes)>=size) return bytes;
    size_t capacity=old<=SIZE_MAX/2?old*2:size;
    if(capacity<size) capacity=size;
    if(alias || lean_is_exclusive(bytes)) {
        int linear=lean_sarray_is_marked_linear(bytes);
        bytes=lean_copy_sarray(bytes,capacity);
        if(linear) lean_sarray_mark_linear_core(bytes);
    } else bytes=lean_copy_sarray_nonlinear(bytes,capacity);
    return bytes;
}

/* Native.Columns.remapPortable: borrowed little-endian u32 buffers and an
   owned output prefix. Validate and write <=4096 entries past the logical end;
   commit the new size only on success; with AVX-512 the entries are remapped by
   column_remap_avx512. Invalid input never changes a borrowed
   buffer or the observable prefix. Borrowed/output aliases retain their owner. */
LEAN_EXPORT lean_obj_res lean_hex_groebner_remap_columns(
        b_lean_obj_arg positions,b_lean_obj_arg support,
        b_lean_obj_arg start_arg,b_lean_obj_arg count_arg,lean_obj_arg output) {
    size_t pb=lean_sarray_size(positions),sb=lean_sarray_size(support);
    size_t start=0,count=0,old=lean_sarray_size(output);
    const uint8_t *ps=lean_sarray_cptr(positions),*ss=lean_sarray_cptr(support);
    lean_object *alias=NULL,*result;
    uint8_t *target;
    if(pb%4 || !lean_is_scalar(start_arg) || !lean_is_scalar(count_arg)) goto invalid;
    start=lean_unbox(start_arg);count=lean_unbox(count_arg);
    if(count>4096 || start>sb/4 || count>sb/4-start || count*4>SIZE_MAX-old) goto invalid;
    if(count) {
        if(output==positions || output==support) {alias=output;lean_inc(alias);}
        output=remap_reserve(output,old+count*4,alias!=NULL);
        target=lean_sarray_cptr(output)+old;
#if HEX_GROEBNER_ROW_VALID_AVX512
        if(pb/4<=(UINT64_C(1)<<31) && row_valid_available()) {
            if(!column_remap_avx512(ps,pb/4,ss+start*4,count,target)) goto invalid;
        } else
#endif
        for(size_t i=0;i<count;++i) {
            uint64_t id=read_le(ss+(start+i)*4,4),value;
            if(id>=pb/4) goto invalid;
            value=read_le(ps+(size_t)id*4,4);
            if(!value) goto invalid;
            write_le(target+i*4,4,value-1);
        }
        lean_sarray_set_size(output,old+count*4);
    }
    if(alias) lean_dec(alias);
    result=lean_alloc_ctor(1,1,0);lean_ctor_set(result,0,output);return result;
invalid:
    if(alias) lean_dec(alias);
    lean_dec(output);return lean_box(0);
}
/* SymbolicMatrix.RowBatch.remapPortable: every reducer support remapped through
   borrowed packed positions in one call. A SymbolicReducer holds its basis
   index, multiplier, polynomial and sugar as boxed fields 0..3; a Polynomial
   holds its support and coefficients as fields 0 and 1. Rows share their
   reducer's coefficients. The loop prefetches later reducers, polynomials and
   supports, so their header misses overlap the current row. With AVX-512
   each support is remapped by column_remap_avx512, sixteen identifiers per
   gather. Any absent identifier returns none and releases the partial result. */
LEAN_EXPORT lean_obj_res lean_hex_groebner_batch_rows(b_lean_obj_arg positions,
        b_lean_obj_arg reducers) {
    size_t n=lean_array_size(reducers),pb=lean_sarray_size(positions);
    const uint8_t *ps=lean_sarray_cptr(positions);
    lean_object *const *src=lean_array_cptr(reducers);
    lean_object *rows=lean_alloc_array(n,n),*sugars=lean_alloc_array(n,n);
    size_t terms=0,bytes=0,entries=0,input=0,done=0;
#if HEX_GROEBNER_ROW_VALID_AVX512
    int gather=pb/4<=(UINT64_C(1)<<31) && row_valid_available();
#endif
    for(size_t i=0;i<n;++i) {
        if(i+8<n) __builtin_prefetch(src[i+8]);
        if(i+4<n) __builtin_prefetch(lean_ctor_get(src[i+4],2));
        if(i+2<n) __builtin_prefetch(lean_ctor_get(lean_ctor_get(src[i+2],2),0));
        lean_object *p=lean_ctor_get(src[i],2);
        lean_object *support=lean_ctor_get(p,0),*coefficients=lean_ctor_get(p,1);
        size_t sb=lean_sarray_size(support),count=sb/4;
        if(count && pb%4) goto invalid;
        lean_object *columns=lean_alloc_sarray(1,count*4,count*4);
        const uint8_t *ss=lean_sarray_cptr(support);
        uint8_t *target=lean_sarray_cptr(columns);
#if HEX_GROEBNER_ROW_VALID_AVX512
        if(gather) {
            if(!column_remap_avx512(ps,pb/4,ss,count,target)) {lean_dec(columns);goto invalid;}
        } else
#endif
        for(size_t j=0;j<count;++j) {
            uint64_t id=read_le(ss+j*4,4),value;
            if(id>=pb/4) {lean_dec(columns);goto invalid;}
            value=read_le(ps+(size_t)id*4,4);
            if(!value) {lean_dec(columns);goto invalid;}
            write_le(target+j*4,4,value-1);
        }
        lean_object *row=lean_alloc_ctor(0,2,0);
        lean_ctor_set(row,0,columns);
        lean_inc(coefficients);lean_ctor_set(row,1,coefficients);
        lean_array_cptr(rows)[i]=row;
        lean_object *sugar=lean_ctor_get(src[i],3);
        lean_inc(sugar);lean_array_cptr(sugars)[i]=sugar;
        done=i+1;
        terms+=count;bytes+=sb;entries+=count;input+=count*4+lean_sarray_size(coefficients);
    }
    {
        lean_object *batch=lean_alloc_ctor(0,6,0);
        lean_ctor_set(batch,0,rows);lean_ctor_set(batch,1,sugars);
        lean_ctor_set(batch,2,lean_usize_to_nat(terms));lean_ctor_set(batch,3,lean_usize_to_nat(bytes));
        lean_ctor_set(batch,4,lean_usize_to_nat(entries));lean_ctor_set(batch,5,lean_usize_to_nat(input));
        lean_object *result=lean_alloc_ctor(1,1,0);lean_ctor_set(result,0,batch);
        return result;
    }
invalid:
    lean_to_array(rows)->m_size=done;lean_to_array(sugars)->m_size=done;
    lean_dec(rows);lean_dec(sugars);
    return lean_box(0);
}

/* SymbolicMatrix.RowBatch.takePortable with the reducers owned. Each support
   is remapped as by lean_hex_groebner_batch_rows. A support is overwritten in
   place, and becomes its row's columns, only when the array, the reducer, its
   polynomial and the support are all exclusive: no other object, such as the
   reducer cache or the basis, can then reach that support. A shared support is
   copied, as by batch_rows. When an identifier is absent, or the charges do not
   fit, every overwritten identifier, including the written prefix of the row
   that failed, is restored through the inverse of the positions and the
   reducers are returned unchanged. Supports are overwritten only when distinct
   identifiers have distinct positions, all at most the number of identifiers,
   so that inverse exists. That is checked once per call, when the positions
   are at most 64 per reducer plus 64 per identifier read so far, so that it
   costs little beside the remap. Non-scalar
   charge arguments use the portable definition. */
static int take_injective(const uint8_t *ps,size_t np) {
    uint64_t *seen=calloc(np/64+1,8);
    if(!seen) return 0;
    int ok=1;
    for(size_t k=0;k<np;++k) {
        size_t v=read_le(ps+k*4,4);
        if(!v) continue;
        if(v>np || seen[v/64]>>(v%64)&1) {ok=0;break;}
        seen[v/64]|=UINT64_C(1)<<(v%64);
    }
    free(seen);
    return ok;
}
extern lean_obj_res lean_hex_groebner_take_portable(lean_obj_arg,lean_obj_arg,
    lean_obj_arg,lean_obj_arg,lean_obj_arg,lean_obj_arg);
#ifndef HEX_GROEBNER_TAKE_INPLACE
#define HEX_GROEBNER_TAKE_INPLACE(inplace,rows) ((void)(inplace),(void)(rows))
#endif
LEAN_EXPORT lean_obj_res lean_hex_groebner_take_rows(b_lean_obj_arg positions,
        lean_obj_arg reducers,b_lean_obj_arg work,b_lean_obj_arg work_limit,
        b_lean_obj_arg used,b_lean_obj_arg byte_limit) {
    if(!lean_is_scalar(work) || !lean_is_scalar(work_limit) || !lean_is_scalar(used) ||
            !lean_is_scalar(byte_limit)) {
        lean_inc(positions);lean_inc(work);lean_inc(work_limit);lean_inc(used);lean_inc(byte_limit);
        return lean_hex_groebner_take_portable(positions,reducers,work,work_limit,used,byte_limit);
    }
    size_t n=lean_array_size(reducers),pb=lean_sarray_size(positions);
    const uint8_t *ps=lean_sarray_cptr(positions);
    lean_object *const *src=lean_array_cptr(reducers);
    int own=n && lean_is_exclusive(reducers) && pb%4==0,injective=-1;
    size_t seen=0;
    lean_object *rows=lean_alloc_array(n,n),*sugars=lean_alloc_array(n,n);
    size_t terms=0,bytes=0,entries=0,input=0,done=0,inplace=0,partial=0;
    lean_object *failed=NULL;
#if HEX_GROEBNER_ROW_VALID_AVX512
    int gather=pb/4<=(UINT64_C(1)<<31) && row_valid_available();
#endif
    for(size_t i=0;i<n;++i) {
        if(i+8<n) __builtin_prefetch(src[i+8]);
        if(i+4<n) __builtin_prefetch(lean_ctor_get(src[i+4],2));
        if(i+2<n) __builtin_prefetch(lean_ctor_get(lean_ctor_get(src[i+2],2),0));
        lean_object *p=lean_ctor_get(src[i],2);
        lean_object *support=lean_ctor_get(p,0),*coefficients=lean_ctor_get(p,1);
        size_t sb=lean_sarray_size(support),count=sb/4;
        if(count && pb%4) goto invalid;
        int mine=own && injective && lean_is_exclusive(src[i]) && lean_is_exclusive(p) &&
            lean_is_exclusive(support);
        seen+=count;
        if(mine && injective<0) {
            if(pb/4<=64*(n+seen)) injective=take_injective(ps,pb/4);
            if(injective<=0) mine=0;
        }
        lean_object *columns=mine?support:lean_alloc_sarray(1,count*4,count*4);
        const uint8_t *ss=lean_sarray_cptr(support);
        uint8_t *target=lean_sarray_cptr(columns);
        size_t written;
#if HEX_GROEBNER_ROW_VALID_AVX512
        if(gather) written=column_remap_avx512_prefix(ps,pb/4,ss,count,target);
        else
#endif
        for(written=0;written<count;++written) {
            uint64_t id=read_le(ss+written*4,4),value;
            if(id>=pb/4) break;
            value=read_le(ps+(size_t)id*4,4);
            if(!value) break;
            write_le(target+written*4,4,value-1);
        }
        if(written<count) {
            if(mine) {failed=support;partial=written;} else lean_dec(columns);
            goto invalid;
        }
        if(mine) {lean_inc(support);++inplace;}
        lean_object *row=lean_alloc_ctor(0,2,0);
        lean_ctor_set(row,0,columns);
        lean_inc(coefficients);lean_ctor_set(row,1,coefficients);
        lean_array_cptr(rows)[i]=row;
        lean_object *sugar=lean_ctor_get(src[i],3);
        lean_inc(sugar);lean_array_cptr(sugars)[i]=sugar;
        done=i+1;
        terms+=count;bytes+=sb;entries+=count;input+=count*4+lean_sarray_size(coefficients);
    }
    {
        size_t w=lean_unbox(work),u=lean_unbox(used);
        if(w>lean_unbox(work_limit) || terms>lean_unbox(work_limit)-w ||
                u>lean_unbox(byte_limit) || bytes>lean_unbox(byte_limit)-u) goto invalid;
    }
    HEX_GROEBNER_TAKE_INPLACE(inplace,n);
    lean_dec(reducers);
    {
        lean_object *batch=lean_alloc_ctor(0,6,0);
        lean_ctor_set(batch,0,rows);lean_ctor_set(batch,1,sugars);
        lean_ctor_set(batch,2,lean_usize_to_nat(terms));lean_ctor_set(batch,3,lean_usize_to_nat(bytes));
        lean_ctor_set(batch,4,lean_usize_to_nat(entries));lean_ctor_set(batch,5,lean_usize_to_nat(input));
        lean_object *result=lean_alloc_ctor(1,1,0);lean_ctor_set(result,0,batch);
        return result;
    }
invalid:
    if(inplace || partial) {
        /* Positions map present identifiers injectively to columns (take_injective). */
        size_t np=pb/4;
        uint32_t *inverse=malloc(np?np*4:4);
        if(!inverse) abort();
        for(size_t k=0;k<np;++k) {size_t v=read_le(ps+k*4,4);if(v) inverse[v-1]=(uint32_t)k;}
        for(size_t i=0;i<done;++i) {
            lean_object *support=lean_ctor_get(lean_ctor_get(src[i],2),0);
            if(lean_ctor_get(lean_array_cptr(rows)[i],0)!=support) continue;
            uint8_t *c=lean_sarray_cptr(support);
            for(size_t j=0,m=lean_sarray_size(support)/4;j<m;++j)
                write_le(c+j*4,4,inverse[read_le(c+j*4,4)]);
        }
        if(failed) {
            uint8_t *c=lean_sarray_cptr(failed);
            for(size_t j=0;j<partial;++j) write_le(c+j*4,4,inverse[read_le(c+j*4,4)]);
        }
        free(inverse);
    }
    lean_to_array(rows)->m_size=done;lean_to_array(sugars)->m_size=done;
    lean_dec(rows);lean_dec(sugars);
    {
        lean_object *result=lean_alloc_ctor(0,1,0);lean_ctor_set(result,0,reducers);
        return result;
    }
}

/* Native.Columns.directPortable through one thread-local buffer. Between
   calls the whole buffer capacity is zero except at the identifiers recorded
   by the previous call, so a reusable buffer is cleared at exactly those words
   and costs one write per column. It is reused only while this cache holds
   its sole reference: a buffer still referenced by Lean, or marked for
   sharing, is released to its holders and replaced by a fresh zeroed buffer
   with a quarter of headroom. Identifiers that are not scalars or are at
   least `count` are skipped, as the total byte update leaves them out. */
static _Thread_local lean_object *direct_buffer;
static _Thread_local size_t *direct_ids;
static _Thread_local size_t direct_written,direct_room;

static __attribute__((noinline)) lean_object *direct_reserve(size_t bytes,size_t columns) {
    lean_object *buffer=direct_buffer;
    if(buffer && lean_is_exclusive(buffer)) {
        uint8_t *p=lean_sarray_cptr(buffer);
        for(size_t i=0;i<direct_written;++i) memset(p+direct_ids[i]*4,0,4);
        direct_written=0;
        if(lean_sarray_capacity(buffer)<bytes) {lean_dec(buffer);buffer=NULL;}
    } else if(buffer) {lean_dec(buffer);buffer=NULL;}
    direct_written=0;
    if(!buffer) {
        size_t capacity=bytes<=SIZE_MAX-bytes/4-4096?bytes+bytes/4+4096:bytes;
        buffer=lean_alloc_sarray(1,0,capacity);
        memset(lean_sarray_cptr(buffer),0,capacity);
    }
    direct_buffer=buffer;
    if(direct_room<columns) {
        size_t *ids=columns<=SIZE_MAX/sizeof(size_t)?realloc(direct_ids,columns*sizeof(size_t)):NULL;
        if(!ids) lean_internal_panic_out_of_memory();
        direct_ids=ids;direct_room=columns;
    }
    if(lean_sarray_capacity(buffer)<bytes) lean_internal_panic("direct column buffer capacity");
    lean_sarray_set_size(buffer,bytes);
    return buffer;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_direct_columns(b_lean_obj_arg count_arg,
        b_lean_obj_arg columns) {
    size_t n=lean_array_size(columns),count;
    if(!lean_is_scalar(count_arg) || (count=lean_unbox(count_arg))>SIZE_MAX/4-4096)
        lean_internal_panic_out_of_memory();
    lean_object *buffer=direct_reserve(count*4,n);
    lean_object *const *src=lean_array_cptr(columns);
    uint8_t *p=lean_sarray_cptr(buffer);
    size_t written=0;
    for(size_t i=0;i<n;++i) {
        lean_object *id=src[i];
        if(!lean_is_scalar(id)) continue;
        size_t v=lean_unbox(id);
        if(v>=count) continue;
        write_le(p+v*4,4,(uint64_t)(i+1)&UINT32_MAX);
        direct_ids[written++]=v;
    }
    direct_written=written;
    lean_inc(buffer);
    return buffer;
}

static uint64_t column_hash(uint64_t h) {
    h=(h^(h>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    h=(h^(h>>27))*UINT64_C(0x94d049bb133111eb);
    return h^(h>>31);
}

/* Exact bounded probing. Empty value zero is distinct from key ID zero.
   Only a successful lookup commits appended bytes; borrowed aliases survive. */
LEAN_EXPORT lean_obj_res lean_hex_groebner_remap_index(
        b_lean_obj_arg slots,b_lean_obj_arg support,b_lean_obj_arg start_arg,
        b_lean_obj_arg count_arg,b_lean_obj_arg probes_arg,lean_obj_arg output) {
    size_t pb=lean_sarray_size(slots),sb=lean_sarray_size(support),capacity=pb/8;
    size_t start=0,count=0,probes=0,old=lean_sarray_size(output);
    const uint8_t *ps=lean_sarray_cptr(slots),*ss=lean_sarray_cptr(support);
    uint8_t *target;
    lean_object *alias=NULL,*result;
    if(pb%8 || !capacity || (capacity&(capacity-1)) || !lean_is_scalar(start_arg) ||
       !lean_is_scalar(count_arg) || !lean_is_scalar(probes_arg)) goto invalid_index;
    start=lean_unbox(start_arg);count=lean_unbox(count_arg);probes=lean_unbox(probes_arg);
    if(probes>64 || count>4096 || start>sb/4 || count>sb/4-start || count*4>SIZE_MAX-old)
        goto invalid_index;
    if(count) {
        if(output==slots || output==support) {alias=output;lean_inc(alias);}
        output=remap_reserve(output,old+count*4,alias!=NULL);
        target=lean_sarray_cptr(output)+old;
        for(size_t i=0;i<count;++i) {
            uint64_t id=read_le(ss+(start+i)*4,4),value=0;
            size_t bucket=(size_t)(column_hash(id)&(capacity-1));
            for(size_t j=0;j<probes;++j) {
                uint64_t v=read_le(ps+bucket*8+4,4);
                if(!v) goto invalid_index;
                if(read_le(ps+bucket*8,4)==id) {value=v;break;}
                bucket=(bucket+1)&(capacity-1);
            }
            if(!value) goto invalid_index;
            write_le(target+i*4,4,value-1);
        }
        lean_sarray_set_size(output,old+count*4);
    }
    if(alias) lean_dec(alias);
    result=lean_alloc_ctor(1,1,0);lean_ctor_set(result,0,output);return result;
invalid_index:
    if(alias) lean_dec(alias);
    lean_dec(output);return lean_box(0);
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_append_zeros(lean_obj_arg output,b_lean_obj_arg count_arg) {
    size_t old=lean_sarray_size(output),count;
    lean_object *result;
    if(!lean_is_scalar(count_arg)) {lean_dec(output);return lean_box(0);}
    count=lean_unbox(count_arg);
    if(count>4096 || count>SIZE_MAX-old) {lean_dec(output);return lean_box(0);}
    if(count) {
        output=remap_reserve(output,old+count,0);
        memset(lean_sarray_cptr(output)+old,0,count);
        lean_sarray_set_size(output,old+count);
    }
    result=lean_alloc_ctor(1,1,0);lean_ctor_set(result,0,output);return result;
}

/* Queueing/clearing does not grow the bitmap. Shared copies need precisely
   its logical size; explicit borrowed aliases preserve the linear mark. */
static lean_object *support_own(lean_obj_arg bits,int alias) {
    if(!alias && lean_is_exclusive(bits)) return bits;
    size_t size=lean_sarray_size(bits);
    if(alias) {
        int linear=lean_sarray_is_marked_linear(bits);
        bits=lean_copy_sarray(bits,size);
        if(linear)lean_sarray_mark_linear_core(bits);
    } else bits=lean_copy_sarray_nonlinear(bits,size);
    return bits;
}

/* Native.Support.queuePortable on owned buffers: 1 with *bits and *pending
   updated, or 0 with both consumed. Validate the entire bounded slice before
   any writes; retain a borrowed alias while copy-on-write replaces the bitmap. */
static inline int queue_core(uint64_t count,b_lean_obj_arg ids,b_lean_obj_arg start_arg,
        b_lean_obj_arg terms_arg,lean_object **bits_io,lean_object **pending_io) {
    lean_object *bits=*bits_io,*pending=*pending_io,*alias=NULL;
    size_t start,terms,bytes=lean_sarray_size(ids),bit_bytes=lean_sarray_size(bits);
    const uint8_t *source=lean_sarray_cptr(ids);
    if(count>UINT64_C(4294967296) || (count+7)/8>bit_bytes || bytes%4 ||
       !lean_is_scalar(start_arg) || !lean_is_scalar(terms_arg)) goto invalid_support;
    start=lean_unbox(start_arg);terms=lean_unbox(terms_arg);
    if(terms>4096 || start>bytes/4 || terms>bytes/4-start) goto invalid_support;
    if(!support_below(source+start*4,terms,count)) goto invalid_support;
    if(terms) {
        if(bits==ids) {alias=bits;lean_inc(alias);}
        bits=support_own(bits,alias!=NULL);
        uint8_t *target=lean_sarray_cptr(bits);
        size_t words=lean_sarray_capacity(bits)/4;
        const uint8_t *slice=source+start*4;
        /* Identifiers before the one `support_scan` returns are in range and
           marked; at most one vector step per sixteen identifiers, however
           many are new. */
        if(lean_is_exclusive(pending)) {
            /* Room for every term once, then unchecked appends of boxed u32 IDs. */
            size_t size=lean_array_size(pending);
            while(lean_array_capacity(pending)-size<terms) pending=lean_copy_expand_array(pending,1);
            lean_object **out=lean_array_cptr(pending);
            for(size_t i=0;(i=support_scan(target,words,slice,i,terms,count))<terms;) {
                for(size_t end=terms-i<16?terms:i+16;i<end;++i) {
                    uint64_t id=read_le(slice+i*4,4);
                    uint8_t mask=(uint8_t)(1u<<(id%8));
                    if(!(target[id/8]&mask)) {
                        target[id/8]|=mask;
                        out[size++]=lean_unsigned_to_nat((unsigned)id);
                    }
                }
            }
            lean_to_array(pending)->m_size=size;
        } else {
            for(size_t i=0;(i=support_scan(target,words,slice,i,terms,count))<terms;) {
                for(size_t end=terms-i<16?terms:i+16;i<end;++i) {
                    uint64_t id=read_le(slice+i*4,4);
                    uint8_t mask=(uint8_t)(1u<<(id%8));
                    if(!(target[id/8]&mask)) {
                        target[id/8]|=mask;
                        pending=lean_array_push(pending,lean_unsigned_to_nat((unsigned)id));
                    }
                }
            }
        }
    }
    if(alias) lean_dec(alias);
    *bits_io=bits;*pending_io=pending;return 1;
invalid_support:
    lean_dec(bits);lean_dec(pending);return 0;
}

/* Native.Support.queuePortable. */
LEAN_EXPORT lean_obj_res lean_hex_groebner_queue_support(uint64_t count,
        b_lean_obj_arg ids,b_lean_obj_arg start_arg,b_lean_obj_arg terms_arg,
        lean_obj_arg bits,lean_obj_arg pending) {
    lean_object *pair,*result;
    if(!queue_core(count,ids,start_arg,terms_arg,&bits,&pending)) return lean_box(0);
    pair=lean_alloc_ctor(0,2,0);lean_ctor_set(pair,0,bits);lean_ctor_set(pair,1,pending);
    result=lean_alloc_ctor(1,1,0);lean_ctor_set(result,0,pair);return result;
}

/* SupportWorkspace.queuePortable: the scratch's two buffers are queued from
   offset 0 and written back into the scratch itself when it is exclusive. */
__attribute__((noinline)) LEAN_EXPORT lean_obj_res lean_hex_groebner_queue_owned(uint64_t count,
        b_lean_obj_arg ids,b_lean_obj_arg terms_arg,lean_obj_arg scratch) {
    lean_object *bits=lean_ctor_get(scratch,0),*pending=lean_ctor_get(scratch,1),*result;
    if(lean_is_exclusive(scratch)) {
        lean_ctor_set(scratch,0,lean_box(0));lean_ctor_set(scratch,1,lean_box(0));
    } else {
        lean_inc(bits);lean_inc(pending);lean_dec_ref(scratch);
        scratch=lean_alloc_ctor(0,2,0);
    }
    if(!queue_core(count,ids,lean_box(0),terms_arg,&bits,&pending)) {
        lean_free_object(scratch);return lean_box(0);
    }
    lean_ctor_set(scratch,0,bits);lean_ctor_set(scratch,1,pending);
    result=lean_alloc_ctor(1,1,0);lean_ctor_set(result,0,scratch);return result;
}


/* Clear a bounded visited-ID slice. Nat conversion is exact after the u32
   check, including boxed u32 values on 32-bit hosts. Validate before writes. */
LEAN_EXPORT lean_obj_res lean_hex_groebner_clear_support(lean_obj_arg bits,
        b_lean_obj_arg queue,b_lean_obj_arg start_arg,b_lean_obj_arg terms_arg) {
    size_t start,terms,n=lean_array_size(queue),bytes=lean_sarray_size(bits);
    lean_object *max_id,*result;
    if(!lean_is_scalar(start_arg) || !lean_is_scalar(terms_arg)) goto invalid_clear;
    start=lean_unbox(start_arg);terms=lean_unbox(terms_arg);
    if(terms>4096 || start>n || terms>n-start) goto invalid_clear;
    max_id=lean_unsigned_to_nat(UINT32_MAX);
    for(size_t i=0;i<terms;++i) {
        lean_object *id=lean_array_cptr(queue)[start+i];
        if(!lean_nat_dec_le(id,max_id) || lean_uint64_of_nat(id)/8>=bytes) {
            lean_dec(max_id);goto invalid_clear;
        }
    }
    lean_dec(max_id);
    if(terms) {
        bits=support_own(bits,0);
        uint8_t *target=lean_sarray_cptr(bits);
        for(size_t i=0;i<terms;++i) {
            uint64_t id=lean_uint64_of_nat(lean_array_cptr(queue)[start+i]);
            target[id/8]&=(uint8_t)~(1u<<(id%8));
        }
    }
    result=lean_alloc_ctor(1,1,0);lean_ctor_set(result,0,bits);return result;
invalid_clear:
    lean_dec(bits);return lean_box(0);
}

#endif
