/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Leading-monomial divisor scan of interreduction and the proper-LCM test of
   the chain criterion (HexGroebner/NativeLeads.lean).

   `lean_hex_groebner_redundant` computes `Native.Leads.redundantPortable`. On
   its fast range it scans directly; everywhere else it passes all of its
   arguments to the exported portable definition, which is the reference.

   MonomialTable has eight object fields (arity, exponents, metadata, count,
   workspace, index, hashBits, work) and one trailing Width byte (u8=0, u16=1,
   u32=2); `ffi/monomial_hit.c` binds the same layout. The fast range is an
   unchanged layout, scalar arity and count, exponents of exactly
   count*arity*width bytes, metadata of exactly count*24 bytes (degree, mask
   and hash as little-endian u64 words), and scalar position, charge,
   allowance and counter. A leading identifier that is not scalar exceeds every
   scalar count, so `MonomialTable.divides` rejects it, as it does any
   identifier at or beyond count.

   Divisibility applies the same exact test as the reference: identifiers
   below count, cached degree no larger, support mask a subset, then every
   exponent no larger. A visit costs `charge` and exhausts exactly when the
   counter plus `charge` exceeds the allowance, returning the counter before
   that visit, so the scan covers exactly the affordable visits and finds the
   first divisor among them; with AVX-512F the degree and mask filter runs on
   eight gathered positions at a time. Results are below the scalar allowance.
   No pointer is retained and nothing is mutated. */
#include <lean/lean.h>
#include <stdint.h>
#include <string.h>

extern lean_object *lean_hex_groebner_proper_portable(lean_obj_arg table, lean_obj_arg variables,
    lean_obj_arg lcm, lean_obj_arg middle, lean_obj_arg left, lean_obj_arg right);
extern lean_object *lean_hex_groebner_redundant_portable(lean_obj_arg table,
    lean_obj_arg leads, lean_obj_arg i, lean_obj_arg charge, lean_obj_arg max_work,
    lean_obj_arg j, lean_obj_arg work);

static inline uint64_t leads_read(const uint8_t *p, unsigned width) {
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
    switch(width) {
    case 1: return p[0];
    case 2: {uint16_t v; memcpy(&v,p,2); return v;}
    case 4: {uint32_t v; memcpy(&v,p,4); return v;}
    default: {uint64_t v; memcpy(&v,p,8); return v;}
    }
#else
    uint64_t out=0;
    for(unsigned k=0;k<width;++k) out|=(uint64_t)p[k]<<(8*k);
    return out;
#endif
}

/* The table layout bound by `ffi/monomial_hit.c`; see the header comment. */
static int leads_layout(b_lean_obj_arg table) {
    if(lean_is_scalar(table) || !lean_is_ctor(table) || lean_ctor_num_objs(table)!=8) return 0;
    for(unsigned k=1;k<=2;++k) {
        lean_object *bytes=lean_ctor_get(table,k);
        if(lean_is_scalar(bytes) || !lean_is_sarray(bytes) || lean_sarray_elem_size(bytes)!=1)
            return 0;
    }
    return lean_is_scalar(lean_ctor_get(table,0)) && lean_is_scalar(lean_ctor_get(table,3)) &&
        lean_ctor_get_uint8(table,8*sizeof(void*))<=2;
}

static lean_object *leads_result(int status, uint64_t work) {
    lean_object *found=lean_box(0);
    if(status) {found=lean_alloc_ctor(1,1,0); lean_ctor_set(found,0,lean_box(status==1));}
    lean_object *out=lean_alloc_ctor(0,2,0);
    lean_ctor_set(out,0,found); lean_ctor_set(out,1,lean_uint64_to_nat(work));
    return out;
}

/* The scan's divisibility test of position j, for a valid leading identifier
   `leading` at position i with the given degree, support mask and exponent
   row: a scalar identifier below count other than position i, of no larger
   cached degree and support mask a subset, not an equal identifier after i,
   and every exponent no larger. */
struct leads_scan {
    lean_object *const *ids;
    const uint8_t *exponents,*metadata,*row;
    uint64_t count,i,leading,degree,mask;
    size_t row_bytes;
    unsigned width;
};

static inline int leads_exact(const struct leads_scan *s,size_t j,uint64_t other) {
    if(j==s->i || (other==s->leading && j>s->i)) return 0;
    const uint8_t *x=s->exponents+other*s->row_bytes;
    for(size_t k=0;k<s->row_bytes;k+=s->width)
        if(leads_read(x+k,s->width)>leads_read(s->row+k,s->width)) return 0;
    return 1;
}

static inline int leads_test(const struct leads_scan *s,size_t j) {
    lean_object *other_arg=s->ids[j];
    if(!lean_is_scalar(other_arg)) return 0;
    uint64_t other=lean_unbox(other_arg);
    if(other>=s->count) return 0;
    const uint8_t *m=s->metadata+other*24;
    uint64_t other_mask=leads_read(m+8,8);
    if(leads_read(m,8)>s->degree || (other_mask&s->mask)!=other_mask) return 0;
    return leads_exact(s,j,other);
}

/* The first position in [j, end) whose identifier divides the leading one, or end. */
__attribute__((noinline))
static size_t leads_first_base(const struct leads_scan *s,size_t j,size_t end) {
    for(;j<end;++j) if(leads_test(s,j)) return j;
    return end;
}

/* leads_first_base with AVX-512F: eight positions at a time, the scalar
   identifiers below count gather their degree and mask words (the metadata
   holds count 24-byte records, so every gathered word lies in it), and only
   positions passing both filters take the exact test, in increasing order.
   Little-endian hosts only: the gathered words are the metadata's
   little-endian u64 words. */
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) && !defined(HEX_GROEBNER_NO_AVX512) && \
    defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
#include <immintrin.h>
#define LEADS_AVX512 1
__attribute__((target("avx512f"),noinline))
static size_t leads_first_avx512(const struct leads_scan *s,size_t j,size_t end) {
    const __m512i one=_mm512_set1_epi64(1),count=_mm512_set1_epi64((long long)s->count);
    const __m512i degree=_mm512_set1_epi64((long long)s->degree),outside=_mm512_set1_epi64((long long)~s->mask);
    for(;j+8<=end;j+=8) {
        __m512i x=_mm512_loadu_si512((const void *)(s->ids+j));
        __mmask8 scalar=_mm512_test_epi64_mask(x,one);
        __m512i id=_mm512_srli_epi64(x,1);
        __mmask8 ok=_mm512_mask_cmplt_epu64_mask(scalar,id,count);
        if(!ok) continue;
        __m512i word=_mm512_add_epi64(_mm512_slli_epi64(id,1),id);
        __m512i d=_mm512_mask_i64gather_epi64(_mm512_setzero_si512(),ok,word,(const void *)s->metadata,8);
        __m512i m=_mm512_mask_i64gather_epi64(_mm512_setzero_si512(),ok,_mm512_add_epi64(word,one),
            (const void *)s->metadata,8);
        __mmask8 pass=_mm512_mask_cmple_epu64_mask(ok,d,degree);
        pass=_mm512_mask_testn_epi64_mask(pass,m,outside);
        while(pass) {
            unsigned lane=(unsigned)__builtin_ctz(pass);
            pass&=(__mmask8)(pass-1);
            if(leads_exact(s,j+lane,lean_unbox(s->ids[j+lane]))) return j+lane;
        }
    }
    return leads_first_base(s,j,end);
}
static int leads_simd(void) {return __builtin_cpu_supports("avx512f");}
#endif

static size_t leads_first(const struct leads_scan *s,size_t j,size_t end) {
#ifdef LEADS_AVX512
    if(leads_simd()) return leads_first_avx512(s,j,end);
#endif
    return leads_first_base(s,j,end);
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_redundant(b_lean_obj_arg table, b_lean_obj_arg leads,
        lean_obj_arg i_arg, lean_obj_arg charge_arg, lean_obj_arg max_arg, lean_obj_arg j_arg,
        lean_obj_arg work_arg) {
    if(!leads_layout(table) || !lean_is_scalar(i_arg) || !lean_is_scalar(charge_arg) ||
       !lean_is_scalar(max_arg) || !lean_is_scalar(j_arg) || !lean_is_scalar(work_arg))
        goto portable;
    uint64_t arity=lean_unbox(lean_ctor_get(table,0)),count=lean_unbox(lean_ctor_get(table,3));
    uint8_t tag=lean_ctor_get_uint8(table,8*sizeof(void*));
    unsigned width=tag==0?1:tag==1?2:4;
    const uint8_t *exponents=lean_sarray_cptr(lean_ctor_get(table,1));
    const uint8_t *metadata=lean_sarray_cptr(lean_ctor_get(table,2));
    size_t exponent_bytes,metadata_bytes;
    if(__builtin_mul_overflow((size_t)count,(size_t)arity,&exponent_bytes) ||
       __builtin_mul_overflow(exponent_bytes,(size_t)width,&exponent_bytes) ||
       __builtin_mul_overflow((size_t)count,(size_t)24,&metadata_bytes) ||
       exponent_bytes!=lean_sarray_size(lean_ctor_get(table,1)) ||
       metadata_bytes!=lean_sarray_size(lean_ctor_get(table,2)) ||
       arity>SIZE_MAX/width) goto portable;
    uint64_t i=lean_unbox(i_arg),charge=lean_unbox(charge_arg),max_work=lean_unbox(max_arg);
    uint64_t j=lean_unbox(j_arg),work=lean_unbox(work_arg);
    size_t n=lean_array_size(leads);
    if(j>=n) return leads_result(2,work);
    if(work>max_work) return leads_result(0,work);
    /* Every visit costs `charge`: the allowance covers `visits` of them, and
       the scan exhausts at the first visit beyond, at the counter before it. */
    uint64_t visits=charge?(max_work-work)/charge:UINT64_MAX;
    size_t end=n;
    int exhausts=visits<n-j;
    if(exhausts) end=j+(size_t)visits;
    /* `leads[i]!` reads the default identifier 0 past the end. */
    lean_object *leading_arg=i<n?lean_array_get_core(leads,i):lean_box(0);
    size_t found=end;
    if(lean_is_scalar(leading_arg) && lean_unbox(leading_arg)<count) {
        uint64_t leading=lean_unbox(leading_arg);
        struct leads_scan s={lean_array_cptr(leads),exponents,metadata,exponents+leading*arity*width,
            count,i,leading,leads_read(metadata+leading*24,8),leads_read(metadata+leading*24+8,8),
            (size_t)arity*width,width};
        found=leads_first(&s,(size_t)j,end);
    }
    if(found<end) return leads_result(1,work+(found-j+1)*charge);
    work+=(end-j)*charge;
    return leads_result(exhausts?0:2,work);
portable:
    lean_inc(table); lean_inc(leads);
    return lean_hex_groebner_redundant_portable(table,leads,i_arg,charge_arg,max_arg,j_arg,work_arg);
}

/* `Native.Leads.properPortable` on the fast range: the table layout above, a
   scalar variable count and scalar identifiers whose first `variables`
   exponents lie inside the packed exponents. Everywhere else the exported
   portable definition decides. */
LEAN_EXPORT lean_obj_res lean_hex_groebner_proper(b_lean_obj_arg table, lean_obj_arg n_arg,
        lean_obj_arg lcm_arg, lean_obj_arg middle_arg, lean_obj_arg left_arg, lean_obj_arg right_arg) {
    lean_object *ids[4]={lcm_arg,middle_arg,left_arg,right_arg};
    if(!leads_layout(table) || !lean_is_scalar(n_arg)) goto portable;
    for(unsigned k=0;k<4;++k) if(!lean_is_scalar(ids[k])) goto portable;
    {
        uint64_t arity=lean_unbox(lean_ctor_get(table,0)),n=lean_unbox(n_arg);
        uint8_t tag=lean_ctor_get_uint8(table,8*sizeof(void*));
        unsigned width=tag==0?1:tag==1?2:4;
        lean_object *bytes=lean_ctor_get(table,1);
        const uint8_t *exponents=lean_sarray_cptr(bytes);
        size_t slots=lean_sarray_size(bytes)/width;
        const uint8_t *row[4];
        for(unsigned k=0;k<4;++k) {
            size_t start,end;
            if(__builtin_mul_overflow((size_t)lean_unbox(ids[k]),(size_t)arity,&start) ||
               __builtin_add_overflow(start,(size_t)n,&end) || end>slots) goto portable;
            row[k]=exponents+start*width;
        }
        int left=0,right=0;
        for(uint64_t i=0;i<n;++i) {
            uint64_t bound=leads_read(row[0]+i*width,width),value=leads_read(row[1]+i*width,width);
            uint64_t a=leads_read(row[2]+i*width,width),b=leads_read(row[3]+i*width,width);
            left|=(a>value?a:value)<bound;
            right|=(b>value?b:value)<bound;
        }
        lean_object *out=lean_alloc_ctor(0,2,0);
        lean_ctor_set(out,0,lean_box(left));
        lean_ctor_set(out,1,lean_box(right));
        return out;
    }
portable:
    lean_inc(table);
    return lean_hex_groebner_proper_portable(table,n_arg,lcm_arg,middle_arg,left_arg,right_arg);
}
