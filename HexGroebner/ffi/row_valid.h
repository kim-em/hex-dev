/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
#ifndef HEX_GROEBNER_ROW_VALID_H
#define HEX_GROEBNER_ROW_VALID_H

/* Canonical-row validation of borrowed packed rows, sixteen columns and
   sixteen to sixty-four coefficients per AVX-512 step.

   A row of n entries is canonical for a frame of `columns` columns over
   F_p when its little-endian UInt32 columns strictly increase, its last
   column is below `columns`, and each of its n coefficients of width w
   (1, 2 or 4 little-endian bytes) lies in [1,p). Strictly increasing
   columns are all below `columns` exactly when the last one is.

   Coefficients. For p >= 2 and a coefficient v of width w, let M = 2^(8w)-1
   and cap = min(p-1,M). Then v lies in [1,p) exactly when the wrapping
   width-w difference v-1 is below cap: v = 0 wraps to M >= cap; for v >= 1,
   v-1 < cap means v-1 < p-1, and if p-1 > M every v-1 <= M-1 < cap = M.

   Tails use masked loads, which read only the selected entries, so the
   kernel never reads past the n entries of either array. */

#include <stdint.h>
#include <stddef.h>
#include <string.h>

#if (defined(__x86_64__) || defined(__i386__)) && defined(__GNUC__) && \
    !defined(HEX_GROEBNER_NO_AVX2) && !defined(HEX_GROEBNER_NO_AVX512) && \
    defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
#define HEX_GROEBNER_ROW_VALID_AVX512 1
#include <immintrin.h>
#include <cpuid.h>
#include <stdatomic.h>

/* AVX-512F and AVX-512BW, with the OS saving the ZMM state. Its own cache,
   so the other availability checks keep their inlining. */
__attribute__((noinline))
static int row_valid_available(void) {
    static atomic_uint cached=0;
    unsigned known=atomic_load_explicit(&cached,memory_order_relaxed);
    if(known) return known==2;
    unsigned a,b,c,d,lo,hi;int available=0;
    if(__get_cpuid(1,&a,&b,&c,&d) && (c&(1u<<27))) {
        __asm__ volatile("xgetbv" : "=a"(lo),"=d"(hi) : "c"(0));
        (void)hi;
        if((lo&0xe6)==0xe6 && __get_cpuid_count(7,0,&a,&b,&c,&d) &&
           (b&(1u<<16)) && (b&(1u<<30))) available=1;
    }
    atomic_store_explicit(&cached,available?2:1,memory_order_relaxed);
    return available;
}

/* Whether the n-entry row (cs,vs) of coefficient width w in {1,2,4} is
   canonical for `columns` columns over F_p (see above). */
__attribute__((target("avx512f,avx512bw"),noinline))
static int row_valid_avx512(const uint8_t *cs,const uint8_t *vs,size_t n,unsigned w,
        uint64_t columns,uint64_t p) {
    if(!n) return 1;
    if(p<2) return 0;
    uint32_t last;memcpy(&last,cs+(n-1)*4,4);
    if(last>=columns) return 0;
    /* Columns j in [1,n) against their predecessors. */
    __mmask16 bad=0;
    size_t j=1;
    for(;j+16<=n;j+=16) {
        __m512i cur=_mm512_loadu_si512((const void *)(cs+j*4));
        __m512i prev=_mm512_loadu_si512((const void *)(cs+(j-1)*4));
        bad|=_mm512_cmple_epu32_mask(cur,prev);
    }
    if(j<n) {
        __mmask16 k=(__mmask16)((1u<<(n-j))-1);
        __m512i cur=_mm512_maskz_loadu_epi32(k,(const void *)(cs+j*4));
        __m512i prev=_mm512_maskz_loadu_epi32(k,(const void *)(cs+(j-1)*4));
        bad|=_mm512_mask_cmple_epu32_mask(k,cur,prev);
    }
    if(bad) return 0;
    size_t i=0;
    if(w==1) {
        const __m512i one=_mm512_set1_epi8(1),cap=_mm512_set1_epi8((char)(p-1<0xff?p-1:0xff));
        __mmask64 b=0;
        for(;i+64<=n;i+=64)
            b|=_mm512_cmpge_epu8_mask(_mm512_sub_epi8(_mm512_loadu_si512((const void *)(vs+i)),one),cap);
        if(i<n) {
            __mmask64 k=(UINT64_C(1)<<(n-i))-1;
            b|=_mm512_mask_cmpge_epu8_mask(k,_mm512_sub_epi8(
                _mm512_maskz_loadu_epi8(k,(const void *)(vs+i)),one),cap);
        }
        return !b;
    }
    if(w==2) {
        const __m512i one=_mm512_set1_epi16(1),cap=_mm512_set1_epi16((short)(p-1<0xffff?p-1:0xffff));
        __mmask32 b=0;
        for(;i+32<=n;i+=32)
            b|=_mm512_cmpge_epu16_mask(_mm512_sub_epi16(_mm512_loadu_si512((const void *)(vs+i*2)),one),cap);
        if(i<n) {
            __mmask32 k=(__mmask32)((UINT64_C(1)<<(n-i))-1);
            b|=_mm512_mask_cmpge_epu16_mask(k,_mm512_sub_epi16(
                _mm512_maskz_loadu_epi16(k,(const void *)(vs+i*2)),one),cap);
        }
        return !b;
    }
    const __m512i one=_mm512_set1_epi32(1),cap=_mm512_set1_epi32((int)(p-1<0xffffffffu?p-1:0xffffffffu));
    __mmask16 b=0;
    for(;i+16<=n;i+=16)
        b|=_mm512_cmpge_epu32_mask(_mm512_sub_epi32(_mm512_loadu_si512((const void *)(vs+i*4)),one),cap);
    if(i<n) {
        __mmask16 k=(__mmask16)((1u<<(n-i))-1);
        b|=_mm512_mask_cmpge_epu32_mask(k,_mm512_sub_epi32(
            _mm512_maskz_loadu_epi32(k,(const void *)(vs+i*4)),one),cap);
    }
    return !b;
}

/* Column remap of n little-endian u32 identifiers `ss` through the `np`
   little-endian u32 positions `ps`, sixteen per gather: target[j] =
   ps[ss[j]]-1. Returns 0, with target partly written, when some identifier
   is at least np or maps to the absent position 0. The gathers read only
   in-range identifiers. Requires np <= 2^31, so gather indices are
   nonnegative as signed 32-bit offsets. The prefix form returns how many
   leading identifiers it wrote: n on success, otherwise the start of the
   sixteen-identifier block that failed, whose targets are not written. */
__attribute__((target("avx512f"),noinline,unused))
static size_t column_remap_avx512_prefix(const uint8_t *ps,size_t np,const uint8_t *ss,size_t n,
        uint8_t *target) {
    const __m512i limit=_mm512_set1_epi32((int)(uint32_t)np),one=_mm512_set1_epi32(1);
    const __m512i zero=_mm512_setzero_si512();
    size_t j=0;
    for(;j+16<=n;j+=16) {
        __m512i ids=_mm512_loadu_si512((const void *)(ss+j*4));
        if(_mm512_cmplt_epu32_mask(ids,limit)!=0xffff) return j;
        __m512i v=_mm512_i32gather_epi32(ids,(const void *)ps,4);
        if(_mm512_cmpeq_epi32_mask(v,zero)) return j;
        _mm512_storeu_si512((void *)(target+j*4),_mm512_sub_epi32(v,one));
    }
    if(j<n) {
        __mmask16 k=(__mmask16)((1u<<(n-j))-1);
        __m512i ids=_mm512_maskz_loadu_epi32(k,(const void *)(ss+j*4));
        if(_mm512_mask_cmplt_epu32_mask(k,ids,limit)!=k) return j;
        __m512i v=_mm512_mask_i32gather_epi32(zero,k,ids,(const void *)ps,4);
        if(_mm512_mask_cmpeq_epi32_mask(k,v,zero)) return j;
        _mm512_mask_storeu_epi32((void *)(target+j*4),k,_mm512_sub_epi32(v,one));
    }
    return n;
}
/* Whether every identifier remaps; on failure target is partly written. */
__attribute__((target("avx512f"),unused))
static int column_remap_avx512(const uint8_t *ps,size_t np,const uint8_t *ss,size_t n,
        uint8_t *target) {
    return column_remap_avx512_prefix(ps,np,ss,n,target)==n;
}
#endif

#endif
