/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
#ifndef HEX_GROEBNER_GROUP_H
#define HEX_GROEBNER_GROUP_H

/* Blocked reduction of delayed prime-field targets by the known pivots.

   This is the known-pivot phase of msolve's exact F4 elimination
   (`reduce_dense_rows_by_known_pivots` in neogb/la_ff_common.c). The targets
   are split into jobs of `lanes` consecutive input rows: 32 for p < 2^16,
   16 otherwise. A job's nonempty targets share one interleaved accumulator
   `acc[column*lanes+lane]` of canonical residues in [0,p), UInt16 for
   p < 2^16 and UInt32 otherwise, so a column's lanes fill 64 bytes in both
   cases. Visiting the known leading columns in increasing order, every
   column whose lanes are not all zero applies its pivot to all lanes at
   once, each lane with its own multiplier; a lane with multiplier zero is
   unchanged. One 512-bit (or two 256-bit) vector operations perform 32 or 16
   exact updates per pivot entry, with no gather or scatter. The
   calling thread then finishes the targets in input order: it moves each
   lane's remainder into the ordinary UInt64 accumulator and continues with
   the ordinary delayed scan, which can only apply pivots installed by earlier
   targets, followed by the ordinary gather and installation.

   Arithmetic. For p < 2^31 and residues 0 <= a,c < p, Shoup's multiplier
   m = floor(a*2^32/p) gives q = floor(m*c/2^32) with a*c-q*p in [0,2p), so the
   wrapping UInt32 difference a*c-q*p is exact. An unsigned minimum with its
   difference by p reduces it to [0,p). For t in [0,p) the wrapping difference
   d = t-prod is either t-prod in [0,p) or at least 2^32-p+1 > p, in which case
   d+p (mod 2^32) is the residue; the unsigned minimum of d and d+p selects it.
   For p < 2^16 the lanes use Montgomery's method with R = 2^16 instead
   (msolve's LA_ACC_MONT). With pi = p^-1 mod R and the multiplier kept as
   m = a*R mod p, the product T = m*c of canonical m and c is below p^2, and
   u = (T*pi) mod R makes T - u*p divisible by R. Its quotient is
   hi(T) - hi(u*p), where hi(x) = floor(x/R); both halves are below p, so the
   difference lies in (-p,p) and adding p when hi(T) < hi(u*p) gives a*c mod p
   in [0,p). The UInt16 difference t-prod of canonical t and prod wraps
   exactly when t < prod, and then t-prod+p is in (0,p); adding p modulo 2^16
   yields it. m itself is the Montgomery product of a and R^2 mod p.
   Every stored cell therefore stays canonical, and a lane's value at a known
   column is its exact residue when that column is reached.

   Exactness. Known pivots have distinct leading columns and are monic; target
   pivots are zero at every known leading column (each is reduced by every
   pivot present when it is installed). Applying a target pivot therefore never
   changes a known column's coefficient, and applying a known pivot never
   changes an earlier target pivot's head. By induction over the reference's
   column-ordered scan, it applies exactly the known pivots applied here, with
   the same multipliers, and then the target pivots applied by the calling
   thread's ordinary scan of the remainder. Per lane, the applied pivot count,
   the summed pivot sizes, the extended final column (initialized from the
   input's final column even if that entry cancels) and the sugar maximum are
   recorded exactly. The calling thread charges the scan prefix and update
   totals of each target before its gather and installation, as in
   matrix_parallel.h, so every counter, installation and decline equals the
   sequential frame's.

   Budget and fallback. Each job runs under a lease from one budget, the work
   allowance remaining when the frame starts grouping. Loading a target
   reserves its entries, each visited known head one unit, every pivot
   application its size for each active lane before touching the accumulator,
   and each remainder its scan span; unused work is returned, so speculative
   work never exceeds that allowance. Each job additionally performs one
   binary search over the known heads and one byte clear of at most `columns`
   bytes. An exhausted lease marks the job failed. On that, or on any other
   failure while grouping, the calling thread stops the helpers, releases the
   grouped payload, restores the counters from before the current target and
   redoes it, and every later target, on the sequential path. Declines and
   their counters therefore match the sequential frame's exactly.

   Threads. With `threads` above one, helper pthreads reduce later jobs while
   the calling thread finishes earlier targets; it also reduces unclaimed jobs
   while it waits. Helpers stay at most `ring` jobs ahead, read only borrowed
   immutable target rows and private copies of the known pivot descriptors,
   write only their own job buffers (allocated by the calling thread), and
   never allocate or reference-count Lean objects. Publication uses
   release/acquire atomics. The thread count never changes the result.

   Payload. The known-column map, copied known descriptors and `ring` job
   buffers (a 64-byte accumulator column per matrix column, 32 UInt16 or 16
   UInt32 lanes, and a column byte map) are reserved against the
   packed-byte allowance in addition to the frame scratch while grouping, like
   the helper payload of matrix_parallel.h. A frame where it does not fit with
   helpers tries one job buffer, and otherwise runs sequentially. */

#include <stdatomic.h>
#include <stdint.h>
#include <stdlib.h>

#ifndef HEX_GROEBNER_GROUP_USED
#define HEX_GROEBNER_GROUP_USED(active) ((void)(active))
#endif
/* Test hook: zero disables grouping for a reference sequential frame. */
#ifndef HEX_GROEBNER_GROUP_ENABLED
#define HEX_GROEBNER_GROUP_ENABLED 1
#endif
/* Grouping starts only with at least this many nonempty targets. */
#ifndef HEX_GROEBNER_GROUP_MIN_TARGETS
#define HEX_GROEBNER_GROUP_MIN_TARGETS 32
#endif
#ifndef HEX_GROEBNER_PARALLEL_SPENT
#define HEX_GROEBNER_PARALLEL_SPENT(work) ((void)(work))
#endif
#ifndef HEX_GROEBNER_PARALLEL_STARTED
#define HEX_GROEBNER_PARALLEL_STARTED(budget) ((void)(budget))
#endif
#ifndef HEX_GROEBNER_PARALLEL_RESTART
#define HEX_GROEBNER_PARALLEL_RESTART() ((void)0)
#endif
#ifndef HEX_GROEBNER_PARALLEL_STOPPED
#define HEX_GROEBNER_PARALLEL_STOPPED() ((void)0)
#endif
/* Maximal lanes of a job; frames over p < 2^16 use all 32, others 16. */
#define GROUP_LANES 32
/* Bytes of one accumulator column: 32 UInt16 or 16 UInt32 lanes. */
#define GROUP_COLUMN_BYTES 64

typedef struct {
    uint64_t first,last,sugar,reductions,updates;
} group_lane;

typedef struct {
    /* UInt16 lanes when the frame is narrow, otherwise UInt32. */
    void *acc;
    void *raw;
    uint8_t *touched;
    uint64_t count,taken,low,high;
    int failed;
    group_lane lanes[GROUP_LANES];
    _Atomic uint64_t ready;
} group_job;

typedef struct group_frame group_frame;
typedef struct {
    group_frame *frame;
#ifdef HEX_GROEBNER_PARALLEL
    pthread_t thread;
#endif
    int started;
} group_worker;

struct group_frame {
    b_lean_obj_arg targets,sugars;
    uint64_t nr,nt,ns,jobs,ring,bytes,columns,p,pinv,nheads,current;
    unsigned width,count,lanes;
    /* narrow: UInt16 Montgomery lanes, with pi = p^-1 mod 2^16 and r2 = 2^32 mod p. */
    int narrow;
    uint32_t pi,r2;
    int started,hooked;
    uint8_t *known;
    uint32_t *heads;
    delayed_pivot *pivots;
    group_job *slots;
    group_worker *workers;
    _Atomic uint64_t next,done,budget;
    _Atomic int stop;
};

/* Shoup multipliers floor(a*2^32/p) for canonical a. */
static inline uint32_t group_shoup(uint64_t a,uint64_t p,uint64_t pinv) {
    uint64_t x=a<<32;
#if defined(__SIZEOF_INT128__) && !defined(HEX_GROEBNER_NO_UINT128)
    uint64_t q=(uint64_t)(((unsigned __int128)x*pinv)>>64);
    while(x-q*p>=p) ++q;
    return (uint32_t)q;
#else
    (void)pinv;return (uint32_t)(x/p);
#endif
}
/* Packed indices and coefficients are little endian. */
static inline uint32_t group_coefficient(const uint8_t *v,uint64_t j,unsigned width) {
    if(width==4) return sparse_column(v+(size_t)j*4);
    if(width==2) return (uint32_t)v[2*j]|(uint32_t)v[2*j+1]<<8;
    return v[j];
}
static inline uint32_t group_column(const uint8_t *ids,uint64_t j) {
    return sparse_column(ids+(size_t)j*4);
}

/* One pivot application. The descriptor fields are copied into restrict
   locals: the accumulator, the touched map and the borrowed pivot payload are
   disjoint, so stores through one never reload the others. */
typedef struct {
    const uint8_t *restrict ids,*restrict cfs;
    uint64_t size;
} group_pivot;

static inline uint32_t group_cf(const uint8_t *restrict v,uint64_t j,unsigned width) {
    if(width==4) return sparse_column(v+(size_t)j*4);
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
    if(width==2) {uint16_t h;memcpy(&h,v+(size_t)j*2,2);return h;}
#else
    if(width==2) return (uint32_t)v[2*j]|(uint32_t)v[2*j+1]<<8;
#endif
    return v[j];
}

/* Subtract a[r]*pivot from every UInt32 lane r for entries 1..size-1; the
   caller clears the head column. Lanes with a zero multiplier are unchanged,
   so the scalar route visits only the active ones. */
static void group_update_scalar(uint32_t *restrict acc,uint8_t *restrict touched,group_pivot pv,
        const uint32_t *a,const uint32_t *m,uint32_t p,unsigned width) {
    unsigned lanes[16],active=0;
    for(unsigned r=0;r<16;++r) if(a[r]) lanes[active++]=r;
    for(uint64_t j=1;j<pv.size;++j) {
        uint32_t col=group_column(pv.ids,j),cf=group_cf(pv.cfs,j,width);
        uint32_t *t=acc+(size_t)col*16;
        touched[col]=1;
        for(unsigned k=0;k<active;++k) {
            unsigned r=lanes[k];
            uint32_t q=(uint32_t)(((uint64_t)m[r]*cf)>>32);
            uint32_t prod=a[r]*cf-q*p;
            if(prod>=p) prod-=p;
            t[r]=t[r]>=prod?t[r]-prod:t[r]+p-prod;
        }
    }
}

#if HEX_GROEBNER_AVX2
__attribute__((target("avx2")))
static void group_update_avx2(uint32_t *restrict acc,uint8_t *restrict touched,group_pivot pv,
        const uint32_t *a,const uint32_t *m,uint32_t p,unsigned width) {
    const __m256i pv8=_mm256_set1_epi32((int)p);
    __m256i av[2],me[2],mo[2];
    for(unsigned h=0;h<2;++h) {
        av[h]=_mm256_loadu_si256((const __m256i_u *)(a+8*h));
        me[h]=_mm256_loadu_si256((const __m256i_u *)(m+8*h));
        mo[h]=_mm256_srli_epi64(me[h],32);
    }
    for(uint64_t j=1;j<pv.size;++j) {
        uint32_t col=group_column(pv.ids,j),cf=group_cf(pv.cfs,j,width);
        uint32_t *t=acc+(size_t)col*16;
        touched[col]=1;
        __m256i cv=_mm256_set1_epi32((int)cf);
        for(unsigned h=0;h<2;++h) {
            /* q: high halves of the even-lane and odd-lane 64-bit products. */
            __m256i q=_mm256_blend_epi32(_mm256_srli_epi64(_mm256_mul_epu32(me[h],cv),32),
                _mm256_mul_epu32(mo[h],cv),0xAA);
            __m256i prod=_mm256_sub_epi32(_mm256_mullo_epi32(av[h],cv),_mm256_mullo_epi32(q,pv8));
            prod=_mm256_min_epu32(prod,_mm256_sub_epi32(prod,pv8));
            __m256i x=_mm256_sub_epi32(_mm256_load_si256((const __m256i *)(t+8*h)),prod);
            x=_mm256_min_epu32(x,_mm256_add_epi32(x,pv8));
            _mm256_store_si256((__m256i *)(t+8*h),x);
        }
    }
}
#endif

#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
__attribute__((target("avx512f")))
static void group_update_avx512(uint32_t *restrict acc,uint8_t *restrict touched,group_pivot pv,
        const uint32_t *a,const uint32_t *m,uint32_t p,unsigned width) {
    const __m512i pv16=_mm512_set1_epi32((int)p);
    const __m512i high=_mm512_setr_epi32(1,17,3,19,5,21,7,23,9,25,11,27,13,29,15,31);
    __m512i av=_mm512_loadu_si512((const void *)a),me=_mm512_loadu_si512((const void *)m);
    __m512i mo=_mm512_srli_epi64(me,32);
    for(uint64_t j=1;j<pv.size;++j) {
        uint32_t col=group_column(pv.ids,j),cf=group_cf(pv.cfs,j,width);
        uint32_t *t=acc+(size_t)col*16;
        touched[col]=1;
        __m512i cv=_mm512_set1_epi32((int)cf);
        __m512i q=_mm512_permutex2var_epi32(_mm512_mul_epu32(me,cv),high,_mm512_mul_epu32(mo,cv));
        __m512i prod=_mm512_sub_epi32(_mm512_mullo_epi32(av,cv),_mm512_mullo_epi32(q,pv16));
        prod=_mm512_min_epu32(prod,_mm512_sub_epi32(prod,pv16));
        __m512i x=_mm512_sub_epi32(_mm512_load_si512((const void *)t),prod);
        x=_mm512_min_epu32(x,_mm512_add_epi32(x,pv16));
        _mm512_store_si512((void *)t,x);
    }
}

/* AVX-512F with BW, and the OS saving the ZMM state. */
static int group_avx512bw_available(void) {
    static atomic_uint cached=0;
    unsigned known=atomic_load_explicit(&cached,memory_order_relaxed);
    if(known) return known==2;
    unsigned a,b,c,d,lo,hi;int available=0;
    if(hex_avx2_available()) {
        __asm__ volatile("xgetbv" : "=a"(lo),"=d"(hi) : "c"(0));
        (void)hi;
        if((lo&0xe6)==0xe6 && __get_cpuid_count(7,0,&a,&b,&c,&d) &&
           (b&(1u<<16)) && (b&(1u<<30))) available=1;
    }
    atomic_store_explicit(&cached,available?2:1,memory_order_relaxed);
    return available;
}
#endif

/* Montgomery product a*c/2^16 mod p of canonical a, c, for odd p < 2^16. */
static inline uint32_t group_mont(uint32_t a,uint32_t c,uint32_t p,uint32_t pi) {
    uint32_t x=a*c,u=(uint16_t)((x&0xffffu)*pi);
    uint32_t h=x>>16,b=(u*p)>>16;
    return h>=b?h-b:h+p-b;
}

/* Subtract a[r]*pivot from every UInt16 lane r for entries 1..size-1, where
   m[r] = a[r]*2^16 mod p and a lane with a[r] = 0 has m[r] = 0. */
static void group_update16_scalar(uint16_t *restrict acc,uint8_t *restrict touched,group_pivot pv,
        const uint16_t *a,const uint16_t *m,uint32_t p,uint32_t pi,unsigned width) {
    unsigned lanes[32],active=0;
    for(unsigned r=0;r<32;++r) if(a[r]) lanes[active++]=r;
    for(uint64_t j=1;j<pv.size;++j) {
        uint32_t col=group_column(pv.ids,j),cf=group_cf(pv.cfs,j,width);
        uint16_t *t=acc+(size_t)col*32;
        touched[col]=1;
        for(unsigned k=0;k<active;++k) {
            unsigned r=lanes[k];
            uint32_t prod=group_mont(m[r],cf,p,pi);
            t[r]=(uint16_t)(t[r]>=prod?t[r]-prod:t[r]+p-prod);
        }
    }
}

#if HEX_GROEBNER_AVX2
__attribute__((target("avx2")))
static void group_update16_avx2(uint16_t *restrict acc,uint8_t *restrict touched,group_pivot pv,
        const uint16_t *a,const uint16_t *m,uint32_t p,uint32_t pi,unsigned width) {
    (void)a;
    const __m256i pv16=_mm256_set1_epi16((short)p),piv=_mm256_set1_epi16((short)pi);
    __m256i mv[2];
    for(unsigned h=0;h<2;++h) mv[h]=_mm256_loadu_si256((const __m256i_u *)(m+16*h));
    for(uint64_t j=1;j<pv.size;++j) {
        uint32_t col=group_column(pv.ids,j),cf=group_cf(pv.cfs,j,width);
        uint16_t *t=acc+(size_t)col*32;
        touched[col]=1;
        __m256i cv=_mm256_set1_epi16((short)cf);
        for(unsigned h=0;h<2;++h) {
            __m256i hv=_mm256_mulhi_epu16(mv[h],cv);
            __m256i bv=_mm256_mulhi_epu16(_mm256_mullo_epi16(_mm256_mullo_epi16(mv[h],cv),piv),pv16);
            /* hv < bv iff min(hv,bv) != bv */
            __m256i prod=_mm256_sub_epi16(hv,bv);
            prod=_mm256_add_epi16(prod,_mm256_andnot_si256(
                _mm256_cmpeq_epi16(_mm256_min_epu16(hv,bv),bv),pv16));
            __m256i x=_mm256_load_si256((const __m256i *)(t+16*h));
            __m256i y=_mm256_sub_epi16(x,prod);
            y=_mm256_add_epi16(y,_mm256_andnot_si256(
                _mm256_cmpeq_epi16(_mm256_min_epu16(x,prod),prod),pv16));
            _mm256_store_si256((__m256i *)(t+16*h),y);
        }
    }
}
#endif

#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
__attribute__((target("avx512f,avx512bw")))
static void group_update16_avx512(uint16_t *restrict acc,uint8_t *restrict touched,group_pivot pv,
        const uint16_t *a,const uint16_t *m,uint32_t p,uint32_t pi,unsigned width) {
    (void)a;
    const __m512i pv32=_mm512_set1_epi16((short)p),piv=_mm512_set1_epi16((short)pi);
    const __m512i mv=_mm512_loadu_si512((const void *)m);
    for(uint64_t j=1;j<pv.size;++j) {
        uint32_t col=group_column(pv.ids,j),cf=group_cf(pv.cfs,j,width);
        uint16_t *t=acc+(size_t)col*32;
        touched[col]=1;
        __m512i cv=_mm512_set1_epi16((short)cf);
        __m512i hv=_mm512_mulhi_epu16(mv,cv);
        __m512i bv=_mm512_mulhi_epu16(_mm512_mullo_epi16(_mm512_mullo_epi16(mv,cv),piv),pv32);
        __m512i prod=_mm512_sub_epi16(hv,bv);
        prod=_mm512_mask_add_epi16(prod,_mm512_cmplt_epu16_mask(hv,bv),prod,pv32);
        __m512i x=_mm512_load_si512((const void *)t);
        __m512i y=_mm512_sub_epi16(x,prod);
        y=_mm512_mask_add_epi16(y,_mm512_cmplt_epu16_mask(x,prod),y,pv32);
        _mm512_store_si512((void *)t,y);
    }
}
#endif

/* Take a share of the remaining budget; zero when it is exhausted. */
static uint64_t group_lease(group_frame *f) {
    uint64_t b=atomic_load_explicit(&f->budget,memory_order_relaxed),l;
    do {
        if(!b) return 0;
        l=b/f->count;
        if(!l) l=b;
    } while(!atomic_compare_exchange_weak_explicit(&f->budget,&b,b-l,
        memory_order_relaxed,memory_order_relaxed));
    return l;
}

/* Lane r of column col in a narrow (UInt16) or wide (UInt32) accumulator. */
static inline uint32_t group_get(const group_frame *f,const group_job *g,uint64_t col,unsigned r) {
    return f->narrow?((const uint16_t *)g->acc)[(size_t)col*32+r]:((const uint32_t *)g->acc)[(size_t)col*16+r];
}
static inline void group_set(const group_frame *f,group_job *g,uint64_t col,unsigned r,uint32_t x) {
    if(f->narrow) ((uint16_t *)g->acc)[(size_t)col*32+r]=(uint16_t)x;
    else ((uint32_t *)g->acc)[(size_t)col*16+r]=x;
}

/* Apply the known pivot pv to the lanes with nonzero a[r], the residues of
   the job's column head, which the caller has cleared. */
static void group_apply(const group_frame *f,group_job *g,const delayed_pivot *pv,const uint32_t *a) {
    uint32_t p=(uint32_t)f->p;unsigned width=f->width;
    group_pivot piv={pv->columns,pv->coefficients,pv->size};
    if(f->narrow) {
        uint16_t a16[32] __attribute__((aligned(64))),m16[32] __attribute__((aligned(64)));
        for(unsigned r=0;r<32;++r) {
            a16[r]=(uint16_t)a[r];
            m16[r]=(uint16_t)(a[r]?group_mont(a[r],f->r2,p,f->pi):0);
        }
        uint16_t *acc=g->acc;
#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
        if(group_avx512bw_available()) {group_update16_avx512(acc,g->touched,piv,a16,m16,p,f->pi,width);return;}
#endif
#if HEX_GROEBNER_AVX2
        if(hex_avx2_available()) {group_update16_avx2(acc,g->touched,piv,a16,m16,p,f->pi,width);return;}
#endif
        group_update16_scalar(acc,g->touched,piv,a16,m16,p,f->pi,width);
        return;
    }
    uint32_t m[16] __attribute__((aligned(64)));
    for(unsigned r=0;r<16;++r) m[r]=a[r]?group_shoup(a[r],p,f->pinv):0;
    uint32_t *acc=g->acc;
#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
    if(delayed_avx512_available()) {group_update_avx512(acc,g->touched,piv,a,m,p,width);return;}
#endif
#if HEX_GROEBNER_AVX2
    if(hex_avx2_available()) {group_update_avx2(acc,g->touched,piv,a,m,p,width);return;}
#endif
    group_update_scalar(acc,g->touched,piv,a,m,p,width);
}

/* Reduce job j (targets lanes*j..lanes*j+lanes-1) by the known pivots and publish it. */
static void group_reduce(group_frame *f,uint64_t j) {
    group_job *g=&f->slots[j%f->ring];
    unsigned width=f->width,lanes=f->lanes;
    uint64_t low=UINT64_MAX,high=0,used=0,lease=group_lease(f);
    g->count=0;g->taken=0;g->failed=!lease;
    for(uint64_t t=lanes*j;!g->failed && t<f->nt && t<lanes*j+lanes;++t) {
        lean_object *row=lean_array_cptr(f->targets)[t];
        lean_object *cs=lean_ctor_get(row,0);
        uint64_t n=lean_sarray_size(cs)/4;
        if(!n) continue;
        if(n>lease-used) {g->failed=1;break;}
        used+=n;
        const uint8_t *ids=lean_sarray_cptr(cs),*vs=lean_sarray_cptr(lean_ctor_get(row,1));
        group_lane *l=&g->lanes[g->count];
        l->reductions=0;l->updates=0;
        l->first=group_column(ids,0);l->last=group_column(ids,n-1);
        l->sugar=f->ns?lean_unbox(lean_array_cptr(f->sugars)[f->nr+t]):0;
        if(l->first<low) low=l->first;
        if(l->last>high) high=l->last;
        for(uint64_t k=0;k<n;++k) {
            uint32_t col=group_column(ids,k);
            group_set(f,g,col,(unsigned)g->count,group_coefficient(vs,k,width));
            g->touched[col]=1;
        }
        ++g->count;
    }
    g->low=low;g->high=high;
    if(!g->count || g->failed) goto publish;
    /* First known head at or after the lowest first column. */
    uint64_t lo=0,hi=f->nheads;
    while(lo<hi) {uint64_t mid=(lo+hi)/2;if(f->heads[mid]<low) lo=mid+1;else hi=mid;}
    for(uint64_t h=lo;h<f->nheads && f->heads[h]<=g->high;++h) {
        /* One unit per visited known head. */
        if(used==lease) {g->failed=1;goto publish;}
        ++used;
        uint32_t k=f->heads[h];
        if(!g->touched[k]) continue;
        uint32_t a[GROUP_LANES] __attribute__((aligned(64)));
        unsigned active=0;
        for(unsigned r=0;r<lanes;++r) {a[r]=group_get(f,g,k,r);active+=a[r]!=0;}
        if(!active) continue;
        const delayed_pivot *pv=&f->pivots[h];
        if(pv->size>(lease-used)/active) {g->failed=1;goto publish;}
        used+=active*pv->size;
        for(unsigned r=0;r<lanes;++r) {
            if(a[r]) {
                group_lane *l=&g->lanes[r];
                ++l->reductions;l->updates+=pv->size;
                if(pv->end>l->last) l->last=pv->end;
                if(pv->sugar>l->sugar) l->sugar=pv->sugar;
            }
            group_set(f,g,k,r,0);
        }
        if(pv->end>g->high) g->high=pv->end;
        HEX_GROEBNER_GROUP_USED(active);
        group_apply(f,g,pv,a);
    }
    for(unsigned r=0;r<g->count;++r) {
        uint64_t scan=g->lanes[r].last+1-g->lanes[r].first;
        if(scan>lease-used) {g->failed=1;goto publish;}
        used+=scan;
    }
publish:
    HEX_GROEBNER_PARALLEL_SPENT(used);
    if(!g->failed) atomic_fetch_add_explicit(&f->budget,lease-used,memory_order_relaxed);
    atomic_store_explicit(&g->ready,j+1,memory_order_release);
}

#ifdef HEX_GROEBNER_PARALLEL
static void *group_main(void *arg) {
    group_worker *me=arg;
    group_frame *f=me->frame;
    while(!atomic_load_explicit(&f->stop,memory_order_acquire)) {
        uint64_t j=atomic_fetch_add_explicit(&f->next,1,memory_order_relaxed);
        if(j>=f->jobs) break;
        unsigned spins=0;
        while(atomic_load_explicit(&f->done,memory_order_acquire)+f->ring<=j) {
            if(atomic_load_explicit(&f->stop,memory_order_acquire)) return NULL;
            parallel_pause(&spins);
        }
        group_reduce(f,j);
    }
    return NULL;
}
#endif

/* Join helpers and release every private buffer. Safe on partial setup. */
static void group_stop(group_frame *f,matrix_context *c) {
    atomic_store_explicit(&f->stop,1,memory_order_release);
    if(f->workers) {
#ifdef HEX_GROEBNER_PARALLEL
        for(unsigned k=0;k<f->count;++k) if(f->workers[k].started) pthread_join(f->workers[k].thread,NULL);
#endif
        free(f->workers);f->workers=NULL;
    }
    if(f->slots) {
        for(uint64_t k=0;k<f->ring;++k) {free(f->slots[k].raw);free(f->slots[k].touched);}
        free(f->slots);f->slots=NULL;
    }
    free(f->known);free(f->heads);free(f->pivots);
    f->known=NULL;f->heads=NULL;f->pivots=NULL;
    if(f->hooked) {HEX_GROEBNER_PARALLEL_STOPPED();f->hooked=0;}
    f->started=0;
    c->scratch-=f->bytes;f->bytes=0;
}

/* Start once every known reducer is installed. Returns 0, with no state
   change, when the frame should not group. */
static int group_start(group_frame *f,matrix_context *c,b_lean_obj_arg targets,
        b_lean_obj_arg sugars,uint64_t nr,uint64_t nt,uint64_t ns,unsigned threads) {
    memset(f,0,sizeof(*f));
    if(!HEX_GROEBNER_GROUP_ENABLED || !c->delayed || c->sparse_binary || c->binary ||
       !c->rank || !c->columns || c->p>=UINT64_C(2147483648)) return 0;
    uint64_t cap=c->limits[5]<c->quantum?c->limits[5]:c->quantum;
    if(c->stats[0]>=cap) return 0;
    uint64_t nonempty=0,cols=c->columns,nheads=0;
    for(uint64_t t=0;t<nt;++t) nonempty+=lean_sarray_size(lean_ctor_get(lean_array_cptr(targets)[t],0))!=0;
    if(nonempty<HEX_GROEBNER_GROUP_MIN_TARGETS) return 0;
    const uint8_t *slots=lean_sarray_cptr(c->slots);
    for(uint64_t col=0;col<cols;++col) nheads+=matrix_read(slots+(size_t)col*4,4)!=0;
    unsigned lanes=c->p<65536?32:16;
    uint64_t jobs=(nt+lanes-1)/lanes;
#ifdef HEX_GROEBNER_PARALLEL
    if(threads<1) threads=1;
    if(threads>jobs) threads=(unsigned)jobs;
#else
    threads=1;
#endif
    uint64_t bytes;
    for(;;) {
        uint64_t ring=threads>1?2*(uint64_t)threads:1;
        if(ring>jobs) ring=jobs;
        bytes=(cols+8)+(4+sizeof(delayed_pivot))*nheads+
            ring*(GROUP_COLUMN_BYTES*cols+63+cols+8+sizeof(group_job))+threads*sizeof(group_worker);
        if(c->scratch<=c->limits[4] && bytes<=c->limits[4]-c->scratch &&
           c->stats[3]<=c->limits[4]-c->scratch-bytes) {f->ring=ring;break;}
        if(threads==1) return 0;
        threads=1;
    }
    f->targets=targets;f->sugars=sugars;f->nr=nr;f->nt=nt;f->ns=ns;f->jobs=jobs;
    f->columns=cols;f->p=c->p;f->pinv=UINT64_MAX/c->p;f->width=c->width;f->count=threads;
    f->current=UINT64_MAX;f->lanes=lanes;f->narrow=lanes==32;
    if(f->narrow) {
        /* p is odd: Newton's iteration doubles the correct low bits of p^-1. */
        uint32_t inv=(uint32_t)c->p;
        for(unsigned k=0;k<4;++k) inv=(uint32_t)(uint16_t)(inv*(UINT32_C(0x10002)-(uint32_t)(uint16_t)(c->p*inv)));
        f->pi=inv;f->r2=(uint32_t)((UINT64_C(1)<<32)%c->p);
    }
    f->known=calloc(cols+8,1);f->heads=malloc((size_t)(nheads?nheads:1)*4);
    f->pivots=malloc((size_t)(nheads?nheads:1)*sizeof(delayed_pivot));
    f->slots=calloc(f->ring,sizeof(group_job));
    f->workers=calloc(threads,sizeof(group_worker));
    if(!f->known || !f->heads || !f->pivots || !f->slots || !f->workers) goto fail;
    for(uint64_t k=0;k<f->ring;++k) {
        atomic_init(&f->slots[k].ready,0);
        /* 64-byte aligned rows from an ordinary allocation. */
        f->slots[k].raw=calloc((size_t)cols*GROUP_COLUMN_BYTES+63,1);
        if(!f->slots[k].raw) goto fail;
        f->slots[k].acc=(void *)(((uintptr_t)f->slots[k].raw+63)&~(uintptr_t)63);
        f->slots[k].touched=calloc(cols+8,1);
        if(!f->slots[k].touched) goto fail;
    }
    const uint8_t *meta=lean_sarray_cptr(c->delayed_meta);
    for(uint64_t col=0;col<cols;++col) {
        uint64_t slot=matrix_read(slots+(size_t)col*4,4);
        if(!slot) continue;
        f->known[col]=1;f->heads[f->nheads]=(uint32_t)col;
        memcpy(&f->pivots[f->nheads],meta+(size_t)(slot-1)*sizeof(delayed_pivot),sizeof(delayed_pivot));
        ++f->nheads;
    }
    atomic_init(&f->next,0);atomic_init(&f->done,0);atomic_init(&f->stop,0);
    atomic_init(&f->budget,cap-c->stats[0]);
    f->bytes=bytes;c->scratch+=bytes;
    /* Test accounting starts before any job can be reduced. */
    HEX_GROEBNER_PARALLEL_STARTED(cap-c->stats[0]);f->hooked=1;
#ifdef HEX_GROEBNER_PARALLEL
    /* Worker 0 is the calling thread. */
    for(unsigned k=1;k<threads;++k) {
        f->workers[k].frame=f;
        if(pthread_create(&f->workers[k].thread,NULL,group_main,&f->workers[k])) break;
        f->workers[k].started=1;f->started=1;
    }
#endif
    return 1;
fail:
    group_stop(f,c);return 0;
}

/* Wait until the current job is published, reducing unclaimed jobs meanwhile. */
static group_job *group_await(group_frame *f) {
    uint64_t j=f->current;
    group_job *g=&f->slots[j%f->ring];
#ifdef HEX_GROEBNER_PARALLEL
    unsigned spins=0;
#endif
    while(atomic_load_explicit(&g->ready,memory_order_acquire)!=j+1) {
        uint64_t k=atomic_load_explicit(&f->next,memory_order_relaxed);
        if(k<f->jobs && k<j+f->ring &&
           atomic_compare_exchange_weak_explicit(&f->next,&k,k+1,
               memory_order_relaxed,memory_order_relaxed)) group_reduce(f,k);
#ifdef HEX_GROEBNER_PARALLEL
        else parallel_pause(&spins);
#endif
    }
    return g;
}

/* Wait for target t's job. Jobs are released in order: a job with only empty
   targets is still awaited, so no helper can be writing its slot when a later
   job reuses it. */
static group_job *group_wait(group_frame *f,uint64_t t) {
    uint64_t j=t/f->lanes;
    while(f->current!=j) {
        f->current=f->current==UINT64_MAX?0:f->current+1;
        atomic_store_explicit(&f->done,f->current,memory_order_release);
        if(f->current!=j) group_await(f);
    }
    return group_await(f);
}

/* Move the job's next lane remainder (its nonzero non-known columns) into the
   zero delayed accumulator and clear those cells. Returns the leading column
   + 1, or 0 for a zero remainder. Clears the column map after the last lane. */
static uint64_t group_take(group_frame *f,group_job *g,matrix_context *c) {
    unsigned r=(unsigned)g->taken;
    const group_lane *l=&g->lanes[r];
    uint64_t lead=0;
    for(uint64_t col=l->first;col<=l->last;) {
        if(!(col&7) && col+8<=l->last+1) {
            uint64_t t,k;memcpy(&t,g->touched+col,8);memcpy(&k,f->known+col,8);
            if(!(t&~k)) {col+=8;continue;}
        }
        if(g->touched[col] && !f->known[col]) {
            uint32_t cell=group_get(f,g,col,r);
            if(cell) {
                delayed_write(c,col,cell);group_set(f,g,col,r,0);
                if(!lead) lead=col+1;
            }
        }
        ++col;
    }
    if(++g->taken==g->count) memset(g->touched+g->low,0,(size_t)(g->high+1-g->low));
    return lead;
}

#endif
