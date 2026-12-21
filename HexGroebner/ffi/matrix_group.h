/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
#ifndef HEX_GROEBNER_GROUP_H
#define HEX_GROEBNER_GROUP_H

/* Blocked reduction of delayed prime-field and F2 targets by the known
   pivots.

   This is the known-pivot phase of msolve's exact F4 elimination
   (`reduce_dense_rows_by_known_pivots` in neogb/la_ff_common.c). The targets
   are split into jobs of `lanes` consecutive input rows: 32 for p < 2^16,
   16 otherwise. A job's nonempty targets share one interleaved accumulator
   `acc[column*lanes+lane]` of residues, UInt16 for p < 2^16 and UInt32
   otherwise, so a column's lanes fill 64 bytes in both cases. Visiting the known leading columns in increasing order, every
   column whose lanes are not all zero applies its pivot to all lanes at
   once, each lane with its own multiplier; a lane with multiplier zero is
   unchanged. One 512-bit (or two 256-bit) vector operations perform 32 or 16
   exact updates per pivot entry, with no gather or scatter. The
   calling thread then finishes the targets in input order: it moves each
   lane's remainder into the ordinary UInt64 accumulator and continues with
   the ordinary delayed scan, which can only apply pivots installed by earlier
   targets, followed by the ordinary gather and installation.

   Arithmetic. For p < 2^31 and residues 0 <= a,c < p, Shoup's multiplier
   m = floor(a*2^32/p) gives q = floor(m*c/2^32) with prod = a*c-q*p in
   [0,2p), so the wrapping UInt32 difference a*c-q*p is exact. A UInt32 cell
   is any representative t < 2^32 of its residue (lazy wide cells). The
   wrapping difference d = t-prod is exact when t >= prod; otherwise it is
   t-prod+2^32, which exceeds the residue by wrap = 2^32 mod p, and with
   2^32 = s*p+wrap, s >= 2, it is at least 2^32-2p+1 > wrap, so d-wrap is a
   representative again. One comparison and one masked subtraction per
   update keep the invariant for every p < 2^31, and every read of a wide
   cell (a known head, a remainder finished by the calling thread) reduces
   it mod p first (group_head32, group_residue).
   For p < 2^16 the lanes use Montgomery's method with R = 2^16 instead
   (msolve's LA_ACC_MONT). With pi = p^-1 mod R and the multiplier kept as
   m = a*R mod p, the product T = m*c of canonical m and c is below p^2, and
   u = (T*pi) mod R makes T - u*p divisible by R. Its quotient is
   hi(T) - hi(u*p), where hi(x) = floor(x/R); both halves are below p, so the
   difference lies in (-p,p) and adding p when hi(T) < hi(u*p) gives a*c mod p
   in [0,p). The UInt16 difference t-prod of canonical t and prod wraps
   exactly when t < prod, and then t-prod+p is in (0,p); adding p modulo 2^16
   yields it. m itself is the Montgomery product of a and R^2 mod p.
   Every stored cell therefore stays canonical. With AVX-512BW and p < 2^15
   the frame is lazy instead: the multiplier is Shoup's m = floor(a*2^16/p),
   the product a*c-q*p with q = floor(m*c/2^16) lies in [0,2p), and cells
   are kept in [0,2p), adding 2p when the subtraction wraps. Every read of
   a cell (a known head, or a remainder finished by the calling thread)
   reduces it to [0,p) first. Otherwise narrow cells stay canonical. In
   every case a lane's residue at a known column is exact when that column
   is reached.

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

   Extension. A delayed frame that installs its target pivots adds them to the
   known pivots every `ring` jobs (group_extend). Jobs of the next chunk are
   released only after every earlier target is finished, so no helper is
   reducing while the heads change. A new pivot was reduced by every pivot
   present when it was installed, so it vanishes at every earlier known head;
   the exactness argument applies to the extended set, with the pivots that
   reach a later job split between its lanes and the remainder scan exactly as
   for the original known pivots. This keeps per-target remainder work bounded
   by one chunk's pivots instead of every earlier target's. An extension can
   move every current head, so it waits until the work charged since the
   previous extension is at least their number, keeping descriptor moves
   within the frame's charged work.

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

   F2 frames. Jobs use msolve's bit-sliced GF(2) layout
   (`neogb/la_gf2.c`): up to 64*GROUP_F2_WORDS consecutive targets, one bit
   per target in each column's cell of `words` UInt64 words. Every nonzero
   coefficient is one, so a known pivot applies to all lanes set in its head
   cell by one XOR of that cell into each tail cell; per lane the same final
   columns and sugars are recorded, and the same lease charges are reserved,
   as for a delayed job, plus the width of the job's column range for its
   column sweep and clear. The applied pivot counts and summed sizes are kept
   only as job totals, which the job's first target charges for all its
   lanes; a later failed target recovers the per-lane values by reducing the
   job again (group_settle), so its restart starts from the sequential
   frame's counters. After the known heads the job lists its
   nonzero columns, all free (without a known head), and transposes their lane
   words so a lane's remainder is read from one contiguous word array. In a
   packed frame the calling thread moves each remainder into the frame's bit
   accumulator and finishes it with the packed scan; such a frame skips its
   known-pivot projection, whose table savings are then never credited, so it
   groups only when its physical bound holds without them (matrix_eliminate.c).
   In a sparse frame the calling thread finishes each remainder either through
   the sparse accumulator and scan, or, when its payload fits, on a bit vector over the
   free columns against earlier target pivots kept in the same form (see
   group_scan_dense below). That scan checks, before each pivot application,
   that the scan span through the pivot's head plus every update so far fits
   the remaining work allowance, so it never does more than the work it then
   charges; a pivot with fewer entries than vector words toggles its entries
   instead of XORing the word range. Past the remainder's leading column the
   scan visits only the set bits that head a target pivot: the others change
   nothing there. A sparse frame without known pivots
   (the back-substitution among a round's new pivots) has no jobs; it
   finishes every target the same way, on bit vectors over the columns of
   the targets' supports (group_start_bare).

   Payload. The known-column map, copied known descriptors and `ring` job
   buffers (a 64-byte accumulator column per matrix column, 32 UInt16 or 16
   UInt32 lanes, and a column byte map, or the F2 cells, their transposed copy,
   column list and block runs) are reserved against the packed-byte allowance in addition
   to the frame scratch while grouping, like the helper payload of
   matrix_parallel.h, together with the dense F2 remainder state when it is
   used. A frame where it does not fit first drops the dense F2 remainders,
   then tries one job buffer, and otherwise runs sequentially. */

#include <stdatomic.h>
#include <stdint.h>
#include <stdlib.h>

#ifndef HEX_GROEBNER_GROUP_USED
#define HEX_GROEBNER_GROUP_USED(active) ((void)(active))
#endif
/* Test hook: counts F2 targets finished on the dense free-column vector. */
/* Test hook: `n` target pivots added to the known pivots. */
#ifndef HEX_GROEBNER_GROUP_EXTENDED
#define HEX_GROEBNER_GROUP_EXTENDED(n,moved) ((void)(n),(void)(moved))
#endif
/* Test hook: a delayed job's head search stopped at column col (high + 1
   when no touched head remains) with `rank` known heads below it. */
#ifndef HEX_GROEBNER_GROUP_HEAD
#define HEX_GROEBNER_GROUP_HEAD(frame,col,rank) ((void)(frame),(void)(col),(void)(rank))
#endif
/* Test hook: a delayed job starts on cells that are all zero, p when lazy, or
   multiples of p when wide. */
#ifndef HEX_GROEBNER_GROUP_ZERO
#define HEX_GROEBNER_GROUP_ZERO(frame,job) ((void)(frame),(void)(job))
#endif
/* Test hook: a delayed job starts on a zero touched map of `bytes` bytes. */
#ifndef HEX_GROEBNER_GROUP_CLEAN
#define HEX_GROEBNER_GROUP_CLEAN(map,bytes) ((void)(map),(void)(bytes))
#endif
/* Test hook: zero keeps the known pivots fixed for the whole frame. */
#ifndef HEX_GROEBNER_GROUP_EXTEND
#define HEX_GROEBNER_GROUP_EXTEND 1
#endif
/* Test hook: a completed F2 job of `words` lane words in a packed or sparse frame. */
#ifndef HEX_GROEBNER_GROUP_BINARY
#define HEX_GROEBNER_GROUP_BINARY(packed,words) ((void)(packed),(void)(words))
#endif
/* Test hook: a remainder block moved into the dense vector by one shift,
   `straddle` when it also reaches the next vector word. */
#ifndef HEX_GROEBNER_GROUP_RUN_USED
#define HEX_GROEBNER_GROUP_RUN_USED(straddle) ((void)(straddle))
#endif
/* Test hook: a dense scan past its leading column searched only headed bits. */
#ifndef HEX_GROEBNER_GROUP_HEADED_USED
#define HEX_GROEBNER_GROUP_HEADED_USED() ((void)0)
#endif
#ifndef HEX_GROEBNER_GROUP_DENSE_USED
#define HEX_GROEBNER_GROUP_DENSE_USED() ((void)0)
#endif
/* Test hook: a sparse F2 frame without known pivots finishes its targets on
   dense vectors over `nfree` support columns (group_start_bare). */
#ifndef HEX_GROEBNER_GROUP_BARE
#define HEX_GROEBNER_GROUP_BARE(nfree) ((void)(nfree))
#endif
/* Test hook: a failed F2 target that is lane `lane` of its job of `count`
   lanes settles the job's charges ahead (group_settle). */
#ifndef HEX_GROEBNER_GROUP_SETTLED
#define HEX_GROEBNER_GROUP_SETTLED(lane,count) ((void)(lane),(void)(count))
#endif
/* Test hook: zero keeps F2 remainders in the ordinary sparse scan. */
#ifndef HEX_GROEBNER_GROUP_DENSE
#define HEX_GROEBNER_GROUP_DENSE 1
#endif
/* Test hook: zero disables grouping for a reference sequential frame. */
#ifndef HEX_GROEBNER_GROUP_ENABLED
#define HEX_GROEBNER_GROUP_ENABLED 1
#endif
/* Grouping starts only with at least this many nonempty targets. */
#ifndef HEX_GROEBNER_GROUP_MIN_TARGETS
#define HEX_GROEBNER_GROUP_MIN_TARGETS 32
#endif
/* Sparse F2 frames group from this many nonempty targets, as msolve's
   `rows_per_group_gf2` does: a job's lanes are bits of one cell, so even a
   few targets apply each shared known pivot once instead of once per target. */
#ifndef HEX_GROEBNER_GROUP_MIN_SPARSE_TARGETS
#define HEX_GROEBNER_GROUP_MIN_SPARSE_TARGETS (HEX_GROEBNER_GROUP_MIN_TARGETS<4?HEX_GROEBNER_GROUP_MIN_TARGETS:4)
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
/* Maximal lanes of a prime-field job; frames over p < 2^16 use all 32,
   others 16. */
#define GROUP_LANES 32
/* Bytes of one accumulator column: 32 UInt16 or 16 UInt32 lanes. */
#define GROUP_COLUMN_BYTES 64
/* F2 jobs hold at most 64*GROUP_F2_WORDS targets, one bit each. */
#ifndef GROUP_F2_WORDS
#define GROUP_F2_WORDS 8
#endif
#if GROUP_F2_WORDS!=1 && GROUP_F2_WORDS!=2 && GROUP_F2_WORDS!=4 && GROUP_F2_WORDS!=8
#error "GROUP_F2_WORDS must be 1, 2, 4 or 8"
#endif

/* After group_pack, the first column of a delayed lane that a known pivot
   reached is no longer needed: it holds lo | hi << 32 instead, bounds of
   the lane's nonzero cells with lo > hi when they are all zero (columns are
   UInt32). */
typedef struct {
    uint64_t first,last,sugar,reductions,updates;
} group_lane;

/* Delayed jobs use acc and touched, a byte per column during reduction and
   then a bit map of the live columns (group_pack). F2 jobs use bits (words per column) and,
   after reduction, the sorted nonzero non-known columns nz[0..nnz). Their
   cells are transposed by 64x64 bit blocks: lane r's bit t of packed[r*blocks+b]
   is its entry at column nz[64*b+t], so a remainder's columns are read
   word by word. When the lanes*blocks words exceed the buffer's words*columns
   (fewer than 64 spare columns), blocks is 0 and packed[w*nnz+i] instead
   holds lane word w of column nz[i]. With dense F2 remainders, run[b] is the
   free position of nz[64*b] when the block's columns are consecutive free
   columns, so a lane's block word moves into the vector by one shift, and
   UINT64_MAX otherwise. */
typedef struct {
    /* UInt16 lanes when the frame is narrow, otherwise UInt32. */
    void *acc;
    uint64_t *bits,*packed;
    uint32_t *nz;
    uint64_t *run;
    void *raw;
    uint8_t *touched;
    uint64_t count,taken,low,high,nnz,blocks;
    /* F2 jobs: the reductions and update sums of all lanes together. */
    uint64_t reductions,updates;
    int failed;
    group_lane *lanes;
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
    uint64_t nr,nt,ns,jobs,ring,bytes,columns,p,pinv,nheads,current,lanes;
    unsigned width,count,words;
    /* narrow: UInt16 lanes, with pi = p^-1 mod 2^16 and r2 = 2^32 mod p for
       Montgomery's method. lazy: the narrow lanes use Shoup's method and
       keep cells in [0,2p) (AVX-512BW and p < 2^15), with shoup =
       floor(2^48/p)+1 for the multipliers. Wide lanes estimate their Shoup
       multipliers with scale = 2^32/p rounded to a double (group_head32),
       and correct a wrapped update by wrap = 2^32 mod p. */
    int narrow,lazy;
    uint32_t pi,r2,wrap;
    uint64_t shoup;
    double scale;
    int started,hooked,binary,packed;
    uint8_t *known;
    uint32_t *heads;
    delayed_pivot *pivots;
    /* F2 remainders as dense bit vectors over the free (non-known) columns:
       free[k] is the k-th free column and index[col] its position. Target
       pivots are stored in rows (capacity rows of fwords words) with their
       descriptor; slot[k] is the row + 1 of the target pivot headed at free
       column k, 0 if none, and bit k of headed is set exactly when slot[k] is
       nonzero. vector is the current target's remainder. */
    int dense;
    uint64_t nfree,fwords,capacity,stored;
    uint32_t *free,*index,*slot;
    uint64_t *rows,*vector,*headed;
    void *rows_raw,*vector_raw;
    delayed_pivot *stored_pivots;
    group_job *slots;
    group_worker *workers;
    _Atomic uint64_t next,done,budget;
    _Atomic int stop;
    uint64_t initial;
    /* The largest known pivot sugar and the sum of the known pivot sizes. */
    uint64_t sugar,sizes;
    /* Delayed frames: jobs below `limit` may be reduced. Every `chunk` jobs
       the calling thread adds the target pivots installed so far, the frame
       pivots from index `seen` on, to the known pivots (group_extend), once
       the work charged since the previous extension, from `charged`, covers
       moving the current heads. */
    _Atomic uint64_t limit;
    uint64_t chunk,seen,space,charged;
    uint64_t *fresh_keys;
    uint32_t *fresh_heads;
    delayed_pivot *fresh_pivots;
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
/* x mod p for a wide cell x < 2^32, with pinv = floor((2^64-1)/p): the
   estimate q = floor(x*pinv/2^64) is floor(x/p) or one below it. */
static inline uint32_t group_residue(uint32_t x,uint64_t p,uint64_t pinv) {
#if defined(__SIZEOF_INT128__) && !defined(HEX_GROEBNER_NO_UINT128)
    uint64_t q=(uint64_t)(((unsigned __int128)x*pinv)>>64),r=x-q*p;
    return (uint32_t)(r>=p?r-p:r);
#else
    (void)pinv;return (uint32_t)(x%p);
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
        const uint32_t *a,const uint32_t *m,uint32_t p,uint32_t wrap,unsigned width) {
    unsigned lanes[16],active=0;
    for(unsigned r=0;r<16;++r) if(a[r]) lanes[active++]=r;
    for(uint64_t j=1;j<pv.size;++j) {
        uint32_t col=group_column(pv.ids,j),cf=group_cf(pv.cfs,j,width);
        uint32_t *t=acc+(size_t)col*16;
        touched[col]=1;
        for(unsigned k=0;k<active;++k) {
            unsigned r=lanes[k];
            uint32_t q=(uint32_t)(((uint64_t)m[r]*cf)>>32);
            uint32_t prod=a[r]*cf-q*p,x=t[r]-prod;
            t[r]=t[r]>=prod?x:x-wrap;
        }
    }
}

#if HEX_GROEBNER_AVX2
__attribute__((target("avx2")))
static void group_update_avx2(uint32_t *restrict acc,uint8_t *restrict touched,group_pivot pv,
        const uint32_t *a,const uint32_t *m,uint32_t p,uint32_t wrap,unsigned width) {
    const __m256i pv8=_mm256_set1_epi32((int)p),kv=_mm256_set1_epi32((int)wrap);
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
            /* keep: all ones in the lanes where t >= prod, which do not wrap. */
            __m256i t8=_mm256_load_si256((const __m256i *)(t+8*h));
            __m256i keep=_mm256_cmpeq_epi32(_mm256_max_epu32(t8,prod),t8);
            __m256i x=_mm256_sub_epi32(_mm256_sub_epi32(t8,prod),_mm256_andnot_si256(keep,kv));
            _mm256_store_si256((__m256i *)(t+8*h),x);
        }
    }
}
#endif

#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
/* One wide update of the cell at t by the entry coefficient cf. */
__attribute__((target("avx512f"),always_inline))
static inline void group_wide_step(uint32_t *t,__m512i av,__m512i me,__m512i mo,__m512i high,
        __m512i pv16,__m512i kv,uint32_t cf) {
    __m512i cv=_mm512_set1_epi32((int)cf);
    __m512i q=_mm512_permutex2var_epi32(_mm512_mul_epu32(me,cv),high,_mm512_mul_epu32(mo,cv));
    __m512i prod=_mm512_sub_epi32(_mm512_mullo_epi32(av,cv),_mm512_mullo_epi32(q,pv16));
    __m512i x=_mm512_load_si512((const void *)t);
    /* The all-lanes masked subtraction keeps the compiler from
       reassociating x-(a*c-q*p) into (x-a*c)+q*p. */
    __m512i d=_mm512_maskz_sub_epi32((__mmask16)-1,x,prod);
    _mm512_store_si512((void *)t,_mm512_mask_sub_epi32(d,_mm512_cmplt_epu32_mask(x,prod),d,kv));
}
/* Two entries per iteration keep two independent chains in flight. */
__attribute__((target("avx512f"),always_inline))
static inline void group_wide_body(uint32_t *restrict acc,uint8_t *restrict touched,group_pivot pv,
        const uint32_t *a,const uint32_t *m,uint32_t p,uint32_t wrap,unsigned width) {
    const __m512i pv16=_mm512_set1_epi32((int)p),kv=_mm512_set1_epi32((int)wrap);
    const __m512i high=_mm512_setr_epi32(1,17,3,19,5,21,7,23,9,25,11,27,13,29,15,31);
    __m512i av=_mm512_loadu_si512((const void *)a),me=_mm512_loadu_si512((const void *)m);
    __m512i mo=_mm512_srli_epi64(me,32);
    uint64_t j=1;
    for(;j+1<pv.size;j+=2) {
        uint32_t c0=group_column(pv.ids,j),c1=group_column(pv.ids,j+1);
        touched[c0]=1;touched[c1]=1;
        group_wide_step(acc+(size_t)c0*16,av,me,mo,high,pv16,kv,group_cf(pv.cfs,j,width));
        group_wide_step(acc+(size_t)c1*16,av,me,mo,high,pv16,kv,group_cf(pv.cfs,j+1,width));
    }
    if(j<pv.size) {
        uint32_t c0=group_column(pv.ids,j);
        touched[c0]=1;
        group_wide_step(acc+(size_t)c0*16,av,me,mo,high,pv16,kv,group_cf(pv.cfs,j,width));
    }
}
/* One copy of the loop per coefficient width. */
/* Hot kernels start on a 64-byte boundary, so their inner loops keep the same
   cache-line and fetch-window offsets whatever code precedes them. */
__attribute__((target("avx512f")))
__attribute__((aligned(64)))
static void group_update_avx512(uint32_t *restrict acc,uint8_t *restrict touched,group_pivot pv,
        const uint32_t *a,const uint32_t *m,uint32_t p,uint32_t wrap,unsigned width) {
    if(width==4) group_wide_body(acc,touched,pv,a,m,p,wrap,4);
    else if(width==2) group_wide_body(acc,touched,pv,a,m,p,wrap,2);
    else group_wide_body(acc,touched,pv,a,m,p,wrap,1);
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

/* Shoup's method on lazy cells, for p < 2^15 so that 2p < 2^16. For canonical
   a and c, with m = floor(a*2^16/p) and q = floor(m*c/2^16), a*c-q*p lies in
   [0,2p), so the wrapping UInt16 difference a*c-q*p is exact. For a cell t in
   [0,2p) the wrapping difference t-prod is t-prod in [0,2p) or, when t < prod,
   wraps to t-prod+2^16, and adding 2p modulo 2^16 gives t-prod+2p in (0,2p).
   The wrap happens exactly when the difference exceeds t: without it the
   difference is t-prod <= t, and with it the difference is t+(2^16-prod) > t.
   Testing the difference rather than prod leaves GCC free to compute it as
   (t-a*c)+q*p without an extra operation.
   Two entries per iteration keep two independent chains in flight. */
__attribute__((target("avx512f,avx512bw"),always_inline))
static inline __m512i group_shoup16(__m512i x,__m512i av,__m512i mv,__m512i pv,__m512i p2,uint32_t cf) {
    __m512i cv=_mm512_set1_epi16((short)cf);
    __m512i prod=_mm512_sub_epi16(_mm512_mullo_epi16(av,cv),_mm512_mullo_epi16(_mm512_mulhi_epu16(mv,cv),pv));
    __m512i d=_mm512_sub_epi16(x,prod);
    return _mm512_mask_add_epi16(d,_mm512_cmpgt_epu16_mask(d,x),d,p2);
}
__attribute__((target("avx512f,avx512bw"),always_inline))
static inline void group_lazy_body(uint16_t *restrict acc,uint8_t *restrict touched,group_pivot pv,
        const uint16_t *a,const uint16_t *m,uint32_t p,unsigned width) {
    const __m512i pv16=_mm512_set1_epi16((short)p),p2=_mm512_set1_epi16((short)(2*p));
    const __m512i av=_mm512_load_si512((const void *)a),mv=_mm512_load_si512((const void *)m);
    uint64_t j=1;
    char *base=(char *)acc;
    for(;j+1<pv.size;j+=2) {
        uint64_t c0=group_column(pv.ids,j),c1=group_column(pv.ids,j+1);
        touched[c0]=1;touched[c1]=1;
        __m512i *t0=(__m512i *)(base+(c0<<6)),*t1=(__m512i *)(base+(c1<<6));
        __m512i x0=_mm512_load_si512((const void *)t0),x1=_mm512_load_si512((const void *)t1);
        __m512i y0=group_shoup16(x0,av,mv,pv16,p2,group_cf(pv.cfs,j,width));
        __m512i y1=group_shoup16(x1,av,mv,pv16,p2,group_cf(pv.cfs,j+1,width));
        _mm512_store_si512((void *)t0,y0);_mm512_store_si512((void *)t1,y1);
    }
    if(j<pv.size) {
        uint32_t c0=group_column(pv.ids,j),f0=group_cf(pv.cfs,j,width);
        uint16_t *t0=acc+(size_t)c0*32;
        touched[c0]=1;
        _mm512_store_si512((void *)t0,group_shoup16(_mm512_load_si512((const void *)t0),av,mv,pv16,p2,f0));
    }
}
/* One copy of the loop per coefficient width. */
__attribute__((target("avx512f,avx512bw")))
static void group_update16_lazy(uint16_t *restrict acc,uint8_t *restrict touched,group_pivot pv,
        const uint16_t *a,const uint16_t *m,uint32_t p,unsigned width) {
    if(width==2) group_lazy_body(acc,touched,pv,a,m,p,2);
    else if(width==1) group_lazy_body(acc,touched,pv,a,m,p,1);
    else group_lazy_body(acc,touched,pv,a,m,p,4);
}

/* The job's 32 lanes at head column cell: their canonical residues into a and
   multipliers into m (Shoup's floor(a*2^16/p) when lazy, otherwise
   Montgomery's a*2^16 mod p, computed as the Montgomery product of a and
   2^32 mod p), clearing the cell. Returns the mask of nonzero lanes.
   A lazy cell x in [0,2p) is canonical as min(x, x-p): for x < p the
   wrapping x-p exceeds x. With s = floor(2^48/p)+1 = 2^48/p+e, 0 < e <= 1,
   a*s/2^32 exceeds a*2^16/p by less than 2^-17 < 1/p, the distance from
   a*2^16/p to the next integer, so floor(a*s/2^32) = floor(a*2^16/p). It is
   s_hi*a + floor(s_lo*a/2^32) for s = s_hi*2^32+s_lo. */
__attribute__((target("avx512f,avx512bw")))
static uint32_t group_head16(const group_frame *f,uint16_t *cell,uint16_t *a,uint16_t *m) {
    const __m512i pv=_mm512_set1_epi16((short)f->p);
    __m512i x=_mm512_load_si512((const void *)cell);
    if(f->lazy) x=_mm512_min_epu16(x,_mm512_sub_epi16(x,pv));
    __mmask32 nz=_mm512_test_epi16_mask(x,x);
    if(!nz) return 0;
    _mm512_store_si512((void *)cell,_mm512_setzero_si512());
    _mm512_store_si512((void *)a,x);
    if(f->lazy) {
        const __m512i hi=_mm512_set1_epi64((long long)(f->shoup>>32)),lo=_mm512_set1_epi64((long long)(uint32_t)f->shoup);
        for(unsigned q=0;q<4;++q) {
            __m512i w=_mm512_cvtepu16_epi64(_mm_load_si128((const __m128i *)(a+8*q)));
            __m512i r=_mm512_add_epi64(_mm512_mul_epu32(w,hi),_mm512_srli_epi64(_mm512_mul_epu32(w,lo),32));
            _mm_store_si128((__m128i *)(m+8*q),_mm512_cvtepi64_epi16(r));
        }
    } else {
        const __m512i cv=_mm512_set1_epi16((short)f->r2),piv=_mm512_set1_epi16((short)f->pi);
        __m512i h=_mm512_mulhi_epu16(x,cv);
        __m512i b=_mm512_mulhi_epu16(_mm512_mullo_epi16(_mm512_mullo_epi16(x,cv),piv),pv);
        __m512i r=_mm512_mask_add_epi16(_mm512_sub_epi16(h,b),_mm512_cmplt_epu16_mask(h,b),_mm512_sub_epi16(h,b),pv);
        _mm512_store_si512((void *)m,r);
    }
    return (uint32_t)nz;
}
/* The residues of 16 wide cells x < 2^32, for 2^16 < p < 2^31:
   q = floor(x*scale/2^32) is floor(x/p), or one below it when x is a
   multiple of p, so x-q*p lies in [0,p]. */
__attribute__((target("avx512f"),always_inline))
static inline __m512i group_residues32(__m512i x,double scale,__m512i pw) {
    const __m512d inverse=_mm512_set1_pd(scale*0x1p-32);
    __m256i q0=_mm512_cvttpd_epu32(_mm512_mul_pd(_mm512_cvtepu32_pd(_mm512_castsi512_si256(x)),inverse));
    __m256i q1=_mm512_cvttpd_epu32(_mm512_mul_pd(_mm512_cvtepu32_pd(_mm512_extracti64x4_epi64(x,1)),inverse));
    __m512i q=_mm512_inserti64x4(_mm512_castsi256_si512(q0),q1,1);
    x=_mm512_sub_epi32(x,_mm512_mullo_epi32(q,pw));
    return _mm512_min_epu32(x,_mm512_sub_epi32(x,pw));
}
/* The job's 16 wide lanes at head column cell: their residues a, canonical,
   into a and their Shoup multipliers floor(a*2^32/p) into m, clearing the
   cell. Returns the mask of nonzero residues. For a < p < 2^31 the double
   product a*scale, with scale = 2^32/p rounded, is within 2^-19 of
   t = a*2^32/p < 2^32, so its truncation q is floor(t) or one off it. The
   remainder a*2^32-q*p, exact in Int64 since q*p < 2^63, is then negative
   when q is one too large, at least p when q is one too small, and in
   [0,p) exactly when q = floor(t). */
__attribute__((target("avx512f"),noinline))
static uint32_t group_head32(const group_frame *f,uint32_t *cell,uint32_t *a,uint32_t *m) {
    __m512i x=_mm512_load_si512((const void *)cell);
    if(!_mm512_test_epi32_mask(x,x)) return 0;
    _mm512_store_si512((void *)cell,_mm512_setzero_si512());
    const __m512d scale=_mm512_set1_pd(f->scale);
    x=group_residues32(x,f->scale,_mm512_set1_epi32((int)f->p));
    __mmask16 nz=_mm512_test_epi32_mask(x,x);
    if(!nz) return 0;
    _mm512_store_si512((void *)a,x);
    const __m512i p=_mm512_set1_epi64((long long)f->p),one=_mm512_set1_epi64(1),zero=_mm512_setzero_si512();
    __m256i half[2];
    for(unsigned h=0;h<2;++h) {
        __m256i v=h?_mm512_extracti64x4_epi64(x,1):_mm512_castsi512_si256(x);
        __m512i q=_mm512_cvtepu32_epi64(_mm512_cvttpd_epu32(_mm512_mul_pd(_mm512_cvtepu32_pd(v),scale)));
        __m512i r=_mm512_sub_epi64(_mm512_slli_epi64(_mm512_cvtepu32_epi64(v),32),_mm512_mul_epu32(q,p));
        q=_mm512_mask_sub_epi64(q,_mm512_cmplt_epi64_mask(r,zero),q,one);
        q=_mm512_mask_add_epi64(q,_mm512_cmpge_epi64_mask(r,p),q,one);
        half[h]=_mm512_cvtepi64_epi32(q);
    }
    /* One store, which the update's 64-byte load of m can forward from. */
    _mm512_store_si512((void *)m,_mm512_inserti64x4(_mm512_castsi256_si512(half[0]),half[1],1));
    return (uint32_t)nz;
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

/* d ^= m for the words of one F2 column cell. */
static inline void group_xor_scalar(uint64_t *restrict d,const uint64_t *restrict m,unsigned words) {
    for(unsigned w=0;w<words;++w) d[w]^=m[w];
}
/* XOR the lane mask m into every tail column of the pivot; the caller clears
   the head cell. Canonical tail columns are distinct, so the cells are too. */
static void group_xor_pivot(uint64_t *bits,const delayed_pivot *pv,const uint64_t *m,unsigned words) {
    for(uint64_t j=1;j<pv->size;++j)
        group_xor_scalar(bits+(size_t)group_column(pv->columns,j)*words,m,words);
}
#if HEX_GROEBNER_AVX2
__attribute__((target("avx2")))
__attribute__((aligned(64)))
static void group_xor_pivot_avx2(uint64_t *bits,const delayed_pivot *pv,const uint64_t *m,unsigned words) {
    __m256i lo=_mm256_loadu_si256((const __m256i_u *)m);
    __m256i hi=words==8?_mm256_loadu_si256((const __m256i_u *)(m+4)):_mm256_setzero_si256();
    for(uint64_t j=1;j<pv->size;++j) {
        __m256i *t=(__m256i *)(bits+(size_t)group_column(pv->columns,j)*words);
        _mm256_store_si256(t,_mm256_xor_si256(_mm256_load_si256(t),lo));
        if(words==8) _mm256_store_si256(t+1,_mm256_xor_si256(_mm256_load_si256(t+1),hi));
    }
}
#endif
#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
__attribute__((target("avx512f")))
__attribute__((aligned(64)))
static void group_xor_pivot_avx512(uint64_t *bits,const delayed_pivot *pv,const uint64_t *m) {
    /* Locals: the cell stores cannot change the descriptor's fields. */
    const uint8_t *ids=pv->columns;
    const uint64_t n=pv->size;
    __m512i v=_mm512_loadu_si512((const void *)m);
    uint64_t j=1;
    for(;j+4<=n;j+=4) {
        void *t0=bits+(size_t)group_column(ids,j)*8,*t1=bits+(size_t)group_column(ids,j+1)*8,
            *t2=bits+(size_t)group_column(ids,j+2)*8,*t3=bits+(size_t)group_column(ids,j+3)*8;
        _mm512_store_si512(t0,_mm512_xor_si512(_mm512_load_si512(t0),v));
        _mm512_store_si512(t1,_mm512_xor_si512(_mm512_load_si512(t1),v));
        _mm512_store_si512(t2,_mm512_xor_si512(_mm512_load_si512(t2),v));
        _mm512_store_si512(t3,_mm512_xor_si512(_mm512_load_si512(t3),v));
    }
    for(;j<n;++j) {
        void *t=bits+(size_t)group_column(ids,j)*8;
        _mm512_store_si512(t,_mm512_xor_si512(_mm512_load_si512(t),v));
    }
}
#endif

#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
/* The per-lane maxima of one applied pivot, eight lanes per masked update:
   every lane set in m takes the maxima of its final column and sugar with
   the pivot's. The arrays hold 64*words lanes, 64-byte aligned. Reduction
   counts and update sums are per job (group_reduce_binary). */
__attribute__((target("avx512f")))
static void group_maxima_avx512(uint64_t *last,uint64_t *sug,const uint64_t *m,unsigned words,
        const delayed_pivot *pv) {
    const __m512i end=_mm512_set1_epi64((long long)pv->end),sugar=_mm512_set1_epi64((long long)pv->sugar);
    for(unsigned w=0;w<words;++w)
        for(uint64_t x=m[w];x;) {
            unsigned g=(unsigned)__builtin_ctzll(x)>>3;
            __mmask8 k=(__mmask8)(x>>(8*g));
            x&=~(UINT64_C(0xFF)<<(8*g));
            size_t i=64*(size_t)w+8*g;
            _mm512_store_si512(last+i,_mm512_mask_max_epu64(_mm512_load_si512(last+i),k,_mm512_load_si512(last+i),end));
            _mm512_store_si512(sug+i,_mm512_mask_max_epu64(_mm512_load_si512(sug+i),k,_mm512_load_si512(sug+i),sugar));
        }
}

/* group_maxima_avx512 with UInt32 maxima, sixteen lanes per update, when
   every final column and sugar of the job is below 2^32. The four
   sixteen-lane groups of each word sit at fixed offsets. */
__attribute__((target("avx512f")))
static void group_maxima32_avx512(uint32_t *last,uint32_t *sug,const uint64_t *m,unsigned words,
        const delayed_pivot *pv) {
    const __m512i end=_mm512_set1_epi32((int)(uint32_t)pv->end),sugar=_mm512_set1_epi32((int)(uint32_t)pv->sugar);
    for(unsigned w=0;w<words;++w) {
        uint64_t x=m[w];
        if(!x) continue;
        for(unsigned g=0;g<4;++g) {
            __mmask16 k=(__mmask16)(x>>(16*g));
            if(!k) continue;
            size_t i=64*(size_t)w+16*g;
            __m512i a=_mm512_load_si512(last+i);_mm512_store_si512(last+i,_mm512_mask_max_epu32(a,k,a,end));
            a=_mm512_load_si512(sug+i);_mm512_store_si512(sug+i,_mm512_mask_max_epu32(a,k,a,sugar));
        }
    }
}
#endif

/* In-place 64x64 bit transpose: on return bit r of a[c] is bit c of the
   input a[r]. */
static void group_transpose64(uint64_t a[64]) {
    uint64_t m=UINT64_C(0x00000000FFFFFFFF);
    for(unsigned j=32;j;j>>=1,m^=m<<j)
        for(unsigned k=0;k<64;k=((k|j)+1)&~j) {
            uint64_t t=((a[k]>>j)^a[k|j])&m;
            a[k]^=t<<j;a[k|j]^=t;
        }
}

/* Reduce F2 job j (targets j*lanes..) by the known pivots and publish it.
   Lane r of a column cell is bit r%64 of word r/64. Every nonzero coefficient
   is one, so applying a pivot to all lanes with a set bit at its head is one
   XOR of the head cell into each tail cell. The same exactness argument as
   for the delayed job applies; final columns and sugars are kept per lane,
   reductions and updates per job. Afterwards the nonzero
   non-known columns are listed with their lane words transposed, and the
   cells are cleared for the next job. */
static void group_reduce_binary(group_frame *f,uint64_t j) {
    group_job *g=&f->slots[j%f->ring];
    unsigned words=f->words;
    uint64_t low=UINT64_MAX,high=0,used=0,lease=group_lease(f),lanes=f->lanes;
    g->count=0;g->taken=0;g->nnz=0;g->blocks=0;g->failed=!lease;g->reductions=0;g->updates=0;
    for(uint64_t t=lanes*j;!g->failed && t<f->nt && t<lanes*j+lanes;++t) {
        lean_object *row=lean_array_cptr(f->targets)[t];
        lean_object *cs=lean_ctor_get(row,0);
        uint64_t n=lean_sarray_size(cs)/4;
        if(!n) continue;
        if(n>lease-used) {g->failed=1;break;}
        used+=n;
        const uint8_t *ids=lean_sarray_cptr(cs);
        group_lane *l=&g->lanes[g->count];
        l->first=group_column(ids,0);l->last=group_column(ids,n-1);
        l->sugar=f->ns?lean_unbox(lean_array_cptr(f->sugars)[f->nr+t]):0;
        if(l->first<low) low=l->first;
        if(l->last>high) high=l->last;
        uint64_t word=g->count>>6,bit=UINT64_C(1)<<(g->count&63);
        for(uint64_t k=0;k<n;++k) g->bits[(size_t)group_column(ids,k)*words+word]|=bit;
        ++g->count;
    }
    g->low=low;g->high=high;
    if(!g->count) goto publish;
    /* A failed nonempty job is always reached by the calling thread, which
       then stops grouping and frees the ring, so its cells need no clear. */
    if(g->failed) goto publish;
    uint64_t lo=0,hi=f->nheads;
    while(lo<hi) {uint64_t mid=(lo+hi)/2;if(f->heads[mid]<low) lo=mid+1;else hi=mid;}
#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
    int wide=words==8 && delayed_avx512_available();
#endif
#if HEX_GROEBNER_AVX2
    int avx2=words>=4 && hex_avx2_available();
#endif
#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
    /* Lane maxima as separate arrays for the masked updates: UInt32 when
       every sugar fits, otherwise UInt64. Columns are below 2^32. */
    int soa=delayed_avx512_available(),narrow=soa && f->sugar<=UINT32_MAX;
    for(unsigned r=0;narrow && r<g->count;++r) narrow=g->lanes[r].sugar<=UINT32_MAX;
    uint64_t fin[64*GROUP_F2_WORDS] __attribute__((aligned(64))),sug[64*GROUP_F2_WORDS] __attribute__((aligned(64)));
    uint32_t *fin32=(uint32_t *)fin,*sug32=(uint32_t *)sug;
    if(soa)
        for(unsigned r=0;r<g->count;++r) {
            if(narrow) {fin32[r]=(uint32_t)g->lanes[r].last;sug32[r]=(uint32_t)g->lanes[r].sugar;}
            else {fin[r]=g->lanes[r].last;sug[r]=g->lanes[r].sugar;}
        }
#endif
    /* Lane final columns and sugars only grow from their input values, so a
       pivot whose final column and sugar are at most every input's leaves
       every lane maximum unchanged. */
    uint64_t floor_last=UINT64_MAX,floor_sugar=UINT64_MAX;
    for(unsigned r=0;r<g->count;++r) {
        if(g->lanes[r].last<floor_last) floor_last=g->lanes[r].last;
        if(g->lanes[r].sugar<floor_sugar) floor_sugar=g->lanes[r].sugar;
    }
    for(uint64_t h=lo;h<f->nheads && f->heads[h]<=g->high;++h) {
        if(used==lease) {g->failed=1;goto publish;}
        ++used;
        uint32_t k=f->heads[h];
        uint64_t *v=g->bits+(size_t)k*words,m[GROUP_F2_WORDS] __attribute__((aligned(64)));
        uint64_t active=0;
        for(unsigned w=0;w<words;++w) {m[w]=v[w];active+=(uint64_t)__builtin_popcountll(v[w]);}
        if(!active) continue;
        const delayed_pivot *pv=&f->pivots[h];
        /* size > floor((lease-used)/active) exactly when size*active exceeds
           lease-used; the product test avoids a division per pivot. */
#if defined(__GNUC__) || defined(__clang__)
        uint64_t cost;
        if(__builtin_mul_overflow(pv->size,active,&cost) || cost>lease-used) {g->failed=1;goto publish;}
#else
        if(pv->size>(lease-used)/active) {g->failed=1;goto publish;}
        uint64_t cost=active*pv->size;
#endif
        used+=cost;
        /* Both totals stay within the lease. */
        g->reductions+=active;g->updates+=cost;
        for(unsigned w=0;w<words;++w) v[w]=0;
        if(pv->end>floor_last || pv->sugar>floor_sugar) {
#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
            if(soa) {
                if(narrow) group_maxima32_avx512(fin32,sug32,m,words,pv);
                else group_maxima_avx512(fin,sug,m,words,pv);
            } else
#endif
            for(unsigned w=0;w<words;++w)
                for(uint64_t x=m[w];x;x&=x-1) {
                    group_lane *l=&g->lanes[64*w+(unsigned)__builtin_ctzll(x)];
                    if(pv->end>l->last) l->last=pv->end;
                    if(pv->sugar>l->sugar) l->sugar=pv->sugar;
                }
        }
        if(pv->end>g->high) g->high=pv->end;
        HEX_GROEBNER_GROUP_USED(active);
#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
        if(wide) group_xor_pivot_avx512(g->bits,pv,m); else
#endif
#if HEX_GROEBNER_AVX2
        if(avx2) group_xor_pivot_avx2(g->bits,pv,m,words); else
#endif
        group_xor_pivot(g->bits,pv,m,words);
    }
#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
    if(soa)
        for(unsigned r=0;r<g->count;++r) {
            group_lane *l=&g->lanes[r];
            if(narrow) {l->last=fin32[r];l->sugar=sug32[r];}
            else {l->last=fin[r];l->sugar=sug[r];}
        }
#endif
    for(unsigned r=0;r<g->count;++r) {
        uint64_t scan=g->lanes[r].last+1-g->lanes[r].first;
        if(scan>lease-used) {g->failed=1;goto publish;}
        used+=scan;
    }
    /* The column sweep and the clear visit the job's whole column range. */
    if(g->high+1-g->low>lease-used) {g->failed=1;goto publish;}
    used+=g->high+1-g->low;
    /* Known head cells are zero now; list the nonzero remaining columns. */
    for(uint64_t col=g->low;col<=g->high;++col) {
        const uint64_t *v=g->bits+(size_t)col*words;
        uint64_t any=0;
        for(unsigned w=0;w<words;++w) any|=v[w];
        if(any) g->nz[g->nnz++]=(uint32_t)col;
    }
    uint64_t blocks=(g->nnz+63)/64;
    if(64*blocks<=f->columns) {
        uint64_t a[64];
        for(unsigned w=0;w<words;++w)
            for(uint64_t b=0;b<blocks;++b) {
                uint64_t n=g->nnz-64*b<64?g->nnz-64*b:64;
                for(uint64_t t=0;t<n;++t) a[t]=g->bits[(size_t)g->nz[64*b+t]*words+w];
                for(uint64_t t=n;t<64;++t) a[t]=0;
                group_transpose64(a);
                for(unsigned l=0;l<64;++l) g->packed[(size_t)(64*w+l)*blocks+b]=a[l];
            }
        g->blocks=blocks;
        if(f->dense)
            for(uint64_t b=0;b<blocks;++b) {
                uint64_t n=g->nnz-64*b<64?g->nnz-64*b:64,base=f->index[g->nz[64*b]];
                g->run[b]=f->index[g->nz[64*b+n-1]]-base==n-1?base:UINT64_MAX;
            }
    } else {
        g->blocks=0;
        for(unsigned w=0;w<words;++w)
            for(uint64_t i=0;i<g->nnz;++i) g->packed[w*g->nnz+i]=g->bits[(size_t)g->nz[i]*words+w];
    }
    memset(g->bits+(size_t)g->low*words,0,(size_t)(g->high+1-g->low)*words*8);
    HEX_GROEBNER_GROUP_BINARY(f->packed,words);
publish:
    HEX_GROEBNER_PARALLEL_SPENT(used);
    if(!g->failed) atomic_fetch_add_explicit(&f->budget,lease-used,memory_order_relaxed);
    atomic_store_explicit(&g->ready,j+1,memory_order_release);
}

/* The residue of lane r of column col in a narrow (UInt16) or wide (UInt32)
   accumulator. Wide cells are any representatives (group_residue). Lazy
   narrow cells lie in [0,2p) and are read as min(x,x-p): for x < p the
   wrapping x-p exceeds x. Most remainders cancel, leaving 0 or p, so the
   minimum is computed without a branch. */
static inline uint32_t group_get(const group_frame *f,const group_job *g,uint64_t col,unsigned r) {
    if(!f->narrow) return group_residue(((const uint32_t *)g->acc)[(size_t)col*16+r],f->p,f->pinv);
    uint32_t x=((const uint16_t *)g->acc)[(size_t)col*32+r];
    uint32_t y=x-(f->lazy?(uint32_t)f->p:0);
    return y<x?y:x;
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
    if(delayed_avx512_available()) {group_update_avx512(acc,g->touched,piv,a,m,p,f->wrap,width);return;}
#endif
#if HEX_GROEBNER_AVX2
    if(hex_avx2_available()) {group_update_avx2(acc,g->touched,piv,a,m,p,f->wrap,width);return;}
#endif
    group_update_scalar(acc,g->touched,piv,a,m,p,f->wrap,width);
}

/* Eight map bytes as a word with byte i in bits 8i..8i+7. */
static inline uint64_t group_load8(const uint8_t *v) {
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
    uint64_t x;memcpy(&x,v,8);return x;
#else
    uint64_t x=0;
    for(unsigned i=0;i<8;++i) x|=(uint64_t)v[i]<<(8*i);
    return x;
#endif
}

/* The first column c in [*col,high] that is touched and known, or high+1 if
   there is none, into *col, adding the known columns in [*col,c) to *h. The
   maps hold 0 or 1 per column and have 8 readable bytes from every column
   up to high. */
static inline void group_next_head(const uint8_t *t,const uint8_t *k,uint64_t *col,uint64_t high,uint64_t *h) {
    uint64_t c=*col,n=*h;
    while(c<=high) {
        uint64_t base=c&~(uint64_t)7,keep=~UINT64_C(0)<<(8*(c-base));
        if(high+1-base<8) keep&=~(~UINT64_C(0)<<(8*(high+1-base)));
        uint64_t known=group_load8(k+base)&keep,x=group_load8(t+base)&known;
        if(x) {
            unsigned b=(unsigned)__builtin_ctzll(x)>>3;
            *h=n+(uint64_t)__builtin_popcountll(known&~(~UINT64_C(0)<<(8*b)));
            *col=base+b;
            return;
        }
        n+=(uint64_t)__builtin_popcountll(known);
        c=base+8;
    }
    *col=high+1;*h=n;
}

/* The touched bytes of 8 columns, without the known ones, as 8 bits. Both
   maps hold 0 or 1 per column. */
static inline uint64_t group_live8(const uint8_t *t,const uint8_t *k) {
    /* Byte i of the difference is bit 8i; the product gathers bit 8i to bit 56+i. */
    return ((group_load8(t)&~group_load8(k))*UINT64_C(0x0102040810204080))>>56;
}

#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
/* group_pack, also bounding each lane's nonzero cells: one vector test of
   the lanes per live column, reading lazy and wide cells as their
   residues. A lane's cells outside its bounds are then zero, p when lazy,
   or a multiple of p when wide, which is how a job may find them. */
__attribute__((target("avx512f,avx512bw"),noinline))
static void group_pack_bounds(const group_frame *f,group_job *g) {
    uint8_t *t=g->touched;
    char *acc=(char *)g->acc;
    uint32_t seen=0;
    uint64_t lo[GROUP_LANES],hi[GROUP_LANES];
    const __m512i pv=_mm512_set1_epi16((short)f->p),pw=_mm512_set1_epi32((int)f->p);
    for(uint64_t b=g->low>>6;b<=g->high>>6;++b) {
        uint64_t word=0;
        for(unsigned q=0;q<8 && 64*b+8*q<=g->high;++q)
            word|=group_live8(t+64*b+8*q,f->known+64*b+8*q)<<(8*q);
        memcpy(t+8*b,&word,8);
        for(uint64_t x=word;x;x&=x-1) {
            uint64_t col=64*b+(uint64_t)__builtin_ctzll(x);
            __m512i v=_mm512_load_si512((const void *)(acc+(col<<6)));
            uint32_t nz;
            if(f->narrow) {
                if(f->lazy) v=_mm512_min_epu16(v,_mm512_sub_epi16(v,pv));
                nz=(uint32_t)_mm512_test_epi16_mask(v,v);
            } else if(_mm512_test_epi32_mask(v,v)) {
                v=group_residues32(v,f->scale,pw);
                nz=(uint32_t)_mm512_test_epi32_mask(v,v);
            } else nz=0;
            for(uint32_t y=nz&~seen;y;y&=y-1) lo[__builtin_ctz(y)]=col;
            seen|=nz;
            for(uint32_t y=nz;y;y&=y-1) hi[__builtin_ctz(y)]=col;
        }
    }
    for(unsigned r=0;r<g->count;++r)
        if(g->lanes[r].reductions) g->lanes[r].first=(seen>>r)&1?lo[r]|hi[r]<<32:1;
}
#endif

/* Pack the reduced job's live columns, touched and not known, into a bit map
   at the front of its touched map: column col is bit col&63 of the word at
   byte 8*(col>>6). Lane takes then visit only live columns. Word b covers
   columns 64b..64b+63 and is stored after they are read at bytes 8b..8b+7,
   whose columns lie in word b/8 <= b, so packing the words in increasing
   order reads every byte before it is overwritten. Bytes outside the job's
   columns are zero, and reads stay below high+8 <= the map's cols+8 bytes.
   It also sets each reduced lane's nonzero bounds (group_lane): without
   AVX-512BW, the lane's first and last columns. */
#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
static void group_pack(const group_frame *f,group_job *g) {
    uint8_t *t=g->touched;
#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
    if(group_avx512bw_available()) {group_pack_bounds(f,g);return;}
#endif
    for(unsigned r=0;r<g->count;++r)
        if(g->lanes[r].reductions) g->lanes[r].first|=g->lanes[r].last<<32;
    for(uint64_t b=g->low>>6;b<=g->high>>6;++b) {
        uint64_t word=0;
        for(unsigned q=0;q<8 && 64*b+8*q<=g->high;++q)
            word|=group_live8(t+64*b+8*q,f->known+64*b+8*q)<<(8*q);
        memcpy(t+8*b,&word,8);
    }
}

/* Reduce job j (targets lanes*j..lanes*j+lanes-1) by the known pivots and publish it. */
static void group_reduce(group_frame *f,uint64_t j) {
    if(f->binary) {group_reduce_binary(f,j);return;}
    group_job *g=&f->slots[j%f->ring];
    HEX_GROEBNER_GROUP_CLEAN(g->touched,f->columns+8);
    HEX_GROEBNER_GROUP_ZERO(f,g);
    unsigned width=f->width,lanes=(unsigned)f->lanes;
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
    /* Visit the known heads from lo up to the (growing) high column, one
       unit each, in order. Heads are exactly the known columns, so the next
       touched one is found on the byte maps, and the units of the untouched
       heads before it are charged together: the lease fails exactly where
       the head-by-head visit would. charged is the next uncharged head. */
    uint64_t charged=lo,next=lo,col=low;
    for(;;) {
        group_next_head(g->touched,f->known,&col,g->high,&next);
        HEX_GROEBNER_GROUP_HEAD(f,col,next);
        uint64_t units=next-charged+(col<=g->high);
        if(units>lease-used) {used=lease;g->failed=1;goto publish;}
        used+=units;
        if(col>g->high) break;
        uint64_t h=next++;
        uint32_t k=(uint32_t)col++;
        charged=next;
#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
        if(f->narrow && group_avx512bw_available()) {
            /* The lanes of the head as one vector; the same reductions,
               charges and lane statistics as the scalar loop below. */
            uint16_t a16[32] __attribute__((aligned(64))),m16[32] __attribute__((aligned(64)));
            uint32_t nz=group_head16(f,(uint16_t *)g->acc+(size_t)k*32,a16,m16);
            if(!nz) continue;
            unsigned active=(unsigned)__builtin_popcount(nz);
            const delayed_pivot *pv=&f->pivots[h];
            if(pv->size>(lease-used)/active) {g->failed=1;goto publish;}
            used+=active*pv->size;
            for(uint32_t x=nz;x;x&=x-1) {
                group_lane *l=&g->lanes[__builtin_ctz(x)];
                ++l->reductions;l->updates+=pv->size;
                if(pv->end>l->last) l->last=pv->end;
                if(pv->sugar>l->sugar) l->sugar=pv->sugar;
            }
            if(pv->end>g->high) g->high=pv->end;
            HEX_GROEBNER_GROUP_USED(active);
            group_pivot piv={pv->columns,pv->coefficients,pv->size};
            if(f->lazy) group_update16_lazy(g->acc,g->touched,piv,a16,m16,(uint32_t)f->p,width);
            else group_update16_avx512(g->acc,g->touched,piv,a16,m16,(uint32_t)f->p,f->pi,width);
            continue;
        }
        if(!f->narrow && delayed_avx512_available()) {
            /* The same for 16 wide lanes. */
            uint32_t a[16] __attribute__((aligned(64))),m[16] __attribute__((aligned(64)));
            uint32_t nz=group_head32(f,(uint32_t *)g->acc+(size_t)k*16,a,m);
            if(!nz) continue;
            unsigned active=(unsigned)__builtin_popcount(nz);
            const delayed_pivot *pv=&f->pivots[h];
            if(pv->size>(lease-used)/active) {g->failed=1;goto publish;}
            used+=active*pv->size;
            for(uint32_t x=nz;x;x&=x-1) {
                group_lane *l=&g->lanes[__builtin_ctz(x)];
                ++l->reductions;l->updates+=pv->size;
                if(pv->end>l->last) l->last=pv->end;
                if(pv->sugar>l->sugar) l->sugar=pv->sugar;
            }
            if(pv->end>g->high) g->high=pv->end;
            HEX_GROEBNER_GROUP_USED(active);
            group_pivot piv={pv->columns,pv->coefficients,pv->size};
            group_update_avx512(g->acc,g->touched,piv,a,m,(uint32_t)f->p,f->wrap,width);
            continue;
        }
#endif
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
    group_pack(f,g);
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
        while(atomic_load_explicit(&f->done,memory_order_acquire)+f->ring<=j ||
              atomic_load_explicit(&f->limit,memory_order_acquire)<=j) {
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
        for(uint64_t k=0;k<f->ring;++k) {
            free(f->slots[k].raw);free(f->slots[k].touched);free(f->slots[k].lanes);
            free(f->slots[k].packed);free(f->slots[k].nz);free(f->slots[k].run);
        }
        free(f->slots);f->slots=NULL;
    }
    free(f->known);free(f->heads);free(f->pivots);free(f->fresh_keys);free(f->fresh_heads);free(f->fresh_pivots);
    f->known=NULL;f->heads=NULL;f->pivots=NULL;f->fresh_keys=NULL;f->fresh_heads=NULL;f->fresh_pivots=NULL;
    free(f->free);free(f->index);free(f->slot);free(f->rows_raw);free(f->vector_raw);free(f->stored_pivots);
    free(f->headed);
    f->free=NULL;f->index=NULL;f->slot=NULL;f->rows_raw=NULL;f->vector_raw=NULL;f->stored_pivots=NULL;
    f->rows=NULL;f->vector=NULL;f->headed=NULL;f->dense=0;
    if(f->hooked) {
        matrix_helper_spent(c,f->initial,atomic_load_explicit(&f->budget,memory_order_relaxed));
        HEX_GROEBNER_PARALLEL_STOPPED();f->hooked=0;
    }
    f->started=0;
    c->scratch-=f->bytes;f->bytes=0;
}

/* Whether a frame may group its targets; packed F2 frames then allocate their
   projection buffers only if grouping declines. */
static int group_wanted(b_lean_obj_arg targets,uint64_t nt) {
    if(!HEX_GROEBNER_GROUP_ENABLED) return 0;
    uint64_t nonempty=0;
    for(uint64_t t=0;t<nt && nonempty<HEX_GROEBNER_GROUP_MIN_TARGETS;++t)
        nonempty+=lean_sarray_size(lean_ctor_get(lean_array_cptr(targets)[t],0))!=0;
    return nonempty>=HEX_GROEBNER_GROUP_MIN_TARGETS;
}

/* Start once every known reducer is installed. Returns 0, with no state
   change, when the frame should not group. */
static int group_start(group_frame *f,matrix_context *c,b_lean_obj_arg targets,
        b_lean_obj_arg sugars,uint64_t nr,uint64_t nt,uint64_t ns,unsigned threads,int extend) {
    memset(f,0,sizeof(*f));
    atomic_init(&f->next,0);atomic_init(&f->done,0);atomic_init(&f->stop,0);
    int binary=c->sparse_binary || c->binary;
    if(!HEX_GROEBNER_GROUP_ENABLED || !(c->delayed || binary) ||
       !c->rank || !c->columns || c->p>=UINT64_C(2147483648)) return 0;
    uint64_t room=matrix_helper_room(c);
    if(!room) return 0;
    uint64_t nonempty=0,cols=c->columns,nheads=0;
    for(uint64_t t=0;t<nt;++t) nonempty+=lean_sarray_size(lean_ctor_get(lean_array_cptr(targets)[t],0))!=0;
    if(nonempty<(c->sparse_binary?HEX_GROEBNER_GROUP_MIN_SPARSE_TARGETS:HEX_GROEBNER_GROUP_MIN_TARGETS)) return 0;
    const uint8_t *slots=lean_sarray_cptr(c->slots);
    for(uint64_t col=0;col<cols;++col) nheads+=matrix_read(slots+(size_t)col*4,4)!=0;
    /* F2 jobs use the fewest words that hold every target, at most
       GROUP_F2_WORDS; prime-field jobs use 32 UInt16 lanes for p < 2^16 and
       16 UInt32 lanes otherwise. */
    unsigned words=1;
    while(binary && words<GROUP_F2_WORDS && 64*(uint64_t)words<nt) words*=2;
    uint64_t lanes=binary?64*(uint64_t)words:(c->p<65536?32:16);
    uint64_t jobs=(nt+lanes-1)/lanes;
    /* Per job: the cells, the lane records and, for F2, the transposed copy,
       the column list and the block runs; for delayed jobs, the column byte map. */
    uint64_t cell=binary?8*(uint64_t)words:GROUP_COLUMN_BYTES;
    uint64_t job=cell*cols+63+lanes*sizeof(group_lane)+sizeof(group_job)+
        (binary?cell*cols+4*cols+8*(cols/64+1):cols+8);
#ifdef HEX_GROEBNER_PARALLEL
    if(threads<1) threads=1;
    if(threads>jobs) threads=(unsigned)jobs;
#else
    threads=1;
#endif
    /* Dense F2 remainders: free-column maps, one row and descriptor per
       possible target pivot, and the current vector. */
    uint64_t nfree=cols-nheads,fwords=(nfree+63)/64,capacity=nt<nfree?nt:nfree;
    uint64_t dbytes=4*cols+8*nfree+(8*fwords+sizeof(delayed_pivot))*capacity+16*fwords+128;
    int dense=c->sparse_binary && HEX_GROEBNER_GROUP_DENSE && nfree;
    /* Delayed frames that install target pivots extend the known pivots by
       them every `ring` jobs: room for every possible target pivot, and
       sorting buffers for all of them, since an extension may be deferred. */
    int chunked=extend && c->delayed && HEX_GROEBNER_GROUP_EXTEND;
    uint64_t space=nheads+(chunked?capacity:0),bytes;
    for(;;) {
        uint64_t ring=threads>1?2*(uint64_t)threads:1;
        if(ring>jobs) ring=jobs;
        bytes=(cols+8)+(4+sizeof(delayed_pivot))*space+(chunked?(12+sizeof(delayed_pivot))*capacity:0)+ring*job+
            threads*sizeof(group_worker)+(dense?dbytes:0);
        if(c->scratch<=c->limits[4] && bytes<=c->limits[4]-c->scratch &&
           c->stats[3]<=c->limits[4]-c->scratch-bytes) {f->ring=ring;break;}
        if(dense) {dense=0;continue;}
        if(threads==1) return 0;
        threads=1;dense=c->sparse_binary && HEX_GROEBNER_GROUP_DENSE && nfree;
    }
    f->targets=targets;f->sugars=sugars;f->nr=nr;f->nt=nt;f->ns=ns;f->jobs=jobs;
    f->columns=cols;f->p=c->p;f->pinv=UINT64_MAX/c->p;f->width=c->width;f->count=threads;
    f->binary=binary;f->packed=c->binary;f->words=words;f->lanes=lanes;
    f->current=UINT64_MAX;f->narrow=!binary && lanes==32;
    if(f->narrow) {
        /* p is odd: Newton's iteration doubles the correct low bits of p^-1. */
        uint32_t inv=(uint32_t)c->p;
        for(unsigned k=0;k<4;++k) inv=(uint32_t)(uint16_t)(inv*(UINT32_C(0x10002)-(uint32_t)(uint16_t)(c->p*inv)));
        f->pi=inv;f->r2=(uint32_t)((UINT64_C(1)<<32)%c->p);
#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
        f->lazy=c->p<32768 && group_avx512bw_available();
#endif
        f->shoup=(UINT64_C(1)<<48)/c->p+1;
    } else if(!binary) {
        f->scale=4294967296.0/(double)c->p;
        f->wrap=(uint32_t)((UINT64_C(1)<<32)%c->p);
    }
    f->space=space;
    if(chunked) {
        uint64_t n=capacity?capacity:1;
        f->fresh_keys=malloc((size_t)n*8);f->fresh_heads=malloc((size_t)n*4);
        f->fresh_pivots=malloc((size_t)n*sizeof(delayed_pivot));
        if(!f->fresh_keys || !f->fresh_heads || !f->fresh_pivots) goto fail;
    }
    f->known=calloc(cols+8,1);f->heads=malloc((size_t)(space?space:1)*4);
    f->pivots=malloc((size_t)(space?space:1)*sizeof(delayed_pivot));
    f->slots=calloc(f->ring,sizeof(group_job));
    f->workers=calloc(threads,sizeof(group_worker));
    if(!f->known || !f->heads || !f->pivots || !f->slots || !f->workers) goto fail;
    for(uint64_t k=0;k<f->ring;++k) {
        group_job *g=&f->slots[k];
        atomic_init(&g->ready,0);
        /* 64-byte aligned rows from an ordinary allocation. */
        g->raw=calloc((size_t)(cell*cols+63),1);
        g->lanes=malloc((size_t)lanes*sizeof(group_lane));
        if(!g->raw || !g->lanes) goto fail;
        uintptr_t aligned=((uintptr_t)g->raw+63)&~(uintptr_t)63;
        if(binary) {
            g->bits=(uint64_t *)aligned;
            g->packed=malloc((size_t)(cell*cols));g->nz=malloc((size_t)cols*4);
            g->run=malloc((size_t)(cols/64+1)*8);
            if(!g->packed || !g->nz || !g->run) goto fail;
        } else {
            g->acc=(void *)aligned;
            g->touched=calloc(cols+8,1);
            if(!g->touched) goto fail;
        }
    }
    for(uint64_t col=0;col<cols;++col) {
        uint64_t slot=matrix_read(slots+(size_t)col*4,4);
        if(!slot) continue;
        f->known[col]=1;f->heads[f->nheads]=(uint32_t)col;
        delayed_pivot *pv=&f->pivots[f->nheads];
        if(c->binary) {
            /* Packed pivots keep their column list in the installed row. */
            const uint8_t *meta=lean_sarray_cptr(c->binary_meta)+(size_t)(slot-1)*16;
            pv->columns=matrix_binary_ids(c,slot);pv->coefficients=NULL;
            pv->size=matrix_read(meta,4);pv->end=matrix_read(meta+4,4);pv->sugar=matrix_binary_load(meta+8);
        } else memcpy(pv,lean_sarray_cptr(c->delayed_meta)+(size_t)(slot-1)*sizeof(delayed_pivot),
            sizeof(delayed_pivot));
        if(pv->sugar>f->sugar) f->sugar=pv->sugar;
        f->sizes+=pv->size;
        ++f->nheads;
    }
    if(dense) {
        f->nfree=nfree;f->fwords=fwords;f->capacity=capacity;
        f->free=malloc((size_t)nfree*4);f->index=malloc((size_t)cols*4);
        f->slot=calloc((size_t)nfree,4);
        f->rows_raw=malloc((size_t)(8*fwords*capacity+64));
        f->vector_raw=calloc((size_t)(8*fwords+64),1);
        f->stored_pivots=malloc((size_t)(capacity?capacity:1)*sizeof(delayed_pivot));
        f->headed=calloc((size_t)(fwords?fwords:1),8);
        if(!f->free || !f->index || !f->slot || !f->rows_raw || !f->vector_raw || !f->stored_pivots ||
           !f->headed) goto fail;
        f->rows=(uint64_t *)(((uintptr_t)f->rows_raw+63)&~(uintptr_t)63);
        f->vector=(uint64_t *)(((uintptr_t)f->vector_raw+63)&~(uintptr_t)63);
        uint64_t k=0;
        for(uint64_t col=0;col<cols;++col) {
            f->index[col]=(uint32_t)k;
            if(!f->known[col]) f->free[k++]=(uint32_t)col;
        }
        f->dense=1;
    }
    f->seen=lean_array_size(c->pivots);f->charged=c->stats[0];
    f->chunk=chunked?f->ring:jobs;
    atomic_init(&f->limit,f->chunk<jobs?f->chunk:jobs);
    atomic_init(&f->budget,room);f->initial=room;
    f->bytes=bytes;c->scratch+=bytes;
    /* Test accounting starts before any job can be reduced. */
    HEX_GROEBNER_PARALLEL_STARTED(room);f->hooked=1;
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
        if(k<atomic_load_explicit(&f->limit,memory_order_relaxed) && k<j+f->ring &&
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
static void group_extend(group_frame *f,matrix_context *c);
static group_job *group_wait(group_frame *f,matrix_context *c,uint64_t t) {
    uint64_t j=t/f->lanes;
    while(f->current!=j) {
        f->current=f->current==UINT64_MAX?0:f->current+1;
        atomic_store_explicit(&f->done,f->current,memory_order_release);
        if(f->current==atomic_load_explicit(&f->limit,memory_order_relaxed)) {
            /* Every job below the limit is published and consumed, so no
               helper is reducing; extend before releasing the next chunk. */
            group_extend(f,c);
            uint64_t next=f->current+f->chunk;
            atomic_store_explicit(&f->limit,next<f->jobs?next:f->jobs,memory_order_release);
        }
        if(f->current!=j) group_await(f);
    }
    return group_await(f);
}

/* Add the target pivots installed since the last extension to the known
   pivots, keeping the heads sorted. Each was reduced by every pivot present at
   its installation, so it is zero at every earlier known head, and no later
   pivot changes it: the exactness argument for known pivots applies to the
   extended set for every later job. Whether and when the set is extended
   does not change any row or charge. An extension moves up to every current
   head, so it waits until the work charged since the previous one is at least
   their number: descriptor moves stay within the frame's charged work. */
static int group_key(const void *a,const void *b) {
    uint64_t x=*(const uint64_t *)a,y=*(const uint64_t *)b;
    return x<y?-1:x>y;
}
static void group_extend(group_frame *f,matrix_context *c) {
    uint64_t total=lean_array_size(c->pivots),add=total-f->seen;
    if(!add || c->stats[0]-f->charged<f->nheads) return;
    f->charged=c->stats[0];
    const uint8_t *meta=lean_sarray_cptr(c->delayed_meta);
    /* At most one pivot per target and distinct heads; sort them by head. */
    uint32_t *nh=f->fresh_heads;
    delayed_pivot *np=f->fresh_pivots;
    for(uint64_t k=0;k<add;++k) {
        delayed_pivot pv;
        memcpy(&pv,meta+(size_t)(f->seen+k)*sizeof(pv),sizeof(pv));
        f->fresh_keys[k]=(uint64_t)group_column(pv.columns,0)<<32|k;
    }
    qsort(f->fresh_keys,(size_t)add,8,group_key);
    for(uint64_t k=0;k<add;++k) {
        uint64_t key=f->fresh_keys[k];
        nh[k]=(uint32_t)(key>>32);f->known[nh[k]]=1;
        memcpy(&np[k],meta+(size_t)(f->seen+(uint32_t)key)*sizeof(delayed_pivot),sizeof(delayed_pivot));
    }
    /* Merge downwards into the reserved space after the current heads. The
       current heads above each fresh head move up as one block. */
    uint64_t i=f->nheads,k=add,o=f->nheads+add;
    while(k) {
        uint32_t head=nh[--k];
        uint64_t lo=0,hi=i;
        while(lo<hi) {uint64_t mid=(lo+hi)/2;if(f->heads[mid]>head) hi=mid;else lo=mid+1;}
        if(lo<i) {
            uint64_t run=i-lo;o-=run;
            memmove(f->heads+o,f->heads+lo,(size_t)run*4);
            memmove(f->pivots+o,f->pivots+lo,(size_t)run*sizeof(delayed_pivot));
            i=lo;
        }
        --o;f->heads[o]=head;memcpy(&f->pivots[o],&np[k],sizeof(delayed_pivot));
    }
    HEX_GROEBNER_GROUP_EXTENDED(add,f->nheads-i);
    f->nheads+=add;f->seen=total;
}

/* A grouped F2 target charges its own scan span, but the reductions and
   update sums of its job's lanes all at once, with the job's first lane
   (matrix_eliminate.c). Every later target of the job therefore starts with
   its counters ahead of the sequential frame's by the totals of the lanes
   from its own on, and every charge it makes meets a limit no later than
   the sequential frame's would. When target t then fails, the job is
   reduced again, with the same known pivots (they change only between
   chunks, and the job's lanes are still being taken) and per-lane counts,
   and its lanes' totals from t on are removed from the counters `before`
   it, which are then the sequential frame's. The job's cells are zero once
   it is published, and are cleared again afterwards. */
static void group_settle(group_frame *f,uint64_t t,uint64_t before[8]) {
    uint64_t j=t/f->lanes;
    if(!f->binary || f->current!=j) return;
    group_job *g=&f->slots[j%f->ring];
    unsigned words=f->words;
    uint64_t r=0;
    for(uint64_t u=f->lanes*j;u<t;++u)
        r+=lean_sarray_size(lean_ctor_get(lean_array_cptr(f->targets)[u],0))!=0;
    if(!r || g->failed) return;
    uint64_t red[64*GROUP_F2_WORDS]={0},upd[64*GROUP_F2_WORDS]={0},low=UINT64_MAX,high=0,count=0;
    for(uint64_t u=f->lanes*j;u<f->nt && u<f->lanes*j+f->lanes;++u) {
        lean_object *cs=lean_ctor_get(lean_array_cptr(f->targets)[u],0);
        uint64_t n=lean_sarray_size(cs)/4;
        if(!n) continue;
        const uint8_t *ids=lean_sarray_cptr(cs);
        if(group_column(ids,0)<low) low=group_column(ids,0);
        if(group_column(ids,n-1)>high) high=group_column(ids,n-1);
        uint64_t word=count>>6,bit=UINT64_C(1)<<(count&63);
        for(uint64_t k=0;k<n;++k) g->bits[(size_t)group_column(ids,k)*words+word]|=bit;
        ++count;
    }
    uint64_t lo=0,hi=f->nheads;
    while(lo<hi) {uint64_t mid=(lo+hi)/2;if(f->heads[mid]<low) lo=mid+1;else hi=mid;}
    for(uint64_t h=lo;h<f->nheads && f->heads[h]<=high;++h) {
        uint64_t *v=g->bits+(size_t)f->heads[h]*words,m[GROUP_F2_WORDS],any=0;
        for(unsigned w=0;w<words;++w) {m[w]=v[w];any|=v[w];v[w]=0;}
        if(!any) continue;
        const delayed_pivot *pv=&f->pivots[h];
        for(unsigned w=0;w<words;++w)
            for(uint64_t x=m[w];x;x&=x-1) {
                unsigned l=64*w+(unsigned)__builtin_ctzll(x);
                ++red[l];upd[l]+=pv->size;
            }
        if(pv->end>high) high=pv->end;
        group_xor_pivot(g->bits,pv,m,words);
    }
    memset(g->bits+(size_t)low*words,0,(size_t)(high+1-low)*words*8);
    HEX_GROEBNER_GROUP_SETTLED(r,count);
    for(uint64_t l=r;l<count;++l) {before[0]-=upd[l];before[6]-=red[l];}
}

/* Move the job's next lane remainder (its nonzero non-known columns) into the
   zero delayed, sparse F2 or packed accumulator and clear those cells. Returns the leading column
   + 1, or 0 for a zero remainder. Clears the column map after the last lane.
   ids, vs and n are the lane's nonempty input target. */
static uint64_t group_take(group_frame *f,group_job *g,matrix_context *c,
        const uint8_t *ids,const uint8_t *vs,uint64_t n) {
    unsigned r=(unsigned)g->taken;
    const group_lane *l=&g->lanes[r];
    uint64_t lead=0;
    if(f->binary) {
        /* The lane's columns lie in [first,last]. The accumulator is loaded
           once: its byte stores could otherwise alias the context. */
        uint8_t *dense=c->binary?matrix_binary_dense(c):lean_sarray_cptr(c->dense);
        if(g->blocks) {
            const uint64_t *x=g->packed+(size_t)r*g->blocks;
            for(uint64_t k=0;k<g->blocks;++k)
                for(uint64_t y=x[k];y;y&=y-1) {
                    uint64_t col=g->nz[64*k+(uint64_t)__builtin_ctzll(y)];
                    if(f->packed) dense[col>>3]|=(uint8_t)(1u<<(col&7));
                    else {uint64_t one=1;memcpy(dense+(size_t)col*8,&one,8);}
                    if(!lead) lead=col+1;
                }
            ++g->taken;
            return lead;
        }
        const uint64_t *x=g->packed+(size_t)(r>>6)*g->nnz;
        unsigned b=r&63;
        uint64_t i=0,hi=g->nnz;
        while(i<hi) {uint64_t mid=(i+hi)/2;if(g->nz[mid]<l->first) i=mid+1;else hi=mid;}
        for(;i<g->nnz && g->nz[i]<=l->last;++i) {
            if(!((x[i]>>b)&1)) continue;
            uint64_t col=g->nz[i];
            if(f->packed) dense[col>>3]|=(uint8_t)(1u<<(col&7));
            else {uint64_t one=1;memcpy(dense+(size_t)col*8,&one,8);}
            if(!lead) lead=(uint64_t)g->nz[i]+1;
        }
        ++g->taken;
        return lead;
    }
    if(!l->reductions) {
        /* A lane that no known pivot reached keeps exactly its input entries,
           canonical and nonzero, and none lies at a known head (its head would
           have applied that pivot). So its remainder is the input row, found
           without visiting the job's other touched columns. */
        for(uint64_t k=0;k<n;++k) {
            uint32_t col=group_column(ids,k);
            group_set(f,g,col,r,0);
            delayed_write(c,col,group_coefficient(vs,k,f->width));
        }
        lead=l->first+1;
    } else
    for(uint64_t lo=(uint32_t)l->first,hi=l->first>>32,w=lo>>6,e=hi>>6;lo<=hi && w<=e;++w) {
        /* The live columns of the lane's nonzero bounds, from the job's packed map. */
        uint64_t x;memcpy(&x,g->touched+8*w,8);
        if(w==lo>>6) x&=~UINT64_C(0)<<(lo&63);
        if(w==e) x&=~UINT64_C(0)>>(63-(hi&63));
        for(;x;x&=x-1) {
            uint64_t col=64*w+(uint64_t)__builtin_ctzll(x);
            uint32_t cell=group_get(f,g,col,r);
            group_set(f,g,col,r,0);
            if(cell) {
                delayed_write(c,col,cell);
                if(!lead) lead=col+1;
            }
        }
    }
    if(++g->taken==g->count) {
        uint64_t from=8*(g->low>>6),to=8*(g->high>>6)+8;
        if(to<g->high+1) to=g->high+1;
        memset(g->touched+from,0,(size_t)(to-from));
    }
    return lead;
}

/* Dense F2 remainders. The calling thread finishes a grouped F2 target on a
   bit vector over the free columns instead of the sparse UInt64 accumulator.
   Remainders and target pivots are zero at every known column, so this is the
   ordinary scan restricted to the columns where it can find a nonzero entry:
   visiting the set bits in increasing order applies exactly the target pivots
   the sparse scan applies, finds the same leading column, and extends the
   final column and sugar identically. The charges are the sparse scan's and
   gather's totals, so the counters, and any failure followed by the
   sequential restart, are the sequential frame's. */

/* Move the job's next lane remainder into the zero dense vector. Returns the
   free position of its leading column + 1, or 0 for a zero remainder. */
static uint64_t group_take_dense(group_frame *f,group_job *g) {
    unsigned r=(unsigned)g->taken;
    const group_lane *l=&g->lanes[r];
    uint64_t lead=0;
    if(g->blocks) {
        const uint64_t *x=g->packed+(size_t)r*g->blocks;
        uint64_t *v=f->vector;
        for(uint64_t k=0;k<g->blocks;++k) {
            uint64_t y=x[k];
            if(!y) continue;
            uint64_t base=g->run[k];
            if(base!=UINT64_MAX) {
                /* Bit t of y is free position base+t; positions stay below nfree. */
                unsigned s=(unsigned)(base&63);
                uint64_t high=s?y>>(64-s):0;
                v[base>>6]|=y<<s;
                if(high) v[(base>>6)+1]|=high;
                if(!lead) lead=base+(uint64_t)__builtin_ctzll(y)+1;
                HEX_GROEBNER_GROUP_RUN_USED(high!=0);
                continue;
            }
            for(;y;y&=y-1) {
                uint64_t i=f->index[g->nz[64*k+(uint64_t)__builtin_ctzll(y)]];
                v[i>>6]|=UINT64_C(1)<<(i&63);
                if(!lead) lead=i+1;
            }
        }
        ++g->taken;
        HEX_GROEBNER_GROUP_DENSE_USED();
        return lead;
    }
    const uint64_t *x=g->packed+(size_t)(r>>6)*g->nnz;
    unsigned b=r&63;
    uint64_t i=0;
    uint64_t hi=g->nnz;
    while(i<hi) {uint64_t mid=(i+hi)/2;if(g->nz[mid]<l->first) i=mid+1;else hi=mid;}
    for(;i<g->nnz && g->nz[i]<=l->last;++i) {
        if(!((x[i]>>b)&1)) continue;
        uint64_t k=f->index[g->nz[i]];
        f->vector[k>>6]|=UINT64_C(1)<<(k&63);
        if(!lead) lead=k+1;
    }
    ++g->taken;
    HEX_GROEBNER_GROUP_DENSE_USED();
    return lead;
}

static inline uint64_t group_next_bit(const uint64_t *v,uint64_t i,uint64_t n) {
    if(i>=n) return n;
    uint64_t w=i>>6,nw=(n+63)>>6,x=v[w]&(~UINT64_C(0)<<(i&63));
    while(!x) {if(++w==nw) return n;x=v[w];}
    uint64_t k=(w<<6)+(uint64_t)__builtin_ctzll(x);
    return k<n?k:n;
}

/* The first position >= i set in both v and h, or n. */
static inline uint64_t group_next_both(const uint64_t *v,const uint64_t *h,uint64_t i,uint64_t n) {
    HEX_GROEBNER_GROUP_HEADED_USED();
    if(i>=n) return n;
    uint64_t w=i>>6,nw=(n+63)>>6,x=v[w]&h[w]&(~UINT64_C(0)<<(i&63));
    while(!x) {if(++w==nw) return n;x=v[w]&h[w];}
    uint64_t k=(w<<6)+(uint64_t)__builtin_ctzll(x);
    return k<n?k:n;
}

static void group_xor_words(uint64_t *restrict d,const uint64_t *restrict s,uint64_t n) {
    for(uint64_t w=0;w<n;++w) d[w]^=s[w];
}
#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
__attribute__((target("avx512f")))
static void group_xor_words_avx512(uint64_t *restrict d,const uint64_t *restrict s,uint64_t n) {
    uint64_t w=0;
    for(;w+8<=n;w+=8)
        _mm512_storeu_si512((void *)(d+w),_mm512_xor_si512(_mm512_loadu_si512((const void *)(d+w)),
            _mm512_loadu_si512((const void *)(s+w))));
    for(;w<n;++w) d[w]^=s[w];
}
#endif
#if HEX_GROEBNER_AVX2
__attribute__((target("avx2")))
static void group_xor_words_avx2(uint64_t *restrict d,const uint64_t *restrict s,uint64_t n) {
    uint64_t w=0;
    for(;w+4<=n;w+=4)
        _mm256_storeu_si256((__m256i_u *)(d+w),_mm256_xor_si256(_mm256_loadu_si256((const __m256i_u *)(d+w)),
            _mm256_loadu_si256((const __m256i_u *)(s+w))));
    for(;w<n;++w) d[w]^=s[w];
}
#endif

/* The sparse scan of the remainder from its leading free position lead:
   every set bit with a target pivot applies it, the first without one is the
   leading column. Charges the scanned span and the applied pivot sizes. */
static int group_scan_dense(group_frame *f,matrix_context *c,uint64_t lead,uint64_t *last,
        uint64_t *leading,uint64_t *sugar) {
    uint64_t *v=f->vector,start=f->free[lead],updates=0,reductions=0;
    uint64_t cap=c->limits[5]<c->quantum?c->limits[5]:c->quantum;
    uint64_t room=c->stats[0]<cap?cap-c->stats[0]:0;
#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
    int wide=delayed_avx512_available();
#endif
#if HEX_GROEBNER_AVX2
    int avx2=hex_avx2_available();
#endif
    /* Once the leading column is known, set bits without a target pivot have
       no effect, so the scan visits only the headed bits. */
    const uint64_t *headed=f->headed;
    for(uint64_t k=group_next_bit(v,lead,f->nfree);k<f->nfree;
            k=*leading?group_next_both(v,headed,k+1,f->nfree):group_next_bit(v,k+1,f->nfree)) {
        uint32_t row=f->slot[k];
        if(!row) {if(!*leading) *leading=(uint64_t)f->free[k]+1;continue;}
        const delayed_pivot *pv=&f->stored_pivots[row-1];
        /* The sparse scan has charged at least the span through this column
           and every earlier update before it applies this pivot. */
        if(f->free[k]+1-start>room || pv->size>room-(f->free[k]+1-start) ||
           updates>room-(f->free[k]+1-start)-pv->size) return 0;
        if(pv->end>*last) *last=pv->end;
        if(pv->sugar>*sugar) *sugar=pv->sugar;
        updates+=pv->size;++reductions;
        /* The row is zero below its head word and beyond its final column.
           Pivots with fewer entries than words toggle their entries, so each
           application costs at most its charged size. */
        uint64_t from=k>>6,to=(f->index[pv->end]>>6)+1;
        if(pv->size<to-from) {
            for(uint64_t j=0;j<pv->size;++j) {
                uint64_t x=f->index[group_column(pv->columns,j)];
                v[x>>6]^=UINT64_C(1)<<(x&63);
            }
            continue;
        }
        const uint64_t *src=f->rows+(size_t)(row-1)*f->fwords;
#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
        if(wide) group_xor_words_avx512(v+from,src+from,to-from); else
#endif
#if HEX_GROEBNER_AVX2
        if(avx2) group_xor_words_avx2(v+from,src+from,to-from); else
#endif
        group_xor_words(v+from,src+from,to-from);
    }
    if(!matrix_work(c,*last+1-start) || !matrix_work(c,updates)) return 0;
    c->stats[6]+=reductions;
    return 1;
}

/* The gather of the reduced vector from free column col through last, with
   the sparse gather's charges; the vector is left unchanged. */
static lean_object *group_gather_dense(group_frame *f,matrix_context *c,uint64_t col,uint64_t last) {
    if(!matrix_work(c,last+1-col)) return NULL;
    uint64_t from=f->index[col],n=0;
    for(uint64_t w=from>>6;w<f->fwords;++w) n+=(uint64_t)__builtin_popcountll(f->vector[w]);
    if(!matrix_charge(&c->stats[2],n,c->limits[3]) || !matrix_bytes(c,n*(4+c->width))) return NULL;
    lean_object *cs=lean_alloc_sarray(1,(size_t)n*4,(size_t)n*4);
    lean_object *vs=lean_alloc_sarray(1,(size_t)n,(size_t)n);
    uint8_t *ids=lean_sarray_cptr(cs);
    memset(lean_sarray_cptr(vs),1,(size_t)n);
    uint64_t i=0;
    for(uint64_t k=group_next_bit(f->vector,from,f->nfree);k<f->nfree;
            k=group_next_bit(f->vector,k+1,f->nfree))
        matrix_write(ids+(size_t)(i++)*4,4,f->free[k]);
    return matrix_row(cs,vs);
}

/* Keep the vector, now an installed target pivot headed at free column col,
   for later targets, with its column list (owned by the installed row, which
   the frame keeps alive). */
static void group_store_dense(group_frame *f,const uint8_t *columns,uint64_t col,uint64_t size,
        uint64_t end,uint64_t sugar) {
    uint64_t row=f->stored++,k=f->index[col];
    memcpy(f->rows+(size_t)row*f->fwords,f->vector,(size_t)f->fwords*8);
    delayed_pivot pv={columns,NULL,size,end,sugar};
    f->stored_pivots[row]=pv;
    f->slot[k]=(uint32_t)(row+1);
    f->headed[k>>6]|=UINT64_C(1)<<(k&63);
}

static void group_clear_dense(group_frame *f) {
    memset(f->vector,0,(size_t)f->fwords*8);
}

/* Sparse F2 frames without known pivots. These are the back-substitution
   among a round's new pivots (`SymbolicMatrix.interreduce`), msolve's
   `interreduce_dense_matrix_gf2`: every target is reduced only by earlier
   target pivots, so the frame has no jobs, and its free columns are those of
   the targets' supports. They hold every remainder and target pivot, since
   each is a sum of targets. Each target is moved into the dense vector
   (group_load_dense) and finished exactly as a grouped F2 remainder whose
   known-pivot phase is empty: the scan from its first column applies the
   target pivots the sparse scan applies and charges the same span, updates,
   gather and installation, so rows and counters are the sequential frame's.
   The free-column maps, rows and vector are reserved against the packed-byte
   allowance like a grouped frame's dense remainders; a frame where they do
   not fit, and any failure, continue on the sequential sparse scan. */
__attribute__((noinline))
static int group_start_bare(group_frame *f,matrix_context *c,b_lean_obj_arg targets,uint64_t nt) {
    memset(f,0,sizeof(*f));
    atomic_init(&f->next,0);atomic_init(&f->done,0);atomic_init(&f->stop,0);
    if(!HEX_GROEBNER_GROUP_ENABLED || !HEX_GROEBNER_GROUP_DENSE || !c->sparse_binary ||
       c->rank || !c->columns) return 0;
    uint64_t cols=c->columns,nonempty=0,mwords=(cols+63)/64;
    for(uint64_t t=0;t<nt;++t) nonempty+=lean_sarray_size(lean_ctor_get(lean_array_cptr(targets)[t],0))!=0;
    if(nonempty<HEX_GROEBNER_GROUP_MIN_SPARSE_TARGETS) return 0;
    uint64_t *support=calloc((size_t)mwords,8);
    if(!support) return 0;
    for(uint64_t t=0;t<nt;++t) {
        lean_object *cs=lean_ctor_get(lean_array_cptr(targets)[t],0);
        const uint8_t *ids=lean_sarray_cptr(cs);
        for(uint64_t j=0,n=lean_sarray_size(cs)/4;j<n;++j) {
            uint64_t col=sparse_column(ids+4*j);
            support[col>>6]|=UINT64_C(1)<<(col&63);
        }
    }
    uint64_t nfree=0;
    for(uint64_t w=0;w<mwords;++w) nfree+=(uint64_t)__builtin_popcountll(support[w]);
    uint64_t fwords=(nfree+63)/64,capacity=nonempty<nfree?nonempty:nfree;
    uint64_t bytes=8*mwords+4*cols+8*nfree+(8*fwords+sizeof(delayed_pivot))*capacity+16*fwords+128;
    if(c->scratch>c->limits[4] || bytes>c->limits[4]-c->scratch ||
       c->stats[3]>c->limits[4]-c->scratch-bytes) {free(support);return 0;}
    f->nfree=nfree;f->fwords=fwords;f->capacity=capacity;f->columns=cols;f->binary=1;
    f->free=malloc((size_t)nfree*4);f->index=malloc((size_t)cols*4);
    f->slot=calloc((size_t)nfree,4);
    f->rows_raw=malloc((size_t)(8*fwords*capacity+64));
    f->vector_raw=calloc((size_t)(8*fwords+64),1);
    f->stored_pivots=malloc((size_t)(capacity?capacity:1)*sizeof(delayed_pivot));
    f->headed=calloc((size_t)(fwords?fwords:1),8);
    if(!f->free || !f->index || !f->slot || !f->rows_raw || !f->vector_raw || !f->stored_pivots ||
       !f->headed) {
        free(support);group_stop(f,c);return 0;
    }
    f->rows=(uint64_t *)(((uintptr_t)f->rows_raw+63)&~(uintptr_t)63);
    f->vector=(uint64_t *)(((uintptr_t)f->vector_raw+63)&~(uintptr_t)63);
    for(uint64_t col=0,k=0;col<cols;++col) {
        f->index[col]=(uint32_t)k;
        if((support[col>>6]>>(col&63))&1) f->free[k++]=(uint32_t)col;
    }
    free(support);
    f->dense=1;f->bytes=bytes;c->scratch+=bytes;
    HEX_GROEBNER_GROUP_BARE(nfree);
    return 1;
}

/* Move a target of a frame without known pivots into the zero dense vector.
   Returns the free position of its first column + 1. */
__attribute__((noinline))
static uint64_t group_load_dense(group_frame *f,const uint8_t *ids,uint64_t n) {
    uint64_t *v=f->vector;
    const uint32_t *index=f->index;
    for(uint64_t j=0;j<n;++j) {
        uint64_t k=index[sparse_column(ids+4*j)];
        v[k>>6]|=UINT64_C(1)<<(k&63);
    }
    HEX_GROEBNER_GROUP_DENSE_USED();
    return (uint64_t)index[sparse_column(ids)]+1;
}

#endif
