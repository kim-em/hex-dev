/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
#ifndef HEX_GROEBNER_SIGNATURE_H
#define HEX_GROEBNER_SIGNATURE_H

#if !defined(HEX_GROEBNER_NO_LEAN) || defined(HEX_GROEBNER_SIGNATURE_SELFTEST)
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include "row_valid.h"

/* Ordered elimination of signature-based F4; implements
   Native.Signature.stepPortable and bandPortable. Rows to be reduced are taken
   in bands of up to SIG_BAND rows, scattered into one interleaved u64
   accumulator (SIG_BAND words per column). Over an odd p < 2^16 bands have up
   to SIG_NARROW rows, and those of more than SIG_BAND rows use UInt16 lanes
   (sig_band16); over other p bands have up to SIG_WIDE rows, and those of
   more than SIG_BAND rows use u32 lanes (sig_band32); all three give bandPortable's results and counters for any band, so
   the choice is only a matter of speed. The band and group kernels are kept out of
   line, so that the step's loop compiles the same whichever it calls. Over an odd p < 2^16 the bands between rows
   that would set the pivot of their free leading column are also reduced
   together, as a group (sig_group16 and sig_group), with stepPortable's
   results and counters. Every pivot application adds (p-v)
   times the pivot's tail, subtracting big, the largest multiple of p below
   2^63, where the sum reaches it: entries stay below 2^63 and are reduced
   modulo p only when their column is read. Band rows are reduced by the
   leading terms of earlier band rows through the rel coefficients, applied
   where a column is read. The accumulator is zero between bands, since a scan
   clears every column from the band's first leading column to the last column
   a band row or an applied pivot reaches. */

static inline uint64_t sig_read(const uint8_t *p,unsigned w) {
    uint64_t out=0;
    for(unsigned i=0;i<w;++i) out|=(uint64_t)p[i]<<(8*i);
    return out;
}
static inline void sig_write(uint8_t *p,unsigned w,uint64_t x) {
    for(unsigned i=0;i<w;++i) p[i]=(uint8_t)(x>>(8*i));
}
static inline uint64_t sig_inverse(uint64_t p,uint64_t a) {
    uint64_t result=1,base=a%p,e=p-2;
    while(e) {if(e&1) result=result*base%p;base=base*base%p;e>>=1;}
    return result;
}
/* Whether 3 <= p < 2^32 is prime: Miller-Rabin to the bases 2, 7 and 61,
   which is exact below 4759123141. */
static int sig_prime(uint64_t p) {
    if(p<3 || p>UINT32_MAX || !(p&1)) return 0;
    if(p==7 || p==61) return 1;
    uint64_t d=p-1;unsigned r=0;
    while(!(d&1)) {d>>=1;++r;}
    static const uint64_t bases[3]={2,7,61};
    for(unsigned i=0;i<3;++i) {
        uint64_t x=1,b=bases[i]%p,e=d;
        while(e) {if(e&1) x=x*b%p;b=b*b%p;e>>=1;}
        if(x==1 || x==p-1) continue;
        unsigned j=1;
        for(;j<r;++j) {x=x*x%p;if(x==p-1) break;}
        if(j==r) return 0;
    }
    return 1;
}
/* sig_inverse(p,a) for a prime p < 2^32, by the extended Euclidean algorithm:
   a % p has a unique inverse when nonzero, and both give 0 when it is zero. */
static inline uint64_t sig_euclid(uint64_t p,uint64_t a) {
    uint32_t r0=(uint32_t)p,r1=(uint32_t)(a%p);
    int64_t t0=0,t1=1;
    while(r1) {
        uint32_t q=r0/r1,r=r0-q*r1;r0=r1;r1=r;
        int64_t t=t0-(int64_t)q*t1;t0=t1;t1=t;
    }
    return (uint64_t)(t0<0?t0+(int64_t)p:t0);
}

/* One pivot: u32 columns and u32 monic values, private copies or aliases. */
/* 32-bit words of rows, which may be Lean's byte storage read in place. */
#if defined(__GNUC__) || defined(__clang__)
typedef uint32_t __attribute__((may_alias)) sig_u32;
#else
typedef uint32_t sig_u32;
#endif
/* A pivot's values are u32 words, or u16 ones (vw = 2) read in place from a
   borrowed row of 2-byte coefficients (sig_keep). */
struct sig_pivot {const sig_u32 *col;const void *val;uint32_t n;uint8_t vw;};

struct sig_frame {
    uint64_t p,big,columns;unsigned w;
    uint32_t *slot;           /* pivot index + 1 per column */
    struct sig_pivot *piv;size_t npiv,cap;
    uint64_t *dense;
    uint32_t *ocol,*oval;     /* one row's output */
    void **owned;size_t nowned,capowned;
    uint8_t *at,*end;         /* free part of the current chunk (`sig_words`) */
    int prime;                /* sig_prime(p) */
};

/* sig_inverse(p,a), by sig_euclid when p is prime. */
static inline uint64_t sig_inv(const struct sig_frame *f,uint64_t a) {
    return f->prime?sig_euclid(f->p,a):sig_inverse(f->p,a);
}

static int sig_own(struct sig_frame *f,void *x) {
    if(!x) return 0;
    if(f->nowned==f->capowned) {
        size_t cap=f->capowned?2*f->capowned:64;
        void **o=realloc(f->owned,cap*sizeof(void*));
        if(!o) {free(x);return 0;}
        f->owned=o;f->capowned=cap;
    }
    f->owned[f->nowned++]=x;
    return 1;
}
static void sig_release(struct sig_frame *f) {
    for(size_t i=0;i<f->nowned;++i) free(f->owned[i]);
    free(f->owned);free(f->slot);free(f->piv);free(f->dense);free(f->ocol);free(f->oval);
}
static int sig_pushw(struct sig_frame *f,const sig_u32 *col,const void *val,uint32_t n,uint8_t vw) {
    if(f->npiv==f->cap) {
        size_t cap=f->cap?2*f->cap:256;
        struct sig_pivot *q=realloc(f->piv,cap*sizeof *q);
        if(!q) return 0;
        f->piv=q;f->cap=cap;
    }
    f->piv[f->npiv++]=(struct sig_pivot){col,val,n,vw};
    return 1;
}
static int sig_push(struct sig_frame *f,const sig_u32 *col,const sig_u32 *val,uint32_t n) {
    return sig_pushw(f,col,val,n,4);
}

/* Whether a packed row is canonical; on success copies it to u32 words when
   col/val are given. The width is a constant in each instance. */
static inline int sig_canonical_w(const struct sig_frame *f,const uint8_t *cs,size_t n,
        const uint8_t *vs,unsigned w,uint32_t *col,uint32_t *val) {
    uint64_t previous=0;
    const uint64_t columns=f->columns,p=f->p;
    for(size_t i=0;i<n;++i) {
        uint32_t c32;uint64_t v;
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
        memcpy(&c32,cs+4*i,4);
        if(w==4) {uint32_t v32;memcpy(&v32,vs+4*i,4);v=v32;}
        else if(w==2) {uint16_t v16;memcpy(&v16,vs+2*i,2);v=v16;}
        else v=vs[i];
#else
        c32=(uint32_t)sig_read(cs+4*i,4);v=sig_read(vs+w*i,w);
#endif
        uint64_t c=c32;
        if(c>=columns || (i && c<=previous) || !v || v>=p) return 0;
        previous=c;
        if(col) col[i]=c32;
        if(val) val[i]=(uint32_t)v;
    }
    return 1;
}
/* Out of line, as GCC already kept it, so its callers compile the same. */
#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
static int sig_canonical(const struct sig_frame *f,const uint8_t *cs,size_t cb,
        const uint8_t *vs,size_t vb,uint32_t *col,uint32_t *val) {
    if(cb%4) return 0;
    size_t n=cb/4;
    if(vb!=n*f->w || n>f->columns) return 0;
#if HEX_GROEBNER_ROW_VALID_AVX512
    /* The same check as sig_canonical_w, then the same copies. */
    if(row_valid_available()) {
        unsigned w=f->w==4?4:f->w==2?2:1;
        if(!row_valid_avx512(cs,vs,n,w,f->columns,f->p)) return 0;
        if(col) memcpy(col,cs,n*4);
        if(val) {
            if(w==4) memcpy(val,vs,n*4);
            else if(w==2) for(size_t i=0;i<n;++i) {uint16_t v;memcpy(&v,vs+2*i,2);val[i]=v;}
            else for(size_t i=0;i<n;++i) val[i]=vs[i];
        }
        return 1;
    }
#endif
    switch(f->w) {
        case 4: return sig_canonical_w(f,cs,n,vs,4,col,val);
        case 2: return sig_canonical_w(f,cs,n,vs,2,col,val);
        default: return sig_canonical_w(f,cs,n,vs,1,col,val);
    }
}

#ifdef HEX_GROEBNER_NO_LEAN
#define sig_oom() abort()
#else
#define sig_oom() lean_internal_panic_out_of_memory()
#endif


#define SIG_BAND 8

/* Zeroed band memory of n words, a column of the band to a cache line where
   C11 aligned_alloc is available; freed by free(). */
static uint64_t *sig_alloc_band(size_t n) {
#if !defined(_WIN32) && defined(__STDC_VERSION__) && __STDC_VERSION__>=201112L
    size_t bytes=(n*8+63)/64*64;
    uint64_t *bd=aligned_alloc(64,bytes);
    if(bd) {memset(bd,0,bytes);return bd;}
#endif
    return calloc(n,8);
}
/* Subtract m[b] times the tail of the pivot from the interleaved band rows. */
static void sig_band_sub_scalar(uint64_t *restrict bd,const struct sig_pivot *pv,
        const uint32_t *m,uint64_t big) {
    const sig_u32 *c=pv->col;
    if(pv->vw==2) {const uint16_t *v=(const uint16_t *)pv->val;
        for(uint32_t j=1;j<pv->n;++j) {
            uint64_t *y=bd+(size_t)c[j]*SIG_BAND;uint64_t f=v[j];
            for(unsigned b=0;b<SIG_BAND;++b) {uint64_t t=y[b]+m[b]*f;y[b]=t>=big?t-big:t;}
        }
    } else {const sig_u32 *v=(const sig_u32 *)pv->val;
        for(uint32_t j=1;j<pv->n;++j) {
            uint64_t *y=bd+(size_t)c[j]*SIG_BAND;uint64_t f=v[j];
            for(unsigned b=0;b<SIG_BAND;++b) {uint64_t t=y[b]+m[b]*f;y[b]=t>=big?t-big:t;}
        }
    }
}
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
__attribute__((target("avx512f")))
static void sig_band_sub_avx512(uint64_t *restrict bd,const struct sig_pivot *pv,
        const uint32_t *m,uint64_t big) {
    const sig_u32 *c=pv->col;
    if(pv->vw==2) {const uint16_t *v=(const uint16_t *)pv->val;
        const __m512i mv=_mm512_cvtepu32_epi64(_mm256_loadu_si256((const __m256i *)m));
        const __m512i bv=_mm512_set1_epi64((long long)big);
        for(uint32_t j=1;j<pv->n;++j) {
            uint64_t *y=bd+(size_t)c[j]*SIG_BAND;
            __m512i t=_mm512_add_epi64(_mm512_loadu_si512((const void *)y),
                _mm512_mul_epu32(mv,_mm512_set1_epi64((long long)v[j])));
            __mmask8 o=_mm512_cmpge_epu64_mask(t,bv);
            _mm512_storeu_si512((void *)y,_mm512_mask_sub_epi64(t,o,t,bv));
        }
    } else {const sig_u32 *v=(const sig_u32 *)pv->val;
        const __m512i mv=_mm512_cvtepu32_epi64(_mm256_loadu_si256((const __m256i *)m));
        const __m512i bv=_mm512_set1_epi64((long long)big);
        for(uint32_t j=1;j<pv->n;++j) {
            uint64_t *y=bd+(size_t)c[j]*SIG_BAND;
            __m512i t=_mm512_add_epi64(_mm512_loadu_si512((const void *)y),
                _mm512_mul_epu32(mv,_mm512_set1_epi64((long long)v[j])));
            __mmask8 o=_mm512_cmpge_epu64_mask(t,bv);
            _mm512_storeu_si512((void *)y,_mm512_mask_sub_epi64(t,o,t,bv));
        }
    }
}
/* __builtin_cpu_supports reads the feature word the runtime initialises
   before main, so concurrent calls share no mutable state. */
static int sig_has_avx512(void) {
#ifdef HEX_GROEBNER_NO_AVX512
    return 0;
#else
    return __builtin_cpu_supports("avx512f")?1:0;
#endif
}
#else
static int sig_has_avx512(void) {return 0;}
#define sig_band_sub_avx512 sig_band_sub_scalar
#endif
static inline void sig_band_sub_one(uint64_t *restrict bd,const struct sig_pivot *pv,
        unsigned b,uint64_t m,uint64_t big) {
    const sig_u32 *c=pv->col;
    if(pv->vw==2) {const uint16_t *v=(const uint16_t *)pv->val;
        for(uint32_t j=1;j<pv->n;++j) {
            uint64_t *y=bd+(size_t)c[j]*SIG_BAND+b;uint64_t t=*y+m*v[j];*y=t>=big?t-big:t;
        }
    } else {const sig_u32 *v=(const sig_u32 *)pv->val;
        for(uint32_t j=1;j<pv->n;++j) {
            uint64_t *y=bd+(size_t)c[j]*SIG_BAND+b;uint64_t t=*y+m*v[j];*y=t>=big?t-big:t;
        }
    }
}

/* Reduce the band rows g[0..nb) together, each as if one after the other: by
   the pivots and by the band rows before it. A column without pivot taken as
   the leading column of an earlier band row reduces the later rows through
   rel, applied lazily where their entries are read. Outputs go to oc/ov. */
__attribute__((noinline))
static void sig_band(struct sig_frame *f,uint64_t *bd,const sig_u32 *const *bc,
        const sig_u32 *const *bv,const uint32_t *bn,unsigned nb,uint32_t **oc,uint32_t **ov,
        uint32_t *on,uint64_t *work,uint64_t *reductions,uint64_t *subs,int avx) {
    const uint64_t p=f->p,big=f->big;
    uint64_t from=f->columns,last=0;
    uint64_t rel[SIG_BAND][SIG_BAND],e[SIG_BAND],inv[SIG_BAND];
    uint64_t lead[SIG_BAND];
    memset(rel,0,sizeof rel);
    for(unsigned b=0;b<nb;++b) {
        for(uint32_t i=0;i<bn[b];++i) bd[(size_t)bc[b][i]*SIG_BAND+b]=bv[b][i];
        if(bc[b][0]<from) from=bc[b][0];
        if(bc[b][bn[b]-1]>last) last=bc[b][bn[b]-1];
        on[b]=0;lead[b]=UINT64_MAX;e[b]=0;
    }
    for(uint64_t k=from;k<=last;++k) {
        uint64_t *x=bd+(size_t)k*SIG_BAND;
        uint64_t any=x[0]|x[1]|x[2]|x[3]|x[4]|x[5]|x[6]|x[7];
        if(!any) continue;
        uint32_t s=f->slot[k];
        if(s) {
            uint32_t m[SIG_BAND];unsigned nz=0,one=0;
            for(unsigned b=0;b<SIG_BAND;++b) {
                uint64_t v=x[b]%p;x[b]=0;
                m[b]=v?(uint32_t)(p-v):0;
                if(v) {++nz;one=b;}
            }
            if(!nz) continue;
            const struct sig_pivot *pv=&f->piv[s-1];
            if(nz==1) sig_band_sub_one(bd,pv,one,m[one],big);
            else if(avx) sig_band_sub_avx512(bd,pv,m,big);
            else sig_band_sub_scalar(bd,pv,m,big);
            *work+=(uint64_t)pv->n*nz;*subs+=(uint64_t)pv->n*nz;*reductions+=nz;
            if(pv->col[pv->n-1]>last) last=pv->col[pv->n-1];
            continue;
        }
        unsigned owner=SIG_BAND;
        for(unsigned b=0;b<nb;++b) {
            /* x[b] - sum rel[b][a]*e[a], kept below big: each term big - t
               is below 2^63 and t = rel*e < 2^62, so one division ends it. */
            uint64_t acc=x[b];x[b]=0;
            for(unsigned a=0;a<b;++a)
                if(rel[b][a] && e[a]) {
                    acc+=big-rel[b][a]*e[a];acc=acc>=big?acc-big:acc;++*work;
                }
            uint64_t v=acc%p;
            if(v && owner<b) {rel[b][owner]=v*inv[owner]%p;v=0;++*reductions;}
            else if(v && lead[b]==UINT64_MAX) {lead[b]=k;owner=b;inv[b]=sig_inv(f,v);}
            e[b]=v;
            if(v) {oc[b][on[b]]=(uint32_t)k;ov[b][on[b]++]=(uint32_t)v;}
        }
        for(unsigned b=nb;b<SIG_BAND;++b) x[b]=0;
    }
    *work+=last+1-from;
}


/* The first column from k to last whose 64-byte cell of the band bd is
   nonzero, or last+1; vector when vec (AVX-512F). */
static inline uint64_t sig_next_scalar(const uint8_t *bd,uint64_t k,uint64_t last) {
    for(;k<=last;++k) {
        uint64_t w8[8];memcpy(w8,bd+64*k,64);
        if(w8[0]|w8[1]|w8[2]|w8[3]|w8[4]|w8[5]|w8[6]|w8[7]) break;
    }
    return k;
}
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
__attribute__((target("avx512f")))
static uint64_t sig_next_avx512(const uint8_t *bd,uint64_t k,uint64_t last) {
    for(;k+1<=last;k+=2) {
        __m512i x=_mm512_load_si512((const void *)(bd+64*k)),y=_mm512_load_si512((const void *)(bd+64*k+64));
        if(_mm512_test_epi64_mask(x,x)) return k;
        if(_mm512_test_epi64_mask(y,y)) return k+1;
    }
    if(k<=last) {
        __m512i x=_mm512_load_si512((const void *)(bd+64*k));
        if(!_mm512_test_epi64_mask(x,x)) ++k;
    }
    return k;
}
#else
#define sig_next_avx512 sig_next_scalar
#endif
static inline uint64_t sig_next(const void *bd,uint64_t k,uint64_t last,int vec) {
    return vec?sig_next_avx512((const uint8_t *)bd,k,last):sig_next_scalar((const uint8_t *)bd,k,last);
}

/* Bands over odd p < 2^16 (Native.Signature.bandRows p = 32): up to SIG_NARROW
   rows in UInt16 lanes of canonical residues, a 64-byte column per cache line,
   so one 512-bit operation updates every band row at a pivot entry. A pivot
   application subtracts v[b] times the pivot's tail from lane b by
   Montgomery's method with R = 2^16, as matrix_group.h's narrow lanes: with
   pi = p^-1 mod R and m = v*R mod p, the product T = m*c of canonical m and c
   is below p^2, u = (T*pi) mod R makes T - u*p divisible by R, and its
   quotient hi(T) - hi(u*p), both halves below p, plus p when negative, is
   v*c mod p. The UInt16 difference t - prod of canonical t and prod wraps
   exactly when t < prod, and adding p then gives t - prod + p in (0,p). Every
   cell therefore stays canonical; m itself is the Montgomery product of v and
   R^2 mod p. Any odd p is invertible modulo R, so the arithmetic is exact for
   composite odd p as well. Bands of more than 16 rows with AVX-512BW over
   p < 2^15 instead keep cells in [0,2p) and update them by Shoup's method
   (sig_sub16_lazy), which needs no inverse; sig_band16 reduces a cell to
   [0,p) whenever it reads it. */
#define SIG_NARROW 32
static inline uint32_t sig_mont(uint32_t a,uint32_t c,uint32_t p,uint32_t pi) {
    uint32_t x=a*c,u=(uint16_t)((x&0xffffu)*pi);
    uint32_t h=x>>16,b=(u*p)>>16;
    return h>=b?h-b:h+p-b;
}
static void sig_sub16_scalar(uint16_t *restrict bd,const struct sig_pivot *pv,
        const uint16_t *m,uint32_t p,uint32_t pi) {
    unsigned lanes[SIG_NARROW],active=0;
    for(unsigned r=0;r<SIG_NARROW;++r) if(m[r]) lanes[active++]=r;
    const sig_u32 *c=pv->col;
    if(pv->vw==2) {const uint16_t *v=(const uint16_t *)pv->val;
        for(uint32_t j=1;j<pv->n;++j) {
            uint16_t *t=bd+(size_t)c[j]*SIG_NARROW;uint32_t cf=v[j];
            for(unsigned k=0;k<active;++k) {
                unsigned r=lanes[k];uint32_t prod=sig_mont(m[r],cf,p,pi);
                t[r]=(uint16_t)(t[r]>=prod?t[r]-prod:t[r]+p-prod);
            }
        }
    } else {const sig_u32 *v=(const sig_u32 *)pv->val;
        for(uint32_t j=1;j<pv->n;++j) {
            uint16_t *t=bd+(size_t)c[j]*SIG_NARROW;uint32_t cf=v[j];
            for(unsigned k=0;k<active;++k) {
                unsigned r=lanes[k];uint32_t prod=sig_mont(m[r],cf,p,pi);
                t[r]=(uint16_t)(t[r]>=prod?t[r]-prod:t[r]+p-prod);
            }
        }
    }
}
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
__attribute__((target("avx512f,avx512bw")))
static void sig_sub16_avx512(uint16_t *restrict bd,const struct sig_pivot *pv,
        const uint16_t *m,uint32_t p,uint32_t pi) {
    const __m512i pv32=_mm512_set1_epi16((short)p),piv=_mm512_set1_epi16((short)pi);
    const __m512i mv=_mm512_loadu_si512((const void *)m);
    const sig_u32 *c=pv->col;
    if(pv->vw==2) {const uint16_t *v=(const uint16_t *)pv->val;
        for(uint32_t j=1;j<pv->n;++j) {
            uint16_t *t=bd+(size_t)c[j]*SIG_NARROW;
            __m512i cv=_mm512_set1_epi16((short)v[j]);
            __m512i hv=_mm512_mulhi_epu16(mv,cv);
            __m512i bv=_mm512_mulhi_epu16(_mm512_mullo_epi16(_mm512_mullo_epi16(mv,cv),piv),pv32);
            __m512i prod=_mm512_sub_epi16(hv,bv);
            prod=_mm512_mask_add_epi16(prod,_mm512_cmplt_epu16_mask(hv,bv),prod,pv32);
            __m512i x=_mm512_load_si512((const void *)t);
            __m512i y=_mm512_sub_epi16(x,prod);
            y=_mm512_mask_add_epi16(y,_mm512_cmplt_epu16_mask(x,prod),y,pv32);
            _mm512_store_si512((void *)t,y);
        }
    } else {const sig_u32 *v=(const sig_u32 *)pv->val;
        for(uint32_t j=1;j<pv->n;++j) {
            uint16_t *t=bd+(size_t)c[j]*SIG_NARROW;
            __m512i cv=_mm512_set1_epi16((short)v[j]);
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
}
/* Shoup's method on lazy cells, for p < 2^15 so that 2p < 2^16: with
   a = v canonical and m = floor(a*2^16/p), q = floor(m*c/2^16) gives
   a*c-q*p in [0,2p), exact as a wrapping UInt16 difference. A cell t in
   [0,2p) becomes t-prod, plus 2p when the difference wraps, again in
   [0,2p). Two entries per iteration keep two independent chains in flight. */
__attribute__((target("avx512f,avx512bw"),always_inline))
static inline __m512i sig_shoup16(__m512i x,__m512i av,__m512i mv,__m512i pv,__m512i p2,uint32_t cf) {
    __m512i cv=_mm512_set1_epi16((short)cf);
    __m512i prod=_mm512_sub_epi16(_mm512_mullo_epi16(av,cv),_mm512_mullo_epi16(_mm512_mulhi_epu16(mv,cv),pv));
    /* The all-lanes masked subtraction keeps GCC from reassociating
       x-(a*c-q*p) into (x-a*c)+q*p, which costs one more vector operation. */
    __m512i d=_mm512_maskz_sub_epi16((__mmask32)-1,x,prod);
    return _mm512_mask_add_epi16(d,_mm512_cmplt_epu16_mask(x,prod),d,p2);
}
__attribute__((target("avx512f,avx512bw")))
static void sig_sub16_lazy(uint16_t *restrict bd,const struct sig_pivot *pv,
        const uint16_t *a,const uint16_t *m,uint32_t p) {
    const __m512i pv16=_mm512_set1_epi16((short)p),p2=_mm512_set1_epi16((short)(2*p));
    const __m512i av=_mm512_load_si512((const void *)a),mv=_mm512_load_si512((const void *)m);
    const sig_u32 *c=pv->col;
    if(pv->vw==2) {const uint16_t *v=(const uint16_t *)pv->val;
        char *base=(char *)bd;
        uint32_t j=1;
        for(;j+1<pv->n;j+=2) {
            __m512i *t0=(__m512i *)(base+((size_t)c[j]<<6)),*t1=(__m512i *)(base+((size_t)c[j+1]<<6));
            __m512i x0=_mm512_load_si512((const void *)t0),x1=_mm512_load_si512((const void *)t1);
            __m512i y0=sig_shoup16(x0,av,mv,pv16,p2,v[j]),y1=sig_shoup16(x1,av,mv,pv16,p2,v[j+1]);
            _mm512_store_si512((void *)t0,y0);_mm512_store_si512((void *)t1,y1);
        }
        if(j<pv->n) {
            __m512i *t0=(__m512i *)(base+((size_t)c[j]<<6));
            _mm512_store_si512((void *)t0,sig_shoup16(_mm512_load_si512((const void *)t0),av,mv,pv16,p2,v[j]));
        }
    } else {const sig_u32 *v=(const sig_u32 *)pv->val;
        char *base=(char *)bd;
        uint32_t j=1;
        for(;j+1<pv->n;j+=2) {
            __m512i *t0=(__m512i *)(base+((size_t)c[j]<<6)),*t1=(__m512i *)(base+((size_t)c[j+1]<<6));
            __m512i x0=_mm512_load_si512((const void *)t0),x1=_mm512_load_si512((const void *)t1);
            __m512i y0=sig_shoup16(x0,av,mv,pv16,p2,v[j]),y1=sig_shoup16(x1,av,mv,pv16,p2,v[j+1]);
            _mm512_store_si512((void *)t0,y0);_mm512_store_si512((void *)t1,y1);
        }
        if(j<pv->n) {
            __m512i *t0=(__m512i *)(base+((size_t)c[j]<<6));
            _mm512_store_si512((void *)t0,sig_shoup16(_mm512_load_si512((const void *)t0),av,mv,pv16,p2,v[j]));
        }
    }
}
/* The lanes of a pivot column: their residues (lazy cells reduced by
   min(x,x-lp)) into a, the cell cleared, and the multipliers into m, Shoup's
   floor(a*2^16/p) when lazy with two or more nonzero lanes and
   Montgomery's otherwise. With
   s = floor(2^48/p)+1, floor(a*s/2^32) = floor(a*2^16/p) as in
   matrix_group.h's group_head16. Returns the mask of nonzero lanes. */
__attribute__((target("avx512f,avx512bw")))
static uint32_t sig_head16(uint16_t *cell,uint32_t p,uint32_t lp,int lazy,uint64_t s,uint32_t r2,uint32_t pi,
        uint16_t *a,uint16_t *m) {
    const __m512i pv=_mm512_set1_epi16((short)p);
    __m512i x=_mm512_load_si512((const void *)cell);
    if(lp) x=_mm512_min_epu16(x,_mm512_sub_epi16(x,pv));
    __mmask32 nz=_mm512_test_epi16_mask(x,x);
    _mm512_store_si512((void *)cell,_mm512_setzero_si512());
    _mm512_store_si512((void *)a,x);
    if(!nz) return 0;
    if(lazy && (nz&(nz-1))) {
        const __m512i hi=_mm512_set1_epi64((long long)(s>>32)),lo=_mm512_set1_epi64((long long)(uint32_t)s);
        for(unsigned q=0;q<4;++q) {
            __m512i w=_mm512_cvtepu16_epi64(_mm_load_si128((const __m128i *)(a+8*q)));
            __m512i r=_mm512_add_epi64(_mm512_mul_epu32(w,hi),_mm512_srli_epi64(_mm512_mul_epu32(w,lo),32));
            _mm_store_si128((__m128i *)(m+8*q),_mm512_cvtepi64_epi16(r));
        }
    } else {
        const __m512i cv=_mm512_set1_epi16((short)r2),piv=_mm512_set1_epi16((short)pi);
        __m512i h=_mm512_mulhi_epu16(x,cv);
        __m512i b=_mm512_mulhi_epu16(_mm512_mullo_epi16(_mm512_mullo_epi16(x,cv),piv),pv);
        __m512i d=_mm512_sub_epi16(h,b);
        _mm512_store_si512((void *)m,_mm512_mask_add_epi16(d,_mm512_cmplt_epu16_mask(h,b),d,pv));
    }
    return (uint32_t)nz;
}
/* The residues of a free column's cells (lazy ones reduced by min(x,x-lp))
   into a, the cell cleared; returns the mask of nonzero lanes. */
__attribute__((target("avx512f,avx512bw")))
static uint32_t sig_cell16(uint16_t *cell,uint32_t p,uint32_t lp,uint16_t *a) {
    __m512i x=_mm512_load_si512((const void *)cell);
    if(lp) x=_mm512_min_epu16(x,_mm512_sub_epi16(x,_mm512_set1_epi16((short)p)));
    _mm512_store_si512((void *)cell,_mm512_setzero_si512());
    _mm512_store_si512((void *)a,x);
    return (uint32_t)_mm512_test_epi16_mask(x,x);
}
__attribute__((target("avx2")))
/* The first 16*halves lanes; the others must have m[b] = 0. */
static void sig_sub16_avx2(uint16_t *restrict bd,const struct sig_pivot *pv,
        const uint16_t *m,uint32_t p,uint32_t pi,unsigned halves) {
    const __m256i pv16=_mm256_set1_epi16((short)p),piv=_mm256_set1_epi16((short)pi);
    __m256i mv[2];
    for(unsigned h=0;h<2;++h) mv[h]=_mm256_loadu_si256((const __m256i_u *)(m+16*h));
    const sig_u32 *c=pv->col;
    if(pv->vw==2) {const uint16_t *v=(const uint16_t *)pv->val;
        for(uint32_t j=1;j<pv->n;++j) {
            uint16_t *t=bd+(size_t)c[j]*SIG_NARROW;
            __m256i cv=_mm256_set1_epi16((short)v[j]);
            for(unsigned h=0;h<halves;++h) {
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
    } else {const sig_u32 *v=(const sig_u32 *)pv->val;
        for(uint32_t j=1;j<pv->n;++j) {
            uint16_t *t=bd+(size_t)c[j]*SIG_NARROW;
            __m256i cv=_mm256_set1_epi16((short)v[j]);
            for(unsigned h=0;h<halves;++h) {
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
}
/* The narrow kernel: 2 with AVX-512BW, 1 with AVX2, 0 for the scalar one;
   HEX_GROEBNER_NO_AVX512 and HEX_GROEBNER_NO_AVX2 restrict it as for the
   matrix kernels. */
static int sig_narrow_simd(void) {
#ifdef HEX_GROEBNER_NO_AVX2
    return 0;
#else
#ifndef HEX_GROEBNER_NO_AVX512
    if(__builtin_cpu_supports("avx512f") && __builtin_cpu_supports("avx512bw")) return 2;
#endif
    return __builtin_cpu_supports("avx2")?1:0;
#endif
}
#else
static int sig_narrow_simd(void) {return 0;}
#define sig_sub16_avx512 sig_sub16_scalar
#define sig_sub16_avx2(bd,pv,m,p,pi,halves) sig_sub16_scalar(bd,pv,m,p,pi)
#define sig_sub16_lazy(bd,pv,a,m,p) ((void)(a),(void)(m))
#define sig_head16(cell,p,lp,lazy,s,r2,pi,a,m) 0u
#define sig_cell16(cell,p,lp,a) 0u
#endif

/* sig_band on UInt16 lanes for odd p < 2^16 and nb <= SIG_NARROW: the same
   reductions, outputs and counters as Native.Signature.bandPortable. pi is
   p^-1 mod 2^16 and r2 = 2^32 mod p; simd selects the kernel
   (sig_narrow_simd). The accumulator is zero again on return. */
__attribute__((noinline))
static void sig_band16(struct sig_frame *f,uint16_t *bd,const sig_u32 *const *bc,
        const sig_u32 *const *bv,const uint32_t *bn,unsigned nb,uint32_t **oc,uint32_t **ov,
        uint32_t *on,uint64_t *work,uint64_t *reductions,uint64_t *subs,int simd,uint32_t pi,uint32_t r2) {
    const uint32_t p=(uint32_t)f->p;
    uint64_t from=f->columns,last=0;
    uint32_t rel[SIG_NARROW][SIG_NARROW],e[SIG_NARROW],inv[SIG_NARROW];
    uint64_t lead[SIG_NARROW];
    /* Lazy cells in [0,2p) with the AVX-512 kernel and p < 2^15 (every kernel
       keeps them there: a Montgomery product is canonical), read as
       min(x,x-p), which is x for x < p since then x-p wraps above x. */
    const int lazy=simd==2 && nb>16 && p<32768;
    const uint32_t lp=lazy?p:0;
    const uint64_t shoup=(UINT64_C(1)<<48)/p+1;
    /* Multipliers of the current pivot column, and its residues for the
       lazy kernel; rows nb.. stay zero. */
    uint16_t m[SIG_NARROW] __attribute__((aligned(64)));
    uint16_t a[SIG_NARROW] __attribute__((aligned(64)));
    uint32_t rm[SIG_NARROW],rany=0;
    memset(rel,0,sizeof rel);memset(m,0,sizeof m);memset(a,0,sizeof a);memset(rm,0,sizeof rm);
    for(unsigned b=0;b<nb;++b) {
        for(uint32_t i=0;i<bn[b];++i) bd[(size_t)bc[b][i]*SIG_NARROW+b]=(uint16_t)bv[b][i];
        if(bc[b][0]<from) from=bc[b][0];
        if(bc[b][bn[b]-1]>last) last=bc[b][bn[b]-1];
        on[b]=0;lead[b]=UINT64_MAX;e[b]=0;
    }
    for(uint64_t k=from;k<=last;++k) {
        k=sig_next(bd,k,last,simd==2);
        if(k>last) break;
        uint16_t *x=bd+(size_t)k*SIG_NARROW;
        uint32_t s=f->slot[k];
        if(s) {
            unsigned nz=0,one=0;
            if(simd==2 && nb>16) {
                /* The same residues, multipliers and cleared cell as the loop below. */
                uint32_t mask=sig_head16(x,p,lp,lazy,shoup,r2,pi,a,m);
                nz=(unsigned)__builtin_popcount(mask);one=mask?(unsigned)__builtin_ctz(mask):0;
            } else {
                for(unsigned b=0;b<nb;++b) {
                    uint32_t v=x[b],y=v-lp;x[b]=0;
                    v=y<v?y:v;a[b]=(uint16_t)v;
                    if(v) {++nz;one=b;}
                }
                for(unsigned b=0;b<nb;++b) m[b]=a[b]?(uint16_t)sig_mont(a[b],r2,p,pi):0;
            }
            /* Only lazy cells equal to p, which are zero. */
            if(!nz) continue;
            const int shoup_kernel=lazy && nz>1;
            const struct sig_pivot *pv=&f->piv[s-1];
            if(nz==1) {
                const sig_u32 *c=pv->col;
                if(pv->vw==2) {const uint16_t *w=(const uint16_t *)pv->val;uint32_t mm=m[one];
                    for(uint32_t j=1;j<pv->n;++j) {
                        uint16_t *t=bd+(size_t)c[j]*SIG_NARROW+one;uint32_t prod=sig_mont(mm,w[j],p,pi);
                        *t=(uint16_t)(*t>=prod?*t-prod:*t+p-prod);
                    }
                } else {const sig_u32 *w=(const sig_u32 *)pv->val;uint32_t mm=m[one];
                    for(uint32_t j=1;j<pv->n;++j) {
                        uint16_t *t=bd+(size_t)c[j]*SIG_NARROW+one;uint32_t prod=sig_mont(mm,w[j],p,pi);
                        *t=(uint16_t)(*t>=prod?*t-prod:*t+p-prod);
                    }
                }
            }
            /* Rows nb.. are zero; up to 16 rows fit one 256-bit half. */
            else if(shoup_kernel) sig_sub16_lazy(bd,pv,a,m,p);
            else if(simd==2 && nb>16) sig_sub16_avx512(bd,pv,m,p,pi);
            else if(simd) sig_sub16_avx2(bd,pv,m,p,pi,nb>16?2:1);
            else sig_sub16_scalar(bd,pv,m,p,pi);
            *work+=(uint64_t)pv->n*nz;*subs+=(uint64_t)pv->n*nz;*reductions+=nz;
            if(pv->col[pv->n-1]>last) last=pv->col[pv->n-1];
            continue;
        }
        /* The terms rel[b][a]*e[a] with both factors nonzero, for a in the
           mask rm[b] of rows with rel[b][a] != 0 and em of the rows a < b
           with e[a] != 0 at this column, each one unit of work. Residues
           are below 2^16, so a product fits 32 bits. */
        unsigned owner=SIG_NARROW;
        uint32_t em=0,live=0;
        /* Only rows with a nonzero cell or a nonzero rel take part. */
        if(simd==2) live=sig_cell16(x,p,lp,a);
        else for(unsigned b=0;b<nb;++b) {
            uint32_t v=x[b],y=v-lp;x[b]=0;
            v=y<v?y:v;a[b]=(uint16_t)v;
            if(v) live|=UINT32_C(1)<<b;
        }
        for(uint32_t lv=live|rany;lv;lv&=lv-1) {
            unsigned b=(unsigned)__builtin_ctz(lv);
            uint32_t acc=a[b],q=rm[b]&em;
            if(!acc && !q) continue;
            for(;q;q&=q-1) {
                unsigned a=(unsigned)__builtin_ctz(q);
                uint32_t t=rel[b][a]*e[a]%p;
                acc=acc>=t?acc-t:acc+p-t;++*work;
            }
            uint32_t v=acc;
            if(v && owner<b) {
                /* Zero only for a composite p, where the inverse is no inverse. */
                rel[b][owner]=v*inv[owner]%p;v=0;++*reductions;
                if(rel[b][owner]) {rm[b]|=UINT32_C(1)<<owner;rany|=UINT32_C(1)<<b;}
            }
            else if(v && lead[b]==UINT64_MAX) {lead[b]=k;owner=b;inv[b]=(uint32_t)sig_inv(f,v);}
            e[b]=v;
            if(v) {em|=UINT32_C(1)<<b;oc[b][on[b]]=(uint32_t)k;ov[b][on[b]++]=v;}
        }
    }
    *work+=last+1-from;
}

/* Bands over p >= 2^16, or even p (Native.Signature.bandRows p = 16): up to
   SIG_WIDE rows in u32 lanes, a 64-byte column per cache line. Cells are lazy
   residues in [0,2p), which fits u32 since p < 2^31, and are reduced to
   [0,p) by one conditional subtraction where a column is read. A pivot
   application subtracts a[b] times the pivot's tail from lane b by Shoup's
   method: with m = floor(a*2^32/p) for canonical a, q = floor(m*c/2^32)
   gives prod = a*c - q*p in [0,2p), exact as a wrapping u32 difference. A
   cell t in [0,2p) becomes t - prod, plus 2p when the difference wraps,
   again in [0,2p). The method needs no inverse of p, so it is exact for
   composite p as well. */
#define SIG_WIDE 16
/* floor(a*2^32/p) for canonical a, with pinv = floor((2^64-1)/p). */
static inline uint32_t sig_shoup32(uint64_t a,uint64_t p,uint64_t pinv) {
    uint64_t x=a<<32;
#if defined(__SIZEOF_INT128__) && !defined(HEX_GROEBNER_NO_UINT128)
    uint64_t q=(uint64_t)(((unsigned __int128)x*pinv)>>64);
    while(x-q*p>=p) ++q;
    return (uint32_t)q;
#else
    (void)pinv;return (uint32_t)(x/p);
#endif
}
/* The lazy cell t minus a*c, for canonical a and m = sig_shoup32(a). */
static inline uint32_t sig_lazy32(uint32_t t,uint32_t a,uint32_t m,uint32_t c,uint32_t p) {
    uint32_t q=(uint32_t)(((uint64_t)m*c)>>32);
    uint32_t prod=a*c-q*p;
    return t>=prod?t-prod:t+2*p-prod;
}
static void sig_sub32_scalar(uint32_t *restrict bd,const struct sig_pivot *pv,
        const uint32_t *a,const uint32_t *m,uint32_t p) {
    unsigned lanes[SIG_WIDE],active=0;
    for(unsigned r=0;r<SIG_WIDE;++r) if(a[r]) lanes[active++]=r;
    const sig_u32 *c=pv->col;
    if(pv->vw==2) {const uint16_t *v=(const uint16_t *)pv->val;
        for(uint32_t j=1;j<pv->n;++j) {
            uint32_t *t=bd+(size_t)c[j]*SIG_WIDE;uint32_t cf=v[j];
            for(unsigned k=0;k<active;++k) {unsigned r=lanes[k];t[r]=sig_lazy32(t[r],a[r],m[r],cf,p);}
        }
    } else {const sig_u32 *v=(const sig_u32 *)pv->val;
        for(uint32_t j=1;j<pv->n;++j) {
            uint32_t *t=bd+(size_t)c[j]*SIG_WIDE;uint32_t cf=v[j];
            for(unsigned k=0;k<active;++k) {unsigned r=lanes[k];t[r]=sig_lazy32(t[r],a[r],m[r],cf,p);}
        }
    }
}
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
/* Hot kernels start on a 64-byte boundary, so their inner loops keep the same
   cache-line and fetch-window offsets whatever code precedes them. */
__attribute__((target("avx512f")))
__attribute__((aligned(64)))
static void sig_sub32_avx512(uint32_t *restrict bd,const struct sig_pivot *pv,
        const uint32_t *a,const uint32_t *m,uint32_t p) {
    const __m512i pv16=_mm512_set1_epi32((int)p),p2=_mm512_set1_epi32((int)(2*p));
    /* The odd 32-bit halves of the even-lane and odd-lane products. */
    const __m512i high=_mm512_setr_epi32(1,17,3,19,5,21,7,23,9,25,11,27,13,29,15,31);
    const __m512i av=_mm512_load_si512((const void *)a),me=_mm512_load_si512((const void *)m);
    const __m512i mo=_mm512_srli_epi64(me,32);
    const sig_u32 *c=pv->col;
    if(pv->vw==2) {const uint16_t *v=(const uint16_t *)pv->val;
        char *base=(char *)bd;
        for(uint32_t j=1;j<pv->n;++j) {
            __m512i *t=(__m512i *)(base+((size_t)c[j]<<6));
            __m512i cv=_mm512_set1_epi32((int)v[j]);
            __m512i q=_mm512_permutex2var_epi32(_mm512_mul_epu32(me,cv),high,_mm512_mul_epu32(mo,cv));
            __m512i prod=_mm512_sub_epi32(_mm512_mullo_epi32(av,cv),_mm512_mullo_epi32(q,pv16));
            __m512i x=_mm512_loadu_si512((const void *)t);
            /* The all-lanes masked subtraction keeps x - prod as one operation. */
            __m512i y=_mm512_maskz_sub_epi32((__mmask16)-1,x,prod);
            _mm512_storeu_si512((void *)t,_mm512_mask_add_epi32(y,_mm512_cmplt_epu32_mask(x,prod),y,p2));
        }
    } else {const sig_u32 *v=(const sig_u32 *)pv->val;
        char *base=(char *)bd;
        for(uint32_t j=1;j<pv->n;++j) {
            __m512i *t=(__m512i *)(base+((size_t)c[j]<<6));
            __m512i cv=_mm512_set1_epi32((int)v[j]);
            __m512i q=_mm512_permutex2var_epi32(_mm512_mul_epu32(me,cv),high,_mm512_mul_epu32(mo,cv));
            __m512i prod=_mm512_sub_epi32(_mm512_mullo_epi32(av,cv),_mm512_mullo_epi32(q,pv16));
            __m512i x=_mm512_loadu_si512((const void *)t);
            /* The all-lanes masked subtraction keeps x - prod as one operation. */
            __m512i y=_mm512_maskz_sub_epi32((__mmask16)-1,x,prod);
            _mm512_storeu_si512((void *)t,_mm512_mask_add_epi32(y,_mm512_cmplt_epu32_mask(x,prod),y,p2));
        }
    }
}
/* The first 8*halves lanes; the others must have a[b] = 0. */
__attribute__((target("avx2")))
static void sig_sub32_avx2(uint32_t *restrict bd,const struct sig_pivot *pv,
        const uint32_t *a,const uint32_t *m,uint32_t p,unsigned halves) {
    const __m256i pv8=_mm256_set1_epi32((int)p),p2=_mm256_set1_epi32((int)(2*p));
    __m256i av[2],me[2],mo[2];
    for(unsigned h=0;h<2;++h) {
        av[h]=_mm256_load_si256((const __m256i *)(a+8*h));
        me[h]=_mm256_load_si256((const __m256i *)(m+8*h));
        mo[h]=_mm256_srli_epi64(me[h],32);
    }
    const sig_u32 *c=pv->col;
    if(pv->vw==2) {const uint16_t *v=(const uint16_t *)pv->val;
        for(uint32_t j=1;j<pv->n;++j) {
            uint32_t *t=bd+(size_t)c[j]*SIG_WIDE;
            __m256i cv=_mm256_set1_epi32((int)v[j]);
            for(unsigned h=0;h<halves;++h) {
                __m256i q=_mm256_blend_epi32(_mm256_srli_epi64(_mm256_mul_epu32(me[h],cv),32),
                    _mm256_mul_epu32(mo[h],cv),0xAA);
                __m256i prod=_mm256_sub_epi32(_mm256_mullo_epi32(av[h],cv),_mm256_mullo_epi32(q,pv8));
                __m256i x=_mm256_loadu_si256((const __m256i_u *)(t+8*h));
                __m256i y=_mm256_sub_epi32(x,prod);
                /* The difference wraps exactly when it exceeds x. */
                __m256i keep=_mm256_cmpeq_epi32(_mm256_max_epu32(y,x),x);
                _mm256_storeu_si256((__m256i_u *)(t+8*h),_mm256_add_epi32(y,_mm256_andnot_si256(keep,p2)));
            }
        }
    } else {const sig_u32 *v=(const sig_u32 *)pv->val;
        for(uint32_t j=1;j<pv->n;++j) {
            uint32_t *t=bd+(size_t)c[j]*SIG_WIDE;
            __m256i cv=_mm256_set1_epi32((int)v[j]);
            for(unsigned h=0;h<halves;++h) {
                __m256i q=_mm256_blend_epi32(_mm256_srli_epi64(_mm256_mul_epu32(me[h],cv),32),
                    _mm256_mul_epu32(mo[h],cv),0xAA);
                __m256i prod=_mm256_sub_epi32(_mm256_mullo_epi32(av[h],cv),_mm256_mullo_epi32(q,pv8));
                __m256i x=_mm256_loadu_si256((const __m256i_u *)(t+8*h));
                __m256i y=_mm256_sub_epi32(x,prod);
                /* The difference wraps exactly when it exceeds x. */
                __m256i keep=_mm256_cmpeq_epi32(_mm256_max_epu32(y,x),x);
                _mm256_storeu_si256((__m256i_u *)(t+8*h),_mm256_add_epi32(y,_mm256_andnot_si256(keep,p2)));
            }
        }
    }
}
/* The residues of a free column's lazy cells in [0,2p) into a, the cell
   cleared; returns the mask of nonzero lanes. */
__attribute__((target("avx512f")))
static uint32_t sig_cell32(uint32_t *cell,uint32_t p,uint32_t *a) {
    __m512i x=_mm512_load_si512((const void *)cell);
    x=_mm512_min_epu32(x,_mm512_sub_epi32(x,_mm512_set1_epi32((int)p)));
    _mm512_store_si512((void *)cell,_mm512_setzero_si512());
    _mm512_store_si512((void *)a,x);
    return (uint32_t)_mm512_test_epi32_mask(x,x);
}
/* The wide kernel: 2 with AVX-512F, 1 with AVX2, 0 for the scalar one,
   restricted by HEX_GROEBNER_NO_AVX512 and HEX_GROEBNER_NO_AVX2. */
static int sig_wide_simd(void) {
#ifdef HEX_GROEBNER_NO_AVX2
    return 0;
#else
#ifndef HEX_GROEBNER_NO_AVX512
    if(__builtin_cpu_supports("avx512f")) return 2;
#endif
    return __builtin_cpu_supports("avx2")?1:0;
#endif
}
#else
static int sig_wide_simd(void) {return 0;}
#define sig_sub32_avx512 sig_sub32_scalar
#define sig_sub32_avx2(bd,pv,a,m,p,halves) sig_sub32_scalar(bd,pv,a,m,p)
#define sig_cell32(cell,p,a) 0u
#endif

/* sig_band on u32 lanes for p < 2^31 and nb <= SIG_WIDE: the same
   reductions, outputs and counters as Native.Signature.bandPortable. pinv is
   floor((2^64-1)/p); simd selects the kernel (sig_wide_simd). The
   accumulator is zero again on return. */
__attribute__((noinline))
static void sig_band32(struct sig_frame *f,uint32_t *bd,const sig_u32 *const *bc,
        const sig_u32 *const *bv,const uint32_t *bn,unsigned nb,uint32_t **oc,uint32_t **ov,
        uint32_t *on,uint64_t *work,uint64_t *reductions,uint64_t *subs,int simd,uint64_t pinv) {
    const uint32_t p=(uint32_t)f->p;
    uint64_t from=f->columns,last=0;
    uint32_t rel[SIG_WIDE][SIG_WIDE],e[SIG_WIDE],inv[SIG_WIDE],rm[SIG_WIDE];
    uint64_t lead[SIG_WIDE];
    /* Residues and Shoup multipliers of the current pivot column; rows nb..
       stay zero. */
    uint32_t a[SIG_WIDE] __attribute__((aligned(64)));
    uint32_t m[SIG_WIDE] __attribute__((aligned(64)));
    uint32_t xr[SIG_WIDE] __attribute__((aligned(64)));
    uint32_t rany=0;
    memset(rel,0,sizeof rel);memset(a,0,sizeof a);memset(m,0,sizeof m);memset(rm,0,sizeof rm);
    for(unsigned b=0;b<nb;++b) {
        for(uint32_t i=0;i<bn[b];++i) bd[(size_t)bc[b][i]*SIG_WIDE+b]=bv[b][i];
        if(bc[b][0]<from) from=bc[b][0];
        if(bc[b][bn[b]-1]>last) last=bc[b][bn[b]-1];
        on[b]=0;lead[b]=UINT64_MAX;e[b]=0;
    }
    for(uint64_t k=from;k<=last;++k) {
        k=sig_next(bd,k,last,simd==2);
        if(k>last) break;
        uint32_t *x=bd+(size_t)k*SIG_WIDE;
        uint32_t s=f->slot[k];
        if(s) {
            unsigned nz=0,one=0;
            for(unsigned b=0;b<nb;++b) {
                uint32_t v=x[b];x[b]=0;
                if(v>=p) v-=p;
                a[b]=v;
                if(v) {++nz;one=b;m[b]=sig_shoup32(v,p,pinv);}
                else m[b]=0;
            }
            /* Only lazy cells equal to p, which are zero. */
            if(!nz) continue;
            const struct sig_pivot *pv=&f->piv[s-1];
            if(nz==1) {
                const sig_u32 *c=pv->col;
                if(pv->vw==2) {const uint16_t *w=(const uint16_t *)pv->val;uint32_t aa=a[one],mm=m[one];
                    for(uint32_t j=1;j<pv->n;++j) {
                        uint32_t *t=bd+(size_t)c[j]*SIG_WIDE+one;*t=sig_lazy32(*t,aa,mm,w[j],p);
                    }
                } else {const sig_u32 *w=(const sig_u32 *)pv->val;uint32_t aa=a[one],mm=m[one];
                    for(uint32_t j=1;j<pv->n;++j) {
                        uint32_t *t=bd+(size_t)c[j]*SIG_WIDE+one;*t=sig_lazy32(*t,aa,mm,w[j],p);
                    }
                }
            }
            else if(simd==2) sig_sub32_avx512(bd,pv,a,m,p);
            else if(simd) sig_sub32_avx2(bd,pv,a,m,p,nb>8?2:1);
            else sig_sub32_scalar(bd,pv,a,m,p);
            *work+=(uint64_t)pv->n*nz;*subs+=(uint64_t)pv->n*nz;*reductions+=nz;
            if(pv->col[pv->n-1]>last) last=pv->col[pv->n-1];
            continue;
        }
        /* The terms rel[b][a]*e[a] with both factors nonzero, for a in the
           mask rm[b] of rows with rel[b][a] != 0 and em of the rows a < b
           with e[a] != 0 at this column, each one unit of work. */
        unsigned owner=SIG_WIDE;
        uint32_t em=0,live=0;
        /* Only rows with a nonzero cell or a nonzero rel take part. */
        if(simd==2) live=sig_cell32(x,p,xr);
        else for(unsigned b=0;b<nb;++b) {
            uint32_t v=x[b];x[b]=0;
            if(v>=p) v-=p;
            xr[b]=v;
            if(v) live|=UINT32_C(1)<<b;
        }
        for(uint32_t lv=live|rany;lv;lv&=lv-1) {
            unsigned b=(unsigned)__builtin_ctz(lv);
            uint32_t acc=xr[b],q=rm[b]&em;
            if(!acc && !q) continue;
            for(;q;q&=q-1) {
                unsigned r=(unsigned)__builtin_ctz(q);
                uint32_t t=(uint32_t)((uint64_t)rel[b][r]*e[r]%p);
                acc=acc>=t?acc-t:acc+p-t;++*work;
            }
            uint32_t v=acc;
            if(v && owner<b) {
                /* Zero only for a composite p, where the inverse is no inverse. */
                rel[b][owner]=(uint32_t)((uint64_t)v*inv[owner]%p);v=0;++*reductions;
                if(rel[b][owner]) {rm[b]|=UINT32_C(1)<<owner;rany|=UINT32_C(1)<<b;}
            }
            else if(v && lead[b]==UINT64_MAX) {lead[b]=k;owner=b;inv[b]=(uint32_t)sig_inv(f,v);}
            e[b]=v;
            if(v) {em|=UINT32_C(1)<<b;oc[b][on[b]]=(uint32_t)k;ov[b][on[b]++]=v;}
        }
    }
    *work+=last+1-from;
}

/* A group of band rows over an odd p < 2^16, which may include rows that
   would set the pivot of their free leading column (candidates): the bands
   between such rows reduced together in one pass. A candidate's fate is
   decided at its leading column, where every earlier row has passed it:
   with no earlier row leading there it is installed unreduced, as a monic
   pivot for the later rows only; otherwise a duplicate is skipped and any
   other candidate is reduced as a band row from that column on. The
   remainders are those of the rows one band at a time, a remainder modulo
   pivots of distinct leading columns being unique. The counters are not:
   the kernel records per row what the band partition of stepPortable
   charges for it, and sig_group charges them band by band. */
struct sig_lane {
    uint64_t subs;      /* entries of the applied pivots: frame pivots and installed rows */
    uint32_t red;       /* their number */
    uint32_t last;      /* their greatest last column */
    uint32_t redm,relm; /* earlier rows reducing this one, and those with rel != 0 */
    uint32_t owner;     /* for a candidate not installed: the row leading at its column */
    uint8_t fate;       /* 0 band row, 1 installed, 2 skipped, 3 candidate reduced */
    uint8_t unit;       /* installed: whether its leading residue was invertible */
};
__attribute__((noinline))
static void sig_group16(struct sig_frame *f,uint16_t *bd,const sig_u32 *const *bc,
        const sig_u32 *const *bv,const uint32_t *bn,unsigned nb,uint32_t **oc,uint32_t **ov,
        uint32_t *on,int simd,uint32_t pi,uint32_t r2,const uint8_t *cand,struct sig_lane *ln,
        struct sig_pivot *ip) {
    const uint32_t p=(uint32_t)f->p;
    uint64_t from=f->columns,last=0;
    uint32_t rel[SIG_NARROW][SIG_NARROW],e[SIG_NARROW],inv[SIG_NARROW];
    uint64_t lead[SIG_NARROW];
    /* Lazy cells as in sig_band16. */
    const int lazy=simd==2 && nb>16 && p<32768;
    const uint32_t lp=lazy?p:0;
    const uint64_t shoup=(UINT64_C(1)<<48)/p+1;
    uint16_t m[SIG_NARROW] __attribute__((aligned(64)));
    uint16_t a[SIG_NARROW] __attribute__((aligned(64)));
    uint16_t xr[SIG_NARROW] __attribute__((aligned(64)));
    uint32_t rm[SIG_NARROW],rany=0;
    memset(rel,0,sizeof rel);memset(m,0,sizeof m);memset(a,0,sizeof a);memset(rm,0,sizeof rm);
    /* Candidates still ahead of their leading column, the least of which is nextc. */
    uint32_t pend=0;uint64_t nextc=UINT64_MAX;
    for(unsigned b=0;b<nb;++b) {
        ln[b]=(struct sig_lane){0,0,0,0,0,SIG_NARROW,0,0};
        if(cand[b]) {pend|=UINT32_C(1)<<b;if(bc[b][0]<nextc) nextc=bc[b][0];}
        else for(uint32_t i=0;i<bn[b];++i) bd[(size_t)bc[b][i]*SIG_NARROW+b]=(uint16_t)bv[b][i];
        if(bc[b][0]<from) from=bc[b][0];
        if(bc[b][bn[b]-1]>last) last=bc[b][bn[b]-1];
        on[b]=0;lead[b]=UINT64_MAX;e[b]=0;
    }
    for(uint64_t k=from;k<=last;++k) {
        /* The next nonzero column, or a candidate's leading column. */
        {
            const uint64_t lim=nextc<last?nextc:last,t=sig_next(bd,k,lim,simd==2);
            k=t<=lim?t:nextc<=last?nextc:last+1;
        }
        if(k>last) break;
        uint16_t *x=bd+(size_t)k*SIG_NARROW;
        const int cc=k==nextc;
        uint32_t s=f->slot[k];
        if(s) {
            uint32_t mask=0;
            if(simd==2 && nb>16) mask=sig_head16(x,p,lp,lazy,shoup,r2,pi,a,m);
            else {
                for(unsigned b=0;b<nb;++b) {
                    uint32_t v=x[b],y=v-lp;x[b]=0;
                    v=y<v?y:v;a[b]=(uint16_t)v;
                    if(v) mask|=UINT32_C(1)<<b;
                }
                for(unsigned b=0;b<nb;++b) m[b]=a[b]?(uint16_t)sig_mont(a[b],r2,p,pi):0;
            }
            if(!mask) continue;
            unsigned nz=(unsigned)__builtin_popcount(mask),one=(unsigned)__builtin_ctz(mask);
            const struct sig_pivot *pv=&f->piv[s-1];
            const uint32_t pl=pv->col[pv->n-1];
            for(uint32_t q=mask;q;q&=q-1) {
                struct sig_lane *t=&ln[__builtin_ctz(q)];
                t->subs+=pv->n;++t->red;if(pl>t->last) t->last=pl;
            }
            if(nz==1) {
                const sig_u32 *c=pv->col;
                if(pv->vw==2) {const uint16_t *w=(const uint16_t *)pv->val;uint32_t mm=m[one];
                    for(uint32_t j=1;j<pv->n;++j) {
                        uint16_t *t=bd+(size_t)c[j]*SIG_NARROW+one;uint32_t prod=sig_mont(mm,w[j],p,pi);
                        *t=(uint16_t)(*t>=prod?*t-prod:*t+p-prod);
                    }
                } else {const sig_u32 *w=(const sig_u32 *)pv->val;uint32_t mm=m[one];
                    for(uint32_t j=1;j<pv->n;++j) {
                        uint16_t *t=bd+(size_t)c[j]*SIG_NARROW+one;uint32_t prod=sig_mont(mm,w[j],p,pi);
                        *t=(uint16_t)(*t>=prod?*t-prod:*t+p-prod);
                    }
                }
            }
            else if(lazy) sig_sub16_lazy(bd,pv,a,m,p);
            else if(simd==2 && nb>16) sig_sub16_avx512(bd,pv,m,p,pi);
            else if(simd) sig_sub16_avx2(bd,pv,m,p,pi,nb>16?2:1);
            else sig_sub16_scalar(bd,pv,m,p,pi);
            if(pl>last) last=pl;
            continue;
        }
        /* A free column: the rows in order, as in sig_band16, and a candidate
           leading here decided in its turn. The rows after an installed row
           apply it as a pivot, by their entry corrected for the earlier
           rows, which do not apply it. */
        unsigned owner=SIG_NARROW;
        uint32_t em=0,apply=0,live=0;int il=-1;
        /* Only rows with a nonzero cell or a nonzero rel take part, and the
           candidates, which are not scattered before their leading column. */
        if(simd==2) live=sig_cell16(x,p,lp,xr);
        else for(unsigned b=0;b<nb;++b) {
            uint32_t v=x[b],y=v-lp;x[b]=0;
            v=y<v?y:v;xr[b]=(uint16_t)v;
            if(v) live|=UINT32_C(1)<<b;
        }
        for(uint32_t lv=live|rany|(cc?pend:0);lv;lv&=lv-1) {
            unsigned b=(unsigned)__builtin_ctz(lv);
            if(cc && (pend>>b&1) && bc[b][0]==k) {
                pend&=~(UINT32_C(1)<<b);
                if(owner<b || il>=0) {
                    ln[b].owner=owner<b?owner:(uint32_t)il;
                    if(cand[b]==2) {ln[b].fate=2;continue;}
                    ln[b].fate=3;
                    for(uint32_t i=0;i<bn[b];++i) bd[(size_t)bc[b][i]*SIG_NARROW+b]=(uint16_t)bv[b][i];
                    /* Its entry here, scattered after the column was read. */
                    xr[b]=x[b];x[b]=0;
                } else {
                    ln[b].fate=1;il=(int)b;
                    uint32_t *pc=malloc(4*bn[b]),*pw=malloc(4*bn[b]);
                    if(!pc || !pw) sig_oom();
                    uint32_t iv=(uint32_t)sig_inv(f,bv[b][0]);
                    ln[b].unit=bv[b][0]*iv%p==1;
                    memcpy(pc,bc[b],4*bn[b]);
                    for(uint32_t i=0;i<bn[b];++i) pw[i]=bv[b][i]*iv%p;
                    ip[b]=(struct sig_pivot){pc,pw,bn[b],4};
                    continue;
                }
            }
            uint32_t acc=xr[b],q=rm[b]&em;
            if(!acc && !q) continue;
            for(;q;q&=q-1) {
                unsigned c=(unsigned)__builtin_ctz(q);
                uint32_t t=rel[b][c]*e[c]%p;
                acc=acc>=t?acc-t:acc+p-t;
            }
            uint32_t v=acc;
            if(v && il>=0) {a[b]=(uint16_t)v;apply|=UINT32_C(1)<<b;continue;}
            if(v && owner<b) {
                /* Zero only for a composite p, where the inverse is no inverse. */
                rel[b][owner]=v*inv[owner]%p;v=0;
                ln[b].redm|=UINT32_C(1)<<owner;
                if(rel[b][owner]) {rm[b]|=UINT32_C(1)<<owner;rany|=UINT32_C(1)<<b;ln[b].relm|=UINT32_C(1)<<owner;}
            }
            else if(v && lead[b]==UINT64_MAX) {lead[b]=k;owner=b;inv[b]=(uint32_t)sig_inv(f,v);}
            e[b]=v;
            if(v) {em|=UINT32_C(1)<<b;oc[b][on[b]]=(uint32_t)k;ov[b][on[b]++]=v;}
        }
        if(cc) {nextc=UINT64_MAX;for(unsigned b=0;b<nb;++b) if((pend>>b&1) && bc[b][0]<nextc) nextc=bc[b][0];}
        if(apply) {
            const struct sig_pivot *pv=&ip[il];
            const uint32_t pl=pv->col[pv->n-1];
            unsigned nz=(unsigned)__builtin_popcount(apply),one=(unsigned)__builtin_ctz(apply);
            for(unsigned b=0;b<SIG_NARROW;++b) m[b]=(apply>>b&1)?(uint16_t)sig_mont(a[b],r2,p,pi):0;
            for(uint32_t q=apply;q;q&=q-1) {
                struct sig_lane *t=&ln[__builtin_ctz(q)];
                t->subs+=pv->n;++t->red;if(pl>t->last) t->last=pl;
            }
            if(nz==1) {
                const sig_u32 *c=pv->col,*w=(const sig_u32 *)pv->val;uint32_t mm=m[one];
                for(uint32_t j=1;j<pv->n;++j) {
                    uint16_t *t=bd+(size_t)c[j]*SIG_NARROW+one;uint32_t prod=sig_mont(mm,w[j],p,pi);
                    *t=(uint16_t)(*t>=prod?*t-prod:*t+p-prod);
                }
            }
            else if(simd==2) sig_sub16_avx512(bd,pv,m,p,pi);
            else if(simd) sig_sub16_avx2(bd,pv,m,p,pi,nb>16?2:1);
            else sig_sub16_scalar(bd,pv,m,p,pi);
            if(pl>last) last=pl;
        }
    }
}

/* sig_group16 on u32 lanes, for the p of sig_band32 and at most SIG_WIDE
   rows: the same fates, remainders and records, with sig_band32's lazy cells
   in [0,2p) and Shoup multiplication. */
__attribute__((noinline))
__attribute__((aligned(64)))
static void sig_group32(struct sig_frame *f,uint32_t *bd,const sig_u32 *const *bc,
        const sig_u32 *const *bv,const uint32_t *bn,unsigned nb,uint32_t **oc,uint32_t **ov,
        uint32_t *on,int simd,uint64_t pinv,const uint8_t *cand,struct sig_lane *ln,
        struct sig_pivot *ip) {
    const uint32_t p=(uint32_t)f->p;
    uint64_t from=f->columns,last=0;
    uint32_t rel[SIG_WIDE][SIG_WIDE],e[SIG_WIDE],inv[SIG_WIDE],rm[SIG_WIDE];
    uint64_t lead[SIG_WIDE];
    uint32_t a[SIG_WIDE] __attribute__((aligned(64)));
    uint32_t m[SIG_WIDE] __attribute__((aligned(64)));
    uint32_t xr[SIG_WIDE] __attribute__((aligned(64)));
    uint32_t rany=0;
    memset(rel,0,sizeof rel);memset(a,0,sizeof a);memset(m,0,sizeof m);memset(rm,0,sizeof rm);
    uint32_t pend=0;uint64_t nextc=UINT64_MAX;
    for(unsigned b=0;b<nb;++b) {
        ln[b]=(struct sig_lane){0,0,0,0,0,SIG_WIDE,0,0};
        if(cand[b]) {pend|=UINT32_C(1)<<b;if(bc[b][0]<nextc) nextc=bc[b][0];}
        else for(uint32_t i=0;i<bn[b];++i) bd[(size_t)bc[b][i]*SIG_WIDE+b]=bv[b][i];
        if(bc[b][0]<from) from=bc[b][0];
        if(bc[b][bn[b]-1]>last) last=bc[b][bn[b]-1];
        on[b]=0;lead[b]=UINT64_MAX;e[b]=0;
    }
    for(uint64_t k=from;k<=last;++k) {
        /* The next nonzero column, or a candidate's leading column. */
        {
            const uint64_t lim=nextc<last?nextc:last,t=sig_next(bd,k,lim,simd==2);
            k=t<=lim?t:nextc<=last?nextc:last+1;
        }
        if(k>last) break;
        uint32_t *x=bd+(size_t)k*SIG_WIDE;
        const int cc=k==nextc;
        uint32_t s=f->slot[k];
        if(s) {
            uint32_t mask=0;
            for(unsigned b=0;b<nb;++b) {
                uint32_t v=x[b];x[b]=0;
                if(v>=p) v-=p;
                a[b]=v;
                if(v) {mask|=UINT32_C(1)<<b;m[b]=sig_shoup32(v,p,pinv);}
                else m[b]=0;
            }
            if(!mask) continue;
            unsigned nz=(unsigned)__builtin_popcount(mask),one=(unsigned)__builtin_ctz(mask);
            const struct sig_pivot *pv=&f->piv[s-1];
            const uint32_t pl=pv->col[pv->n-1];
            for(uint32_t q=mask;q;q&=q-1) {
                struct sig_lane *t=&ln[__builtin_ctz(q)];
                t->subs+=pv->n;++t->red;if(pl>t->last) t->last=pl;
            }
            if(nz==1) {
                const sig_u32 *c=pv->col;
                if(pv->vw==2) {const uint16_t *w=(const uint16_t *)pv->val;uint32_t aa=a[one],mm=m[one];
                    for(uint32_t j=1;j<pv->n;++j) {
                        uint32_t *t=bd+(size_t)c[j]*SIG_WIDE+one;*t=sig_lazy32(*t,aa,mm,w[j],p);
                    }
                } else {const sig_u32 *w=(const sig_u32 *)pv->val;uint32_t aa=a[one],mm=m[one];
                    for(uint32_t j=1;j<pv->n;++j) {
                        uint32_t *t=bd+(size_t)c[j]*SIG_WIDE+one;*t=sig_lazy32(*t,aa,mm,w[j],p);
                    }
                }
            }
            else if(simd==2) sig_sub32_avx512(bd,pv,a,m,p);
            else if(simd) sig_sub32_avx2(bd,pv,a,m,p,nb>8?2:1);
            else sig_sub32_scalar(bd,pv,a,m,p);
            if(pl>last) last=pl;
            continue;
        }
        /* A free column, as in sig_group16. */
        unsigned owner=SIG_WIDE;
        uint32_t em=0,apply=0,live=0;int il=-1;
        /* Only rows with a nonzero cell or a nonzero rel take part, and the
           candidates, which are not scattered before their leading column. */
        if(simd==2) live=sig_cell32(x,p,xr);
        else for(unsigned b=0;b<nb;++b) {
            uint32_t v=x[b];x[b]=0;
            if(v>=p) v-=p;
            xr[b]=v;
            if(v) live|=UINT32_C(1)<<b;
        }
        for(uint32_t lv=live|rany|(cc?pend:0);lv;lv&=lv-1) {
            unsigned b=(unsigned)__builtin_ctz(lv);
            if(cc && (pend>>b&1) && bc[b][0]==k) {
                pend&=~(UINT32_C(1)<<b);
                if(owner<b || il>=0) {
                    ln[b].owner=owner<b?owner:(uint32_t)il;
                    if(cand[b]==2) {ln[b].fate=2;continue;}
                    ln[b].fate=3;
                    for(uint32_t i=0;i<bn[b];++i) bd[(size_t)bc[b][i]*SIG_WIDE+b]=bv[b][i];
                    /* Its entry here, scattered after the column was read. */
                    xr[b]=x[b];x[b]=0;
                } else {
                    ln[b].fate=1;il=(int)b;
                    uint32_t *pc=malloc(4*bn[b]),*pw=malloc(4*bn[b]);
                    if(!pc || !pw) sig_oom();
                    uint64_t iv=sig_inv(f,bv[b][0]);
                    ln[b].unit=(uint64_t)bv[b][0]*iv%p==1;
                    memcpy(pc,bc[b],4*bn[b]);
                    for(uint32_t i=0;i<bn[b];++i) pw[i]=(uint32_t)((uint64_t)bv[b][i]*iv%p);
                    ip[b]=(struct sig_pivot){pc,pw,bn[b],4};
                    continue;
                }
            }
            uint32_t acc=xr[b],q=rm[b]&em;
            if(!acc && !q) continue;
            for(;q;q&=q-1) {
                unsigned c=(unsigned)__builtin_ctz(q);
                uint32_t t=(uint32_t)((uint64_t)rel[b][c]*e[c]%p);
                acc=acc>=t?acc-t:acc+p-t;
            }
            uint32_t v=acc;
            if(v && il>=0) {a[b]=v;apply|=UINT32_C(1)<<b;continue;}
            if(v && owner<b) {
                /* Zero only for a composite p, where the inverse is no inverse. */
                rel[b][owner]=(uint32_t)((uint64_t)v*inv[owner]%p);v=0;
                ln[b].redm|=UINT32_C(1)<<owner;
                if(rel[b][owner]) {rm[b]|=UINT32_C(1)<<owner;rany|=UINT32_C(1)<<b;ln[b].relm|=UINT32_C(1)<<owner;}
            }
            else if(v && lead[b]==UINT64_MAX) {lead[b]=k;owner=b;inv[b]=(uint32_t)sig_inv(f,v);}
            e[b]=v;
            if(v) {em|=UINT32_C(1)<<b;oc[b][on[b]]=(uint32_t)k;ov[b][on[b]++]=v;}
        }
        if(cc) {nextc=UINT64_MAX;for(unsigned b=0;b<nb;++b) if((pend>>b&1) && bc[b][0]<nextc) nextc=bc[b][0];}
        if(apply) {
            const struct sig_pivot *pv=&ip[il];
            const uint32_t pl=pv->col[pv->n-1];
            unsigned nz=(unsigned)__builtin_popcount(apply),one=(unsigned)__builtin_ctz(apply);
            for(unsigned b=0;b<SIG_WIDE;++b) {
                if(apply>>b&1) m[b]=sig_shoup32(a[b],p,pinv); else a[b]=m[b]=0;
            }
            for(uint32_t q=apply;q;q&=q-1) {
                struct sig_lane *t=&ln[__builtin_ctz(q)];
                t->subs+=pv->n;++t->red;if(pl>t->last) t->last=pl;
            }
            if(nz==1) {
                const sig_u32 *c=pv->col,*w=(const sig_u32 *)pv->val;uint32_t aa=a[one],mm=m[one];
                for(uint32_t j=1;j<pv->n;++j) {
                    uint32_t *t=bd+(size_t)c[j]*SIG_WIDE+one;*t=sig_lazy32(*t,aa,mm,w[j],p);
                }
            }
            else if(simd==2) sig_sub32_avx512(bd,pv,a,m,p);
            else if(simd) sig_sub32_avx2(bd,pv,a,m,p,nb>8?2:1);
            else sig_sub32_scalar(bd,pv,a,m,p);
            if(pl>last) last=pl;
        }
    }
}

/* sig_band for one row, on a contiguous dense row dr: the same reductions,
   outputs and counters, without the band's interleaving. Over p < 2^16 an
   entry accumulates exactly: it starts below p and each pivot application
   adds less than p^2 < 2^32, at most once per column of the frame (at most
   2^20), so it stays below 2^53 and needs no subtraction of big. The function
   is kept out of line, where its loop keeps dr and the multiplier in
   registers. */
__attribute__((noinline))
static void sig_single(struct sig_frame *f,uint64_t *restrict dr,const sig_u32 *col,
        const sig_u32 *val,uint32_t n,uint32_t *oc,uint32_t *ov,uint32_t *on,
        uint64_t *work,uint64_t *reductions,uint64_t *subs) {
    const uint64_t p=f->p,big=f->big;
    uint64_t from=col[0],last=col[n-1];
    uint32_t o=0;
    for(uint32_t i=0;i<n;++i) dr[col[i]]=val[i];
    for(uint64_t k=from;k<=last;++k) {
        if(!dr[k]) continue;
        uint64_t v=dr[k]%p;dr[k]=0;
        if(!v) continue;
        uint32_t s=f->slot[k];
        if(s) {
            const struct sig_pivot *pv=&f->piv[s-1];
            const sig_u32 *c=pv->col;
            if(pv->vw==2) {const uint16_t *w=(const uint16_t *)pv->val;const uint64_t m=p-v;const uint32_t pn=pv->n;
                if(p<65536) for(uint32_t j=1;j<pn;++j) dr[c[j]]+=m*w[j];
                else for(uint32_t j=1;j<pn;++j) {
                    uint64_t *y=dr+c[j];uint64_t t=*y+m*w[j];*y=t>=big?t-big:t;
                }
                *work+=pv->n;*subs+=pv->n;++*reductions;
                if(c[pv->n-1]>last) last=c[pv->n-1];
                continue;
            } else {const sig_u32 *w=(const sig_u32 *)pv->val;const uint64_t m=p-v;const uint32_t pn=pv->n;
                if(p<65536) for(uint32_t j=1;j<pn;++j) dr[c[j]]+=m*w[j];
                else for(uint32_t j=1;j<pn;++j) {
                    uint64_t *y=dr+c[j];uint64_t t=*y+m*w[j];*y=t>=big?t-big:t;
                }
                *work+=pv->n;*subs+=pv->n;++*reductions;
                if(c[pv->n-1]>last) last=c[pv->n-1];
                continue;
            }
        }
        oc[o]=(uint32_t)k;ov[o++]=(uint32_t)v;
    }
    *on=o;
    *work+=last+1-from;
}

/* Syzygy sets and pair installation; implement the Native.Signature
   references of the same names. Exponent vectors are arity little-endian u32
   words, masks u64 words. */
static inline uint32_t sig_ld32(const uint8_t *p) {
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
    uint32_t x;memcpy(&x,p,4);return x;
#else
    return (uint32_t)sig_read(p,4);
#endif
}
static inline uint64_t sig_ld64(const uint8_t *p) {
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
    uint64_t x;memcpy(&x,p,8);return x;
#else
    return sig_read(p,8);
#endif
}
/* Exponent word i of a vector of width-w words (w = 4 or 8). */
static inline uint64_t sig_word(const uint8_t *e,unsigned w,uint64_t i) {
    return w==4?sig_ld32(e+4*i):sig_ld64(e+8*i);
}
static uint64_t sig_divmask(uint64_t arity,const uint8_t *e,unsigned w) {
    uint64_t mask=0;
    if(!arity) return 0;
    if(arity>64) {
        for(uint64_t i=0;i<arity;++i) if(sig_word(e,w,i)) mask|=(uint64_t)1<<(i%64);
        return mask;
    }
    uint64_t width=64/arity;
    for(uint64_t i=0;i<arity;++i) {
        /* The low k bits without a branch: zero exponents are frequent and
           unpredictable. k <= width <= 64, and k = 0 clears the run. */
        uint64_t x=sig_word(e,w,i),k=x<width?x:width;
        uint64_t run=(~(uint64_t)0>>((64-k)&63))&((uint64_t)0-(k!=0));
        mask|=run<<(i*width);
    }
    return mask;
}
/* Whether the u32 vector a divides the vector b of width-w words. */
static inline int sig_divides(uint64_t arity,const uint8_t *a,const uint8_t *b,unsigned w) {
    for(uint64_t i=0;i<arity;++i) if(sig_ld32(a+4*i)>sig_word(b,w,i)) return 0;
    return 1;
}

/* Divisor scan shared by the syzygy sets and the reducer lookup: the first
   member k in [from,to) of u32 vectors `vecs` with u64 divisor masks `masks`
   whose mask is a submask of qm and whose vector divides the query q of
   width-w words. Returns k+1, or 0 when there is none, and charges what a
   member-by-member scan charges: one unit per member visited, up to and
   including the one found, plus arity per mask hit among them. Masks are
   tested eight at a time, with AVX-512 where available. */
static inline unsigned sig_hits_scalar(const uint8_t *masks,size_t k,unsigned lanes,uint64_t qm) {
    unsigned bits=0;
    for(unsigned j=0;j<lanes;++j) {uint64_t m=sig_ld64(masks+8*(k+j));if((m&qm)==m) bits|=1u<<j;}
    return bits;
}
#define SIG_SCAN_BODY(HITS)                                                     \
    uint64_t hits=0;size_t k=from,found=0;                                      \
    while(k<to && !found) {                                                     \
        unsigned lanes=to-k<8?(unsigned)(to-k):8;                               \
        unsigned bits=lanes==8?(HITS):sig_hits_scalar(masks,k,lanes,qm);        \
        while(bits) {                                                           \
            unsigned j=(unsigned)__builtin_ctz(bits);bits&=bits-1;++hits;        \
            if(sig_divides(arity,vecs+4*arity*(k+j),q,w)) {found=k+j+1;break;}   \
        }                                                                       \
        k+=lanes;                                                               \
    }                                                                           \
    *work+=(found?found-from:to-from)+arity*hits;                               \
    return found;
static size_t sig_scan_scalar(const uint8_t *masks,const uint8_t *vecs,size_t from,size_t to,
        uint64_t arity,const uint8_t *q,unsigned w,uint64_t qm,uint64_t *work) {
    SIG_SCAN_BODY(sig_hits_scalar(masks,k,8,qm))
}
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
__attribute__((target("avx512f")))
__attribute__((aligned(64)))
static size_t sig_scan_avx512(const uint8_t *masks,const uint8_t *vecs,size_t from,size_t to,
        uint64_t arity,const uint8_t *q,unsigned w,uint64_t qm,uint64_t *work) {
    /* (m & ~qm) == 0 exactly when m is a submask of qm. Most members miss,
       so 32 masks are tested before any is visited: a run of 32 misses
       advances at once, exactly as four blocks of eight without a hit do. */
    const __m512i nq=_mm512_set1_epi64((long long)~qm);
    /* For arity <= 16 a member divides q when no u32 word exceeds q's word
       saturated to u32, compared in one register. */
    const int vd=arity<=16;
    const __mmask16 ka=(__mmask16)(arity>=16?0xFFFF:(1u<<arity)-1);
    __m512i qv=_mm512_setzero_si512();
    if(vd) {
        if(w==4) qv=_mm512_maskz_loadu_epi32(ka,q);
        else {
            __m256i lo=_mm512_cvtusepi64_epi32(_mm512_maskz_loadu_epi64((__mmask8)ka,q));
            __m256i hi=_mm512_cvtusepi64_epi32(_mm512_maskz_loadu_epi64((__mmask8)(ka>>8),q+64));
            qv=_mm512_inserti64x4(_mm512_castsi256_si512(lo),hi,1);
        }
    }
#define SIG_DIVIDES(v) (vd?!_mm512_mask_cmpgt_epu32_mask(ka,_mm512_maskz_loadu_epi32(ka,v),qv) \
                          :sig_divides(arity,v,q,w))
    uint64_t hits=0;size_t k=from,found=0;
    while(!found && k<to) {
        if(to-k>=32) {
            const void *b=masks+8*k;
            uint32_t bits=(uint32_t)_mm512_testn_epi64_mask(_mm512_loadu_si512(b),nq)|
                (uint32_t)_mm512_testn_epi64_mask(_mm512_loadu_si512((const uint8_t *)b+64),nq)<<8|
                (uint32_t)_mm512_testn_epi64_mask(_mm512_loadu_si512((const uint8_t *)b+128),nq)<<16|
                (uint32_t)_mm512_testn_epi64_mask(_mm512_loadu_si512((const uint8_t *)b+192),nq)<<24;
            while(bits) {
                unsigned j=(unsigned)__builtin_ctz(bits);bits&=bits-1;++hits;
                if(SIG_DIVIDES(vecs+4*arity*(k+j))) {found=k+j+1;break;}
            }
            k+=32;
            continue;
        }
        unsigned lanes=to-k<8?(unsigned)(to-k):8;
        unsigned bits=lanes==8?(unsigned)_mm512_testn_epi64_mask(_mm512_loadu_si512((const void *)(masks+8*k)),nq)
            :sig_hits_scalar(masks,k,lanes,qm);
        while(bits) {
            unsigned j=(unsigned)__builtin_ctz(bits);bits&=bits-1;++hits;
            if(SIG_DIVIDES(vecs+4*arity*(k+j))) {found=k+j+1;break;}
        }
        k+=lanes;
    }
#undef SIG_DIVIDES
    *work+=(found?found-from:to-from)+arity*hits;
    return found;
}
#else
#define sig_scan_avx512 sig_scan_scalar
#endif
#undef SIG_SCAN_BODY
static inline size_t sig_scan(const uint8_t *masks,const uint8_t *vecs,size_t from,size_t to,
        uint64_t arity,const uint8_t *q,unsigned w,uint64_t qm,uint64_t *work,int avx) {
    return avx?sig_scan_avx512(masks,vecs,from,to,arity,q,w,qm,work)
              :sig_scan_scalar(masks,vecs,from,to,arity,q,w,qm,work);
}

/* A private copy-on-write syzygy set of u32 members; queries are u64 words. */
struct sig_set {const uint8_t *e,*m;uint8_t *oe,*om;size_t n,cap;int dirty;};

/* Whether a member divides the query q of width-w words (w = 4 or 8). */
static int sig_set_find_w(const struct sig_set *s,uint64_t arity,const uint8_t *q,unsigned w,
        uint64_t *work) {
    return sig_scan(s->m,s->e,0,s->n,arity,q,w,sig_divmask(arity,q,w),work,sig_has_avx512())!=0;
}
static int sig_set_find(const struct sig_set *s,uint64_t arity,const uint8_t *q,uint64_t *work) {
    return sig_set_find_w(s,arity,q,8,work);
}
/* Syzygies.findHint for the u64 query q of divisor mask qm: member *hint is
   tried first, then the scan; *hint becomes the member the scan found. */
static int sig_set_find_hint(const struct sig_set *s,uint64_t arity,const uint8_t *q,uint64_t qm,
        size_t *hint,uint64_t *work,int avx) {
    size_t h=*hint;
    if(h<s->n) {
        ++*work;
        if(!(sig_ld64(s->m+8*h)&~qm)) {
            *work+=arity;
            if(sig_divides(arity,s->e+4*arity*h,q,8)) return 1;
        }
    }
    size_t f=sig_scan(s->m,s->e,0,s->n,arity,q,8,qm,work,avx);
    if(f) *hint=f-1;
    return f!=0;
}
/* Returns 1 if inserted, 0 if a member divides q, -1 if q is to be inserted
   but has an exponent above 2^32-1. */
static int sig_set_insert(struct sig_set *s,uint64_t arity,const uint8_t *q,uint64_t *work) {
    if(sig_set_find(s,arity,q,work)) return 0;
    size_t row=4*arity;
    uint8_t *packed=malloc(row);
    if(!packed) sig_oom();
    for(uint64_t i=0;i<arity;++i) {
        uint64_t x=sig_ld64(q+8*i);
        if(x>UINT32_MAX) {free(packed);return -1;}
        sig_write(packed+4*i,4,x);
    }
    *work+=(uint64_t)s->n*(arity+1);
    /* The loop above wrote all arity words that sig_divmask reads; GCC cannot
       relate the two bounds under -fsanitize and warns. */
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wmaybe-uninitialized"
#endif
    uint64_t mask=sig_divmask(arity,packed,4);
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC diagnostic pop
#endif
    if(s->n+1>SIZE_MAX/row) sig_oom();
    uint8_t *ne=malloc((s->n+1)*row),*nm=malloc((s->n+1)*8);
    if(!ne || !nm) sig_oom();
    size_t k=0;
    for(size_t i=0;i<s->n;++i) {
        uint64_t m=sig_ld64(s->m+8*i);
        if((m&mask)==mask && sig_divides(arity,packed,s->e+row*i,4)) continue;
        memcpy(ne+row*k,s->e+row*i,row);memcpy(nm+8*k,s->m+8*i,8);++k;
    }
    memcpy(ne+row*k,packed,row);sig_write(nm+8*k,8,mask);
    ++k;
    free(packed);free(s->oe);free(s->om);
    s->oe=ne;s->om=nm;s->e=ne;s->m=nm;s->n=k;s->dirty=1;
    return 1;
}

/* Support mask of a u32 vector: bit i mod 64 for each nonzero word i, the
   arena's cached monomial mask. */
static inline uint64_t sig_support(uint64_t arity,const uint8_t *e) {
    uint64_t m=0;
    for(uint64_t i=0;i<arity;++i) if(sig_ld32(e+4*i)) m|=(uint64_t)1<<(i%64);
    return m;
}
/* The divisibility scan of the handover gate for one u32 query vector q: the
   first `old` u32 lead vectors `ld`, with support masks `mask`, in order, up to
   the first that divides q. Returns 2*hits+found, hits counting the leads whose
   mask is a submask of q's up to and including the divisor. */
static uint64_t sig_divisible_scan(uint64_t arity,uint64_t old,const uint64_t *mask,
        const uint8_t *ld,const uint8_t *q) {
    uint64_t m=sig_support(arity,q),hits=0;
    for(uint64_t k=0;k<old;++k) {
        if((mask[k]&m)!=mask[k]) continue;
        ++hits;
        if(sig_divides(arity,ld+4*arity*k,q,4)) return 2*hits+1;
    }
    return 2*hits;
}

/* The query of a signature pair (signature_install): word v of q is
   s[v] + max(a[v],b[v]) - a[v] as a u64, for the leads a and b and the
   signature s, all u32 vectors. Also whether a and b are coprime, whether a
   word exceeds 2^32-1, and the query's divisor mask sig_divmask(arity,q,8).
   width is 64/arity, computed once by the caller (a division per pair costs
   more than the rest of the vector query). */
struct sig_query {uint64_t mask;int coprime,wide;};
static struct sig_query sig_query_scalar(uint64_t arity,const uint8_t *a,const uint8_t *b,
        const uint8_t *s,uint8_t *q) {
    struct sig_query r={0,1,0};
    for(uint64_t v=0;v<arity;++v) {
        uint64_t x=sig_ld32(a+4*v),y=sig_ld32(b+4*v);
        if(x && y) r.coprime=0;
        uint64_t e=sig_ld32(s+4*v)+(x>y?x:y)-x;
        if(e>UINT32_MAX) r.wide=1;
        sig_write(q+8*v,8,e);
    }
    r.mask=sig_divmask(arity,q,8);
    return r;
}
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) && \
    defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
/* sig_query_scalar for arity <= 16, one u32 lane per word, the u64 words in
   two halves of eight. A variable shift by 64 or more gives zero, so the
   divisor run of an exponent k = min(e,64/arity) is all ones >> (64-k). */
__attribute__((target("avx512f"),noinline))
static struct sig_query sig_query_avx512(uint64_t arity,uint64_t run,const uint8_t *a,const uint8_t *b,
        const uint8_t *s,uint8_t *q) {
    __mmask16 k=(__mmask16)(arity>=16?0xFFFF:(1u<<arity)-1);
    __m512i x=_mm512_maskz_loadu_epi32(k,a),y=_mm512_maskz_loadu_epi32(k,b),z=_mm512_maskz_loadu_epi32(k,s);
    struct sig_query r;
    r.coprime=!(_mm512_test_epi32_mask(x,x)&_mm512_test_epi32_mask(y,y));
    __m512i d=_mm512_sub_epi32(_mm512_max_epu32(x,y),x);
    const __m512i width=_mm512_set1_epi64((long long)run),ones=_mm512_set1_epi64(-1),
        sixty4=_mm512_set1_epi64(64),u32=_mm512_set1_epi64((long long)UINT32_MAX);
    __m512i acc=_mm512_setzero_si512(),lane=_mm512_set_epi64(7,6,5,4,3,2,1,0);
    __mmask8 wide=0;
    for(unsigned h=0;h<2;++h) {
        __mmask8 m=(__mmask8)(k>>(8*h));
        __m256i zh=h?_mm512_extracti64x4_epi64(z,1):_mm512_castsi512_si256(z);
        __m256i dh=h?_mm512_extracti64x4_epi64(d,1):_mm512_castsi512_si256(d);
        __m512i e=_mm512_add_epi64(_mm512_cvtepu32_epi64(zh),_mm512_cvtepu32_epi64(dh));
        _mm512_mask_storeu_epi64((void *)(q+64*h),m,e);
        wide|=_mm512_mask_cmpgt_epu64_mask(m,e,u32);
        __m512i kk=_mm512_min_epu64(e,width);
        __m512i run=_mm512_maskz_srlv_epi64(m,ones,_mm512_sub_epi64(sixty4,kk));
        __m512i at=_mm512_mul_epu32(_mm512_add_epi64(lane,_mm512_set1_epi64(8*h)),width);
        acc=_mm512_or_si512(acc,_mm512_sllv_epi64(run,at));
    }
    r.wide=wide!=0;
    r.mask=(uint64_t)_mm512_reduce_or_epi64(acc);
    return r;
}
#endif
/* The arity little-endian words of width w (1, 2 or 4) at e as a packed u32
   vector at out. */
static inline void sig_widen(uint8_t *out,const uint8_t *e,uint64_t arity,unsigned w) {
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
    if(w==4) {memcpy(out,e,4*arity);return;}
    if(w==2) {for(uint64_t i=0;i<arity;++i) {uint16_t x;memcpy(&x,e+2*i,2);uint32_t y=x;memcpy(out+4*i,&y,4);}return;}
    if(w==1) {for(uint64_t i=0;i<arity;++i) {uint32_t y=e[i];memcpy(out+4*i,&y,4);}return;}
#endif
    for(uint64_t i=0;i<arity;++i) sig_write(out+4*i,4,sig_read(e+i*w,w));
}
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) && \
    defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
/* sig_widen and then sig_divmask(arity,out,4) for arity <= 16, as in
   sig_query_avx512, with the words widened in a register rather than read
   back from out; run is 64/arity. Reads the 4*ceil(arity*w/4) bytes at e. */
__attribute__((target("avx512f"),noinline))
static uint64_t sig_lead_avx512(uint64_t arity,uint64_t run,const uint8_t *e,unsigned w,uint8_t *out) {
    __mmask16 k=(__mmask16)(arity>=16?0xFFFF:(1u<<arity)-1);
    __mmask16 kd=(__mmask16)((1u<<((arity*w+3)/4))-1);
    /* Lanes at or past arity may hold the bytes after the words; the masked
       store and runs below ignore them. */
    __m512i raw=_mm512_maskz_loadu_epi32(kd,e),x;
    if(w==4) x=raw;
    else if(w==2) x=_mm512_cvtepu16_epi32(_mm512_castsi512_si256(raw));
    else x=_mm512_cvtepu8_epi32(_mm512_castsi512_si128(raw));
    _mm512_mask_storeu_epi32((void *)out,k,x);
    const __m512i wv=_mm512_set1_epi64((long long)run),ones=_mm512_set1_epi64(-1),
        sixty4=_mm512_set1_epi64(64),lane=_mm512_set_epi64(7,6,5,4,3,2,1,0);
    __m512i acc=_mm512_setzero_si512();
    for(unsigned h=0;h<2;++h) {
        __mmask8 m=(__mmask8)(k>>(8*h));
        __m256i xh=h?_mm512_extracti64x4_epi64(x,1):_mm512_castsi512_si256(x);
        __m512i kk=_mm512_min_epu64(_mm512_cvtepu32_epi64(xh),wv);
        __m512i bits=_mm512_maskz_srlv_epi64(m,ones,_mm512_sub_epi64(sixty4,kk));
        __m512i at=_mm512_mul_epu32(_mm512_add_epi64(lane,_mm512_set1_epi64(8*h)),wv);
        acc=_mm512_or_si512(acc,_mm512_sllv_epi64(bits,at));
    }
    return (uint64_t)_mm512_reduce_or_epi64(acc);
}
#endif
/* sig_widen(out,e,arity,w) and its sig_divmask(arity,out,4); the vector path
   when avx, arity <= 16 and fits, that is, the 4*ceil(arity*w/4) bytes at e
   are readable. */
static inline uint64_t sig_lead(uint64_t arity,uint64_t run,const uint8_t *e,unsigned w,int fits,
        uint8_t *out,int avx) {
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) && \
    defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
    if(avx && fits && arity<=16) return sig_lead_avx512(arity,run,e,w,out);
#else
    (void)avx;(void)fits;
#endif
    (void)run;
    sig_widen(out,e,arity,w);
    return sig_divmask(arity,out,4);
}
static inline struct sig_query sig_query(uint64_t arity,uint64_t width,const uint8_t *a,const uint8_t *b,
        const uint8_t *s,uint8_t *q,int avx) {
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) && \
    defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
    if(avx && arity<=16) return sig_query_avx512(arity,width,a,b,s,q);
#else
    (void)avx;
#endif
    (void)width;
    return sig_query_scalar(arity,a,b,s,q);
}

#ifndef HEX_GROEBNER_NO_LEAN
/* min budget 2^40, read from a scalar or, where scalars are narrower, a big Nat. */
static uint64_t sig_budget(b_lean_obj_arg x) {
    const uint64_t cap=UINT64_C(1)<<40;
    if(lean_is_scalar(x)) {uint64_t b=lean_unbox(x);return b<cap?b:cap;}
    if(sizeof(void *)>=8) return cap;  /* every Nat below 2^63 is a scalar */
    lean_object *bound=lean_uint64_to_nat(cap);
    int below=lean_nat_lt(x,bound);
    lean_dec(bound);
    return below?lean_uint64_of_nat(x):cap;
}
static lean_object *sig_bytes(const void *src,size_t n) {
    lean_object *out=lean_alloc_sarray(1,n,n);
    if(n) memcpy(lean_sarray_cptr(out),src,n);
    return out;
}

/* Packs u32 words of width w. */
static lean_object *sig_pack(const sig_u32 *x,size_t n,unsigned w) {
    lean_object *out=lean_alloc_sarray(1,n*w,n*w);
    uint8_t *d=lean_sarray_cptr(out);
    for(size_t i=0;i<n;++i) sig_write(d+i*w,w,x[i]);
    return out;
}

/* min multiply-add bound 2^62, read as sig_budget. */
static uint64_t sig_cap(b_lean_obj_arg x) {
    const uint64_t cap=UINT64_C(1)<<62;
    if(lean_is_scalar(x)) {uint64_t b=lean_unbox(x);return b<cap?b:cap;}
    if(sizeof(void *)>=8) return cap;
    lean_object *bound=lean_uint64_to_nat(cap);
    int below=lean_nat_lt(x,bound);
    lean_dec(bound);
    return below?lean_uint64_of_nat(x):cap;
}
static lean_object *sig_result(lean_object *kinds,lean_object *cols,lean_object *vals,
        uint64_t next,uint64_t work,uint64_t reductions,uint64_t subs,uint64_t stop,uint8_t status) {
    lean_object *out=lean_alloc_ctor(0,8,1);
    lean_ctor_set(out,0,kinds);lean_ctor_set(out,1,cols);lean_ctor_set(out,2,vals);
    lean_ctor_set(out,3,lean_uint64_to_nat(next));lean_ctor_set(out,4,lean_uint64_to_nat(work));
    lean_ctor_set(out,5,lean_uint64_to_nat(reductions));
    lean_ctor_set(out,6,lean_uint64_to_nat(subs));lean_ctor_set(out,7,lean_uint64_to_nat(stop));
    lean_ctor_set_uint8(out,8*sizeof(void*),status);
    return out;
}
static lean_object *sig_reject(void) {
    return sig_result(lean_alloc_sarray(1,0,0),lean_alloc_array(0,0),lean_alloc_array(0,0),0,0,0,0,0,0);
}

/* Row copies and scaled pivot values live until the frame is released, so
   they are carved from owned chunks instead of a C heap allocation each: a
   step of a narrow-width ring copies most of its rows. A request of more than
   a quarter chunk gets an owned allocation of its own, which leaves the
   current chunk in place. */
#define SIG_CHUNK ((size_t)1<<16)
static uint32_t *sig_words(struct sig_frame *f,size_t words) {
    if(!words) words=1;
    if(words>(SIZE_MAX-15)/4) lean_internal_panic_out_of_memory();
    size_t bytes=(words*4+15)&~(size_t)15;
    if(bytes>SIG_CHUNK/4) {
        void *p=malloc(bytes);
        if(!p || !sig_own(f,p)) lean_internal_panic_out_of_memory();
        return p;
    }
    if(!f->at || (size_t)(f->end-f->at)<bytes) {
        uint8_t *c=malloc(SIG_CHUNK);
        if(!c || !sig_own(f,c)) lean_internal_panic_out_of_memory();
        f->at=c;f->end=c+SIG_CHUNK;
    }
    uint32_t *p=(uint32_t *)(void *)f->at;f->at+=bytes;
    return p;
}
/* Returns p, a recent `sig_words(f,words)`, to the frame: the current chunk's
   free part takes it back when p ends it, and an allocation of its own among
   the frame's last few is freed. An emptied chunk stays current, so a row
   copied and returned at a chunk boundary does not allocate again. Anything
   else is left to the frame's release. */
static void sig_unwords(struct sig_frame *f,uint32_t *p,size_t words) {
    if(!p) return;
    if(!words) words=1;
    size_t bytes=(words*4+15)&~(size_t)15;
    if(bytes>SIG_CHUNK/4) {
        for(size_t k=f->nowned,lo=k>8?k-8:0;k>lo;--k)
            if(f->owned[k-1]==(void *)p) {
                free(p);
                memmove(f->owned+k-1,f->owned+k,(f->nowned-k)*sizeof(void *));
                --f->nowned;
                return;
            }
        return;
    }
    if((uint8_t *)p+bytes==f->at) f->at=(uint8_t *)p;
}
#if !(defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__)
/* Copies row r to u32 words from the frame's chunks (`sig_words`). */
static int sig_load(struct sig_frame *f,b_lean_obj_arg rows,b_lean_obj_arg values,uint64_t r,
        uint32_t **col,uint32_t **val,size_t *n) {
    lean_object *cs=lean_array_get_core(rows,r),*vs=lean_array_get_core(values,r);
    *n=lean_sarray_size(cs)/4;
    *col=sig_words(f,*n);*val=sig_words(f,*n);
    return sig_canonical(f,lean_sarray_cptr(cs),lean_sarray_size(cs),
           lean_sarray_cptr(vs),lean_sarray_size(vs),*col,*val);
}
#endif

#if defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
/* A validated row of narrower values: its little-endian u32 columns read in
   place and its values widened to u32 words from the frame's chunks in `val`.
   In-place reads are sound for as long as the frame lives: rows and values
   are borrowed arguments of lean_hex_groebner_signature_step, which releases
   its frame before it returns and returns only fresh packed copies
   (sig_pack), and nothing writes to them. Copying the columns as well kept
   every pivot's columns twice until the frame ended. */
static int sig_narrow(struct sig_frame *f,b_lean_obj_arg rows,b_lean_obj_arg values,uint64_t r,
        const sig_u32 **col,uint32_t **val,size_t *n) {
    lean_object *cs=lean_array_get_core(rows,r),*vs=lean_array_get_core(values,r);
    size_t m=lean_sarray_size(cs)/4;
    uint32_t *v=sig_words(f,m);
    if(!sig_canonical(f,lean_sarray_cptr(cs),lean_sarray_size(cs),
           lean_sarray_cptr(vs),lean_sarray_size(vs),NULL,v)) {sig_unwords(f,v,m);return 0;}
    *n=m;*col=(const sig_u32 *)(const void *)lean_sarray_cptr(cs);*val=v;
    return 1;
}
#endif

/* A validated view of a borrowed pivot. On little-endian hosts its columns are
   read in place, and its values too when they are u32 (sig_narrow); other
   byte orders are copied to owned u32 words. */
static int sig_view(struct sig_frame *f,b_lean_obj_arg rows,b_lean_obj_arg values,uint64_t r,
        const sig_u32 **col,const sig_u32 **val,size_t *n) {
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
    if(f->w==4) {
        lean_object *cs=lean_array_get_core(rows,r),*vs=lean_array_get_core(values,r);
        if(!sig_canonical(f,lean_sarray_cptr(cs),lean_sarray_size(cs),
               lean_sarray_cptr(vs),lean_sarray_size(vs),NULL,NULL)) return 0;
        *n=lean_sarray_size(cs)/4;
        *col=(const sig_u32 *)(const void *)lean_sarray_cptr(cs);
        *val=(const sig_u32 *)(const void *)lean_sarray_cptr(vs);
        return 1;
    }
    uint32_t *v;
    if(!sig_narrow(f,rows,values,r,col,&v,n)) return 0;
    *val=v;
    return 1;
#else
    uint32_t *c,*v;
    if(!sig_load(f,rows,values,r,&c,&v,n)) return 0;
    *col=c;*val=v;
    return 1;
#endif
}

/* The first value of a packed row of width w. */
static uint64_t sig_first(b_lean_obj_arg vs,unsigned w) {
    return sig_read(lean_sarray_cptr(vs),w);
}
/* A validated row of the step: read in place where sig_view reads it in place,
   otherwise a copy in `oc`/`ov` from the frame's chunks. */
/* v16, when set, is the row's borrowed u16 values, which a pivot kept unscaled
   reads in place of the widened copy. */
struct sig_row {const sig_u32 *col,*val;size_t n;uint32_t *oc,*ov;const uint16_t *v16;};
static int sig_take(struct sig_frame *f,b_lean_obj_arg rows,b_lean_obj_arg values,uint64_t r,
        struct sig_row *x) {
    x->oc=x->ov=NULL;x->v16=NULL;
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
    if(f->w==4) {
        lean_object *cs=lean_array_get_core(rows,r),*vs=lean_array_get_core(values,r);
        if(!sig_canonical(f,lean_sarray_cptr(cs),lean_sarray_size(cs),
               lean_sarray_cptr(vs),lean_sarray_size(vs),NULL,NULL)) return 0;
        x->n=lean_sarray_size(cs)/4;
        x->col=(const sig_u32 *)(const void *)lean_sarray_cptr(cs);
        x->val=(const sig_u32 *)(const void *)lean_sarray_cptr(vs);
        return 1;
    }
    if(!sig_narrow(f,rows,values,r,&x->col,&x->ov,&x->n)) return 0;
    x->val=x->ov;
    if(f->w==2) x->v16=(const uint16_t *)(const void *)lean_sarray_cptr(lean_array_get_core(values,r));
    return 1;
#else
    if(!sig_load(f,rows,values,r,&x->oc,&x->ov,&x->n)) return 0;
    x->col=x->oc;x->val=x->ov;
    return 1;
#endif
}
/* A dropped copy goes back to the frame (`sig_unwords`): rows are dropped in
   the reverse of the order they were taken, so a dropped band leaves at most
   the unused tail of the chunk it filled. */
static void sig_drop(struct sig_frame *f,struct sig_row *x) {
    sig_unwords(f,x->ov,x->n);sig_unwords(f,x->oc,x->n);x->oc=x->ov=NULL;
}
/* Keeps a row as a pivot scaled by `inv`: values are scaled in the copy, or in
   the frame's chunks when the row is read in place; aliased columns, and
   unscaled 2-byte values, stay borrowed. */
static int sig_keep(struct sig_frame *f,struct sig_row *x,uint64_t inv) {
    if(inv==1 && x->v16 && !x->oc) {
        /* Unscaled 2-byte values are read in place, as sig_narrow reads the
           columns, and the widened copy goes back to the frame. */
        sig_unwords(f,x->ov,x->n);x->ov=NULL;
        return sig_pushw(f,x->col,x->v16,(uint32_t)x->n,2);
    }
    if(inv!=1) {
        uint32_t *v=x->ov?x->ov:sig_words(f,x->n);
        for(size_t i=0;i<x->n;++i) v[i]=(uint32_t)(x->val[i]*inv%f->p);
        x->ov=v;x->val=v;
    }
    x->oc=x->ov=NULL;
    return sig_push(f,x->col,x->val,(uint32_t)x->n);
}

/* Groups of bands. A group is read when, among the next `lanes` rows taken
   as band rows or candidates, a candidate precedes a band row and more than
   `min` are band rows; fewer gain too little over the bands one at a time.
   The test reads only modes, sizes and leading columns, of at most 4*lanes
   rows, so that runs of skipped duplicates are not read again from every
   band; rows are validated as they are taken. */
#ifndef SIG_GROUP_MIN32
#define SIG_GROUP_MIN32 4
#endif
__attribute__((noinline))
static int sig_groupable(const struct sig_frame *f,b_lean_obj_arg rows,const uint8_t *md,
        uint64_t r,size_t nr,unsigned lanes,unsigned min) {
    unsigned seen_lanes=1,real=1;int seen=0,inner=0;
    for(uint64_t l=r+1;l<nr && l<=r+4*lanes && seen_lanes<lanes;++l) {
        lean_object *cs=lean_array_get_core(rows,l);size_t n=lean_sarray_size(cs)/4;
        if(md[l]>2 || !n) break;
        uint32_t c=sig_ld32(lean_sarray_cptr(cs));
        if(c>=f->columns) break;
        if(md[l]!=1 && !f->slot[c]) {seen=1;++seen_lanes;}
        else if(md[l]!=2) {++seen_lanes;++real;inner|=seen;}
    }
    return inner && real>min;
}

/* The counters of a step and the outputs a group commits. */
struct sig_acc {
    uint8_t *kinds;uint64_t *made;size_t nmade;
    uint64_t work,reductions,subs,stop,next;int rejected;
};

/* Reads a group of at most `lanes` rows from row r, whose row x is to be
   reduced, reduces it with the group kernel `kind` (0: sig_group16 on the
   UInt16 accumulator bd, 1: sig_group32 on the u32 one), and commits its rows as stepPortable processes them: the
   outer loop's rows (the work budget checked before each), installed and
   skipped candidates, and bands, each formed as stepPortable forms it from
   the pivots of the rows before it, then charged and committed, the
   multiply-add cap checked after each. A band is charged as bandPortable
   charges it: its scanned columns, from its least leading column to the
   last column of its rows and of the pivots they apply; per row the entries
   of the frame pivots and installed rows it applies; per reduction by a row
   of an earlier band, that row's remainder entries, as for a pivot; and per
   reduction by an earlier row of the band, one unit per remainder entry of
   that row after its leading one when the multiple is nonzero, the
   corrections bandPortable counts. Which pivots a row applies is that of
   bandPortable too: sig_group16 corrects a row's entry by the earlier rows
   as they stand after their own turn at the column, and at a column where
   a row of an earlier band leads, or an installed row, the earlier rows of
   the row's band have just been reduced there, so the corrected entry is
   the band's dense entry. A band that could continue past the rows read is
   left to the next group, as is everything after it; the first band of a
   group cannot, so every group commits a row. Returns the row to continue
   from. */
__attribute__((noinline))
static uint64_t sig_group(struct sig_frame *f,b_lean_obj_arg rows,b_lean_obj_arg values,
        const uint8_t *md,uint64_t start,size_t nr,uint64_t r,struct sig_row *x,uint64_t budget,
        uint64_t cap,int kind,unsigned lanes,void *bd,uint32_t **oc,uint32_t **ov,uint32_t *gl,
        int simd,uint32_t pi,uint32_t r2,uint64_t pinv,struct sig_acc *A) {
    const uint64_t p=f->p;
    struct sig_row gx[SIG_NARROW];
    const sig_u32 *bc[SIG_NARROW],*bv[SIG_NARROW];uint32_t bn[SIG_NARROW],on[SIG_NARROW];
    uint8_t bk[SIG_NARROW];
    uint64_t gr[SIG_NARROW];
    unsigned nb=1,lastreal=0;
    gx[0]=*x;bk[0]=0;gr[0]=r;gl[r-start]=0;
    /* Why reading stopped at row l: the end of the rows, an empty row, a
       row rejected when read, `lanes` rows read, or a candidate after
       the last band row, with leading column endlead. */
    enum {at_end,at_empty,at_bad,at_full,at_cand} end=at_end;
    uint32_t endlead=0;
    uint64_t l=r+1;
    while(l<nr) {
        if(nb==lanes) {end=at_full;break;}
        struct sig_row y;
        if(md[l]>2 || !sig_take(f,rows,values,l,&y)) {end=at_bad;break;}
        if(!y.n) {sig_drop(f,&y);end=at_empty;break;}
        uint8_t m2=md[l];
        if(m2!=1 && !f->slot[y.col[0]]) bk[nb]=m2==2?2:1;
        else if(m2==2) {gl[l-start]=SIG_NARROW+(uint32_t)y.n;sig_drop(f,&y);++l;continue;}
        else {bk[nb]=0;lastreal=nb;}
        gl[l-start]=nb;gr[nb]=l;gx[nb++]=y;++l;
    }
    if(lastreal+1<nb) {
        l=gr[lastreal+1];end=at_cand;endlead=gx[lastreal+1].col[0];
        while(nb>lastreal+1) sig_drop(f,&gx[--nb]);
    }
    for(unsigned b=0;b<nb;++b) {bc[b]=gx[b].col;bv[b]=gx[b].val;bn[b]=(uint32_t)gx[b].n;}
    struct sig_lane ln[SIG_NARROW];struct sig_pivot ip[SIG_NARROW];
    memset(ip,0,sizeof ip);
    if(kind==0) sig_group16(f,(uint16_t *)bd,bc,bv,bn,nb,oc,ov,on,simd,pi,r2,bk,ln,ip);
    else if(kind==1) sig_group32(f,(uint32_t *)bd,bc,bv,bn,nb,oc,ov,on,simd,pinv,bk,ln,ip);
    /* The band of each committed band row, in order. */
    uint32_t band[SIG_NARROW];
    for(unsigned b=0;b<nb;++b) band[b]=UINT32_MAX;
    uint32_t bands=0;
    uint64_t i=r;
    const uint64_t gend=l;
    while(i<gend) {
        if(i>r && A->work>=budget) {A->next=i;break;}
        uint32_t t=gl[i-start];
        if(t>=SIG_NARROW) {A->work+=t-SIG_NARROW+1;A->kinds[i-start]=3;++i;continue;}
        if(ln[t].fate==1) {
            A->work+=bn[t]+1;
            if(!ln[t].unit) {A->rejected=1;break;}
            if(!sig_own(f,(void *)ip[t].col) || !sig_own(f,(void *)ip[t].val) ||
               !sig_push(f,ip[t].col,ip[t].val,ip[t].n)) lean_internal_panic_out_of_memory();
            ip[t].col=ip[t].val=NULL;
            f->slot[bc[t][0]]=(uint32_t)f->npiv;
            A->made[A->nmade++]=i;A->kinds[i-start]=1;++i;continue;
        }
        if(ln[t].fate==2) {A->work+=bn[t]+1;A->kinds[i-start]=3;++i;continue;}
        /* A band from row i, formed as stepPortable forms it. */
        unsigned s[SIG_NARROW],ns=0;int open=0;
        uint64_t w=bn[t]+1,j=i+1;
        s[ns++]=t;band[t]=bands;
        while(ns<lanes) {
            if(j==gend) {
                if(end==at_bad) A->rejected=1;
                else if(end==at_full) open=1;
                else if(end==at_cand)
                    /* the next row joins the band if a row before it leads at its column */
                    for(unsigned a=0;a<s[0] && !open;++a)
                        open=ln[a].fate==1?bc[a][0]==endlead:
                            band[a]!=UINT32_MAX && on[a] && oc[a][0]==endlead;
                break;
            }
            uint32_t u=gl[j-start];
            if(u>=SIG_NARROW) {w+=u-SIG_NARROW+1;A->kinds[j-start]=3;++j;continue;}
            if(ln[u].fate==1) break;
            if(ln[u].fate>=2) {
                if(band[ln[u].owner]==bands) break;
                if(ln[u].fate==2) {w+=bn[u]+1;A->kinds[j-start]=3;++j;continue;}
            }
            s[ns++]=u;band[u]=bands;w+=bn[u]+1;++j;
        }
        if(A->rejected) break;
        if(bands && open) {
            for(unsigned c=0;c<ns;++c) band[s[c]]=UINT32_MAX;
            break;
        }
        uint64_t from=UINT64_MAX,last=0,red=0,sub=0;
        for(unsigned c=0;c<ns;++c) {
            unsigned b=s[c];
            if(bc[b][0]<from) from=bc[b][0];
            if(bc[b][bn[b]-1]>last) last=bc[b][bn[b]-1];
            if(ln[b].last>last) last=ln[b].last;
            w+=ln[b].subs;sub+=ln[b].subs;red+=ln[b].red;
            for(uint32_t q=ln[b].redm;q;q&=q-1) {
                unsigned a=(unsigned)__builtin_ctz(q);
                ++red;
                if(band[a]==bands) {if(ln[b].relm>>a&1) w+=on[a]-1;}
                else {w+=on[a];sub+=on[a];if(oc[a][on[a]-1]>last) last=oc[a][on[a]-1];}
            }
        }
        A->work+=w+last+1-from;A->reductions+=red;A->subs+=sub;
        for(unsigned c=0;c<ns;++c) {
            unsigned b=s[c];uint64_t row=gr[b];
            if(!on[b]) {A->kinds[row-start]=0;continue;}
            uint64_t inv=sig_inv(f,ov[b][0]);
            if(ov[b][0]*inv%p!=1) {A->rejected=1;break;}
            uint32_t *pc=malloc(on[b]*4),*pvv=malloc(on[b]*4);
            if(!sig_own(f,pc) || !sig_own(f,pvv)) lean_internal_panic_out_of_memory();
            memcpy(pc,oc[b],on[b]*4);
            for(uint32_t k=0;k<on[b];++k) pvv[k]=(uint32_t)(ov[b][k]*inv%p);
            if(!sig_push(f,pc,pvv,on[b])) lean_internal_panic_out_of_memory();
            f->slot[pc[0]]=(uint32_t)f->npiv;
            A->made[A->nmade++]=row;A->kinds[row-start]=2;
        }
        if(A->rejected) break;
        ++bands;i=j;
        /* past the multiply-add bound: msolve stops before the next row */
        if(A->subs>cap) {A->stop=gr[t]+1;A->next=j;break;}
    }
    for(unsigned b=nb;b-->0;) {sig_drop(f,&gx[b]);free((void *)ip[b].col);free((void *)ip[b].val);}
    return i;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_signature_step(uint64_t p,b_lean_obj_arg columns_arg,
        b_lean_obj_arg rows,b_lean_obj_arg values,b_lean_obj_arg modes,b_lean_obj_arg start_arg,
        b_lean_obj_arg pcols,b_lean_obj_arg pvals,b_lean_obj_arg slots,b_lean_obj_arg budget_arg,b_lean_obj_arg cap_arg) {
    if(p<3 || p>=UINT64_C(2147483648) || !lean_is_scalar(columns_arg) || !lean_is_scalar(start_arg))
        return sig_reject();
    struct sig_frame f;memset(&f,0,sizeof f);
    f.p=p;f.w=p<=256?1:p<=65536?2:4;f.columns=lean_unbox(columns_arg);f.prime=sig_prime(p);
    f.big=(UINT64_C(1)<<63)/p*p;
    size_t nr=lean_array_size(rows),np=lean_array_size(pcols);
    uint64_t start=lean_unbox(start_arg);
    uint64_t budget=sig_budget(budget_arg),cap=sig_cap(cap_arg);
    if(f.columns>1048576 || nr>16777216 || np>16777216 || lean_array_size(values)!=nr ||
       lean_sarray_size(modes)!=nr || start>nr || lean_array_size(pvals)!=np ||
       lean_sarray_size(slots)!=4*f.columns) return sig_reject();
    size_t cols=f.columns?f.columns:1;
    f.slot=malloc(cols*4);
    if(!f.slot) lean_internal_panic_out_of_memory();
    const uint8_t *sb=lean_sarray_cptr(slots);
    for(uint64_t c=0;c<f.columns;++c) f.slot[c]=(uint32_t)sig_read(sb+4*c,4);
    /* Existing pivots: canonical, monic, and the pivot of their slot's column. */
    for(size_t i=0;i<np;++i) {
        const sig_u32 *col,*val;size_t n;
        if(!sig_view(&f,pcols,pvals,i,&col,&val,&n) || !n || val[0]!=1 || f.slot[col[0]]!=i+1)
            {sig_release(&f);return sig_reject();}
        if(!sig_push(&f,col,val,(uint32_t)n)) lean_internal_panic_out_of_memory();
    }
    for(uint64_t c=0;c<f.columns;++c) {
        uint32_t s=f.slot[c];
        if(s>np || (s && f.piv[s-1].col[0]!=c)) {sig_release(&f);return sig_reject();}
    }
    const uint8_t *md=lean_sarray_cptr(modes);
    uint8_t *kinds=calloc(nr-start+1,1);
    uint64_t *bd=NULL,*dr=NULL;
    uint16_t *bd16=NULL;
    uint32_t *bd32=NULL;
    uint32_t *gl=NULL;
    /* Native.Signature.bandRows p: SIG_NARROW rows over odd p < 2^16 and
       SIG_WIDE rows otherwise. */
    const int narrow=p<65536 && (p&1);
    const unsigned rows_max=narrow?SIG_NARROW:SIG_WIDE;
    const uint64_t pinv=UINT64_MAX/p;
    uint32_t pi=0,r2=0;
    if(narrow) {
        uint32_t q=(uint32_t)p;
        /* p is odd: Newton's iteration doubles the correct low bits of p^-1. */
        for(unsigned k=0;k<4;++k) q=(uint32_t)(uint16_t)(q*(UINT32_C(0x10002)-(uint32_t)(uint16_t)(p*q)));
        pi=q;r2=(uint32_t)((UINT64_C(1)<<32)%p);
    }
    uint32_t *oc[SIG_NARROW],*ov[SIG_NARROW];
    memset(oc,0,sizeof oc);memset(ov,0,sizeof ov);
    if(!kinds) lean_internal_panic_out_of_memory();
    int avx=sig_has_avx512(),simd=narrow?sig_narrow_simd():sig_wide_simd();
    /* New pivots in row order, as (row, pivot index) for the outputs. */
    uint64_t *made=malloc((nr-start+1)*8);
    if(!made) lean_internal_panic_out_of_memory();
    size_t nmade=0;
    uint64_t work=0,reductions=0,subs=0,stop=0,next=nr;
    uint64_t r=start;
    int rejected=0;
    while(r<nr) {
        if(r>start && work>=budget) {next=r;break;}
        struct sig_row x;
        if(md[r]>2 || !sig_take(&f,rows,values,r,&x)) {rejected=1;break;}
        uint8_t mode=md[r];size_t n=x.n;
        if(!n) {sig_drop(&f,&x);work+=1;kinds[r-start]=0;++r;continue;}
        uint32_t head=x.col[0];
        if(mode!=1 && !f.slot[head]) {
            work+=n+1;
            uint64_t inv=sig_inv(&f,x.val[0]);
            if(x.val[0]*inv%p!=1) {sig_drop(&f,&x);rejected=1;break;}
            if(!sig_keep(&f,&x,inv)) lean_internal_panic_out_of_memory();
            f.slot[head]=(uint32_t)f.npiv;
            made[nmade++]=r;kinds[r-start]=1;++r;continue;
        }
        if(mode==2) {sig_drop(&f,&x);work+=n+1;kinds[r-start]=3;++r;continue;}
        /* Group kernels: 0 UInt16 lanes over an odd p < 2^16, 1 u32 lanes
           otherwise. */
        int kind=-1;unsigned lanes=0,min=0;void *gbd=NULL;
        if(narrow) {kind=0;lanes=SIG_NARROW;min=8;}
        else {kind=1;lanes=SIG_WIDE;min=SIG_GROUP_MIN32;}
        if(kind>=0 && sig_groupable(&f,rows,md,r,nr,lanes,min)) {
            if(!gl && !(gl=malloc((nr-start)*4))) lean_internal_panic_out_of_memory();
            if(kind==0) {
                if(!bd16 && !(bd16=(uint16_t *)sig_alloc_band(cols*SIG_NARROW/4+8))) lean_internal_panic_out_of_memory();
                gbd=bd16;
            }
            if(kind==1) {
                if(!bd32 && !(bd32=(uint32_t *)sig_alloc_band(cols*SIG_WIDE/2+8))) lean_internal_panic_out_of_memory();
                gbd=bd32;
            }
            if(!oc[0]) for(unsigned b=0;b<rows_max;++b) {oc[b]=malloc(cols*4);ov[b]=malloc(cols*4);
                if(!oc[b] || !ov[b]) lean_internal_panic_out_of_memory();}
            struct sig_acc A={kinds,made,nmade,work,reductions,subs,stop,next,0};
            r=sig_group(&f,rows,values,md,start,nr,r,&x,budget,cap,kind,lanes,gbd,oc,ov,gl,simd,pi,r2,pinv,&A);
            nmade=A.nmade;work=A.work;reductions=A.reductions;subs=A.subs;stop=A.stop;next=A.next;
            if(A.rejected) {rejected=1;break;}
            if(stop || next<nr) break;
            continue;
        }
        /* A band: this row and the next rows to be reduced, up to an empty
           row or a row that would set the pivot of its free leading column. */
        struct sig_row bx[SIG_NARROW];
        const sig_u32 *bc[SIG_NARROW],*bv[SIG_NARROW];uint32_t bn[SIG_NARROW];uint64_t br[SIG_NARROW];
        unsigned nb=1;
        bx[0]=x;br[0]=r;work+=n+1;
        uint64_t l=r+1;
        while(nb<rows_max && l<nr) {
            struct sig_row y;
            if(md[l]>2 || !sig_take(&f,rows,values,l,&y)) {rejected=1;break;}
            uint8_t m2=md[l];
            if(!y.n || (m2!=1 && !f.slot[y.col[0]])) {sig_drop(&f,&y);break;}
            if(m2==2) {sig_drop(&f,&y);work+=y.n+1;kinds[l-start]=3;++l;continue;}
            bx[nb]=y;br[nb]=l;work+=y.n+1;++nb;++l;
        }
        if(rejected) {for(unsigned b=nb;b-->0;) sig_drop(&f,&bx[b]); break;}
        for(unsigned b=0;b<nb;++b) {bc[b]=bx[b].col;bv[b]=bx[b].val;bn[b]=(uint32_t)bx[b].n;}
        /* Bands of at most SIG_BAND rows use the u64 lanes for every p. */
        int wide=nb<=SIG_BAND;
        if(!oc[0]) for(unsigned b=0;b<rows_max;++b) {oc[b]=malloc(cols*4);ov[b]=malloc(cols*4);
            if(!oc[b] || !ov[b]) lean_internal_panic_out_of_memory();}
        if(nb>1 && wide && !bd && !(bd=sig_alloc_band(cols*SIG_BAND+8))) lean_internal_panic_out_of_memory();
        if(!wide && narrow && !bd16 && !(bd16=(uint16_t *)sig_alloc_band(cols*SIG_NARROW/4+8)))
            lean_internal_panic_out_of_memory();
        if(!wide && !narrow && !bd32 && !(bd32=(uint32_t *)sig_alloc_band(cols*SIG_WIDE/2+8)))
            lean_internal_panic_out_of_memory();
        uint32_t on[SIG_NARROW];
        if(nb==1) {
            if(!dr && !(dr=calloc(cols+1,8))) lean_internal_panic_out_of_memory();
            sig_single(&f,dr,bc[0],bv[0],bn[0],oc[0],ov[0],on,&work,&reductions,&subs);
        } else if(!wide && narrow) sig_band16(&f,bd16,bc,bv,bn,nb,oc,ov,on,&work,&reductions,&subs,simd,pi,r2);
        else if(!wide) sig_band32(&f,bd32,bc,bv,bn,nb,oc,ov,on,&work,&reductions,&subs,simd,pinv);
        else sig_band(&f,bd,bc,bv,bn,nb,oc,ov,on,&work,&reductions,&subs,avx);
        for(unsigned b=nb;b-->0;) sig_drop(&f,&bx[b]);
        for(unsigned b=0;b<nb;++b) {
            if(!on[b]) {kinds[br[b]-start]=0;continue;}
            uint64_t inv=sig_inv(&f,ov[b][0]);
            if(ov[b][0]*inv%p!=1) {rejected=1;break;}
            uint32_t *pc=malloc(on[b]*4),*pvv=malloc(on[b]*4);
            if(!sig_own(&f,pc) || !sig_own(&f,pvv)) lean_internal_panic_out_of_memory();
            memcpy(pc,oc[b],on[b]*4);
            for(uint32_t i=0;i<on[b];++i) pvv[i]=(uint32_t)(ov[b][i]*inv%p);
            if(!sig_push(&f,pc,pvv,on[b])) lean_internal_panic_out_of_memory();
            f.slot[pc[0]]=(uint32_t)f.npiv;
            made[nmade++]=br[b];kinds[br[b]-start]=2;
        }
        if(rejected) break;
        /* past the multiply-add bound: msolve stops before the next row */
        if(subs>cap) {stop=r+1;next=l;break;}
        r=l;
    }
    for(unsigned b=0;b<SIG_NARROW;++b) {free(oc[b]);free(ov[b]);}
    free(bd);free(bd16);free(bd32);free(dr);free(gl);
    if(rejected) {free(kinds);free(made);sig_release(&f);return sig_reject();}
    /* Outputs in row order: band rows finish in row order, but skipped
       duplicates inside a band do not make pivots, so `made` is increasing. */
    /* An installed row's packed columns are its input; so are its values
       when it was monic, the input being canonical at the same width. */
    /* Only a monic installed row keeps 2-byte values in place (sig_keep with
       inv 1), and its output is its input, so every pivot packed here holds
       u32 values. */
    lean_object *ocols=lean_alloc_array(nmade,nmade),*ovals=lean_alloc_array(nmade,nmade);
    for(size_t i=0;i<nmade;++i) {
        const struct sig_pivot *pv=&f.piv[np+i];
        uint64_t row=made[i];
        if(kinds[row-start]==1) {
            lean_object *cs=lean_array_get_core(rows,row),*vs=lean_array_get_core(values,row);
            lean_inc(cs);lean_array_set_core(ocols,i,cs);
            if(sig_first(vs,f.w)==1) {lean_inc(vs);lean_array_set_core(ovals,i,vs);}
            else lean_array_set_core(ovals,i,sig_pack((const sig_u32 *)pv->val,pv->n,f.w));
            continue;
        }
        lean_array_set_core(ocols,i,sig_pack(pv->col,pv->n,4));
        lean_array_set_core(ovals,i,sig_pack((const sig_u32 *)pv->val,pv->n,f.w));
    }
    lean_object *kb=sig_bytes(kinds,next-start);
    free(kinds);free(made);sig_release(&f);
    return sig_result(kb,ocols,ovals,next,work,reductions,subs,stop,1);
}

static int sig_set_valid(uint64_t arity,b_lean_obj_arg set) {
    size_t eb=lean_sarray_size(lean_ctor_get(set,0)),mb=lean_sarray_size(lean_ctor_get(set,1));
    /* A product beyond SIZE_MAX cannot equal a buffer size. */
    if(mb%8 || (mb/8 && mb/8>SIZE_MAX/(4*arity))) return 0;
    return eb==mb/8*4*arity;
}
static struct sig_set sig_set_view(b_lean_obj_arg set) {
    struct sig_set s;memset(&s,0,sizeof s);
    s.e=lean_sarray_cptr(lean_ctor_get(set,0));s.m=lean_sarray_cptr(lean_ctor_get(set,1));
    s.n=lean_sarray_size(lean_ctor_get(set,1))/8;
    return s;
}
static lean_object *sig_set_object(const struct sig_set *s,uint64_t arity) {
    lean_object *out=lean_alloc_ctor(0,2,0);
    lean_ctor_set(out,0,sig_bytes(s->e,s->n*4*arity));
    lean_ctor_set(out,1,sig_bytes(s->m,s->n*8));
    return out;
}
static lean_object *sig_pair(lean_object *a,lean_object *b) {
    lean_object *out=lean_alloc_ctor(0,2,0);lean_ctor_set(out,0,a);lean_ctor_set(out,1,b);return out;
}
static lean_object *sig_some(lean_object *x) {
    lean_object *out=lean_alloc_ctor(1,1,0);lean_ctor_set(out,0,x);return out;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_signature_is_syzygy(b_lean_obj_arg arity_arg,
        b_lean_obj_arg set,b_lean_obj_arg q) {
    if(!lean_is_scalar(arity_arg)) return lean_box(0);
    uint64_t arity=lean_unbox(arity_arg);
    if(!arity || arity>4096 || !sig_set_valid(arity,set) || lean_sarray_size(q)!=8*arity)
        return lean_box(0);
    struct sig_set s=sig_set_view(set);
    uint64_t work=0;
    int found=sig_set_find(&s,arity,lean_sarray_cptr(q),&work);
    return sig_some(sig_pair(lean_box(found),lean_uint64_to_nat(work)));
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_signature_screen(b_lean_obj_arg arity_arg,
        b_lean_obj_arg sets,b_lean_obj_arg index,b_lean_obj_arg exps) {
    if(!lean_is_scalar(arity_arg)) return lean_box(0);
    uint64_t arity=lean_unbox(arity_arg);
    size_t ib=lean_sarray_size(index),count=ib/4,ns=lean_array_size(sets);
    if(!arity || arity>4096 || ib%4 || count>16777216 || lean_sarray_size(exps)!=count*4*arity)
        return lean_box(0);
    uint64_t members=0;
    for(size_t k=0;k<ns;++k) {
        lean_object *set=lean_array_get_core(sets,k);
        if(!sig_set_valid(arity,set)) return lean_box(0);
        uint64_t n=lean_sarray_size(lean_ctor_get(set,1))/8;
        if(n>members) members=n;
    }
    /* screenAdmits: count*(arity+1)*(members+count+2) < 2^62. With members
       < 2^61 (validated sets), count <= 2^24 and arity <= 4096 the product is
       below 2^98: exact in 128 bits. */
    {
        unsigned __int128 total=(unsigned __int128)count*(arity+1)*
            ((unsigned __int128)members+count+2);
        if(total>=((unsigned __int128)1<<62)) return lean_box(0);
    }
    const uint8_t *ix=lean_sarray_cptr(index),*e=lean_sarray_cptr(exps);
    for(size_t k=0;k<count;++k) if(sig_ld32(ix+4*k)>=ns) return lean_box(0);
    lean_object *out=lean_alloc_sarray(1,count,count);
    uint8_t *o=lean_sarray_cptr(out);
    uint64_t work=0;
    /* screenSlots: linear probing over the copies of byte 0, at most half full. */
    size_t cap=16;
    while(cap<2*count) cap*=2;
    uint32_t *slot=calloc(cap,4);
    if(!slot) sig_oom();
    size_t row=4*arity;
    for(size_t k=0;k<count;++k) {
        uint32_t id=sig_ld32(ix+4*k);
        struct sig_set s=sig_set_view(lean_array_get_core(sets,id));
        if(sig_set_find_w(&s,arity,e+row*k,4,&work)) {o[k]=1;continue;}
        work+=arity+1;
        uint64_t h=(uint64_t)id*UINT64_C(0x9e3779b97f4a7c15);
        for(uint64_t v=0;v<arity;++v) h=(h^sig_ld32(e+row*k+4*v))*UINT64_C(0x100000001b3);
        h^=h>>29;
        size_t i=(size_t)(h&(cap-1));
        o[k]=0;
        for(;slot[i];i=(i+1)&(cap-1)) {
            size_t j=slot[i]-1;
            ++work;
            if(sig_ld32(ix+4*j)!=id) continue;
            work+=arity;
            if(!memcmp(e+row*j,e+row*k,row)) {o[k]=2;break;}
        }
        if(!o[k]) slot[i]=(uint32_t)(k+1);
    }
    free(slot);
    return sig_some(sig_pair(out,lean_uint64_to_nat(work)));
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_signature_add_syzygy(b_lean_obj_arg arity_arg,
        b_lean_obj_arg set,b_lean_obj_arg q) {
    if(!lean_is_scalar(arity_arg)) return lean_box(0);
    uint64_t arity=lean_unbox(arity_arg);
    if(!arity || arity>4096 || !sig_set_valid(arity,set) || lean_sarray_size(q)!=8*arity)
        return lean_box(0);
    struct sig_set s=sig_set_view(set);
    uint64_t work=0;
    int inserted=sig_set_insert(&s,arity,lean_sarray_cptr(q),&work);
    if(inserted<0) return lean_box(0);
    lean_object *out;
    if(inserted) {out=sig_set_object(&s,arity);free(s.oe);free(s.om);}
    else {lean_inc(set);out=set;}
    return sig_some(sig_pair(out,sig_pair(lean_box(inserted),lean_uint64_to_nat(work))));
}

/* A rank below 2^63, read from a scalar or, where scalars are narrower, a big Nat. */
static int sig_rank(b_lean_obj_arg x,uint64_t *out) {
    if(lean_is_scalar(x)) {*out=lean_unbox(x);return *out<(UINT64_C(1)<<63);}
    if(sizeof(void *)>=8) return 0;  /* every Nat below 2^63 is a scalar */
    lean_object *bound=lean_uint64_to_nat(UINT64_C(1)<<63);
    int ok=lean_nat_lt(x,bound);
    lean_dec(bound);
    if(ok) *out=lean_uint64_of_nat(x);
    return ok;
}
static lean_object *sig_install_result(lean_object *sets,lean_object *pi,lean_object *pe,
        uint64_t singular,uint64_t coprime,uint64_t syzygy,uint64_t inserted,uint64_t work,uint8_t status) {
    lean_object *out=lean_alloc_ctor(0,8,1);
    lean_ctor_set(out,0,sets);lean_ctor_set(out,1,pi);lean_ctor_set(out,2,pe);
    lean_ctor_set(out,3,lean_uint64_to_nat(singular));lean_ctor_set(out,4,lean_uint64_to_nat(coprime));
    lean_ctor_set(out,5,lean_uint64_to_nat(syzygy));lean_ctor_set(out,6,lean_uint64_to_nat(inserted));
    lean_ctor_set(out,7,lean_uint64_to_nat(work));
    lean_ctor_set_uint8(out,8*sizeof(void*),status);
    return out;
}
static lean_object *sig_install_reject(void) {
    return sig_install_result(lean_alloc_array(0,0),lean_alloc_sarray(1,0,0),lean_alloc_sarray(1,0,0),
        0,0,0,0,0,0);
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_signature_install(b_lean_obj_arg arity_arg,
        b_lean_obj_arg n_arg,b_lean_obj_arg leads,b_lean_obj_arg sigs,b_lean_obj_arg index,
        b_lean_obj_arg rank,b_lean_obj_arg sets) {
    if(!lean_is_scalar(arity_arg) || !lean_is_scalar(n_arg)) return sig_install_reject();
    uint64_t arity=lean_unbox(arity_arg),n=lean_unbox(n_arg);
    size_t ib=lean_sarray_size(index),count=ib/4,ns=lean_array_size(sets);
    if(!arity || arity>4096 || ib%4 || n>=count || count>16777216 ||
       lean_sarray_size(leads)!=count*4*arity || lean_sarray_size(sigs)!=count*4*arity ||
       lean_array_size(rank)<count) return sig_install_reject();
    /* Every rank is validated; only those of the count elements are kept. */
    size_t nrank=lean_array_size(rank);
    uint64_t *rk=malloc(count*8),extra;
    if(!rk) lean_internal_panic_out_of_memory();
    for(size_t k=0;k<nrank;++k)
        if(!sig_rank(lean_array_get_core(rank,k),k<count?&rk[k]:&extra)) {free(rk);return sig_install_reject();}
    uint64_t members=0;
    for(size_t k=0;k<ns;++k) {
        lean_object *set=lean_array_get_core(sets,k);
        if(!sig_set_valid(arity,set)) {free(rk);return sig_install_reject();}
        /* Saturate: at 2^61 members the bound already exceeds 2^62. */
        members+=lean_sarray_size(lean_ctor_get(set,1))/8;
        if(members>=(UINT64_C(1)<<61)) {free(rk);return sig_install_reject();}
    }
    /* installBound arity n members < 2^62, with n < 2^24 and arity <= 4096. */
    {
        uint64_t f=2*(n+1)*(arity+1);  /* < 2^39 */
        uint64_t g=members+n+1;
        if(g>((UINT64_C(1)<<62)-1)/f) {free(rk);return sig_install_reject();}
    }
    const uint8_t *ix=lean_sarray_cptr(index),*la=lean_sarray_cptr(leads),*sa=lean_sarray_cptr(sigs);
    for(size_t k=0;k<count;++k) if(sig_ld32(ix+4*k)>=ns) {free(rk);return sig_install_reject();}
    struct sig_set *ss=calloc(ns?ns:1,sizeof *ss);
    uint8_t *q=malloc(8*arity),*pe=NULL,*pi=NULL;
    size_t np=0,cap=0;
    if(!ss || !q) lean_internal_panic_out_of_memory();
    for(size_t k=0;k<ns;++k) ss[k]=sig_set_view(lean_array_get_core(sets,k));
    size_t *hint=calloc(ns?ns:1,sizeof *hint);
    if(!hint) lean_internal_panic_out_of_memory();
    uint64_t singular=0,coprime=0,syzygy=0,inserted=0,work=0;
    uint64_t rn=rk[n],width=64/arity;
    int bad=0,avx=sig_has_avx512();
    for(uint64_t i=0;i<n && !bad;++i) {
        work+=arity+1;
        uint64_t ri=rk[i];
        if(ri==rn) {++singular;continue;}
        uint64_t x=ri>rn?i:n,y=ri>rn?n:i;
        uint32_t id=sig_ld32(ix+4*x);
        struct sig_query sq=sig_query(arity,width,la+4*arity*x,la+4*arity*y,sa+4*arity*x,q,avx);
        int cp=sq.coprime,wide=sq.wide;
        uint64_t qm=sq.mask;
        if(cp) {
            int added=sig_set_insert(&ss[id],arity,q,&work);
            if(added<0) {bad=1;break;}
            ++coprime;inserted+=(uint64_t)added;continue;
        }
        /* Each set tries the member that divided last first. */
        if(sig_set_find_hint(&ss[id],arity,q,qm,&hint[id],&work,avx)) {++syzygy;continue;}
        if(wide) {bad=1;break;}
        if(np==cap) {
            cap=cap?2*cap:64;
            if(cap>SIZE_MAX/(4*arity)) lean_internal_panic_out_of_memory();
            pe=realloc(pe,cap*4*arity);pi=realloc(pi,cap*4);
            if(!pe || !pi) lean_internal_panic_out_of_memory();
        }
        for(uint64_t v=0;v<arity;++v) sig_write(pe+np*4*arity+4*v,4,sig_ld64(q+8*v));
        sig_write(pi+4*np,4,id);++np;
    }
    lean_object *out;
    if(bad) out=sig_install_reject();
    else {
        lean_object *arr=lean_alloc_array(ns,ns);
        for(size_t k=0;k<ns;++k) {
            lean_object *o;
            if(ss[k].dirty) o=sig_set_object(&ss[k],arity);
            else {o=lean_array_get_core(sets,k);lean_inc(o);}
            lean_array_set_core(arr,k,o);
        }
        out=sig_install_result(arr,sig_bytes(pi,np*4),sig_bytes(pe,np*4*arity),
            singular,coprime,syzygy,inserted,work,1);
    }
    for(size_t k=0;k<ns;++k) {free(ss[k].oe);free(ss[k].om);}
    free(ss);free(q);free(pe);free(pi);free(rk);free(hint);
    return out;
}

/* Packed u32 exponent vector of arena monomial id, the arena storing arity
   little-endian exponents of width w per monomial. */
static inline void sig_arena_vector(uint8_t *out,const uint8_t *a,uint64_t id,uint64_t arity,unsigned w) {
    sig_widen(out,a+id*arity*w,arity,w);
}

/* Implements Native.Signature.leadTablePortable: the lead identifiers, their
   u32 vectors and their divisor masks, converted once per reducer set. */
LEAN_EXPORT lean_obj_res lean_hex_groebner_signature_lead_table(uint8_t width,b_lean_obj_arg arity_arg,
        b_lean_obj_arg arena,b_lean_obj_arg leads) {
    if(!lean_is_scalar(arity_arg)) return lean_box(0);
    uint64_t arity=lean_unbox(arity_arg),w=width;
    if(!arity || arity>4096 || (w!=1 && w!=2 && w!=4)) return lean_box(0);
    size_t ab=lean_sarray_size(arena),lb=lean_sarray_size(leads);
    if(ab%(arity*w) || lb%4 || lb>4*(size_t)16777216) return lean_box(0);
    size_t count=ab/(arity*w),nl=lb/4;
    const uint8_t *a=lean_sarray_cptr(arena),*ld=lean_sarray_cptr(leads);
    for(size_t k=0;k<nl;++k) if(sig_ld32(ld+4*k)>=count) return lean_box(0);
    lean_object *vo=lean_alloc_sarray(1,nl*4*arity,nl*4*arity),*mo=lean_alloc_sarray(1,nl*8,nl*8);
    uint8_t *vec=lean_sarray_cptr(vo),*mask=lean_sarray_cptr(mo);
    int avx=sig_has_avx512();
    uint64_t run=64/arity;
    size_t tail=4*((arity*w+3)/4);  /* bytes sig_lead's vector path reads */
    for(size_t k=0;k<nl;++k) {
        size_t at=(size_t)sig_ld32(ld+4*k)*arity*w;
        uint64_t x=sig_lead(arity,run,a+at,(unsigned)w,at+tail<=ab,vec+4*arity*k,avx);
        for(unsigned b=0;b<8;++b) mask[8*k+b]=(uint8_t)(x>>(8*b));
    }
    lean_object *t=lean_alloc_ctor(0,3,0);
    lean_ctor_set(t,0,sig_bytes(ld,lb));lean_ctor_set(t,1,vo);lean_ctor_set(t,2,mo);
    return sig_some(t);
}

/* Implements Native.Signature.reducersOnPortable: each query scans the table's
   leads in order, as reducersOnCore does, with the same work. A table whose
   identifiers are not leads, or whose vectors and masks are not one per lead,
   is rejected. */
LEAN_EXPORT lean_obj_res lean_hex_groebner_signature_reducers_on(uint8_t width,b_lean_obj_arg arity_arg,
        b_lean_obj_arg arena,b_lean_obj_arg table,b_lean_obj_arg leads,b_lean_obj_arg queries) {
    if(!lean_is_scalar(arity_arg)) return lean_box(0);
    uint64_t arity=lean_unbox(arity_arg),w=width;
    if(!arity || arity>4096 || (w!=1 && w!=2 && w!=4)) return lean_box(0);
    size_t ab=lean_sarray_size(arena),lb=lean_sarray_size(leads),qb=lean_sarray_size(queries);
    if(ab%(arity*w) || lb%4 || qb%4 || lb>4*(size_t)16777216 || qb>4*(size_t)16777216) return lean_box(0);
    size_t count=ab/(arity*w),nl=lb/4,nq=qb/4;
    b_lean_obj_arg ids=lean_ctor_get(table,0),vo=lean_ctor_get(table,1),mo=lean_ctor_get(table,2);
    const uint8_t *ld=lean_sarray_cptr(leads);
    if(lean_sarray_size(ids)!=lb || (lb && memcmp(lean_sarray_cptr(ids),ld,lb)) ||
       lean_sarray_size(vo)!=nl*4*arity || lean_sarray_size(mo)!=nl*8) return lean_box(0);
    const uint8_t *a=lean_sarray_cptr(arena),*qs=lean_sarray_cptr(queries);
    for(size_t j=0;j<nq;++j) if(sig_ld32(qs+4*j)>=count) return lean_box(0);
    const uint8_t *vec=lean_sarray_cptr(vo),*mask=lean_sarray_cptr(mo);
    uint8_t *q=malloc(4*arity);
    if(!q) lean_internal_panic_out_of_memory();
    int avx=sig_has_avx512();
    uint64_t run=64/arity;
    size_t tail=4*((arity*w+3)/4);  /* bytes sig_lead's vector path reads */
    lean_object *out=lean_alloc_sarray(1,nq*4,nq*4);
    uint8_t *o=lean_sarray_cptr(out);
    uint64_t work=0;
    for(size_t j=0;j<nq;++j) {
        size_t at=(size_t)sig_ld32(qs+4*j)*arity*w;
        uint64_t m=sig_lead(arity,run,a+at,(unsigned)w,at+tail<=ab,q,avx);
        work+=arity+1;
        size_t found=sig_scan(mask,vec,0,nl,arity,q,4,m,&work,avx);
        sig_write(o+4*j,4,(uint32_t)found);
    }
    free(q);
    return sig_some(sig_pair(out,lean_uint64_to_nat(work)));
}

/* Implements Native.Signature.divisiblePortable: for each query, the scan of
   the first `old` lead vectors in order, counting support-mask hits up to the
   first divisor, written as the u64 word 2*hits+found. */
__attribute__((noinline))
LEAN_EXPORT lean_obj_res lean_hex_groebner_signature_divisible(uint8_t width,b_lean_obj_arg arity_arg,
        b_lean_obj_arg old_arg,b_lean_obj_arg arena,b_lean_obj_arg leads,b_lean_obj_arg queries) {
    if(!lean_is_scalar(arity_arg) || !lean_is_scalar(old_arg)) return lean_box(0);
    uint64_t arity=lean_unbox(arity_arg),old=lean_unbox(old_arg),w=width;
    size_t ab=lean_sarray_size(arena),lb=lean_sarray_size(leads),qb=lean_sarray_size(queries);
    if((w!=1 && w!=2 && w!=4) || !arity || arity>4096 || ab%(arity*w) || qb%4 ||
       old>lb/(4*arity)) return lean_box(0);
    size_t count=ab/(arity*w),nq=qb/4;
    const uint8_t *a=lean_sarray_cptr(arena),*ld=lean_sarray_cptr(leads),*qs=lean_sarray_cptr(queries);
    for(size_t j=0;j<nq;++j) if(sig_ld32(qs+4*j)>=count) return lean_box(0);
    uint64_t *mask=malloc(old*8+8);
    uint8_t *q=malloc(4*arity);
    if(!mask || !q) lean_internal_panic_out_of_memory();
    for(uint64_t k=0;k<old;++k) mask[k]=sig_support(arity,ld+4*arity*k);
    if(nq>SIZE_MAX/8) lean_internal_panic_out_of_memory();
    lean_object *out=lean_alloc_sarray(1,nq*8,nq*8);
    uint8_t *o=lean_sarray_cptr(out);
    for(size_t j=0;j<nq;++j) {
        sig_arena_vector(q,a,sig_ld32(qs+4*j),arity,(unsigned)w);
        sig_write(o+8*j,8,sig_divisible_scan(arity,old,mask,ld,q));
    }
    free(mask);free(q);
    return sig_some(out);
}
#endif
#endif
#endif
