/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
#ifndef HEX_GROEBNER_PAIR_INSTALL_H
#define HEX_GROEBNER_PAIR_INSTALL_H

#if !defined(HEX_GROEBNER_NO_LEAN) || defined(HEX_GROEBNER_INSTALL_SELFTEST)
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

/* Gebauer-Moller installation plan; implements Native.Install.scanPortable.
   A pair whose cached support masks are disjoint is a product pair, recorded
   as one bit of the product row at the cost of one metadata load. The LCM of
   every other considered pair is a transient sparse exponent vector (its
   nonzero exponents and their variables) in a private buffer; no
   monomial-table state is read beyond the borrowed arena and metadata or
   written at all. Equal LCMs are grouped through a private open-addressing
   table (its hash is internal and unobservable), the distinct LCMs are sorted
   in increasing term order (on packed sort keys when exponents fit 16 bits;
   one-word keys of more than 64 groups by radix sort) and tested against the
   earlier minimal LCMs in insertion order. Frames of at most INSTALL_DENSE
   variables with one-byte exponents form, group and test their LCMs as
   32-byte vectors with AVX-512BW/VL when the CPU has it.

   Admission (status 3 otherwise, mirrored by the portable model): width 1/2/4,
   1 <= arity <= 4096, count <= 2^32-1, at most 2^20 positions and at most
   2^26 position-exponents. Hence private LCM storage is below 512 MiB, and the
   product row, one bit per basis index below 2^32, below 512 MiB.
   Invalid geometry or an identifier outside the arena returns status 0. Private
   allocation failure makes install_scan return status 3; the Lean binding then
   panics out of memory, as Lean allocation does, so it never diverges from the
   portable model. */

#define INSTALL_POSITIONS (UINT64_C(1)<<20)
#define INSTALL_VISITS (UINT64_C(1)<<26)
/* Frames of at most this many variables take the dense scan. */
#define INSTALL_DENSE 32u

struct install_plan {
    uint8_t *flags;      /* n bytes, the caller's */
    uint32_t *groups;    /* 3 words per distinct non-product LCM */
    uint32_t *degrees;   /* 2 words per group: the LCM's total degree, low then high */
    uint8_t *row;        /* product row over the basis indices, row_bytes long, the caller's */
    size_t row_bytes;
    uint32_t group_count,product_count,duplicates,retire,redundant;
    uint8_t status;
};

static inline uint32_t install_read(const uint8_t *p,unsigned width) {
    if(width==1) return p[0];
    if(width==2) return (uint32_t)p[0]|((uint32_t)p[1]<<8);
    return (uint32_t)p[0]|((uint32_t)p[1]<<8)|((uint32_t)p[2]<<16)|((uint32_t)p[3]<<24);
}

/* Releases the plan's own buffer; flags and row belong to the caller. */
static void install_release(struct install_plan *p) {
    free(p->groups);p->groups=NULL;
    free(p->degrees);p->degrees=NULL;
}

/* The support mask of identifier `id`: the second little-endian u64 word of
   its 24-byte metadata record, one load on little-endian hosts and bytewise
   elsewhere, so it is independent of host byte order. */
static inline uint64_t install_mask(const uint8_t *meta,uint64_t id) {
    const uint8_t *m=meta+(size_t)id*24+8;
    uint64_t x=0;
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
    memcpy(&x,m,8);
#else
    for(unsigned i=0;i<8;++i) x|=(uint64_t)m[i]<<(8*i);
#endif
    return x;
}

/* Whether arena row x divides arena row y componentwise. */
__attribute__((noinline))
static int install_row_divides(const uint8_t *arena,unsigned width,uint64_t arity,uint64_t x,uint64_t y) {
    const uint8_t *u=arena+(size_t)x*arity*width,*v=arena+(size_t)y*arity*width;
    for(uint64_t i=0;i<arity;++i) if(install_read(u+i*width,width)>install_read(v+i*width,width)) return 0;
    return 1;
}

/* Record product position p: its flags, the first retiring and redundant
   positions, and bit ids[p] of the product row. */
static inline void install_product(struct install_plan *plan,uint64_t n,uint64_t p,uint32_t id,
        int divided,int divides) {
    plan->flags[p]=(uint8_t)(1|(divided?4:0)|(divides?8:0));
    if(divided && plan->retire==n) plan->retire=(uint32_t)p;
    if(divides && plan->redundant==n) plan->redundant=(uint32_t)p;
    plan->row[id>>3]|=(uint8_t)(1u<<(id&7));
    if((size_t)(id>>3)+1>plan->row_bytes) plan->row_bytes=(size_t)(id>>3)+1;
    ++plan->product_count;
}

/* Sparse exponent vectors: group g's nonzero exponents are val[off[g]] ..
   val[off[g+1]-1] at the variables idx[off[g]] .. idx[off[g+1]-1], in
   increasing variable order; every other exponent is zero. */
struct install_sparse {
    const uint32_t *off;
    const uint16_t *idx;
    const uint32_t *val;
};

struct install_context {
    struct install_sparse s;
    const uint64_t *degree;   /* per group */
    uint8_t order;
};

/* Strict term-order comparison: 0 lex, 2 grevlex, any other code grlex. The
   variables where both exponents are zero never decide, so the merge of the
   two supports visits exactly the deciding candidates of the dense scan. */
static inline int install_less(const struct install_context *c,uint32_t g,uint32_t h) {
    if(c->order!=0 && c->degree[g]!=c->degree[h]) return c->degree[g]<c->degree[h];
    const uint16_t *ix=c->s.idx;
    const uint32_t *vx=c->s.val;
    uint32_t xs=c->s.off[g],xe=c->s.off[g+1],ys=c->s.off[h],ye=c->s.off[h+1];
    if(c->order==2) {
        while(xe>xs || ye>ys) {
            uint32_t k=xe>xs && (ye==ys || ix[xe-1]>=ix[ye-1])?ix[xe-1]:ix[ye-1],x=0,y=0;
            if(xe>xs && ix[xe-1]==k) x=vx[--xe];
            if(ye>ys && ix[ye-1]==k) y=vx[--ye];
            if(x!=y) return y<x;
        }
    } else {
        while(xs<xe || ys<ye) {
            uint32_t k=xs<xe && (ys==ye || ix[xs]<=ix[ys])?ix[xs]:ix[ys],x=0,y=0;
            if(xs<xe && ix[xs]==k) x=vx[xs++];
            if(ys<ye && ix[ys]==k) y=vx[ys++];
            if(x!=y) return x<y;
        }
    }
    return 0;
}

/* Bottom-up stable merge sort of group identifiers. */
static void install_sort(const struct install_context *c,uint32_t *ids,uint32_t *tmp,uint32_t m) {
    uint32_t *src=ids,*dst=tmp;
    for(uint32_t width=1;width<m;width*=2) {
        for(uint32_t start=0;start<m;start+=2*width) {
            uint32_t mid=start+width<m?start+width:m,stop=start+2*width<m?start+2*width:m;
            uint32_t l=start,r=mid,o=start;
            while(o<stop) {
                if(l<mid && (r>=stop || !install_less(c,src[r],src[l]))) dst[o++]=src[l++];
                else dst[o++]=src[r++];
            }
        }
        uint32_t *t=src;src=dst;dst=t;
    }
    if(src!=ids) memcpy(ids,src,(size_t)m*4);
}

/* Per-variable multipliers of the grouping hash (splitmix64 of the index). The
   hash is the sum of exponent times multiplier, finalized once: the terms are
   independent, so no multiply chain runs through the exponents. */
static inline uint64_t install_multiplier(uint64_t i) {
    uint64_t z=(i+1)*UINT64_C(0x9e3779b97f4a7c15);
    z=(z^(z>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    z=(z^(z>>27))*UINT64_C(0x94d049bb133111eb);
    return (z^(z>>31))|1;
}

static inline uint64_t install_finish(uint64_t h) {
    h^=h>>32;h*=UINT64_C(0xbf58476d1ce4e5b9);h^=h>>29;
    return h;
}

/* Packed sort keys. Each LCM is written as `words` u64 words whose unsigned
   lexicographic order is the term order of `install_less`: lanes most
   significant first, never straddling a word, the degree lane first for graded
   orders, then the exponents in increasing index (lex, grlex) or, for grevlex,
   the complements of the exponents in decreasing index. A lane is as wide as
   the bit length of the largest value it holds; exponent lanes are at most 16
   bits wide, otherwise the generic comparison sorts. */
struct install_keys {
    uint64_t *key;
    uint64_t words;
};

static inline int install_key_less(const struct install_keys *k,uint32_t g,uint32_t h) {
    const uint64_t *x=k->key+(size_t)g*k->words,*y=k->key+(size_t)h*k->words;
    for(uint64_t w=0;w<k->words;++w) if(x[w]!=y[w]) return x[w]<y[w];
    return 0;
}

/* Branch-free x < y for one- or two-word keys (a missing second word is 0). */
static inline int install_key2_less(const uint64_t *key,uint64_t words,uint32_t g,uint32_t h) {
    const uint64_t *x=key+(size_t)g*words,*y=key+(size_t)h*words;
    uint64_t x1=words==2?x[1]:0,y1=words==2?y[1]:0;
    return (x[0]<y[0])|((x[0]==y[0])&(x1<y1));
}

/* Stable merge sort of group identifiers under the packed keys; the same
   order as install_sort, since keys compare as install_less. Keys of one or
   two words merge without data-dependent branches. */
__attribute__((noinline))
static void install_sort_keys(const struct install_keys *k,uint32_t *ids,uint32_t *tmp,uint32_t m) {
    uint32_t *src=ids,*dst=tmp;
    int narrow=k->words<=2;
    for(uint32_t width=1;width<m;width*=2) {
        for(uint32_t start=0;start<m;start+=2*width) {
            uint32_t mid=start+width<m?start+width:m,stop=start+2*width<m?start+2*width:m;
            uint32_t l=start,r=mid,o=start;
            if(narrow) {
                while(l<mid && r<stop) {
                    uint32_t x=src[l],y=src[r];
                    uint32_t take=(uint32_t)install_key2_less(k->key,k->words,y,x);
                    dst[o++]=x^((x^y)&(0u-take));
                    r+=take;l+=1-take;
                }
                while(l<mid) dst[o++]=src[l++];
                while(r<stop) dst[o++]=src[r++];
            } else {
                while(o<stop) {
                    if(l<mid && (r>=stop || !install_key_less(k,src[r],src[l]))) dst[o++]=src[l++];
                    else dst[o++]=src[r++];
                }
            }
        }
        uint32_t *t=src;src=dst;dst=t;
    }
    if(src!=ids) memcpy(ids,src,(size_t)m*4);
}

static inline unsigned install_bit_length(uint64_t x) {
    unsigned b=0;
    while(x) {++b;x>>=1;}
    return b;
}

/* Writes the packed keys of the m groups into a fresh `key` buffer of m*words
   words (2*m words when words is 1, the second half scratch for
   install_sort_flat) and the unused low bits of the last word into `spare`;
   returns 0, writing nothing, when an exponent lane would exceed 16 bits or
   allocation fails. `top` is the bitwise OR of every exponent and `dtop` the
   largest degree. Every key starts from the key of the zero exponent vector
   (all lanes zero, or for grevlex all lanes at their maximum) and then sets
   the degree lane and the lanes of the group's nonzero exponents; for
   grevlex the complement of x in an all-ones lane is the lane xor x. */
__attribute__((noinline))
static int install_pack(uint8_t order,const struct install_sparse *s,const uint64_t *degree,uint64_t arity,
        uint32_t m,uint32_t top,uint64_t dtop,uint64_t **key,uint64_t *words,unsigned *spare) {
    unsigned eb=install_bit_length(top),db=install_bit_length(dtop);
    if(eb>16) return 0;
    if(!eb) eb=1;
    if(!db) db=1;
    uint32_t *lane_word=malloc((size_t)arity*4);
    uint8_t *lane_shift=malloc((size_t)arity);
    if(!lane_word || !lane_shift) {free(lane_word);free(lane_shift);return 0;}
    /* Dry walk of the layout: each variable's lane, the word count and the
       spare bits of the last word. */
    uint64_t w=1;
    unsigned pos=64;
    if(order!=0) pos-=db;
    for(uint64_t j=0;j<arity;++j) {
        uint64_t k=order==2?arity-1-j:j;
        if(eb>pos) {++w;pos=64;}
        pos-=eb;
        lane_word[k]=(uint32_t)(w-1);lane_shift[k]=(uint8_t)pos;
    }
    uint64_t *base=calloc((size_t)w,8);
    uint64_t *out=calloc((size_t)(m?m:1)*w*(w==1?2:1),8);
    if(!base || !out) {free(lane_word);free(lane_shift);free(base);free(out);return 0;}
    uint64_t lane_max=(UINT64_C(1)<<eb)-1;
    if(order==2) for(uint64_t k=0;k<arity;++k) base[lane_word[k]]|=lane_max<<lane_shift[k];
    for(uint32_t g=0;g<m;++g) {
        uint64_t *o=out+(size_t)g*w;
        memcpy(o,base,(size_t)w*8);
        if(order!=0) o[0]|=degree[g]<<(64-db);
        for(uint32_t e=s->off[g];e<s->off[g+1];++e) {
            uint32_t k=s->idx[e];
            uint64_t x=(uint64_t)s->val[e]<<lane_shift[k];
            if(order==2) o[lane_word[k]]^=x; else o[lane_word[k]]|=x;
        }
    }
    free(lane_word);free(lane_shift);free(base);
    *key=out;*words=w;*spare=pos;
    return 1;
}

/* Stable merge sort of one-word keys by value, with a branch-free merge;
   `tmp` holds m words. Callers embed distinct identifiers in the spare low
   bits, so the keys are distinct and the order is that of the key prefixes. */
__attribute__((noinline))
static void install_sort_flat(uint64_t *keys,uint64_t *tmp,uint32_t m) {
    uint64_t *src=keys,*dst=tmp;
    for(uint32_t width=1;width<m;width*=2) {
        for(uint32_t start=0;start<m;start+=2*width) {
            uint32_t mid=start+width<m?start+width:m,stop=start+2*width<m?start+2*width:m;
            uint32_t l=start,r=mid,o=start;
            while(l<mid && r<stop) {
                uint64_t x=src[l],y=src[r],take=y<x;
                dst[o++]=x^((x^y)&(0-take));
                r+=(uint32_t)take;l+=1-(uint32_t)take;
            }
            while(l<mid) dst[o++]=src[l++];
            while(r<stop) dst[o++]=src[r++];
        }
        uint64_t *t=src;src=dst;dst=t;
    }
    if(src!=keys) memcpy(keys,src,(size_t)m*8);
}


/* Least-significant-digit radix sort of m distinct one-word keys by their
   bits from `low` up, in 8-bit digits; `tmp` holds m words. Digits on which
   every key agrees are skipped. Callers embed distinct identifiers below
   `low` and the key prefixes from `low` up are distinct, so the order is that
   of install_sort_flat. */
__attribute__((noinline))
static void install_radix_flat(uint64_t *keys,uint64_t *tmp,uint32_t m,unsigned low) {
    if(m<2) return;
    uint64_t all=keys[0],any=keys[0];
    for(uint32_t i=1;i<m;++i) {all&=keys[i];any|=keys[i];}
    uint64_t varies=all^any;
    uint64_t *src=keys,*dst=tmp;
    for(unsigned shift=low;shift<64;shift+=8) {
        if(!((varies>>shift)&0xff)) continue;
        uint32_t count[256];
        memset(count,0,sizeof count);
        for(uint32_t i=0;i<m;++i) ++count[(src[i]>>shift)&0xff];
        uint32_t at=0;
        for(unsigned d=0;d<256;++d) {uint32_t c=count[d];count[d]=at;at+=c;}
        for(uint32_t i=0;i<m;++i) dst[count[(src[i]>>shift)&0xff]++]=src[i];
        uint64_t *t=src;src=dst;dst=t;
    }
    if(src!=keys) memcpy(keys,src,(size_t)m*8);
}

/* Sort m one-word keys as install_sort_flat does: merge sort for short runs,
   radix sort from bit `low` up otherwise. */
static inline void install_sort_short(uint64_t *keys,uint64_t *tmp,uint32_t m,unsigned low) {
    if(m<=64) install_sort_flat(keys,tmp,m);
    else install_radix_flat(keys,tmp,m,low);
}

/* The scan on dense u32 LCM vectors, for frames of at most INSTALL_DENSE
   variables, where a pass over every variable is cheaper than merging
   supports. It computes the same plan as install_scan. */
struct install_dense_context {
    const uint32_t *lcm;      /* group-major exponent vectors */
    const uint64_t *degree;   /* per group */
    uint64_t arity;
    uint8_t order;
};

/* Strict term-order comparison: 0 lex, 2 grevlex, any other code grlex. */
static inline int install_dense_less(const struct install_dense_context *c,uint32_t g,uint32_t h) {
    if(c->order!=0 && c->degree[g]!=c->degree[h]) return c->degree[g]<c->degree[h];
    const uint32_t *x=c->lcm+(size_t)g*c->arity,*y=c->lcm+(size_t)h*c->arity;
    if(c->order==2) {
        for(uint64_t k=c->arity;k-->0;) if(x[k]!=y[k]) return y[k]<x[k];
    } else {
        for(uint64_t k=0;k<c->arity;++k) if(x[k]!=y[k]) return x[k]<y[k];
    }
    return 0;
}

/* Bottom-up stable merge sort of group identifiers. */
static void install_dense_sort(const struct install_dense_context *c,uint32_t *ids,uint32_t *tmp,uint32_t m) {
    uint32_t *src=ids,*dst=tmp;
    for(uint32_t width=1;width<m;width*=2) {
        for(uint32_t start=0;start<m;start+=2*width) {
            uint32_t mid=start+width<m?start+width:m,stop=start+2*width<m?start+2*width:m;
            uint32_t l=start,r=mid,o=start;
            while(o<stop) {
                if(l<mid && (r>=stop || !install_dense_less(c,src[r],src[l]))) dst[o++]=src[l++];
                else dst[o++]=src[r++];
            }
        }
        uint32_t *t=src;src=dst;dst=t;
    }
    if(src!=ids) memcpy(ids,src,(size_t)m*4);
}

/* Writes the packed keys of the m groups into a fresh `key` buffer of m*words
   words (2*m words when words is 1, the second half scratch for
   install_sort_flat) and the unused low bits of the last word into `spare`;
   returns 0, writing nothing, when an exponent lane would exceed 16 bits or
   allocation fails. `top` is the bitwise OR of every exponent and `dtop` the
   largest degree. */
__attribute__((noinline))
static int install_dense_pack(uint8_t order,const uint32_t *lcm,const uint64_t *degree,uint64_t arity,
        uint32_t m,uint32_t top,uint64_t dtop,uint64_t **key,uint64_t *words,unsigned *spare) {
    unsigned eb=install_bit_length(top),db=install_bit_length(dtop);
    if(eb>16) return 0;
    if(!eb) eb=1;
    if(!db) db=1;
    /* Dry walk of the layout: word count and spare bits of the last word. */
    uint64_t w=1;
    unsigned pos=64;
    if(order!=0) pos-=db;
    for(uint64_t k=0;k<arity;++k) {
        if(eb>pos) {++w;pos=64;}
        pos-=eb;
    }
    uint64_t *out=calloc((size_t)(m?m:1)*w*(w==1?2:1),8);
    if(!out) return 0;
    uint64_t lane_max=(UINT64_C(1)<<eb)-1;
    for(uint32_t g=0;g<m;++g) {
        uint64_t *o=out+(size_t)g*w;
        const uint32_t *v=lcm+(size_t)g*arity;
        unsigned at=64;
#define INSTALL_LANE(value,width) do { if((width)>at) {++o;at=64;} at-=(width); \
        *o|=(uint64_t)(value)<<at; } while(0)
        if(order!=0) INSTALL_LANE(degree[g],db);
        if(order==2) for(uint64_t k=arity;k-->0;) INSTALL_LANE(lane_max-v[k],eb);
        else for(uint64_t k=0;k<arity;++k) INSTALL_LANE(v[k],eb);
#undef INSTALL_LANE
    }
    *key=out;*words=w;*spare=pos;
    return 1;
}

/* One-byte exponents with AVX-512BW/VL: the LCM of rows a and b of at most
   32 exponents, from masked loads that touch exactly the rows' bytes. Writes
   the LCM as `arity` u32 words to v and as 32 zero-padded bytes to z8, its
   degree, support bits (bit i for a nonzero exponent i < 32), grouping hash
   and the OR of its exponents; returns bit 0 for coprime rows, bit 1 when b
   divides a and bit 2 when a divides b. The helpers are inlined only into
   install_scan_dense_avx512; the rest of this file keeps its baseline target. */
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) && !defined(HEX_GROEBNER_NO_AVX512)
#include <immintrin.h>
#define INSTALL_AVX512 1
__attribute__((target("avx512f,avx512bw,avx512vl")))
static inline unsigned install_lcm8(const uint8_t *a,const uint8_t *b,unsigned arity,uint32_t *v,
        uint8_t *z8,uint64_t *degree,uint64_t *bits,uint64_t *hash,uint32_t *high) {
    __mmask32 k=arity>=32?~(__mmask32)0:(((__mmask32)1<<arity)-1);
    __m256i x=_mm256_maskz_loadu_epi8(k,a),y=_mm256_maskz_loadu_epi8(k,b);
    __m256i z=_mm256_max_epu8(x,y);
    _mm256_storeu_si256((__m256i *)(void *)z8,z);
    _mm512_mask_storeu_epi32(v,(__mmask16)k,_mm512_cvtepu8_epi32(_mm256_castsi256_si128(z)));
    if(arity>16)
        _mm512_mask_storeu_epi32(v+16,(__mmask16)(k>>16),_mm512_cvtepu8_epi32(_mm256_extracti128_si256(z,1)));
    __m256i sums=_mm256_sad_epu8(z,_mm256_setzero_si256());
    __m128i t=_mm_add_epi64(_mm256_castsi256_si128(sums),_mm256_extracti128_si256(sums,1));
    *degree=(uint64_t)_mm_cvtsi128_si64(t)+(uint64_t)_mm_extract_epi64(t,1);
    *bits=(uint32_t)_mm256_test_epi8_mask(z,z);
    uint64_t w[4];
    memcpy(w,z8,32);
    *hash=w[0]*UINT64_C(0x9e3779b97f4a7c15)+w[1]*UINT64_C(0xbf58476d1ce4e5b9)+
        w[2]*UINT64_C(0x94d049bb133111eb)+w[3]*UINT64_C(0xd6e8feb86659fd93);
    uint64_t o=w[0]|w[1]|w[2]|w[3];
    o|=o>>32;o|=o>>16;o|=o>>8;
    *high=(uint32_t)(o&0xff);
    unsigned coprime=!(_mm256_test_epi8_mask(x,x)&_mm256_test_epi8_mask(y,y));
    unsigned divided=!_mm256_cmpgt_epu8_mask(y,x),divides=!_mm256_cmpgt_epu8_mask(x,y);
    return coprime|divided<<1|divides<<2;
}
/* Whether two 32-byte LCM byte vectors are equal. */
__attribute__((target("avx512f,avx512bw,avx512vl")))
static inline int install_equal8(const uint8_t *x,const uint8_t *y) {
    return _mm256_cmpeq_epi8_mask(_mm256_loadu_si256((const __m256i *)(const void *)x),
        _mm256_loadu_si256((const __m256i *)(const void *)y))==~(__mmask32)0;
}
/* Whether the 32-byte LCM byte vector x divides y bytewise. */
__attribute__((target("avx512f,avx512bw,avx512vl")))
static inline int install_divides8(const uint8_t *x,const uint8_t *y) {
    return !_mm256_cmpgt_epu8_mask(_mm256_loadu_si256((const __m256i *)(const void *)x),
        _mm256_loadu_si256((const __m256i *)(const void *)y));
}
static int install_simd(void) {
    return __builtin_cpu_supports("avx512f") && __builtin_cpu_supports("avx512bw") &&
        __builtin_cpu_supports("avx512vl");
}
#else
static unsigned install_lcm8(const uint8_t *a,const uint8_t *b,unsigned arity,uint32_t *v,
        uint8_t *z8,uint64_t *degree,uint64_t *bits,uint64_t *hash,uint32_t *high) {
    (void)a;(void)b;(void)arity;(void)v;(void)z8;(void)degree;(void)bits;(void)hash;(void)high;
    return 0;
}
static int install_equal8(const uint8_t *x,const uint8_t *y) {(void)x;(void)y;return 0;}
static int install_divides8(const uint8_t *x,const uint8_t *y) {(void)x;(void)y;return 0;}
#endif

/* `leads` holds n identifiers already checked below count, and `ids` n basis
   indices; `flags` and the zeroed `row` are as for install_scan. On status 1 the
   caller releases the groups with install_release. With `simd`, one-byte
   exponents take install_lcm8 and group on its byte vectors; the plan is the
   same. */
static inline __attribute__((always_inline)) struct install_plan install_scan_dense_with(uint8_t order,
        unsigned width,uint64_t arity,uint64_t b,const uint8_t *arena,const uint8_t *meta,
        const uint32_t *leads,const uint32_t *ids,uint64_t n,uint8_t *flags,uint8_t *row,int simd) {
    struct install_plan plan;memset(&plan,0,sizeof plan);
    plan.flags=flags;plan.row=row;
    plan.status=3;
    uint64_t slots=1;
    while(slots<2*n) slots*=2;
    size_t vector_bytes=(size_t)(n*arity)*4;
    uint32_t *lcm=malloc(vector_bytes?vector_bytes:1),*bvec=malloc((size_t)arity*4);
    uint64_t *mult=malloc((size_t)arity*8);
    uint64_t *degree=malloc((size_t)(n?n:1)*8),*mask=malloc((size_t)(n?n:1)*8);
    uint32_t *table=calloc((size_t)slots,4),*rep=malloc((size_t)(n?n:1)*4);
    uint32_t *sorted=malloc((size_t)(n?n:1)*4),*tmp=malloc((size_t)(n?n:1)*4),*minimal=malloc((size_t)(n?n:1)*4);
    plan.groups=malloc((size_t)(n?n:1)*12);plan.degrees=malloc((size_t)(n?n:1)*8);
    int bytes=simd && width==1;
    uint8_t *z8=bytes?malloc((size_t)(n?n:1)*32):NULL;
    if(!lcm || !bvec || !mult || !degree || !mask || !table || !rep || !sorted || !tmp ||
       !minimal || !plan.groups || !plan.degrees || (bytes && !z8)) {
        install_release(&plan);goto done;
    }
    const uint8_t *brow=arena+(size_t)b*arity*width;
    uint32_t top=0;
    uint64_t dtop=0;
    for(uint64_t i=0;i<arity;++i) {
        bvec[i]=install_read(arena+((size_t)b*arity+i)*width,width);
        mult[i]=install_multiplier(i);
    }
    uint32_t m=0;
    uint64_t mb=install_mask(meta,b);
    plan.retire=(uint32_t)n;plan.redundant=(uint32_t)n;
    for(uint64_t p=0;p<n;++p) {
        uint64_t ma=install_mask(meta,leads[p]);
        if(!(ma&mb)) {
            install_product(&plan,n,p,ids[p],!mb && install_row_divides(arena,width,arity,b,leads[p]),
                !ma && install_row_divides(arena,width,arity,leads[p],b));
            continue;
        }
        const uint8_t *a=arena+(size_t)leads[p]*arity*width;
        uint32_t *v=lcm+(size_t)m*arity;   /* candidate slot for a new group */
        uint64_t d=0,bits=0,hash=0;
        uint32_t high=0;
        int product=1,divided=1,divides=1;
        uint8_t *zv=bytes?z8+(size_t)m*32:NULL;
        if(bytes) {
            unsigned r=install_lcm8(a,brow,(unsigned)arity,v,zv,&d,&bits,&hash,&high);
            product=(int)(r&1);divided=(int)((r>>1)&1);divides=(int)((r>>2)&1);
        } else for(uint64_t i=0;i<arity;++i) {
            uint32_t x=install_read(a+i*width,width),y=bvec[i];
            uint32_t z=x>y?x:y;
            v[i]=z;d+=z;hash+=(uint64_t)z*mult[i];high|=z;
            if(z) bits|=UINT64_C(1)<<(i%64);
            if(x && y) product=0;
            if(y>x) divided=0;
            if(x>y) divides=0;
        }
        if(product) {install_product(&plan,n,p,ids[p],divided,divides);continue;}
        uint8_t flag=(uint8_t)((divided?4:0)|(divides?8:0));
        if(divided && plan.retire==n) plan.retire=(uint32_t)p;
        if(divides && plan.redundant==n) plan.redundant=(uint32_t)p;
        uint64_t s=install_finish(hash)&(slots-1);
        uint32_t g=UINT32_MAX;
        for(;;) {
            uint32_t entry=table[s];
            if(!entry) break;
            uint32_t h=entry-1;
            if(degree[h]==d && mask[h]==bits &&
               (bytes?install_equal8(z8+(size_t)h*32,zv):!memcmp(lcm+(size_t)h*arity,v,(size_t)arity*4))) {
                g=h;break;
            }
            s=(s+1)&(slots-1);
        }
        if(g==UINT32_MAX) {
            top|=high;
            if(d>dtop) dtop=d;
            table[s]=m+1;degree[m]=d;mask[m]=bits;rep[m]=(uint32_t)p;
            ++m;
        } else {++plan.duplicates;flag|=2;}
        plan.flags[p]=flag;
    }
    for(uint32_t g=0;g<m;++g) sorted[g]=g;
    {
        /* `top` ORs the exponents: its bit length is that of the largest. */
        struct install_keys k={NULL,0};
        unsigned spare=0;
        if(install_dense_pack(order,lcm,degree,arity,m,top,dtop,&k.key,&k.words,&spare)) {
            unsigned id_bits=install_bit_length(m?m-1:0);
            if(k.words==1 && id_bits<=spare) {
                uint64_t id_mask=(UINT64_C(1)<<id_bits)-1;
                for(uint32_t g=0;g<m;++g) k.key[g]|=g;
                install_sort_short(k.key,k.key+m,m,spare);
                for(uint32_t g=0;g<m;++g) sorted[g]=(uint32_t)(k.key[g]&id_mask);
            } else install_sort_keys(&k,sorted,tmp,m);
            free(k.key);
        } else {
            struct install_dense_context c={lcm,degree,arity,order};
            install_dense_sort(&c,sorted,tmp,m);
        }
    }
    /* As in install_scan, under a graded order only the `lower` minimal LCMs
       of smaller degree than g's can divide g. */
    uint32_t kept=0,lower=0;
    uint64_t level=0;
    for(uint32_t k=0;k<m;++k) {
        uint32_t g=sorted[k],tested=kept;
        const uint32_t *v=lcm+(size_t)g*arity;
        if(order!=0 && (k==0 || degree[g]!=level)) {level=degree[g];lower=kept;}
        uint32_t scan=order!=0?lower:kept;
        for(uint32_t t=0;t<scan;++t) {
            uint32_t h=minimal[t];
            if(degree[h]>degree[g] || (mask[h]&~mask[g])) continue;
            if(bytes) {
                if(install_divides8(z8+(size_t)h*32,z8+(size_t)g*32)) {tested=t;break;}
                continue;
            }
            const uint32_t *u=lcm+(size_t)h*arity;
            uint64_t i=0;
            while(i<arity && u[i]<=v[i]) ++i;
            if(i==arity) {tested=t;break;}
        }
        int dominated=tested<kept;
        if(!dominated) minimal[kept++]=g;
        plan.groups[3*k]=rep[g];plan.groups[3*k+1]=tested;
        plan.groups[3*k+2]=dominated?2u:0u;
        plan.degrees[2*k]=(uint32_t)degree[g];plan.degrees[2*k+1]=(uint32_t)(degree[g]>>32);
    }
    plan.group_count=m;
    plan.status=1;
done:
    free(lcm);free(bvec);free(mult);free(degree);free(mask);free(table);free(rep);
    free(sorted);free(tmp);free(minimal);free(z8);
    return plan;
}

#define INSTALL_DENSE_PARAMS uint8_t order,unsigned width,uint64_t arity,uint64_t b,const uint8_t *arena, \
    const uint8_t *meta,const uint32_t *leads,const uint32_t *ids,uint64_t n,uint8_t *flags,uint8_t *row
#define INSTALL_DENSE_ARGS order,width,arity,b,arena,meta,leads,ids,n,flags,row
__attribute__((noinline))
static struct install_plan install_scan_dense_base(INSTALL_DENSE_PARAMS) {
    return install_scan_dense_with(INSTALL_DENSE_ARGS,0);
}
#ifdef INSTALL_AVX512
__attribute__((target("avx512f,avx512bw,avx512vl"),noinline))
static struct install_plan install_scan_dense_avx512(INSTALL_DENSE_PARAMS) {
    return install_scan_dense_with(INSTALL_DENSE_ARGS,1);
}
#endif
/* The dense scan, on AVX-512BW/VL when the CPU supports it. */
static struct install_plan install_scan_dense(INSTALL_DENSE_PARAMS) {
#ifdef INSTALL_AVX512
    if(install_simd()) return install_scan_dense_avx512(INSTALL_DENSE_ARGS);
#endif
    return install_scan_dense_base(INSTALL_DENSE_ARGS);
}
#undef INSTALL_DENSE_PARAMS
#undef INSTALL_DENSE_ARGS

/* The nonzero exponents of one arena row, in increasing variable order. An
   all-zero 8-byte word of the row (whole exponents, since the width divides 8)
   is skipped with one load; the exponents of any other word are read singly,
   so the scan is independent of host byte order.

   Page-aligned, as is install_scan: their data-dependent branches alias in the
   branch predictor at some page offsets, depending on the ASLR load address
   (triangular200 paid about 10M extra mispredictions, +4-5% cycles, in about
   half the runs). Fixing both page offsets removed that mode. */
__attribute__((noinline,aligned(4096)))
static uint32_t install_support(const uint8_t *row,unsigned width,uint64_t arity,
        uint16_t *idx,uint32_t *val) {
    size_t bytes=(size_t)arity*width,at=0;
    uint32_t n=0;
    for(;at+8<=bytes;at+=8) {
        uint64_t word;
        memcpy(&word,row+at,8);
        if(!word) continue;
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
        /* Visit only the nonzero exponents: the lowest set bit lies in the
           first nonzero exponent, which is then cleared. */
        uint64_t lane=width==1?UINT64_C(0xff):width==2?UINT64_C(0xffff):UINT64_C(0xffffffff);
        while(word) {
            unsigned e=(unsigned)__builtin_ctzll(word)/(8*width);
            uint64_t x=(word>>(8*width*e))&lane;
            idx[n]=(uint16_t)(at/width+e);val[n++]=(uint32_t)x;
            word&=~(lane<<(8*width*e));
        }
#else
        for(size_t e=at/width;e<(at+8)/width;++e) {
            uint32_t x=install_read(row+e*width,width);
            if(x) {idx[n]=(uint16_t)e;val[n++]=x;}
        }
#endif
    }
    for(size_t e=at/width;e<arity;++e) {
        uint32_t x=install_read(row+e*width,width);
        if(x) {idx[n]=(uint16_t)e;val[n++]=x;}
    }
    return n;
}

/* Grow the sparse LCM store to hold `need` entries, doubling up to `limit`;
   0 on allocation failure, leaving the old buffers in place for release. */
__attribute__((noinline))
static int install_reserve(uint16_t **idx,uint32_t **val,size_t *cap,size_t need,size_t limit) {
    if(need<=*cap) return 1;
    size_t c=*cap?*cap:64;
    while(c<need) c*=2;
    if(c>limit) c=limit>need?limit:need;
    uint16_t *i=realloc(*idx,c*2);
    if(!i) return 0;
    *idx=i;
    uint32_t *v=realloc(*val,c*4);
    if(!v) return 0;
    *val=v;*cap=c;
    return 1;
}

/* `leads` holds n monomial identifiers and `ids` n basis indices; the caller
   supplies `flags` (n bytes) and `row`, zeroed and at least max(ids)/8+1 bytes
   long, which the plan fills. On status 1 the caller releases the groups with
   install_release. A pair whose support masks are disjoint is a product pair
   at the cost of one metadata load; it forms no LCM. Each other LCM is the
   merge of the supports of its two leading monomials, so such a pair costs one
   zero-skipping scan of the old row plus the two supports, rather than a pass
   over every variable. Page-aligned; see install_support. */
__attribute__((noinline,aligned(4096)))
static struct install_plan install_scan(uint8_t order,unsigned width,uint64_t arity,uint64_t count,
        uint64_t b,const uint8_t *arena,size_t arena_bytes,const uint8_t *meta,size_t meta_bytes,
        const uint32_t *leads,const uint32_t *ids,uint64_t n,uint8_t *flags,uint8_t *row) {
    struct install_plan plan;memset(&plan,0,sizeof plan);
    plan.flags=flags;plan.row=row;
    plan.status=3;
    if((width!=1 && width!=2 && width!=4) || arity==0 || arity>4096 || count>UINT32_MAX ||
       n>INSTALL_POSITIONS || n*arity>INSTALL_VISITS) return plan;
    plan.status=0;
    if(arena_bytes!=count*arity*width || meta_bytes!=count*24 || b>=count) return plan;
    for(uint64_t p=0;p<n;++p) if(leads[p]>=count) return plan;
    if(arity<=INSTALL_DENSE)
        return install_scan_dense(order,width,arity,b,arena,meta,leads,ids,n,flags,row);
    plan.status=3;
    uint64_t slots=1;
    while(slots<2*n) slots*=2;
    uint16_t *bi=malloc((size_t)arity*2),*ai=malloc((size_t)arity*2),*sidx=NULL;
    uint32_t *bv=malloc((size_t)arity*4),*av=malloc((size_t)arity*4),*sval=NULL;
    uint32_t *off=malloc((size_t)(n+1)*4);
    /* Before position p the store holds at most p*arity entries, and a
       candidate adds at most 2*arity, so (n+1)*arity entries always suffice. */
    size_t cap=0,limit=(size_t)(n+1)*arity;
    uint64_t *mult=malloc((size_t)arity*8);
    uint64_t *degree=malloc((size_t)(n?n:1)*8),*mask=malloc((size_t)(n?n:1)*8),*kmask=malloc((size_t)(n?n:1)*8);
    uint32_t *table=calloc((size_t)slots,4),*rep=malloc((size_t)(n?n:1)*4);
    uint32_t *sorted=malloc((size_t)(n?n:1)*4),*tmp=malloc((size_t)(n?n:1)*4),*minimal=malloc((size_t)(n?n:1)*4);
    plan.groups=malloc((size_t)(n?n:1)*12);plan.degrees=malloc((size_t)(n?n:1)*8);
    if(!bi || !ai || !bv || !av || !off || !mult || !degree || !mask || !kmask || !table || !rep ||
       !sorted || !tmp || !minimal || !plan.groups || !plan.degrees ||
       !install_reserve(&sidx,&sval,&cap,(size_t)n*4+arity,limit)) {
        install_release(&plan);goto done;
    }
    uint32_t top=0;
    uint64_t dtop=0;
    for(uint64_t i=0;i<arity;++i) mult[i]=install_multiplier(i);
    uint32_t bn=install_support(arena+(size_t)b*arity*width,width,arity,bi,bv);
    uint32_t m=0;
    size_t tail=0;
    off[0]=0;
    uint64_t mb=install_mask(meta,b);
    plan.retire=(uint32_t)n;plan.redundant=(uint32_t)n;
    for(uint64_t p=0;p<n;++p) {
        uint64_t ma=install_mask(meta,leads[p]);
        if(!(ma&mb)) {
            install_product(&plan,n,p,ids[p],!mb && install_row_divides(arena,width,arity,b,leads[p]),
                !ma && install_row_divides(arena,width,arity,leads[p],b));
            continue;
        }
        uint32_t vn=0,high=0;
        uint64_t d=0,bits=0,hash=0;
        int product=1,divided=1,divides=1;
        uint32_t an=install_support(arena+(size_t)leads[p]*arity*width,width,arity,ai,av),i=0,j=0;
        if(!install_reserve(&sidx,&sval,&cap,tail+an+bn,limit)) {install_release(&plan);goto done;}
        uint16_t *vi=sidx+tail;   /* candidate entries for a new group */
        uint32_t *vv=sval+tail;
        while(i<an || j<bn) {
            uint32_t k,x=0,y=0;
            if(j<bn && (i==an || bi[j]<=ai[i])) {k=bi[j];y=bv[j++];}
            else k=ai[i];
            if(i<an && ai[i]==k) x=av[i++];
            uint32_t z=x>y?x:y;
            vi[vn]=(uint16_t)k;vv[vn++]=z;
            d+=z;hash+=(uint64_t)z*mult[k];high|=z;
            bits|=UINT64_C(1)<<(k%64);
            if(x && y) product=0;
            if(y>x) divided=0;
            if(x>y) divides=0;
        }
        if(product) {install_product(&plan,n,p,ids[p],divided,divides);continue;}
        uint8_t flag=(uint8_t)((divided?4:0)|(divides?8:0));
        if(divided && plan.retire==n) plan.retire=(uint32_t)p;
        if(divides && plan.redundant==n) plan.redundant=(uint32_t)p;
        uint64_t s=install_finish(hash)&(slots-1);
        uint32_t g=UINT32_MAX;
        for(;;) {
            uint32_t entry=table[s];
            if(!entry) break;
            uint32_t h=entry-1;
            if(degree[h]==d && mask[h]==bits && off[h+1]-off[h]==vn &&
               !memcmp(sidx+off[h],vi,(size_t)vn*2) && !memcmp(sval+off[h],vv,(size_t)vn*4)) {g=h;break;}
            s=(s+1)&(slots-1);
        }
        if(g==UINT32_MAX) {
            top|=high;
            if(d>dtop) dtop=d;
            table[s]=m+1;degree[m]=d;mask[m]=bits;rep[m]=(uint32_t)p;
            tail+=vn;off[++m]=(uint32_t)tail;
        } else {++plan.duplicates;flag|=2;}
        plan.flags[p]=flag;
    }
    struct install_sparse lcm={off,sidx,sval};
    for(uint32_t g=0;g<m;++g) sorted[g]=g;
    {
        /* `top` ORs the exponents: its bit length is that of the largest. */
        struct install_keys k={NULL,0};
        unsigned spare=0;
        if(install_pack(order,&lcm,degree,arity,m,top,dtop,&k.key,&k.words,&spare)) {
            unsigned id_bits=install_bit_length(m?m-1:0);
            if(k.words==1 && id_bits<=spare) {
                uint64_t id_mask=(UINT64_C(1)<<id_bits)-1;
                for(uint32_t g=0;g<m;++g) k.key[g]|=g;
                install_sort_flat(k.key,k.key+m,m);
                for(uint32_t g=0;g<m;++g) sorted[g]=(uint32_t)(k.key[g]&id_mask);
            } else install_sort_keys(&k,sorted,tmp,m);
            free(k.key);
        } else {
            struct install_context c={lcm,degree,order};
            install_sort(&c,sorted,tmp,m);
        }
    }
    /* The minimal LCMs so far, in insertion order, with their masks side by
       side. A graded order sorts them by degree, all at most g's, and a divisor
       of g other than g itself has smaller degree: only the `lower` minimal
       LCMs inserted before the first group of g's degree can divide g. */
    uint32_t kept=0,lower=0;
    uint64_t level=0;
    for(uint32_t k=0;k<m;++k) {
        uint32_t g=sorted[k],tested=kept;
        uint32_t gs=off[g],ge=off[g+1];
        uint64_t gm=~mask[g];
        if(order!=0 && (k==0 || degree[g]!=level)) {level=degree[g];lower=kept;}
        uint32_t scan=order!=0?lower:kept;
        for(uint32_t t=0;t<scan;++t) {
            if(kmask[t]&gm) continue;
            uint32_t h=minimal[t];
            if(degree[h]>degree[g] || off[h+1]-off[h]>ge-gs) continue;
            /* The support of a divisor lies in that of g, exponent by exponent below. */
            uint32_t x=off[h],xe=off[h+1],y=gs;
            for(;x<xe;++x,++y) {
                while(y<ge && sidx[y]<sidx[x]) ++y;
                if(y==ge || sidx[y]!=sidx[x] || sval[y]<sval[x]) break;
            }
            if(x==xe) {tested=t;break;}
        }
        int dominated=tested<kept;
        if(!dominated) {kmask[kept]=mask[g];minimal[kept++]=g;}
        plan.groups[3*k]=rep[g];plan.groups[3*k+1]=tested;
        plan.groups[3*k+2]=dominated?2u:0u;
        plan.degrees[2*k]=(uint32_t)degree[g];plan.degrees[2*k+1]=(uint32_t)(degree[g]>>32);
    }
    plan.group_count=m;
    plan.status=1;
done:
    free(bi);free(ai);free(bv);free(av);free(off);free(sidx);free(sval);
    free(mult);free(degree);free(mask);free(kmask);free(table);free(rep);
    free(sorted);free(tmp);free(minimal);
    return plan;
}

#ifndef HEX_GROEBNER_NO_LEAN
/* Serialize u32 words little-endian, independent of host byte order. */
static lean_object *install_words(const uint32_t *data,size_t words) {
    lean_object *out=lean_alloc_sarray(1,words*4,words*4);
    uint8_t *o=lean_sarray_cptr(out);
    for(size_t i=0;i<words;++i) {
        uint32_t w=data[i];
        o[4*i]=(uint8_t)w;o[4*i+1]=(uint8_t)(w>>8);o[4*i+2]=(uint8_t)(w>>16);o[4*i+3]=(uint8_t)(w>>24);
    }
    return out;
}

static lean_object *install_bytes(const uint8_t *data,size_t size) {
    lean_object *out=lean_alloc_sarray(1,size,size);
    if(size) memcpy(lean_sarray_cptr(out),data,size);
    return out;
}

/* Reads n boxed identifiers into out; 0 unless every one is a scalar below `bound`. */
static int install_unbox(b_lean_obj_arg array,size_t n,uint64_t bound,uint32_t *out) {
    for(size_t p=0;p<n;++p) {
        lean_object *x=lean_array_get_core(array,p);
        if(!lean_is_scalar(x) || lean_unbox(x)>=bound) return 0;
        out[p]=(uint32_t)lean_unbox(x);
    }
    return 1;
}

/* ABI: order, width are u8; arity, count and the new identifier are u64;
   arena is a borrowed ByteArray of count*arity little-endian exponents of the
   given width, metadata a borrowed ByteArray of count 24-byte records; leads
   and ids are borrowed Array Nat. A non-scalar lead or basis index exceeds
   every admitted bound and returns status 0, exactly as the portable model
   does. The result is Plan(flags,groups,row,degrees : ByteArray; products,duplicates,
   retire,redundant : Nat; status : UInt8), with object fields in declaration
   order. */
LEAN_EXPORT lean_obj_res lean_hex_groebner_install_scan(uint8_t order,uint8_t width,uint64_t arity,
        uint64_t count,uint64_t b,b_lean_obj_arg arena,b_lean_obj_arg metadata,b_lean_obj_arg leads,
        b_lean_obj_arg idx) {
    size_t n=lean_array_size(leads);
    struct install_plan plan;memset(&plan,0,sizeof plan);
    plan.status=3;
    lean_object *flags=NULL,*row=NULL;
    if((width==1 || width==2 || width==4) && arity && arity<=4096 && count<=UINT32_MAX &&
       n<=INSTALL_POSITIONS && n*arity<=INSTALL_VISITS) {
        uint32_t *ids=malloc(n?n*8:1);
        if(!ids) lean_internal_panic_out_of_memory();
        if(lean_array_size(idx)!=n || !install_unbox(leads,n,count,ids) ||
           !install_unbox(idx,n,UINT64_C(1)<<32,ids+n)) plan.status=0;
        else {
            uint32_t top=0;
            for(size_t p=0;p<n;++p) if(ids[n+p]>top) top=ids[n+p];
            size_t cap=(size_t)(top>>3)+1;
            flags=lean_alloc_sarray(1,n,n);
            row=lean_alloc_sarray(1,cap,cap);
            memset(lean_sarray_cptr(row),0,cap);
            plan=install_scan(order,width,arity,count,b,lean_sarray_cptr(arena),lean_sarray_size(arena),
                lean_sarray_cptr(metadata),lean_sarray_size(metadata),ids,ids+n,n,
                lean_sarray_cptr(flags),lean_sarray_cptr(row));
            /* Admitted frames decline only on private allocation failure;
               abort as the Lean runtime does rather than diverge from `scanPortable`. */
            if(plan.status==3) lean_internal_panic_out_of_memory();
        }
        free(ids);
    }
    lean_object *out=lean_alloc_ctor(0,8,1);
    if(plan.status==1) {
        lean_to_sarray(row)->m_size=plan.row_bytes;
        lean_ctor_set(out,0,flags);
        lean_ctor_set(out,1,install_words(plan.groups,(size_t)plan.group_count*3));
        lean_ctor_set(out,2,row);
        lean_ctor_set(out,3,install_words(plan.degrees,(size_t)plan.group_count*2));
        lean_ctor_set(out,4,lean_box(plan.product_count));
        lean_ctor_set(out,5,lean_box(plan.duplicates));
        lean_ctor_set(out,6,lean_box(plan.retire));
        lean_ctor_set(out,7,lean_box(plan.redundant));
    } else {
        if(flags) lean_dec_ref(flags);
        if(row) lean_dec_ref(row);
        for(unsigned k=0;k<4;++k) lean_ctor_set(out,k,install_bytes(NULL,0));
        for(unsigned k=4;k<8;++k) lean_ctor_set(out,k,lean_box(0));
    }
    install_release(&plan);
    lean_ctor_set_uint8(out,8*sizeof(void*),plan.status);
    return out;
}

/* Native.Install.tallyPortable: over the size/12 groups of three little-endian u32
   words, the dominated groups (flag bit 1), the divisor tests charged (one more
   for a dominated group) and the indices of the other groups, in order. The
   groups are borrowed; the result is Tally(dominated, tests : Nat;
   queued : Array Nat). */
LEAN_EXPORT lean_obj_res lean_hex_groebner_install_tally(b_lean_obj_arg groups) {
    const uint8_t *g=lean_sarray_cptr(groups);
    size_t n=lean_sarray_size(groups)/12,queued=0;
    uint64_t dominated=0,tests=0;
    for(size_t k=0;k<n;++k) {
        uint64_t tested=install_read(g+12*k+4,4),dom=(install_read(g+12*k+8,4)>>1)&1;
        dominated+=dom;tests+=tested+dom;
    }
    queued=n-(size_t)dominated;
    lean_object *ids=lean_alloc_array(queued,queued);
    lean_object **out=lean_array_cptr(ids);
    for(size_t k=0;k<n;++k) if(!((install_read(g+12*k+8,4)>>1)&1)) *out++=lean_box(k);
    lean_object *t=lean_alloc_ctor(0,3,0);
    lean_ctor_set(t,0,lean_uint64_to_nat(dominated));
    lean_ctor_set(t,1,lean_uint64_to_nat(tests));
    lean_ctor_set(t,2,ids);
    return t;
}
#endif
#endif
#endif
