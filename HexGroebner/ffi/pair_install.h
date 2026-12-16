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
   The LCM of every considered pair is a transient u32 exponent vector in a
   private buffer; no monomial-table state is read beyond the borrowed arena or
   written at all. Equal LCMs are grouped through a private open-addressing
   table (its hash is internal and unobservable), the distinct LCMs are sorted
   in increasing term order (on packed sort keys when exponents fit 16 bits)
   and tested against the earlier minimal LCMs in insertion order.

   Admission (status 3 otherwise, mirrored by the portable model): width 1/2/4,
   1 <= arity <= 4096, count <= 2^32-1, at most 16384 positions and at most
   2^22 position-exponents. Hence private storage is below 32 MiB.
   Invalid geometry or an identifier outside the arena returns status 0. Private
   allocation failure makes install_scan return status 3; the Lean binding then
   panics out of memory, as Lean allocation does, so it never diverges from the
   portable model. */

#define INSTALL_POSITIONS 16384u
#define INSTALL_VISITS (UINT64_C(1)<<22)

struct install_plan {
    uint8_t *flags;      /* n bytes */
    uint32_t *groups;    /* 3 words per distinct LCM */
    uint32_t *products;  /* product positions */
    uint32_t group_count,product_count,duplicates,retire;
    uint8_t status;
};

static inline uint32_t install_read(const uint8_t *p,unsigned width) {
    if(width==1) return p[0];
    if(width==2) return (uint32_t)p[0]|((uint32_t)p[1]<<8);
    return (uint32_t)p[0]|((uint32_t)p[1]<<8)|((uint32_t)p[2]<<16)|((uint32_t)p[3]<<24);
}

struct install_context {
    const uint32_t *lcm;      /* group-major exponent vectors */
    const uint64_t *degree;   /* per group */
    uint64_t arity;
    uint8_t order;
};

/* Strict term-order comparison: 0 lex, 2 grevlex, any other code grlex. */
static inline int install_less(const struct install_context *c,uint32_t g,uint32_t h) {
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
   largest degree. */
static int install_pack(uint8_t order,const uint32_t *lcm,const uint64_t *degree,uint64_t arity,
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

static void install_release(struct install_plan *p) {
    free(p->flags);free(p->groups);free(p->products);
    p->flags=NULL;p->groups=NULL;p->products=NULL;
}

/* `leads` holds n identifiers already checked below count. On status 1 the
   caller owns the three plan buffers and releases them with install_release. */
__attribute__((noinline))
static struct install_plan install_scan(uint8_t order,unsigned width,uint64_t arity,uint64_t count,
        uint64_t b,const uint8_t *arena,size_t arena_bytes,const uint32_t *leads,uint64_t n) {
    struct install_plan plan;memset(&plan,0,sizeof plan);
    plan.status=3;
    if((width!=1 && width!=2 && width!=4) || arity==0 || arity>4096 || count>UINT32_MAX ||
       n>INSTALL_POSITIONS || n*arity>INSTALL_VISITS) return plan;
    plan.status=0;
    if(arena_bytes!=count*arity*width || b>=count) return plan;
    for(uint64_t p=0;p<n;++p) if(leads[p]>=count) return plan;
    plan.status=3;
    uint64_t slots=1;
    while(slots<2*n) slots*=2;
    size_t vector_bytes=(size_t)(n*arity)*4;
    uint32_t *lcm=malloc(vector_bytes?vector_bytes:1),*bvec=malloc((size_t)arity*4);
    uint64_t *mult=malloc((size_t)arity*8);
    uint64_t *degree=malloc((size_t)(n?n:1)*8),*mask=malloc((size_t)(n?n:1)*8);
    uint32_t *table=calloc((size_t)slots,4),*rep=malloc((size_t)(n?n:1)*4);
    uint8_t *rep_product=malloc((size_t)(n?n:1));
    uint32_t *sorted=malloc((size_t)(n?n:1)*4),*tmp=malloc((size_t)(n?n:1)*4),*minimal=malloc((size_t)(n?n:1)*4);
    plan.flags=malloc((size_t)(n?n:1));
    plan.groups=malloc((size_t)(n?n:1)*12);
    plan.products=malloc((size_t)(n?n:1)*4);
    if(!lcm || !bvec || !mult || !degree || !mask || !table || !rep || !rep_product || !sorted || !tmp ||
       !minimal || !plan.flags || !plan.groups || !plan.products) {
        install_release(&plan);goto done;
    }
    uint32_t top=0;
    uint64_t dtop=0;
    for(uint64_t i=0;i<arity;++i) {
        bvec[i]=install_read(arena+((size_t)b*arity+i)*width,width);
        mult[i]=install_multiplier(i);
    }
    uint32_t m=0;
    plan.retire=(uint32_t)n;
    for(uint64_t p=0;p<n;++p) {
        const uint8_t *a=arena+(size_t)leads[p]*arity*width;
        uint32_t *v=lcm+(size_t)m*arity;   /* candidate slot for a new group */
        uint64_t d=0,bits=0,hash=0;
        uint32_t high=0;
        int product=1,divided=1;
        for(uint64_t i=0;i<arity;++i) {
            uint32_t x=install_read(a+i*width,width),y=bvec[i];
            uint32_t z=x>y?x:y;
            v[i]=z;d+=z;hash+=(uint64_t)z*mult[i];high|=z;
            if(z) bits|=UINT64_C(1)<<(i%64);
            if(x && y) product=0;
            if(y>x) divided=0;
        }
        uint8_t flag=(uint8_t)((product?1:0)|(divided?4:0));
        if(divided && plan.retire==n) plan.retire=(uint32_t)p;
        if(product) plan.products[plan.product_count++]=(uint32_t)p;
        uint64_t s=install_finish(hash)&(slots-1);
        uint32_t g=UINT32_MAX;
        for(;;) {
            uint32_t entry=table[s];
            if(!entry) break;
            uint32_t h=entry-1;
            if(degree[h]==d && mask[h]==bits && !memcmp(lcm+(size_t)h*arity,v,(size_t)arity*4)) {g=h;break;}
            s=(s+1)&(slots-1);
        }
        if(g==UINT32_MAX) {
            top|=high;
            if(d>dtop) dtop=d;
            table[s]=m+1;degree[m]=d;mask[m]=bits;rep[m]=(uint32_t)p;rep_product[m]=(uint8_t)product;
            ++m;
        } else {
            if(!product || !rep_product[g]) {++plan.duplicates;flag|=2;}
            if(product && !rep_product[g]) {rep[g]=(uint32_t)p;rep_product[g]=1;}
        }
        plan.flags[p]=flag;
    }
    for(uint32_t g=0;g<m;++g) sorted[g]=g;
    {
        /* `top` ORs the exponents: its bit length is that of the largest. */
        struct install_keys k={NULL,0};
        unsigned spare=0;
        if(install_pack(order,lcm,degree,arity,m,top,dtop,&k.key,&k.words,&spare)) {
            unsigned id_bits=install_bit_length(m?m-1:0);
            if(k.words==1 && id_bits<=spare) {
                uint64_t id_mask=(UINT64_C(1)<<id_bits)-1;
                for(uint32_t g=0;g<m;++g) k.key[g]|=g;
                install_sort_flat(k.key,k.key+m,m);
                for(uint32_t g=0;g<m;++g) sorted[g]=(uint32_t)(k.key[g]&id_mask);
            } else install_sort_keys(&k,sorted,tmp,m);
            free(k.key);
        } else {
            struct install_context c={lcm,degree,arity,order};
            install_sort(&c,sorted,tmp,m);
        }
    }
    uint32_t kept=0;
    for(uint32_t k=0;k<m;++k) {
        uint32_t g=sorted[k],tested=kept;
        const uint32_t *v=lcm+(size_t)g*arity;
        for(uint32_t t=0;t<kept;++t) {
            uint32_t h=minimal[t];
            if(degree[h]>degree[g] || (mask[h]&~mask[g])) continue;
            const uint32_t *u=lcm+(size_t)h*arity;
            uint64_t i=0;
            while(i<arity && u[i]<=v[i]) ++i;
            if(i==arity) {tested=t;break;}
        }
        int dominated=tested<kept;
        if(!dominated) minimal[kept++]=g;
        plan.groups[3*k]=rep[g];plan.groups[3*k+1]=tested;
        plan.groups[3*k+2]=(uint32_t)((rep_product[g]?1:0)|(dominated?2:0));
    }
    plan.group_count=m;
    plan.status=1;
done:
    free(lcm);free(bvec);free(mult);free(degree);free(mask);free(table);free(rep);free(rep_product);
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

/* ABI: order, width are u8; arity, count and the new identifier are u64;
   arena is a borrowed ByteArray of count*arity little-endian exponents of the
   given width; leads is a borrowed Array Nat. A non-scalar lead exceeds every
   admitted count and returns status 0, exactly as the portable model does.
   The result is Plan(flags,groups,products : ByteArray; duplicates,retire : Nat;
   status : UInt8), with object fields in declaration order. */
LEAN_EXPORT lean_obj_res lean_hex_groebner_install_scan(uint8_t order,uint8_t width,uint64_t arity,
        uint64_t count,uint64_t b,b_lean_obj_arg arena,b_lean_obj_arg leads) {
    size_t n=lean_array_size(leads);
    struct install_plan plan;memset(&plan,0,sizeof plan);
    plan.status=3;
    uint32_t *ids=NULL;
    if((width==1 || width==2 || width==4) && arity && arity<=4096 && count<=UINT32_MAX &&
       n<=INSTALL_POSITIONS && n*arity<=INSTALL_VISITS) {
        ids=malloc(n?n*4:1);
        if(!ids) lean_internal_panic_out_of_memory();
        {
            int scalar=1;
            for(size_t p=0;p<n;++p) {
                lean_object *x=lean_array_get_core(leads,p);
                if(!lean_is_scalar(x) || lean_unbox(x)>=count) {scalar=0;break;}
                ids[p]=(uint32_t)lean_unbox(x);
            }
            if(!scalar) plan.status=0;
            else {
                plan=install_scan(order,width,arity,count,b,lean_sarray_cptr(arena),
                    lean_sarray_size(arena),ids,n);
                /* Admitted frames decline only on private allocation failure;
                   abort as the Lean runtime does rather than diverge from `scanPortable`. */
                if(plan.status==3) lean_internal_panic_out_of_memory();
            }
        }
    }
    free(ids);
    lean_object *out=lean_alloc_ctor(0,5,1);
    if(plan.status==1) {
        lean_ctor_set(out,0,install_bytes(plan.flags,n));
        lean_ctor_set(out,1,install_words(plan.groups,(size_t)plan.group_count*3));
        lean_ctor_set(out,2,install_words(plan.products,plan.product_count));
        lean_ctor_set(out,3,lean_box(plan.duplicates));
        lean_ctor_set(out,4,lean_box(plan.retire));
    } else {
        lean_ctor_set(out,0,install_bytes(NULL,0));
        lean_ctor_set(out,1,install_bytes(NULL,0));
        lean_ctor_set(out,2,install_bytes(NULL,0));
        lean_ctor_set(out,3,lean_box(0));
        lean_ctor_set(out,4,lean_box(0));
    }
    install_release(&plan);
    lean_ctor_set_uint8(out,5*sizeof(void*),plan.status);
    return out;
}
#endif
#endif
#endif
