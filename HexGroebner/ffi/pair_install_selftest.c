/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#define HEX_GROEBNER_NO_LEAN
#define HEX_GROEBNER_INSTALL_SELFTEST
#include "pair_install.h"
#include <stdio.h>
#if defined(__linux__)
#include <sys/mman.h>
#include <unistd.h>
#endif

/* Compares install_scan with an independent quadratic model: linear-search
   grouping, insertion sort and the same minimal-LCM test order. Read-only
   guard-page buffers catch overreads, underreads and writes to borrowed data.
   Built natively this checks the AVX-512 dense scan where the CPU has it, and
   with -DHEX_GROEBNER_NO_AVX512 the baseline scan. */

static void require(int condition,const char *message) {
    if(!condition) {fprintf(stderr,"pair_install_selftest: %s\n",message);exit(1);}
}
static void put(uint8_t *out,unsigned width,uint64_t value) {
    for(unsigned i=0;i<width;++i) out[i]=(uint8_t)(value>>(8*i));
}
struct buffer {uint8_t *data,*mapping;size_t size,mapped;};
static struct buffer buffer_new(size_t size,unsigned end) {
    struct buffer out={0};out.size=size;
#if defined(__linux__)
    size_t page=(size_t)sysconf(_SC_PAGESIZE),body=((size+page-1)/page)*page;
    if(!body) body=page;
    out.mapped=body+2*page;
    out.mapping=mmap(NULL,out.mapped,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    require(out.mapping!=MAP_FAILED,"mmap");
    require(!mprotect(out.mapping+page,body,PROT_READ|PROT_WRITE),"mprotect write");
    out.data=out.mapping+page+(end?body-size:0);
#else
    (void)end;out.mapping=calloc(size+1,1);require(out.mapping!=NULL,"allocation");out.data=out.mapping;
#endif
    memset(out.data,0,size);return out;
}
static void readonly(struct buffer *b) {
#if defined(__linux__)
    size_t page=(size_t)sysconf(_SC_PAGESIZE);
    require(!mprotect(b->mapping+page,b->mapped-2*page,PROT_READ),"mprotect read");
#else
    (void)b;
#endif
}
static void release(struct buffer b) {
#if defined(__linux__)
    require(!munmap(b.mapping,b.mapped),"munmap");
#else
    free(b.mapping);
#endif
}

static uint64_t state=0x243f6a8885a308d3u;
static uint64_t next(void) {state=state*6364136223846793005u+1442695040888963407u;return state>>33;}

static uint32_t get(const uint8_t *arena,unsigned width,uint64_t arity,uint64_t id,uint64_t i) {
    return install_read(arena+(id*arity+i)*width,width);
}

/* x < y in the term order; vectors given by explicit (a,b) pairs. */
static int model_less(uint8_t order,const uint32_t *x,const uint32_t *y,uint64_t arity) {
    uint64_t d=0,e=0;
    for(uint64_t i=0;i<arity;++i) {d+=x[i];e+=y[i];}
    if(order!=0 && d!=e) return d<e;
    for(uint64_t k=0;k<arity;++k) {
        uint64_t i=order==2?arity-1-k:k;
        if(x[i]!=y[i]) return order==2?y[i]<x[i]:x[i]<y[i];
    }
    return 0;
}

/* Metadata records for count identifiers: the support mask (bit i % 64 for
   every nonzero exponent i) when `coherent`, otherwise random masks, which the
   plan must follow exactly as the portable model does. */
static struct buffer metadata_new(const struct buffer *arena,unsigned width,uint64_t arity,uint64_t count,
        int coherent) {
    struct buffer meta=buffer_new(count*24,1);
    for(uint64_t id=0;id<count;++id) {
        uint64_t mask=0;
        if(coherent) {for(uint64_t i=0;i<arity;++i) if(get(arena->data,width,arity,id,i)) mask|=UINT64_C(1)<<(i%64);}
        else mask=next()%3==0?0:(next()<<33)^next()^(next()<<50);
        put(meta.data+id*24,8,next());put(meta.data+id*24+8,8,mask);put(meta.data+id*24+16,8,next());
    }
    readonly(&meta);
    return meta;
}

static uint64_t model_mask(const struct buffer *meta,uint64_t id) {
    uint64_t x=0;
    for(unsigned i=0;i<8;++i) x|=(uint64_t)meta->data[id*24+8+i]<<(8*i);
    return x;
}

static void check(uint8_t order,unsigned width,uint64_t arity,uint64_t count,uint64_t b,
        const struct buffer *arena,const struct buffer *meta,const uint32_t *leads,const uint32_t *ids,uint64_t n) {
    uint8_t *out_flags=malloc(n?n:1),*out_row=calloc(1<<17,1);
    require(out_flags && out_row,"output allocation");
    struct install_plan plan=install_scan(order,width,arity,count,b,arena->data,arena->size,meta->data,meta->size,
        leads,ids,n,out_flags,out_row);
    require(plan.status==1,"admitted plan completes");
    uint32_t *v=malloc((n?n:1)*arity*4),*rep=malloc((n?n:1)*4),*sorted=malloc((n?n:1)*4);
    uint8_t *flags=malloc(n?n:1),*row=calloc(1<<17,1);
    uint32_t m=0,dups=0,retire=(uint32_t)n,redundant=(uint32_t)n,products=0;
    size_t row_bytes=0;
    require(v && rep && sorted && flags && row,"model allocation");
    uint64_t mb=model_mask(meta,b);
    for(uint64_t p=0;p<n;++p) {
        uint32_t *w=v+(size_t)m*arity;
        uint64_t ma=model_mask(meta,leads[p]);
        int disjoint=!(ma&mb),coprime=1,b_le_a=1,a_le_b=1;
        for(uint64_t i=0;i<arity;++i) {
            uint32_t x=get(arena->data,width,arity,leads[p],i),y=get(arena->data,width,arity,b,i);
            w[i]=x>y?x:y;
            if(x && y) coprime=0;
            if(y>x) b_le_a=0;
            if(x>y) a_le_b=0;
        }
        int product=disjoint || coprime;
        int divided=(!disjoint || !mb) && b_le_a,divides=(!disjoint || !ma) && a_le_b;
        flags[p]=(uint8_t)((product?1:0)|(divided?4:0)|(divides?8:0));
        if(divided && retire==n) retire=(uint32_t)p;
        if(divides && redundant==n) redundant=(uint32_t)p;
        if(product) {
            row[ids[p]>>3]|=(uint8_t)(1u<<(ids[p]&7));
            if((size_t)(ids[p]>>3)+1>row_bytes) row_bytes=(size_t)(ids[p]>>3)+1;
            ++products;
            continue;
        }
        uint32_t g=0;
        while(g<m && memcmp(v+(size_t)g*arity,w,arity*4)) ++g;
        if(g==m) {rep[m]=(uint32_t)p;++m;}
        else {++dups;flags[p]|=2;}
    }
    require(products==plan.product_count && row_bytes==plan.row_bytes && !memcmp(row,plan.row,row_bytes),
        "product row");
    require(dups==plan.duplicates && retire==plan.retire && redundant==plan.redundant && m==plan.group_count,
        "plan summary");
    require(!memcmp(flags,plan.flags,n),"position flags");
    for(uint32_t g=0;g<m;++g) {
        uint32_t k=g;
        while(k>0 && model_less(order,v+(size_t)g*arity,v+(size_t)sorted[k-1]*arity,arity)) {sorted[k]=sorted[k-1];--k;}
        sorted[k]=g;
    }
    uint32_t kept=0,*minimal=malloc((m?m:1)*4);
    require(minimal!=NULL,"model minimal allocation");
    for(uint32_t k=0;k<m;++k) {
        uint32_t g=sorted[k],tested=kept;
        for(uint32_t t=0;t<kept && tested==kept;++t) {
            uint64_t i=0;
            while(i<arity && v[(size_t)minimal[t]*arity+i]<=v[(size_t)g*arity+i]) ++i;
            if(i==arity) tested=t;
        }
        int dominated=tested<kept;
        if(!dominated) minimal[kept++]=g;
        require(plan.groups[3*k]==rep[g] && plan.groups[3*k+1]==tested &&
            plan.groups[3*k+2]==(uint32_t)(dominated?2:0),"group record");
        uint64_t degree=0;
        for(uint64_t i=0;i<arity;++i) degree+=v[(size_t)g*arity+i];
        require(plan.degrees[2*k]==(uint32_t)degree && plan.degrees[2*k+1]==(uint32_t)(degree>>32),
            "group degree");
    }
    free(minimal);free(v);free(rep);free(sorted);free(flags);free(row);
    install_release(&plan);free(out_flags);free(out_row);
}

/* Basis indices for n positions: increasing with gaps, below 2^20. */
static uint32_t *indices(uint64_t n) {
    uint32_t *ids=malloc((n?n:1)*4),at=0;
    require(ids!=NULL,"ids allocation");
    for(uint64_t p=0;p<n;++p) {at+=1+(uint32_t)(next()%(n>4096?2:9));ids[p]=at%(1u<<20);}
    return ids;
}

/* Every order with coherent and with random masks. */
static void check_all(unsigned width,uint64_t arity,uint64_t count,const struct buffer *arena,
        const uint32_t *leads,uint64_t n) {
    uint32_t *ids=indices(n);
    for(int coherent=1;coherent>=0;--coherent) {
        struct buffer meta=metadata_new(arena,width,arity,count,coherent);
        for(uint8_t order=0;order<4;++order)
            check(order,width,arity,count,(uint32_t)(next()%count),arena,&meta,leads,ids,n);
        release(meta);
    }
    free(ids);
}

/* spread 0: zeros and the three largest values of the width (packed-key
   fallback); otherwise exponents below spread, so that spread and arity set
   the packed-key lane widths and word count. */
static void random_case(unsigned width,uint64_t arity,uint64_t count,uint64_t n,unsigned end,uint64_t spread) {
    struct buffer arena=buffer_new(count*arity*width,end);
    uint64_t top=width==1?255:width==2?65535:UINT32_MAX;
    for(uint64_t id=0;id<count;++id)
        for(uint64_t i=0;i<arity;++i) {
            uint64_t r=next()%5;
            uint64_t value=spread?(r<2?0:spread-1-next()%(r==4?spread:2)):(r<2?0:top-(r-2));
            put(arena.data+(id*arity+i)*width,width,value);
        }
    readonly(&arena);
    uint32_t *leads=malloc((n?n:1)*4);
    require(leads!=NULL,"leads allocation");
    for(uint64_t p=0;p<n;++p) leads[p]=(uint32_t)(next()%count);
    check_all(width,arity,count,&arena,leads,n);
    free(leads);release(arena);
}

/* Sparse rows, as leading monomials are: each row has at most `support`
   nonzero exponents at random variables, some rows are repeated, so that LCMs
   collide, and the new monomial shares variables with some rows only. */
static void sparse_case(unsigned width,uint64_t arity,uint64_t count,uint64_t n,unsigned end,uint64_t support) {
    struct buffer arena=buffer_new(count*arity*width,end);
    uint64_t top=width==1?255:width==2?65535:UINT32_MAX;
    for(uint64_t id=0;id<count;++id) {
        if(id && next()%4==0) {
            memcpy(arena.data+id*arity*width,arena.data+(next()%id)*arity*width,arity*width);
            continue;
        }
        uint64_t k=next()%(support+1);
        for(uint64_t j=0;j<k;++j) {
            uint64_t i=next()%arity,value=next()%8==0?top-next()%3:1+next()%3;
            put(arena.data+(id*arity+i)*width,width,value);
        }
    }
    readonly(&arena);
    uint32_t *leads=malloc((n?n:1)*4);
    require(leads!=NULL,"leads allocation");
    for(uint64_t p=0;p<n;++p) leads[p]=(uint32_t)(next()%count);
    check_all(width,arity,count,&arena,leads,n);
    free(leads);release(arena);
}

static void boundaries(void) {
    struct buffer arena=buffer_new(4*2,1);
    put(arena.data,1,1);put(arena.data+2,1,2);
    readonly(&arena);
    struct buffer meta=metadata_new(&arena,1,2,4,1);
    uint32_t leads[2]={0,1},ids[2]={0,9};
    uint8_t bf[2],br[2]={0,0};
    struct install_plan p;
    p=install_scan(0,3,2,4,0,arena.data,arena.size,meta.data,meta.size,leads,ids,2,bf,br);require(p.status==3,"width");
    p=install_scan(0,1,0,4,0,arena.data,arena.size,meta.data,meta.size,leads,ids,2,bf,br);require(p.status==3,"zero arity");
    p=install_scan(0,1,4097,4,0,arena.data,arena.size,meta.data,meta.size,leads,ids,2,bf,br);require(p.status==3,"arity cap");
    p=install_scan(0,1,2,UINT64_C(1)<<32,0,arena.data,arena.size,meta.data,meta.size,leads,ids,2,bf,br);
    require(p.status==3,"count cap");
    p=install_scan(0,1,2,4,0,arena.data,arena.size,meta.data,meta.size,leads,ids,(UINT64_C(1)<<20)+1,bf,br);
    require(p.status==3,"position cap");
    p=install_scan(0,1,128,4,0,arena.data,arena.size,meta.data,meta.size,leads,ids,(UINT64_C(1)<<19)+1,bf,br);
    require(p.status==3,"visit cap");
    p=install_scan(0,1,2,4,0,arena.data,arena.size-1,meta.data,meta.size,leads,ids,2,bf,br);require(p.status==0,"arena geometry");
    p=install_scan(0,1,2,4,0,arena.data,arena.size,meta.data,meta.size-1,leads,ids,2,bf,br);
    require(p.status==0,"metadata geometry");
    p=install_scan(0,1,2,4,4,arena.data,arena.size,meta.data,meta.size,leads,ids,2,bf,br);require(p.status==0,"new identifier");
    leads[1]=4;
    p=install_scan(0,1,2,4,0,arena.data,arena.size,meta.data,meta.size,leads,ids,2,bf,br);require(p.status==0,"lead identifier");
    p=install_scan(0,1,2,4,0,arena.data,arena.size,meta.data,meta.size,leads,ids,0,bf,br);
    require(p.status==1 && p.group_count==0 && p.retire==0 && p.redundant==0 && p.row_bytes==0,"empty");
    install_release(&p);
    release(meta);release(arena);
}

/* Only the new monomial carries the widest exponent, so the lane width must
   account for it: identifiers 0 = (3,0), 1 = (2,0), 2 = b = (0,top), with top
   beyond the 2-bit lanes of the leads (4) and beyond 8 bits (256). */
static void new_exponent_lane(uint64_t top) {
    struct buffer arena=buffer_new(3*2*2,1);
    put(arena.data,2,3);put(arena.data+4,2,2);put(arena.data+10,2,top);
    readonly(&arena);
    uint32_t leads[2]={0,1},ids[2]={5,70};
    for(int coherent=1;coherent>=0;--coherent) {
        struct buffer meta=metadata_new(&arena,2,2,3,coherent);
        for(uint8_t order=0;order<4;++order) check(order,2,2,3,2,&arena,&meta,leads,ids,2);
        release(meta);
    }
    release(arena);
}

int main(void) {
    boundaries();
    new_exponent_lane(4);
    new_exponent_lane(256);
    unsigned widths[3]={1,2,4};
    uint64_t arities[12]={1,2,3,8,16,17,31,32,33,64,65,300};
    for(unsigned w=0;w<3;++w)
        for(unsigned a=0;a<12;++a)
            for(unsigned end=0;end<2;++end) {
                random_case(widths[w],arities[a],1+next()%40,next()%120,end,0);
                random_case(widths[w],arities[a],3,200,end,0);
                random_case(widths[w],arities[a],1+next()%40,next()%200,end,4);
            }
    /* Packed-key lane widths from 1 to 17 bits: one-word keys with and without
       room for the group identifier, multiword keys, and the 16-bit cap. */
    uint64_t spreads[11]={2,3,5,9,17,33,129,256,257,65536,65537};
    for(unsigned k=0;k<11;++k)
        for(uint64_t arity=1;arity<=20;++arity) {
            unsigned width=spreads[k]<=256?1:spreads[k]<=65536?2:4;
            if(spreads[k]==257) width=2;
            random_case(width,arity,2+next()%30,next()%150,1,spreads[k]);
            random_case(width==1?2:width,arity,2+next()%30,next()%150,0,spreads[k]);
        }
    /* Sparse leading monomials over many variables, every width and row end. */
    uint64_t wide[6]={7,8,9,100,301,4096};
    for(unsigned w=0;w<3;++w)
        for(unsigned a=0;a<6;++a)
            for(unsigned end=0;end<2;++end) {
                sparse_case(widths[w],wide[a],1+next()%60,next()%300,end,1+next()%4);
                sparse_case(widths[w],wide[a],2+next()%10,next()%300,end,0);
            }
    /* Dense frames with thousands of distinct LCMs (the radix sort of the
       packed keys), in both 16-exponent halves of the one-byte vectors. */
    random_case(1,9,3000,20000,1,9);
    random_case(1,15,3000,20000,0,5);
    random_case(1,32,3000,20000,1,3);
    random_case(2,9,3000,20000,1,9);
    /* Large frames: 65536 positions of arity 256, 2^20 positions of arity 33,
       and 2^20 positions of arity 64, exactly the visit cap. */
    random_case(1,256,64,65536,1,0);
    random_case(1,256,64,65536,1,2);
    sparse_case(1,33,64,UINT64_C(1)<<20,1,2);
    sparse_case(1,64,64,UINT64_C(1)<<20,1,2);
    puts("pair_install_selftest: passed");
    return 0;
}
