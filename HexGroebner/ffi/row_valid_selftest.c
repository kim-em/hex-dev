/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Compares row_valid_avx512 with the scalar canonical-row check on rows of
   every length up to 200 and every coefficient width, valid and with one
   defect each, with both arrays ending just before a protected page. Then
   compares column_remap_avx512 with the scalar remap on supports of every
   length up to 200, valid and with one defect each, with the positions, the
   support and the target each ending just before a protected page. */
#define _DEFAULT_SOURCE
#include "row_valid.h"
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

static void require(int ok,const char *what) {
    if(!ok) {fprintf(stderr,"FAIL row_valid: %s\n",what);exit(1);}
}

/* The specification: strictly increasing columns below `columns`,
   coefficients in [1,p). */
static int reference(const uint8_t *cs,const uint8_t *vs,size_t n,unsigned w,uint64_t columns,uint64_t p) {
    uint64_t previous=0;
    for(size_t j=0;j<n;++j) {
        uint64_t col=0,v=0;
        for(unsigned b=0;b<4;++b) col|=(uint64_t)cs[4*j+b]<<(8*b);
        for(unsigned b=0;b<w;++b) v|=(uint64_t)vs[w*j+b]<<(8*b);
        if(col>=columns || (j && col<=previous) || !v || v>=p) return 0;
        previous=col;
    }
    return 1;
}

static uint64_t state=0x9e3779b97f4a7c15u;
static uint64_t next(void) {
    state^=state<<13;state^=state>>7;state^=state<<17;return state;
}
static void put(uint8_t *p,unsigned w,uint64_t x) {
    for(unsigned b=0;b<w;++b) p[b]=(uint8_t)(x>>(8*b));
}

#if HEX_GROEBNER_ROW_VALID_AVX512
/* The specification: target[j] = ps[ss[j]]-1, failing on an identifier at
   least np or an absent position 0. */
static int remap_reference(const uint8_t *ps,size_t np,const uint8_t *ss,size_t n,uint8_t *target) {
    for(size_t j=0;j<n;++j) {
        uint64_t id=0,v=0;
        for(unsigned b=0;b<4;++b) id|=(uint64_t)ss[4*j+b]<<(8*b);
        if(id>=np) return 0;
        for(unsigned b=0;b<4;++b) v|=(uint64_t)ps[4*id+b]<<(8*b);
        if(!v) return 0;
        put(target+4*j,4,v-1);
    }
    return 1;
}

static void remap_checks(size_t page) {
    /* Positions, support and target each end at a protected page. */
    size_t span=page*4;
    uint8_t *mp=mmap(NULL,span+page,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    uint8_t *ms=mmap(NULL,page*2,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    uint8_t *mt=mmap(NULL,page*2,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    require(mp!=MAP_FAILED && ms!=MAP_FAILED && mt!=MAP_FAILED,"mmap");
    require(!mprotect(mp+span,page,PROT_NONE) && !mprotect(ms+page,page,PROT_NONE) &&
        !mprotect(mt+page,page,PROT_NONE),"mprotect");
    static uint8_t want[4*200];
    static const size_t sizes[]={1,2,15,16,17,100,1000};
    unsigned cases=0,valid=0;
    for(unsigned si=0;si<sizeof(sizes)/sizeof(sizes[0]);++si)
    for(size_t n=0;n<=200;++n) for(unsigned defect=0;defect<6;++defect) {
        size_t np=sizes[si];
        uint8_t *ps=mp+span-4*np,*ss=ms+page-4*n,*target=mt+page-4*n;
        /* Positions: mostly present, values near both ends of u32. */
        for(size_t i=0;i<np;++i) {
            uint64_t v=next()%4==0?UINT64_C(0xffffffff)-next()%4:1+next()%1000000;
            put(ps+4*i,4,next()%8==0?0:v);
        }
        size_t present=0;
        for(size_t i=0;i<np;++i) present+=ps[4*i]|ps[4*i+1]|ps[4*i+2]|ps[4*i+3]?1:0;
        if(!present) put(ps,4,7);
        for(size_t j=0;j<n;++j) {
            uint64_t id;
            do id=next()%np; while(!(ps[4*id]|ps[4*id+1]|ps[4*id+2]|ps[4*id+3]));
            put(ss+4*j,4,id);
        }
        size_t at=n?(size_t)(next()%n):0;
        if(n) switch(defect) {
            case 1: put(ss+4*at,4,np);break;                                 /* first identifier past the positions */
            case 2: put(ss+4*at,4,UINT64_C(0xffffffff));break;              /* largest identifier */
            case 3: put(ss+4*at,4,UINT64_C(0x80000000)+next()%16);break;   /* negative as a signed offset */
            case 4: {uint64_t id=(uint64_t)ss[4*at]|(uint64_t)ss[4*at+1]<<8|
                (uint64_t)ss[4*at+2]<<16|(uint64_t)ss[4*at+3]<<24;
                put(ps+4*id,4,0);break;}                                    /* absent position */
            default: break;
        }
        memset(target,0xa5,4*n);
        int expected=remap_reference(ps,np,ss,n,want);
        int actual=column_remap_avx512(ps,np,ss,n,target);
        require(actual==expected,"remap verdict differs from the reference");
        if(expected) require(!memcmp(target,want,4*n),"remapped columns differ from the reference");
        valid+=(unsigned)expected;++cases;
    }
    munmap(mp,span+page);munmap(ms,page*2);munmap(mt,page*2);
    require(cases==7*201*6,"remap case count");
    fprintf(stderr,"PASS column_remap AVX-512F guard-page cases: %u (%u remapped)\n",cases,valid);
}
#endif

int main(void) {
#if HEX_GROEBNER_ROW_VALID_AVX512
    if(!row_valid_available()) {fprintf(stderr,"SKIP row_valid: no AVX-512BW\n");return 0;}
    size_t page=(size_t)sysconf(_SC_PAGESIZE);
    /* Two guarded regions: the columns and the coefficients each end at a
       protected page. */
    uint8_t *mc=mmap(NULL,page*2,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    uint8_t *mv=mmap(NULL,page*2,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    require(mc!=MAP_FAILED && mv!=MAP_FAILED,"mmap");
    require(!mprotect(mc+page,page,PROT_NONE) && !mprotect(mv+page,page,PROT_NONE),"mprotect");
    static const uint64_t primes[]={0,1,2,3,7,251,255,256,257,32003,65521,65535,65536,65537,
        2147483647u,4294967291u,4294967295u,UINT64_C(4294967296),UINT64_C(4294967311)};
    static const unsigned widths[]={1,2,4};
    unsigned cases=0,valid=0;
    for(unsigned wi=0;wi<3;++wi) for(unsigned pi=0;pi<sizeof(primes)/sizeof(primes[0]);++pi)
    for(size_t n=0;n<=200;++n) for(unsigned defect=0;defect<8;++defect) {
        unsigned w=widths[wi];uint64_t p=primes[pi];
        uint8_t *cs=mc+page-4*n,*vs=mv+page-w*n;
        uint64_t max=w==4?UINT64_C(0xffffffff):w==2?0xffff:0xff;
        uint64_t top=p-1<max?p-1:max;
        uint64_t col=next()%3,last=0;
        for(size_t j=0;j<n;++j) {
            put(cs+4*j,4,col);last=col;col+=1+(next()%3==0?next()%50:0);
            /* Coefficients near both ends of [1,p). */
            uint64_t v=top?1+(next()%2?next()%top:top-1-next()%(top<4?top:4)):0;
            put(vs+w*j,w,v);
        }
        uint64_t columns=col+(next()%3);
        size_t at=n?(size_t)(next()%n):0;
        if(n) switch(defect) {
            case 1: put(cs+4*at,4,at?(uint64_t)cs[4*at-4]|(uint64_t)cs[4*at-3]<<8|
                (uint64_t)cs[4*at-2]<<16|(uint64_t)cs[4*at-1]<<24:0);break;   /* repeated column */
            case 2: if(at+1<n) put(cs+4*at,4,UINT64_C(0xffffffff));break;    /* descent */
            case 3: columns=last-(last?next()%2:0);break;                    /* last column out of range */
            case 4: put(vs+w*at,w,0);break;                                  /* zero coefficient */
            case 5: put(vs+w*at,w,p<=max?p:max);break;                       /* p, or the width's maximum */
            case 6: put(vs+w*at,w,max);break;                                /* the width's maximum */
            case 7: columns=0;break;
            default: break;
        }
        int want=reference(cs,vs,n,w,columns,p);
        require(row_valid_avx512(cs,vs,n,w,columns,p)==want,"verdict differs from the reference");
        valid+=(unsigned)want;++cases;
    }
    munmap(mc,page*2);munmap(mv,page*2);
    require(cases==3*19*201*8,"case count");
    fprintf(stderr,"PASS row_valid AVX-512BW guard-page cases: %u (%u canonical)\n",cases,valid);
    remap_checks(page);
#else
    fprintf(stderr,"SKIP row_valid: AVX-512 kernel not compiled\n");
#endif
    return 0;
}
