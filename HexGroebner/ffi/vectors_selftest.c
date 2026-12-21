/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Self-test of the signature exponent-vector kernels (`vectors.c`) against an
   independent model of `Native.Vectors.ratioPortable`, `packPortable` and
   `queryPortable`: every width, ties in every coordinate, total-degree ties,
   coordinates on either side of 2^32 - 1, empty arities and identifier
   arrays, and every input outside the fast range, which must reach the
   portable definition (stubbed here) with all of its arguments and new
   references to the borrowed ones. */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
void lean_initialize_runtime_module(void);
#include "vectors.c"

#define MAX_COUNT 12
#define MAX_ARITY 10

static uint64_t state=0x9e3779b97f4a7c15ULL;
static uint64_t next_random(void) {
    state^=state<<13; state^=state>>7; state^=state<<17;
    return state;
}

typedef struct {
    unsigned width;
    uint64_t arity,count;
    uint64_t exponent[MAX_COUNT][MAX_ARITY];
} model_table;

static unsigned ratio_calls,pack_calls,query_calls;
static lean_object *last_table,*last_order,*last_ids,*last_nat;

uint8_t lean_hex_groebner_ratio_portable(lean_obj_arg table, lean_obj_arg order,
        lean_obj_arg x, lean_obj_arg y, lean_obj_arg z, lean_obj_arg w) {
    assert(!lean_is_exclusive(table));
    assert(lean_is_scalar(order) || !lean_is_exclusive(order));
    ++ratio_calls; last_table=table; last_order=order; last_nat=x;
    lean_dec(table); lean_dec(order);
    lean_dec(x); lean_dec(y); lean_dec(z); lean_dec(w);
    return 7;
}

lean_object *lean_hex_groebner_pack_portable(lean_obj_arg table, lean_obj_arg ids) {
    assert(!lean_is_exclusive(table) && !lean_is_exclusive(ids));
    ++pack_calls; last_table=table; last_ids=ids;
    lean_dec(table); lean_dec(ids);
    return lean_box(5);
}

lean_object *lean_hex_groebner_query_portable(lean_obj_arg table, lean_obj_arg ids) {
    assert(!lean_is_exclusive(table) && !lean_is_exclusive(ids));
    ++query_calls; last_table=table; last_ids=ids;
    lean_dec(table); lean_dec(ids);
    return lean_box(6);
}

static unsigned sort_calls,positions_calls;
static lean_object *last_sigs;

lean_object *lean_hex_groebner_sort_sigs_portable(lean_obj_arg table, lean_obj_arg order,
        lean_obj_arg sigs) {
    assert(!lean_is_exclusive(table) && !lean_is_exclusive(sigs));
    assert(lean_is_scalar(order) || !lean_is_exclusive(order));
    ++sort_calls; last_table=table; last_order=order; last_sigs=sigs;
    lean_dec(table); lean_dec(order); lean_dec(sigs);
    return lean_box(8);
}

lean_object *lean_hex_groebner_sort_positions_portable(lean_obj_arg table, lean_obj_arg order,
        lean_obj_arg sigs) {
    assert(!lean_is_exclusive(table) && !lean_is_exclusive(sigs));
    assert(lean_is_scalar(order) || !lean_is_exclusive(order));
    ++positions_calls; last_table=table; last_order=order; last_sigs=sigs;
    lean_dec(table); lean_dec(order); lean_dec(sigs);
    return lean_box(9);
}

static void write_le(uint8_t *p, unsigned width, uint64_t v) {
    for(unsigned k=0;k<width;++k) p[k]=(uint8_t)(v>>(8*k));
}

static uint64_t read_le(const uint8_t *p, unsigned width) {
    uint64_t v=0;
    for(unsigned k=0;k<width;++k) v|=(uint64_t)p[k]<<(8*k);
    return v;
}

static lean_object *big(void) {return lean_cstr_to_nat("100000000000000000000000");}

/* `objects` other than 8, `tag` above 2, an extra exponent byte, or a given
   arity or count object leave the fast range. */
static lean_object *pack_table(const model_table *t, long extra, unsigned objects, unsigned tag,
        lean_object *arity_arg, lean_object *count_arg) {
    size_t bytes=(size_t)((long)(t->count*t->arity*t->width)+extra);
    lean_object *exps=lean_alloc_sarray(1,bytes,bytes);
    uint8_t *e=lean_sarray_cptr(exps);
    memset(e,0,bytes);
    for(uint64_t a=0;a<t->count;++a)
        for(uint64_t k=0;k<t->arity;++k)
            write_le(e+(a*t->arity+k)*t->width,t->width,t->exponent[a][k]);
    lean_object *table=lean_alloc_ctor(0,objects,1);
    lean_ctor_set(table,0,arity_arg?arity_arg:lean_box(t->arity));
    lean_ctor_set(table,1,exps);
    /* Each monomial's metadata row starts with its cached total degree. */
    lean_object *meta=lean_alloc_sarray(1,t->count*24,t->count*24);
    memset(lean_sarray_cptr(meta),0,t->count*24);
    for(uint64_t a=0;a<t->count;++a) {
        uint64_t d=0;
        for(uint64_t k=0;k<t->arity;++k) d+=t->exponent[a][k];
        write_le(lean_sarray_cptr(meta)+a*24,8,d);
    }
    lean_ctor_set(table,2,meta);
    lean_ctor_set(table,3,count_arg?count_arg:lean_box(t->count));
    for(unsigned k=4;k<objects;++k) lean_ctor_set(table,k,lean_box(0));
    lean_ctor_set_uint8(table,objects*sizeof(void*),(uint8_t)tag);
    return table;
}

static unsigned tag_of(unsigned width) {return width==1?0:width==2?1:2;}

static void random_table(model_table *t) {
    unsigned widths[3]={1,2,4};
    t->width=widths[next_random()%3];
    t->arity=next_random()%(MAX_ARITY+1);
    t->count=1+next_random()%MAX_COUNT;
    uint64_t top=t->width==4?0xffffffffULL:t->width==2?0xffffULL:0xffULL;
    unsigned mode=next_random()%4;
    for(uint64_t a=0;a<t->count;++a)
        for(uint64_t k=0;k<t->arity;++k) {
            uint64_t v=next_random();
            /* Small ranges make ties; the top range crosses 2^32 - 1 in sums. */
            t->exponent[a][k]=mode==0?v%2:mode==1?v%4:mode==2?top-v%3:v&top;
        }
}

/* `compareOn` over the coordinatewise sums: lt=0, eq=1, gt=2. */
static uint8_t model_ratio(const model_table *t, unsigned order, uint64_t x, uint64_t y,
        uint64_t z, uint64_t w) {
    uint64_t a[MAX_ARITY],b[MAX_ARITY],da=0,db=0;
    for(uint64_t i=0;i<t->arity;++i) {
        a[i]=t->exponent[x][i]+t->exponent[y][i];
        b[i]=t->exponent[z][i]+t->exponent[w][i];
        da+=a[i]; db+=b[i];
    }
    if(order!=0 && da!=db) return da<db?0:2;
    for(uint64_t k=0;k<t->arity;++k) {
        uint64_t i=order==2?t->arity-1-k:k;
        if(a[i]!=b[i]) return order==2?(b[i]<a[i]?0:2):(a[i]<b[i]?0:2);
    }
    return 1;
}

static lean_object *pack_ids(const uint64_t *ids, size_t n) {
    lean_object *out=lean_alloc_array(n,n);
    for(size_t k=0;k<n;++k) lean_array_set_core(out,k,lean_box(ids[k]));
    return out;
}

/* Model of `packPortable` (width 4) and `queryPortable` (width 8). */
static void check_product(const model_table *t, lean_object *table, const uint64_t *ids, size_t n,
        unsigned width) {
    lean_object *arr=pack_ids(ids,n);
    unsigned pc=pack_calls,qc=query_calls;
    lean_object *out=width==4?lean_hex_groebner_pack(table,arr):lean_hex_groebner_query(table,arr);
    assert(pack_calls==pc && query_calls==qc);
    int over=0;
    uint64_t sums[MAX_ARITY];
    for(uint64_t i=0;i<t->arity;++i) {
        sums[i]=0;
        for(size_t j=0;j<n;++j) sums[i]+=t->exponent[ids[j]][i];
        if(width==4 && sums[i]>0xffffffffULL) over=1;
    }
    if(over) assert(out==lean_box(0));
    else {
        assert(!lean_is_scalar(out) && lean_obj_tag(out)==1);
        lean_object *bytes=lean_ctor_get(out,0);
        assert(lean_sarray_size(bytes)==width*t->arity);
        for(uint64_t i=0;i<t->arity;++i)
            assert(read_le(lean_sarray_cptr(bytes)+i*width,width)==sums[i]);
    }
    lean_dec(out); lean_dec(arr);
}

/* `compareSig`: the Schreyer monomials in the order (total degree first for
   grlex and grevlex), then the indices: lt=0, eq=1, gt=2. */
static uint8_t model_sig(const model_table *t, unsigned order, const uint64_t *a,
        const uint64_t *b) {
    uint64_t da=0,db=0;
    for(uint64_t i=0;i<t->arity;++i) {da+=t->exponent[a[1]][i]; db+=t->exponent[b[1]][i];}
    if(order!=0 && da!=db) return da<db?0:2;
    for(uint64_t k=0;k<t->arity;++k) {
        uint64_t i=order==2?t->arity-1-k:k;
        uint64_t x=t->exponent[a[1]][i],y=t->exponent[b[1]][i];
        if(x!=y) return order==2?(y<x?0:2):(x<y?0:2);
    }
    return a[0]==b[0]?1:a[0]<b[0]?0:2;
}

#define MAX_SIGS 48

static lean_object *make_sigs(const uint64_t (*sig)[2], size_t n) {
    lean_object *out=lean_alloc_array(n,n);
    for(size_t j=0;j<n;++j) {
        lean_object *s=lean_alloc_ctor(0,2,0);
        lean_ctor_set(s,0,lean_box(sig[j][0])); lean_ctor_set(s,1,lean_box(sig[j][1]));
        lean_array_set_core(out,j,s);
    }
    return out;
}

/* Model of `sortSigsPortable` and `sortPositionsPortable`: a stable insertion
   sort by `model_sig`. Equal signatures are distinct objects, so the sorted
   array's pointers witness stability. */
static void check_sort(const model_table *t, lean_object *table, unsigned order,
        const uint64_t (*sig)[2], size_t n) {
    size_t perm[MAX_SIGS];
    for(size_t j=0;j<n;++j) {
        size_t k=j;
        while(k>0 && model_sig(t,order,sig[perm[k-1]],sig[j])==2) {perm[k]=perm[k-1]; --k;}
        perm[k]=j;
    }
    lean_object *sigs=make_sigs(sig,n);
    unsigned sc=sort_calls,pc=positions_calls;
    lean_object *sorted=lean_hex_groebner_sort_sigs(table,lean_box(order),sigs);
    lean_object *positions=lean_hex_groebner_sort_positions(table,lean_box(order),sigs);
    assert(sort_calls==sc && positions_calls==pc);
    assert(lean_array_size(sorted)==n && lean_array_size(positions)==n);
    for(size_t j=0;j<n;++j) {
        assert(lean_array_get_core(sorted,j)==lean_array_get_core(sigs,perm[j]));
        assert(lean_array_get_core(positions,j)==lean_box(perm[j]));
    }
    lean_dec(sorted);
    /* The sorted array holds new references: the input is still intact. */
    for(size_t j=0;j<n;++j)
        assert(lean_ctor_get(lean_array_get_core(sigs,j),1)==lean_box(sig[j][1]));
    lean_dec(positions); lean_dec(sigs);
}

/* An input outside the sort's fast range reaches both portable definitions. */
static void check_sort_fallback(lean_object *table, lean_object *order, lean_object *sigs) {
    unsigned sc=sort_calls,pc=positions_calls;
    assert(lean_hex_groebner_sort_sigs(table,order,sigs)==lean_box(8) && sort_calls==sc+1 &&
        last_table==table && last_order==order && last_sigs==sigs);
    assert(lean_hex_groebner_sort_positions(table,order,sigs)==lean_box(9) &&
        positions_calls==pc+1 && last_table==table && last_order==order && last_sigs==sigs);
}

int main(void) {
    lean_initialize_runtime_module();
    unsigned checks=0;
    model_table t;
    for(unsigned round=0;round<20000;++round) {
        random_table(&t);
        lean_object *table=pack_table(&t,0,8,tag_of(t.width),NULL,NULL);
        for(unsigned rep=0;rep<4;++rep) {
            uint64_t x=next_random()%t.count,y=next_random()%t.count;
            uint64_t z=next_random()%t.count,w=next_random()%t.count;
            /* Swapped and shared factors give equal products and equal degrees. */
            if(next_random()%4==0) {z=y; w=x;}
            else if(next_random()%3==0) z=x;
            for(unsigned order=0;order<3;++order) {
                unsigned rc=ratio_calls;
                uint8_t got=lean_hex_groebner_ratio(table,lean_box(order),lean_box(x),lean_box(y),
                    lean_box(z),lean_box(w));
                assert(ratio_calls==rc);
                assert(got==model_ratio(&t,order,x,y,z,w));
                ++checks;
            }
            uint64_t ids[8];
            size_t n=next_random()%9;
            for(size_t j=0;j<n;++j) ids[j]=next_random()%t.count;
            check_product(&t,table,ids,n,4);
            check_product(&t,table,ids,n,8);
            checks+=2;
        }
        /* Few indices and identifiers make equal signatures and equal keys. */
        uint64_t sig[MAX_SIGS][2];
        size_t n=next_random()%(MAX_SIGS+1);
        unsigned indices=1+next_random()%4;
        for(size_t j=0;j<n;++j) {
            sig[j][0]=next_random()%4==0?0xffffffffULL-next_random()%indices:next_random()%indices;
            sig[j][1]=next_random()%t.count;
        }
        for(unsigned order=0;order<3;++order) {check_sort(&t,table,order,sig,n); ++checks;}
        /* Ascending, descending and sawtooth inputs: one run, n runs, and runs
           of unequal lengths for the natural merge. */
        uint64_t fixed=next_random()%t.count;
        for(unsigned shape=0;shape<3;++shape) {
            for(size_t j=0;j<n;++j) {
                sig[j][0]=shape==0?j:shape==1?n-j:j%(1+n/3);
                sig[j][1]=next_random()%2?fixed:sig[j][1];
            }
            for(unsigned order=0;order<3;++order) {check_sort(&t,table,order,sig,n); ++checks;}
        }
        lean_dec(table);
    }
    /* Inputs outside the fast range reach the portable definitions. */
    random_table(&t);
    if(t.arity==0) t.arity=1;
    /* u32 rows, so the out-of-range tag 3 has the geometry of a valid width. */
    t.width=4;
    lean_object *ok=pack_table(&t,0,8,tag_of(t.width),NULL,NULL);
    lean_object *bad[7]={
        pack_table(&t,0,9,tag_of(t.width),NULL,NULL),
        pack_table(&t,1,8,tag_of(t.width),NULL,NULL),
        pack_table(&t,-1,8,tag_of(t.width),NULL,NULL),
        pack_table(&t,0,7,tag_of(t.width),NULL,NULL),
        pack_table(&t,0,8,3,NULL,NULL),
        pack_table(&t,0,8,tag_of(t.width),big(),NULL),
        pack_table(&t,0,8,tag_of(t.width),NULL,big())};
    for(unsigned k=0;k<7;++k) {
        unsigned rc=ratio_calls,pc=pack_calls,qc=query_calls;
        assert(lean_hex_groebner_ratio(bad[k],lean_box(1),lean_box(0),lean_box(0),lean_box(0),
            lean_box(0))==7 && ratio_calls==rc+1 && last_table==bad[k]);
        lean_object *ids=pack_ids((uint64_t[]){0},1);
        assert(lean_hex_groebner_pack(bad[k],ids)==lean_box(5) && pack_calls==pc+1 &&
            last_table==bad[k] && last_ids==ids);
        assert(lean_hex_groebner_query(bad[k],ids)==lean_box(6) && query_calls==qc+1 &&
            last_table==bad[k] && last_ids==ids);
        lean_object *sigs=make_sigs((const uint64_t[][2]){{0,0}},1);
        check_sort_fallback(bad[k],lean_box(1),sigs);
        lean_dec(sigs); lean_dec(ids); lean_dec(bad[k]); checks+=4;
    }
    /* A block order, an out-of-range scalar order, and identifiers at or past
       count or not scalar. */
    lean_object *block=lean_alloc_ctor(3,2,1);
    lean_ctor_set(block,0,lean_box(0)); lean_ctor_set(block,1,lean_box(0));
    lean_ctor_set_uint8(block,2*sizeof(void*),2);
    lean_object *orders[2]={block,lean_box(3)};
    for(unsigned k=0;k<2;++k) {
        unsigned rc=ratio_calls;
        assert(lean_hex_groebner_ratio(ok,orders[k],lean_box(0),lean_box(0),lean_box(0),
            lean_box(0))==7 && ratio_calls==rc+1 && last_order==orders[k]);
        ++checks;
    }
    for(unsigned pos=0;pos<4;++pos)
        for(unsigned kind=0;kind<2;++kind) {
            lean_object *args[4]={lean_box(0),lean_box(0),lean_box(0),lean_box(0)};
            args[pos]=kind?big():lean_box(t.count);
            unsigned rc=ratio_calls;
            lean_object *first=args[0];
            assert(lean_hex_groebner_ratio(ok,lean_box(2),args[0],args[1],args[2],args[3])==7 &&
                ratio_calls==rc+1 && last_nat==first);
            ++checks;
        }
    for(unsigned kind=0;kind<3;++kind) {
        lean_object *ids=lean_alloc_array(3,3);
        lean_array_set_core(ids,0,lean_box(0));
        lean_array_set_core(ids,1,kind==0?lean_box(t.count):kind==1?big():lean_box(t.count-1));
        lean_array_set_core(ids,2,lean_box(0));
        unsigned pc=pack_calls,qc=query_calls;
        lean_object *p=lean_hex_groebner_pack(ok,ids),*q=lean_hex_groebner_query(ok,ids);
        if(kind<2) assert(p==lean_box(5) && q==lean_box(6) && pack_calls==pc+1 &&
            query_calls==qc+1 && last_ids==ids);
        else {
            assert(pack_calls==pc && query_calls==qc);
            lean_dec(p); lean_dec(q);
        }
        lean_dec(ids); checks+=2;
    }
    /* The sort's own fast range: lex, grlex or grevlex, metadata of 24 bytes
       per monomial, indices below 2^32 and Schreyer identifiers below count. */
    {
        lean_object *sigs=make_sigs((const uint64_t[][2]){{1,0},{0,0}},2);
        check_sort_fallback(ok,block,sigs);
        check_sort_fallback(ok,lean_box(3),sigs);
        /* Metadata one byte short, one row short and one row long. */
        size_t meta_bytes=lean_sarray_size(lean_ctor_get(ok,2));
        size_t sizes[3]={meta_bytes-1,meta_bytes-24,meta_bytes+24};
        for(unsigned m=0;m<3;++m) {
            lean_object *odd=lean_alloc_ctor(0,8,1);
            for(unsigned k=0;k<8;++k) {
                lean_object *f=k==2?lean_alloc_sarray(1,sizes[m],sizes[m]):lean_ctor_get(ok,k);
                if(k!=2) lean_inc(f);
                lean_ctor_set(odd,k,f);
            }
            lean_ctor_set_uint8(odd,8*sizeof(void*),lean_ctor_get_uint8(ok,8*sizeof(void*)));
            check_sort_fallback(odd,lean_box(2),sigs);
            lean_dec(odd); ++checks;
        }
        lean_dec(sigs); checks+=2;
        /* An index at 2^32 or not scalar, a Schreyer identifier at count or
           not scalar, or a constructor of three fields, between valid ones. */
        for(unsigned kind=0;kind<5;++kind) {
            lean_object *sigs=make_sigs((const uint64_t[][2]){{0,0},{0,0},{0,0}},3);
            lean_object *s=lean_alloc_ctor(0,kind==4?3:2,0);
            lean_ctor_set(s,0,kind==0?lean_box(0x100000000ULL):kind==1?big():lean_box(0));
            lean_ctor_set(s,1,kind==2?lean_box(t.count):kind==3?big():lean_box(0));
            if(kind==4) lean_ctor_set(s,2,lean_box(0));
            lean_dec(lean_array_get_core(sigs,1));
            lean_array_set_core(sigs,1,s);
            check_sort_fallback(ok,lean_box(1),sigs);
            lean_dec(sigs); ++checks;
        }
        /* Empty and single inputs, and the largest index, stay native. */
        check_sort(&t,ok,2,NULL,0);
        check_sort(&t,ok,0,(const uint64_t[][2]){{0xffffffffULL,t.count-1}},1);
        checks+=2;
    }
    lean_dec(block); lean_dec(ok);
    printf("vectors self-test: %u checks\n",checks);
    return 0;
}
