/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Self-test of the rewriter scan (`rewrite.c`) against an independent model of
   `Native.Rewrite.scanPortable`: every width and order, rank ties broken by the
   order and by member position, repeated members, cached degrees and masks that
   disagree with the exponents (the reference reads the cache), and every input
   outside the fast range, which must reach the portable definition (stubbed
   here) with all of its arguments and new references to the borrowed ones. */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
void lean_initialize_runtime_module(void);
#include "rewrite.c"

#define MAX_COUNT 12
#define MAX_ARITY 9
#define MAX_MEMBERS 10

static uint64_t state=0x853c49e6748fea9bULL;
static uint64_t next_random(void) {
    state^=state<<13; state^=state>>7; state^=state<<17;
    return state;
}

typedef struct {
    unsigned width;
    uint64_t arity,count;
    uint64_t exponent[MAX_COUNT][MAX_ARITY],degree[MAX_COUNT],mask[MAX_COUNT];
} model_table;

static unsigned portable_calls;
static lean_object *last_args[6];

lean_object *lean_hex_groebner_rewriter_portable(lean_obj_arg table, lean_obj_arg order,
        lean_obj_arg members, lean_obj_arg schreyer, lean_obj_arg rank, lean_obj_arg target) {
    assert(!lean_is_exclusive(table) && !lean_is_exclusive(members) &&
        !lean_is_exclusive(schreyer) && !lean_is_exclusive(rank));
    assert(lean_is_scalar(order) || !lean_is_exclusive(order));
    ++portable_calls;
    lean_object *args[6]={table,order,members,schreyer,rank,target};
    memcpy(last_args,args,sizeof args);
    lean_dec(table); lean_dec(order); lean_dec(members); lean_dec(schreyer); lean_dec(rank);
    lean_dec(target);
    return lean_box(9);
}

static void write_le(uint8_t *p, unsigned width, uint64_t v) {
    for(unsigned k=0;k<width;++k) p[k]=(uint8_t)(v>>(8*k));
}

static lean_object *make_bytes(const uint8_t *data, size_t size) {
    lean_object *out=lean_alloc_sarray(1,size,size);
    if(size) memcpy(lean_sarray_cptr(out),data,size);
    return out;
}

static lean_object *big(void) {return lean_cstr_to_nat("100000000000000000000000");}

static unsigned tag_of(unsigned width) {return width==1?0:width==2?1:2;}

/* `objects` other than 8, `tag` above 2, extra exponent or metadata bytes, or a
   given arity or count object leave the fast range. */
static lean_object *pack_table(const model_table *t, long exponent_extra, long metadata_extra,
        unsigned objects, unsigned tag, lean_object *arity_arg, lean_object *count_arg) {
    static uint8_t exponents[MAX_COUNT*MAX_ARITY*4+8],metadata[MAX_COUNT*24+8];
    memset(exponents,0,sizeof exponents); memset(metadata,0,sizeof metadata);
    for(uint64_t a=0;a<t->count;++a) {
        for(uint64_t k=0;k<t->arity;++k)
            write_le(exponents+(a*t->arity+k)*t->width,t->width,t->exponent[a][k]);
        write_le(metadata+a*24,8,t->degree[a]);
        write_le(metadata+a*24+8,8,t->mask[a]);
        write_le(metadata+a*24+16,8,next_random());
    }
    size_t eb=(size_t)(t->count*t->arity*t->width),mb=(size_t)(t->count*24);
    lean_object *table=lean_alloc_ctor(0,objects,1);
    lean_ctor_set(table,0,arity_arg?arity_arg:lean_box(t->arity));
    lean_ctor_set(table,1,make_bytes(exponents,(size_t)((long)eb+exponent_extra)));
    lean_ctor_set(table,2,make_bytes(metadata,(size_t)((long)mb+metadata_extra)));
    lean_ctor_set(table,3,count_arg?count_arg:lean_box(t->count));
    for(unsigned k=4;k<objects;++k) lean_ctor_set(table,k,lean_box(0));
    lean_ctor_set_uint8(table,objects*sizeof(void*),(uint8_t)tag);
    return table;
}

static void random_table(model_table *t) {
    unsigned widths[3]={1,2,4};
    t->width=widths[next_random()%3];
    t->arity=next_random()%(MAX_ARITY+1);
    t->count=1+next_random()%MAX_COUNT;
    uint64_t top=t->width==4?0xffffffffULL:t->width==2?0xffffULL:0xffULL;
    int honest=next_random()%4!=0;
    for(uint64_t a=0;a<t->count;++a) {
        uint64_t d=0,m=0;
        for(uint64_t k=0;k<t->arity;++k) {
            uint64_t v=next_random()%3?next_random()%3:next_random()&top;
            t->exponent[a][k]=v; d+=v; if(v) m|=(uint64_t)1<<(k%64);
        }
        t->degree[a]=honest?d:next_random()%(d+2);
        t->mask[a]=honest?m:next_random()&0x1ff;
    }
}

static int model_divides(const model_table *t, uint64_t a, uint64_t b) {
    if(t->degree[a]>t->degree[b] || (t->mask[a]&t->mask[b])!=t->mask[a]) return 0;
    for(uint64_t k=0;k<t->arity;++k) if(t->exponent[a][k]>t->exponent[b][k]) return 0;
    return 1;
}

/* `table.compare order a b == .gt`. */
static int model_greater(const model_table *t, unsigned order, uint64_t a, uint64_t b) {
    if(a==b) return 0;
    if(order!=0 && t->degree[a]!=t->degree[b]) return t->degree[a]>t->degree[b];
    for(uint64_t k=0;k<t->arity;++k) {
        uint64_t i=order==2?t->arity-1-k:k;
        uint64_t x=t->exponent[a][i],y=t->exponent[b][i];
        if(x!=y) return order==2?x<y:x>y;
    }
    return 0;
}

/* `members.foldl step none`, with -1 for `none`. */
static int64_t model_scan(const model_table *t, unsigned order, const uint64_t *members, size_t n,
        const uint64_t *sc, const uint64_t *rank, uint64_t target) {
    int64_t result=-1;
    for(size_t j=0;j<n;++j) {
        uint64_t k=members[j];
        if(!model_divides(t,sc[k],target)) continue;
        if(result<0) {result=(int64_t)k; continue;}
        uint64_t old=(uint64_t)result;
        if(rank[k]>rank[old] || (rank[k]==rank[old] && model_greater(t,order,sc[k],sc[old])))
            result=(int64_t)k;
    }
    return result;
}

static lean_object *nat_array(const uint64_t *v, size_t n) {
    lean_object *out=lean_alloc_array(n,n);
    for(size_t k=0;k<n;++k) lean_array_set_core(out,k,lean_box(v[k]));
    return out;
}

static lean_object *label_bytes(const uint64_t *sc, size_t n) {
    lean_object *out=lean_alloc_sarray(1,4*n,4*n);
    for(size_t k=0;k<n;++k) write_le(lean_sarray_cptr(out)+4*k,4,sc[k]);
    return out;
}

int main(void) {
    lean_initialize_runtime_module();
    unsigned checks=0;
    model_table t;
    for(unsigned round=0;round<30000;++round) {
        random_table(&t);
        lean_object *table=pack_table(&t,0,0,8,tag_of(t.width),NULL,NULL);
        size_t labels=1+next_random()%MAX_MEMBERS;
        uint64_t sc[MAX_MEMBERS],rank[MAX_MEMBERS],members[MAX_MEMBERS];
        for(size_t k=0;k<labels;++k) {
            sc[k]=next_random()%t.count;
            rank[k]=next_random()%3==0?next_random()%1000:next_random()%2;
        }
        size_t n=next_random()%(MAX_MEMBERS+1);
        for(size_t j=0;j<n;++j) members[j]=next_random()%labels;
        lean_object *schreyer=label_bytes(sc,labels),*ranks=nat_array(rank,labels);
        lean_object *mem=nat_array(members,n);
        for(unsigned order=0;order<3;++order) {
            uint64_t target=next_random()%t.count;
            int64_t want=model_scan(&t,order,members,n,sc,rank,target);
            unsigned before=portable_calls;
            lean_object *got=lean_hex_groebner_rewriter(table,lean_box(order),mem,schreyer,ranks,
                lean_box(target));
            assert(portable_calls==before);
            if(want<0) assert(got==lean_box(0));
            else {
                assert(!lean_is_scalar(got) && lean_obj_tag(got)==1 &&
                    lean_ctor_get(got,0)==lean_box((uint64_t)want));
                lean_dec(got);
            }
            ++checks;
        }
        lean_dec(mem); lean_dec(ranks); lean_dec(schreyer); lean_dec(table);
    }
    /* Inputs outside the fast range reach the portable definition. */
    random_table(&t);
    if(t.arity==0) t.arity=1;
    t.width=4;
    for(uint64_t a=0;a<t.count;++a) {t.degree[a]=0; t.mask[a]=0;}
    lean_object *ok=pack_table(&t,0,0,8,tag_of(4),NULL,NULL);
    lean_object *bad[9]={
        pack_table(&t,1,0,8,tag_of(4),NULL,NULL), pack_table(&t,-1,0,8,tag_of(4),NULL,NULL),
        pack_table(&t,0,1,8,tag_of(4),NULL,NULL), pack_table(&t,0,-1,8,tag_of(4),NULL,NULL),
        pack_table(&t,0,0,7,tag_of(4),NULL,NULL), pack_table(&t,0,0,9,tag_of(4),NULL,NULL),
        pack_table(&t,0,0,8,3,NULL,NULL), pack_table(&t,0,0,8,tag_of(4),big(),NULL),
        pack_table(&t,0,0,8,tag_of(4),NULL,big())};
    uint64_t sc0[2]={0,0},rank0[2]={0,0},members0[2]={0,1};
    lean_object *schreyer=label_bytes(sc0,2),*ranks=nat_array(rank0,2),*mem=nat_array(members0,2);
    for(unsigned k=0;k<9;++k) {
        unsigned before=portable_calls;
        assert(lean_hex_groebner_rewriter(bad[k],lean_box(1),mem,schreyer,ranks,lean_box(0))==
            lean_box(9) && portable_calls==before+1 && last_args[0]==bad[k] && last_args[2]==mem &&
            last_args[3]==schreyer && last_args[4]==ranks);
        lean_dec(bad[k]); ++checks;
    }
    /* A block order, an out-of-range scalar order, and targets at or past count
       or not scalar. */
    lean_object *block=lean_alloc_ctor(3,2,1);
    lean_ctor_set(block,0,lean_box(0)); lean_ctor_set(block,1,lean_box(0));
    lean_ctor_set_uint8(block,2*sizeof(void*),2);
    lean_object *orders[2]={block,lean_box(3)};
    for(unsigned k=0;k<2;++k) {
        unsigned before=portable_calls;
        assert(lean_hex_groebner_rewriter(ok,orders[k],mem,schreyer,ranks,lean_box(0))==lean_box(9) &&
            portable_calls==before+1 && last_args[1]==orders[k]);
        ++checks;
    }
    lean_object *targets[2]={lean_box(t.count),big()};
    for(unsigned k=0;k<2;++k) {
        unsigned before=portable_calls;
        lean_object *target=targets[k];
        assert(lean_hex_groebner_rewriter(ok,lean_box(0),mem,schreyer,ranks,target)==lean_box(9) &&
            portable_calls==before+1 && last_args[5]==target);
        ++checks;
    }
    /* Members that are not scalar, without a rank or label, with a non-scalar
       rank, or with a Schreyer identifier at or past count; a bad member after
       a good one still reaches the reference. */
    for(unsigned kind=0;kind<6;++kind) {
        lean_object *m=lean_alloc_array(2,2);
        lean_array_set_core(m,0,lean_box(0));
        lean_array_set_core(m,1,kind==0?big():kind==1?lean_box(2):kind==5?lean_box(1):lean_box(1));
        uint64_t sc1[2]={0,kind==4?t.count:0};
        lean_object *s1=kind==3?label_bytes(sc1,1):label_bytes(sc1,2);
        lean_object *r1=lean_alloc_array(2,2);
        lean_array_set_core(r1,0,lean_box(0));
        lean_array_set_core(r1,1,kind==2?big():lean_box(0));
        if(kind==5) {lean_dec(s1); s1=make_bytes((const uint8_t *)"\0\0\0\0\0\0\0",7);}
        unsigned before=portable_calls;
        assert(lean_hex_groebner_rewriter(ok,lean_box(2),m,s1,r1,lean_box(0))==lean_box(9) &&
            portable_calls==before+1 && last_args[2]==m);
        lean_dec(m); lean_dec(s1); lean_dec(r1); ++checks;
    }
    /* A member with a label but no rank. */
    {
        uint64_t sc2[3]={0,0,0},r2v[2]={0,0},m2v[2]={0,2};
        lean_object *m=nat_array(m2v,2),*s1=label_bytes(sc2,3);
        /* Spare capacity holding a scalar, so a read past the size looks like a rank. */
        lean_object *r1=lean_alloc_array(2,4);
        for(unsigned k=0;k<4;++k) lean_array_cptr(r1)[k]=lean_box(k<2?r2v[k]:0);
        unsigned before=portable_calls;
        assert(lean_hex_groebner_rewriter(ok,lean_box(1),m,s1,r1,lean_box(0))==lean_box(9) &&
            portable_calls==before+1 && last_args[4]==r1);
        lean_dec(m); lean_dec(s1); lean_dec(r1); ++checks;
    }
    /* An empty label buffer with no members stays native. */
    {
        lean_object *m=lean_alloc_array(0,0),*s1=make_bytes(NULL,0),*r1=lean_alloc_array(0,0);
        unsigned before=portable_calls;
        assert(lean_hex_groebner_rewriter(ok,lean_box(0),m,s1,r1,lean_box(0))==lean_box(0) &&
            portable_calls==before);
        lean_dec(m); lean_dec(s1); lean_dec(r1); ++checks;
    }
    lean_dec(mem); lean_dec(ranks); lean_dec(schreyer); lean_dec(block); lean_dec(ok);
    printf("rewriter scan self-test: %u checks\n",checks);
    return 0;
}
