/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Self-test of the interreduction lead scan (`leads.c`) against an
   independent model of `Native.Leads.redundantPortable`: unpacked exponent
   rows, separately stored degree and mask words (so inconsistent metadata is
   filtered exactly as the reference filters it), and 128-bit work sums.
   Random tables cover every exponent width, empty arity and count, repeated,
   out-of-range and non-scalar leading identifiers, every start position,
   zero charges and every exhaustion boundary. Up to 48 leads exercise the
   eight-position AVX-512 filter and its scalar tail where the CPU has it. Inputs outside the fast range
   must reach the portable definition, stubbed here, with every argument. */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
void lean_initialize_runtime_module(void);
#include "leads.c"

static unsigned portable_calls;
static lean_object *portable_args[7];

lean_object *lean_hex_groebner_redundant_portable(lean_obj_arg table, lean_obj_arg leads,
        lean_obj_arg i, lean_obj_arg charge, lean_obj_arg max_work, lean_obj_arg j,
        lean_obj_arg work) {
    ++portable_calls;
    lean_object *args[7]={table,leads,i,charge,max_work,j,work};
    for(unsigned k=0;k<7;++k) portable_args[k]=args[k];
    for(unsigned k=0;k<7;++k) lean_dec(args[k]);
    return lean_box(7);
}

static unsigned proper_calls;

lean_object *lean_hex_groebner_proper_portable(lean_obj_arg table, lean_obj_arg variables,
        lean_obj_arg lcm, lean_obj_arg middle, lean_obj_arg left, lean_obj_arg right) {
    ++proper_calls;
    lean_object *args[6]={table,variables,lcm,middle,left,right};
    for(unsigned k=0;k<6;++k) lean_dec(args[k]);
    return lean_box(9);
}

static uint64_t state=0x9e3779b97f4a7c15ULL;
static uint64_t next_random(void) {
    state^=state<<13; state^=state>>7; state^=state<<17;
    return state;
}

enum {MAX_COUNT=40, MAX_ARITY=9, MAX_LEADS=48};

typedef struct {
    unsigned width; uint64_t arity,count;
    uint64_t exponent[MAX_COUNT][MAX_ARITY],degree[MAX_COUNT],mask[MAX_COUNT];
} model_table;

static int model_divides(const model_table *t, uint64_t a, uint64_t b) {
    if(a>=t->count || b>=t->count) return 0;
    if(t->degree[a]>t->degree[b] || (t->mask[a]&t->mask[b])!=t->mask[a]) return 0;
    for(uint64_t k=0;k<t->arity;++k) if(t->exponent[a][k]>t->exponent[b][k]) return 0;
    return 1;
}

/* Status 0 = none, 1 = some true, 2 = some false. A negative identifier
   stands for a non-scalar natural, which exceeds every count. */
static int model_scan(const model_table *t, const int64_t *ids, uint64_t n, uint64_t i,
        uint64_t charge, uint64_t max_work, uint64_t j, uint64_t *work) {
    for(;j<n;++j) {
        unsigned __int128 next=(unsigned __int128)*work+charge;
        if(next>max_work) return 0;
        int64_t other=ids[j],leading=i<n?ids[i]:0;
        int divides=other>=0 && leading>=0 && model_divides(t,(uint64_t)other,(uint64_t)leading);
        *work=(uint64_t)next;
        if(j!=i && divides && (other!=leading || j<i)) return 1;
    }
    return 2;
}

static void write_le(uint8_t *p, unsigned width, uint64_t value) {
    for(unsigned k=0;k<width;++k) p[k]=(uint8_t)(value>>(8*k));
}

static lean_object *make_bytes(const uint8_t *data, size_t size) {
    lean_object *out=lean_alloc_sarray(1,size,size);
    if(size) memcpy(lean_sarray_cptr(out),data,size);
    return out;
}

static lean_object *pack_table(const model_table *t, long exponent_extra, long metadata_extra,
        unsigned objects, lean_object *arity_arg, lean_object *count_arg) {
    static uint8_t exponents[MAX_COUNT*MAX_ARITY*4+8],metadata[MAX_COUNT*24+8];
    unsigned tag=t->width==1?0:t->width==2?1:2;
    size_t eb=(size_t)(t->count*t->arity*t->width),mb=(size_t)(t->count*24);
    memset(exponents,0,sizeof exponents); memset(metadata,0,sizeof metadata);
    for(uint64_t a=0;a<t->count;++a) {
        for(uint64_t k=0;k<t->arity;++k)
            write_le(exponents+(a*t->arity+k)*t->width,t->width,t->exponent[a][k]);
        write_le(metadata+a*24,8,t->degree[a]);
        write_le(metadata+a*24+8,8,t->mask[a]);
        write_le(metadata+a*24+16,8,next_random());
    }
    lean_object *table=lean_alloc_ctor(0,objects,1);
    lean_ctor_set(table,0,arity_arg?arity_arg:lean_box(t->arity));
    lean_ctor_set(table,1,make_bytes(exponents,(size_t)((long)eb+exponent_extra)));
    lean_ctor_set(table,2,make_bytes(metadata,(size_t)((long)mb+metadata_extra)));
    lean_ctor_set(table,3,count_arg?count_arg:lean_box(t->count));
    for(unsigned k=4;k<objects;++k) lean_ctor_set(table,k,lean_box(0));
    lean_ctor_set_uint8(table,objects*sizeof(void*),(uint8_t)tag);
    return table;
}

static lean_object *big(void) {return lean_cstr_to_nat("100000000000000000000000");}

static lean_object *pack_leads(const int64_t *ids, uint64_t n) {
    lean_object *out=lean_alloc_array(n,n);
    for(uint64_t k=0;k<n;++k) lean_array_set_core(out,k,ids[k]<0?big():lean_box((uint64_t)ids[k]));
    return out;
}

static void random_table(model_table *t) {
    unsigned widths[3]={1,2,4};
    t->width=widths[next_random()%3];
    t->arity=next_random()%(MAX_ARITY+1);
    t->count=next_random()%6==0?next_random()%3:next_random()%(MAX_COUNT+1);
    uint64_t top=t->width==1?255:t->width==2?65535:4294967295u;
    uint64_t span=next_random()%2?3:top;
    for(uint64_t a=0;a<t->count;++a) {
        uint64_t degree=0,mask=0;
        for(uint64_t k=0;k<t->arity;++k) {
            uint64_t e=next_random()%(span+1);
            if(next_random()%4==0) e=0;
            if(next_random()%16==0) e=top;
            t->exponent[a][k]=e; degree+=e; if(e) mask|=(uint64_t)1<<k;
        }
        /* Occasionally inconsistent metadata, filtered as the reference does. */
        if(next_random()%16==0) degree=next_random()%8;
        if(next_random()%16==0) mask^=(uint64_t)1<<(next_random()%64);
        t->degree[a]=degree; t->mask[a]=mask;
    }
    /* Duplicate rows give equal monomials under distinct identifiers. */
    if(t->count>1 && next_random()%2) {
        uint64_t a=next_random()%t->count,b=next_random()%t->count;
        memcpy(t->exponent[a],t->exponent[b],sizeof t->exponent[a]);
        t->degree[a]=t->degree[b]; t->mask[a]=t->mask[b];
    }
}

static void check_result(lean_object *r, int status, uint64_t work) {
    assert(!lean_is_scalar(r) && lean_ctor_num_objs(r)==2);
    lean_object *found=lean_ctor_get(r,0),*w=lean_ctor_get(r,1);
    if(status==0) assert(lean_is_scalar(found) && lean_unbox(found)==0);
    else {
        assert(!lean_is_scalar(found) && lean_obj_tag(found)==1);
        assert(lean_unbox(lean_ctor_get(found,0))==(status==1));
    }
    assert(lean_is_scalar(w) && lean_unbox(w)==work);
}

int main(void) {
    lean_initialize_runtime_module();
    unsigned checks=0,found=0,exhausted=0;
    for(unsigned round=0;round<4000;++round) {
        model_table t; random_table(&t);
        uint64_t n=next_random()%(MAX_LEADS+1);
        int64_t ids[MAX_LEADS];
        for(uint64_t k=0;k<n;++k) {
            uint64_t r=next_random()%32;
            ids[k]=r==0?-1:r==1?(int64_t)(t.count+next_random()%3):
                t.count?(int64_t)(next_random()%t.count):(int64_t)(next_random()%3);
        }
        if(n>2 && next_random()%2) ids[next_random()%n]=ids[next_random()%n];
        lean_object *table=pack_table(&t,0,0,8,NULL,NULL),*leads=pack_leads(ids,n);
        for(unsigned trial=0;trial<24;++trial) {
            uint64_t i=next_random()%(n+2),j=next_random()%4==0?next_random()%(n+2):0;
            uint64_t charge=next_random()%4==0?0:1+next_random()%3,work=next_random()%5;
            uint64_t full=work+charge*(n+1),max_work;
            switch(next_random()%5) {
            case 0: max_work=next_random()%(full+2); break;
            case 1: max_work=work+charge*(next_random()%(n+1)); break;
            case 2: max_work=work+charge*(next_random()%(n+1)); if(max_work) --max_work; break;
            case 3: max_work=work?work-1:0; break;
            default: max_work=full+next_random()%3;
            }
            uint64_t expected_work=work;
            int status=model_scan(&t,ids,n,i,charge,max_work,j,&expected_work);
            unsigned before=portable_calls;
            lean_object *r=lean_hex_groebner_redundant(table,leads,lean_box(i),lean_box(charge),
                lean_box(max_work),lean_box(j),lean_box(work));
            assert(portable_calls==before);
            check_result(r,status,expected_work);
            lean_dec(r);
            ++checks; found+=status==1; exhausted+=status==0;
        }
        lean_dec(table); lean_dec(leads);
    }
    /* Exhaustion at the largest scalar counter. */
    {
        model_table t={.width=1,.arity=1,.count=1}; int64_t ids[2]={0,0};
        lean_object *table=pack_table(&t,0,0,8,NULL,NULL),*leads=pack_leads(ids,2);
        uint64_t top=LEAN_MAX_SMALL_NAT;
        lean_object *r=lean_hex_groebner_redundant(table,leads,lean_box(1),lean_box(top),
            lean_box(top),lean_box(0),lean_box(top));
        check_result(r,0,top); lean_dec(r);
        r=lean_hex_groebner_redundant(table,leads,lean_box(1),lean_box(top-1),
            lean_box(top),lean_box(0),lean_box(1));
        check_result(r,1,top); lean_dec(r);
        lean_dec(table); lean_dec(leads); checks+=2;
    }
    /* Everything outside the fast range reaches the portable definition. */
    {
        model_table t={.width=2,.arity=2,.count=2}; int64_t ids[2]={0,1};
        lean_object *leads=pack_leads(ids,2);
        lean_object *tables[7]={pack_table(&t,1,0,8,NULL,NULL),pack_table(&t,0,-1,8,NULL,NULL),
            pack_table(&t,0,1,8,NULL,NULL),
            pack_table(&t,0,0,7,NULL,NULL),pack_table(&t,0,0,9,NULL,NULL),
            pack_table(&t,0,0,8,big(),NULL),pack_table(&t,0,0,8,NULL,big())};
        for(unsigned k=0;k<7;++k) {
            unsigned before=portable_calls;
            lean_object *r=lean_hex_groebner_redundant(tables[k],leads,lean_box(0),lean_box(1),
                lean_box(100),lean_box(0),lean_box(0));
            assert(portable_calls==before+1 && r==lean_box(7) && portable_args[0]==tables[k]);
            lean_dec(tables[k]); ++checks;
        }
        lean_object *table=pack_table(&t,0,0,8,NULL,NULL);
        for(unsigned k=0;k<5;++k) {
            lean_object *args[5]={lean_box(0),lean_box(1),lean_box(100),lean_box(0),lean_box(0)};
            lean_dec(args[k]); args[k]=big();
            lean_object *expected=args[k];
            unsigned before=portable_calls;
            lean_object *r=lean_hex_groebner_redundant(table,leads,args[0],args[1],args[2],args[3],args[4]);
            assert(portable_calls==before+1 && r==lean_box(7) && portable_args[1]==leads &&
                portable_args[2+k]==expected);
            ++checks;
        }
        lean_dec(table); lean_dec(leads);
    }
    /* The proper-LCM test against the flat exponent model, on identifier tuples
       whose first `variables` exponents lie in the arena; any other tuple, a
       non-scalar argument or a malformed table reaches the portable definition. */
    unsigned proper_checks=0,proper_found=0;
    for(unsigned round=0;round<4000;++round) {
        model_table t; random_table(&t);
        if(!t.count || !t.arity) continue;
        lean_object *table=pack_table(&t,0,0,8,NULL,NULL);
        for(unsigned trial=0;trial<16;++trial) {
            uint64_t n=next_random()%(2*t.arity+2),id[4];
            int inside=1;
            for(unsigned k=0;k<4;++k) {
                id[k]=next_random()%(t.count+1);
                if(id[k]*t.arity+n>t.count*t.arity) inside=0;
            }
            unsigned before=proper_calls;
            lean_object *r=lean_hex_groebner_proper(table,lean_box(n),lean_box(id[0]),lean_box(id[1]),
                lean_box(id[2]),lean_box(id[3]));
            if(!inside) {assert(proper_calls==before+1 && r==lean_box(9)); continue;}
            int left=0,right=0;
            for(uint64_t i=0;i<n;++i) {
                uint64_t e[4];
                for(unsigned k=0;k<4;++k) {
                    uint64_t flat=id[k]*t.arity+i;
                    e[k]=t.exponent[flat/t.arity][flat%t.arity];
                }
                if((e[2]>e[1]?e[2]:e[1])<e[0]) left=1;
                if((e[3]>e[1]?e[3]:e[1])<e[0]) right=1;
            }
            assert(proper_calls==before);
            assert(lean_unbox(lean_ctor_get(r,0))==(size_t)left && lean_unbox(lean_ctor_get(r,1))==(size_t)right);
            lean_dec(r);
            ++proper_checks; proper_found+=left&&right;
        }
        lean_object *args[5]={lean_box(1),lean_box(0),lean_box(0),lean_box(0),lean_box(0)};
        for(unsigned k=0;k<5;++k) {
            lean_object *a[5]; for(unsigned m=0;m<5;++m) a[m]=args[m];
            a[k]=big();
            unsigned before=proper_calls;
            lean_object *r=lean_hex_groebner_proper(table,a[0],a[1],a[2],a[3],a[4]);
            assert(proper_calls==before+1 && r==lean_box(9));
        }
        lean_dec(table);
    }
    {
        model_table t={.width=1,.arity=2,.count=2};
        lean_object *bad=pack_table(&t,0,0,7,NULL,NULL);
        unsigned before=proper_calls;
        lean_object *r=lean_hex_groebner_proper(bad,lean_box(1),lean_box(0),lean_box(0),lean_box(0),lean_box(0));
        assert(proper_calls==before+1 && r==lean_box(9));
        lean_dec(bad);
    }
    assert(proper_checks>10000 && proper_found>100);
    printf("proper test: %u checks (%u proper)\n",proper_checks,proper_found);
    assert(found>1000 && exhausted>1000);
    printf("lead scan: %u checks (%u found, %u exhausted)\n",checks,found,exhausted);
    return 0;
}
