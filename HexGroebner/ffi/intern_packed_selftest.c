/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Self-test of the native packed intern (`lean_hex_groebner_intern_packed`
   in `monomial_hit.c`) against an independent model of
   `MonomialTable.internOwned` on the decoded vector: hits along probe clusters
   of equal hashes and tags, probes that wrap around the slot array, empty
   slots whose high words carry the query's tag, appends, every count, byte and
   work allowance around its boundary, widening values, index growth,
   mismatched arities, vectors past the end of the packed buffer, malformed
   tables and shared tables. Every input the model does not compute natively
   must reach the portable definition (stubbed here) with all of its
   arguments; a shared table must be left unchanged. The same model checks the
   owned product (`hit_compute`) and product batches with planned insertions
   (`products_hits`), including their exact work and the work allowance at
   that total, and the radix sort of
   `lean_hex_groebner_sort_ids` against its merge sort. */
#include <assert.h>
#include <stdio.h>
#include <string.h>
void lean_initialize_runtime_module(void);
#include "monomial_hit.c"

#define MAX_COUNT 12
#define MAX_ARITY 6
#define MAX_CAPACITY 128
#define MAX_TERMS 8

static uint64_t state=0x2545f4914f6cdd1dULL;
static uint64_t next_random(void) {
    state^=state<<13; state^=state>>7; state^=state<<17;
    return state;
}

static unsigned portable_calls;
static lean_object *last_table,*last_exps,*last_arity,*last_k,*last_count,*last_bytes,*last_work;

lean_object *lean_hex_groebner_intern_packed_portable(lean_obj_arg table,lean_obj_arg exps,
        lean_obj_arg arity,lean_obj_arg k,lean_obj_arg max_count,lean_obj_arg max_bytes,
        lean_obj_arg max_work) {
    assert(!lean_is_exclusive(exps));
    ++portable_calls; last_table=table; last_exps=exps; last_arity=arity; last_k=k;
    last_count=max_count; last_bytes=max_bytes; last_work=max_work;
    lean_dec(table); lean_dec(exps); lean_dec(arity); lean_dec(k);
    lean_dec(max_count); lean_dec(max_bytes); lean_dec(max_work);
    return lean_box(11);
}

typedef struct {
    unsigned width;
    uint64_t arity,count,capacity,bits,work;
    uint64_t exponent[MAX_COUNT+MAX_TERMS][MAX_ARITY];
    size_t workspace;
    /* Every empty slot's high word: the tag of empty slots is never read. */
    uint32_t empty_tag;
} model_table;

static void put(uint8_t *p,unsigned width,uint64_t v) {
    for(unsigned k=0;k<width;++k) p[k]=(uint8_t)(v>>(8*k));
}

/* `Native.Monomial.hashWeight`, transcribed from `Native.lean`. */
static uint64_t weight(uint64_t i) {
    uint64_t z=UINT64_C(0x243f6a8885a308d3)+(i+1)*UINT64_C(0x9e3779b97f4a7c15);
    z=(z^(z>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    z=(z^(z>>27))*UINT64_C(0x94d049bb133111eb);
    return z^(z>>31);
}
static uint64_t mix(uint64_t h) {
    h=(h^(h>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    h=(h^(h>>27))*UINT64_C(0x94d049bb133111eb);
    return h^(h>>31);
}

static void summary(const model_table *t,const uint64_t *v,uint64_t *degree,uint64_t *mask,
        uint64_t *hash) {
    *degree=0; *mask=0; *hash=0;
    for(uint64_t i=0;i<t->arity;++i) {
        *degree+=v[i];
        if(v[i]) *mask|=UINT64_C(1)<<(i%64);
        *hash+=v[i]*weight(i);
    }
    if(t->bits<64) *hash&=(UINT64_C(1)<<t->bits)-1;
}

/* Slot words (identifier plus one, tag) after inserting the identifiers in
   increasing order, each into the first empty slot from its home. */
static void model_index(const model_table *t,uint64_t count,uint32_t *slots) {
    assert(t->capacity<=MAX_CAPACITY && count<=t->capacity);
    for(uint64_t pos=0;pos<t->capacity;++pos) {slots[2*pos]=0; slots[2*pos+1]=t->empty_tag;}
    for(uint64_t id=0;id<count;++id) {
        uint64_t d,m,h;
        summary(t,t->exponent[id],&d,&m,&h);
        size_t slot=(size_t)(mix(h)&(t->capacity-1));
        while(slots[2*slot]) slot=(slot+1)%t->capacity;
        slots[2*slot]=(uint32_t)(id+1); slots[2*slot+1]=(uint32_t)(mix(h)>>32);
    }
}

static lean_object *bytes_of(const uint8_t *data,size_t n) {
    lean_object *out=lean_alloc_sarray(1,n,n);
    if(n) memcpy(lean_sarray_cptr(out),data,n);
    return out;
}

static lean_object *build(const model_table *t) {
    uint8_t exps[(MAX_COUNT+MAX_TERMS)*MAX_ARITY*4],meta[(MAX_COUNT+MAX_TERMS)*24];
    uint32_t slots[2*MAX_CAPACITY];
    for(uint64_t id=0;id<t->count;++id) {
        for(uint64_t i=0;i<t->arity;++i)
            put(exps+(id*t->arity+i)*t->width,t->width,t->exponent[id][i]);
        uint64_t d,m,h;
        summary(t,t->exponent[id],&d,&m,&h);
        put(meta+id*24,8,d); put(meta+id*24+8,8,m); put(meta+id*24+16,8,h);
    }
    model_index(t,t->count,slots);
    uint8_t zeros[64]={0};
    /* `MonomialIndex` is a single-field structure: field 5 is the slot array. */
    lean_object *index=bytes_of((const uint8_t *)slots,t->capacity*8);
    lean_object *table=lean_alloc_ctor(0,8,1);
    lean_ctor_set(table,0,lean_box(t->arity));
    lean_ctor_set(table,1,bytes_of(exps,t->count*t->arity*t->width));
    lean_ctor_set(table,2,bytes_of(meta,t->count*24));
    lean_ctor_set(table,3,lean_box(t->count));
    lean_ctor_set(table,4,bytes_of(zeros,t->workspace));
    lean_ctor_set(table,5,index);
    lean_ctor_set(table,6,lean_box(t->bits));
    lean_ctor_set(table,7,lean_box(t->work));
    lean_ctor_set_uint8(table,8*sizeof(void*),(uint8_t)(t->width==1?0:t->width==2?1:2));
    return table;
}

static int same_bytes(lean_object *a,const uint8_t *b,size_t n) {
    return lean_sarray_size(a)==n && (n==0 || memcmp(lean_sarray_cptr(a),b,n)==0);
}

/* The table's bytes equal the model's `count` monomials and the given work,
   with a workspace of `workspace` bytes. */
static void check_table_with(lean_object *table,const model_table *t,uint64_t count,uint64_t work,
        size_t workspace) {
    model_table m=*t; m.count=count; m.work=work;
    lean_object *expected=build(&m);
    assert(lean_ctor_get(table,0)==lean_ctor_get(expected,0));
    for(unsigned f=1;f<=2;++f) {
        lean_object *e=lean_ctor_get(expected,f);
        assert(same_bytes(lean_ctor_get(table,f),lean_sarray_cptr(e),lean_sarray_size(e)));
    }
    assert(lean_ctor_get(table,3)==lean_box(count));
    assert(lean_sarray_size(lean_ctor_get(table,4))==workspace);
    lean_object *e=lean_ctor_get(expected,5);
    assert(same_bytes(lean_ctor_get(table,5),lean_sarray_cptr(e),lean_sarray_size(e)));
    assert(lean_ctor_get(table,6)==lean_box(t->bits));
    assert(lean_ctor_get(table,7)==lean_box(work));
    assert(lean_ctor_get_uint8(table,8*sizeof(void*))==lean_ctor_get_uint8(expected,8*sizeof(void*)));
    lean_dec(expected);
}
static void check_table(lean_object *table,const model_table *t,uint64_t count,uint64_t work) {
    check_table_with(table,t,count,work,t->workspace);
}

static unsigned wraps;

/* Outcome of `internOwned` on `v`: 0 hit, 1 append, 2 anything else (an error
   or a widening or growing append, all left to the portable definition). */
static unsigned model_intern(const model_table *t,const uint64_t *v,uint64_t max_count,
        uint64_t max_bytes,uint64_t max_work,uint64_t *id,uint64_t *work) {
    uint64_t w=t->work+t->arity;
    if(w>max_work) return 2;
    uint64_t reserve=t->arity*4+28,ws=t->workspace>reserve?t->workspace:reserve;
    uint64_t bytes=t->count*t->arity*t->width+t->count*24+ws+t->capacity*8;
    if(bytes>max_bytes) return 2;
    uint64_t d,m,h,largest=0;
    summary(t,v,&d,&m,&h);
    for(uint64_t i=0;i<t->arity;++i) if(v[i]>largest) largest=v[i];
    /* The probe visits occupied slots from the home slot, wrapping, until an
       empty one; a tag is the upper half of the identifier's mixed hash. */
    uint32_t slots[2*MAX_CAPACITY];
    model_index(t,t->count,slots);
    uint64_t pos=mix(h)%t->capacity,link=slots[2*pos];
    for(uint64_t visit=0;visit<t->count && link;++visit) {
        uint64_t c=link-1;
        if(++w>max_work) return 2;
        pos=(pos+1)%t->capacity; link=slots[2*pos];
        if(!pos) ++wraps;
        uint64_t cd,cm,ch;
        summary(t,t->exponent[c],&cd,&cm,&ch);
        if(mix(ch)>>32!=mix(h)>>32) continue;
        w+=t->arity;
        if(w>max_work) return 2;
        if(!memcmp(t->exponent[c],v,t->arity*sizeof(uint64_t))) {*id=c; *work=w; return 0;}
    }
    if(link || t->count>=max_count) return 2;
    if((t->width==1 && largest>255) || (t->width==2 && largest>65535)) return 2;
    if(8*(t->count+1)>t->capacity) return 2;
    uint64_t peak=(t->count+1)*(t->arity*t->width+24)+ws+8*t->capacity;
    if(peak>max_bytes) return 2;
    w+=t->arity+2;
    if(w>max_work) return 2;
    *id=t->count; *work=w;
    return 1;
}

static void random_table(model_table *t) {
    unsigned widths[3]={1,2,4};
    t->width=widths[next_random()%3];
    t->arity=1+next_random()%MAX_ARITY;
    t->count=1+next_random()%MAX_COUNT;
    uint64_t cap=16;
    while(cap<4*t->count) cap*=2;
    t->capacity=next_random()%3==0?2*cap:cap;
    t->empty_tag=0;
    unsigned bits[4]={0,1,3,64};
    t->bits=bits[next_random()%4];
    t->work=next_random()%5;
    t->workspace=next_random()%3==0?t->arity*4+40:next_random()%2?t->arity*4+28:0;
    uint64_t top=t->width==4?0xffffffffULL:t->width==2?0xffffULL:0xffULL;
    /* Distinct monomials; small coordinates make equal hashes under 0 or 1 bits. */
    for(uint64_t id=0;id<t->count;++id) {
        int fresh;
        do {
            for(uint64_t i=0;i<t->arity;++i)
                t->exponent[id][i]=next_random()%5==0?top-next_random()%2:
                    next_random()%(t->arity<3?16:3);
            fresh=1;
            for(uint64_t j=0;j<id && fresh;++j)
                if(!memcmp(t->exponent[j],t->exponent[id],t->arity*sizeof(uint64_t))) fresh=0;
        } while(!fresh);
    }
}

/* Owned products (`lean_hex_groebner_combine_owned`, through `hit_compute`) and
   product batches (`products_hits`, whose planned insertions are found through
   their overlay by later terms) against the same model: a product's work is
   the model's interning work plus the operand validation `arity`, and a batch
   is the sequence of its terms. With generous allowances the native paths
   accept exactly the hits and the appends that neither widen nor grow; every
   accepted result must equal the model. */
static unsigned op_hits,op_appends,op_deferred,batch_accepted,batch_planned,batch_deferred;
/* The prepared workspace of an accepted operation with result `v`: its
   coordinates, then degree, support mask, full additive hash and largest
   coordinate (`prepare_monomial`). */
static void check_prepared(lean_object *table,const uint64_t *v,uint64_t arity) {
    lean_object *w=lean_ctor_get(table,4);
    assert(lean_sarray_size(w)==arity*4+28);
    const uint8_t *p=lean_sarray_cptr(w);
    uint64_t degree=0,mask=0,hash=0,largest=0;
    for(uint64_t i=0;i<arity;++i) {
        assert(read_le(p+4*i,4)==v[i]);
        degree+=v[i];if(v[i]) mask|=UINT64_C(1)<<(i%64);
        hash+=v[i]*monomial_weight(i);if(v[i]>largest) largest=v[i];
    }
    assert(hit_read64(p+arity*4)==degree && hit_read64(p+arity*4+8)==mask &&
           hit_read64(p+arity*4+16)==hash && read_le(p+arity*4+24,4)==largest);
}
static void check_operations(void) {
    model_table t;
    for(unsigned round=0;round<60000;++round) {
        random_table(&t);
        if(next_random()%2) t.empty_tag=(uint32_t)next_random();
        uint64_t a=next_random()%t.count,b=next_random()%t.count,v[MAX_ARITY]={0},id=0,work=0;
        /* Operation 0 is the lcm, 1 the product and 2 the quotient; half of
           the quotients take a divisor of `a`, so that most are defined. */
        unsigned operation=next_random()%3;
        if(operation==2 && next_random()%2) {
            uint64_t divisors[MAX_COUNT],n=0;
            for(uint64_t j=0;j<t.count;++j) {
                int divides=1;
                for(uint64_t i=0;i<t.arity;++i) divides&=t.exponent[j][i]<=t.exponent[a][i];
                if(divides) divisors[n++]=j;
            }
            b=divisors[next_random()%n];
        }
        int wide=0;
        for(uint64_t i=0;i<t.arity;++i) {
            uint64_t x=t.exponent[a][i],y=t.exponent[b][i];
            v[i]=operation==0?(x>y?x:y):operation==1?x+y:x-y;
            wide|=operation==1?v[i]>0xffffffffULL:operation==2?y>x:0;
        }
        unsigned outcome=wide?2:model_intern(&t,v,100,1000000,1000000,&id,&work);
        lean_object *table=build(&t);
        int shared=next_random()%4==0;
        if(shared) lean_inc(table);
        lean_object *result=lean_hex_groebner_combine_owned(table,operation,lean_box(a),lean_box(b),
            lean_box(100),lean_box(1000000),lean_box(1000000),1);
        if(outcome==2) {
            assert(lean_obj_tag(result)==1 && lean_ctor_get(result,0)==table);
            ++op_deferred;
        } else {
            assert(lean_obj_tag(result)==0);
            lean_object *r=lean_ctor_get(lean_ctor_get(result,0),0),*out=lean_ctor_get(lean_ctor_get(result,0),1);
            assert(lean_obj_tag(r)==1 && lean_ctor_get(r,0)==lean_box(id));
            model_table m=t;
            if(outcome==1) {memcpy(m.exponent[m.count],v,sizeof v);++m.count;++op_appends;} else ++op_hits;
            check_table_with(out,&m,m.count,work+t.arity,t.arity*4+28);
            check_prepared(out,v,t.arity);
        }
        /* A completed operation releases its reference to a shared table. */
        if(shared) {
            check_table(table,&t,t.count,t.work);
            assert(outcome==2 || lean_is_exclusive(table));
            lean_dec(table);
        }
        lean_dec(result);
        /* The flat `lean_hex_groebner_combine_hit` result of the same operation:
           Hit (table, code), with code the identifier plus one, or zero. */
        table=build(&t);
        shared=next_random()%4==0;
        if(shared) lean_inc(table);
        result=lean_hex_groebner_combine_hit(table,operation,lean_box(a),lean_box(b),
            lean_box(100),lean_box(1000000),lean_box(1000000),1);
        assert(lean_obj_tag(result)==0 && lean_ctor_num_objs(result)==2 &&
               lean_object_byte_size(result)==sizeof(lean_ctor_object)+2*sizeof(void*));
        if(outcome==2) {
            assert(lean_ctor_get(result,0)==table && lean_ctor_get(result,1)==lean_box(0));
        } else {
            assert(lean_ctor_get(result,1)==lean_box(id+1));
            model_table m=t;
            if(outcome==1) {memcpy(m.exponent[m.count],v,sizeof v);++m.count;}
            check_table_with(lean_ctor_get(result,0),&m,m.count,work+t.arity,t.arity*4+28);
            check_prepared(lean_ctor_get(result,0),v,t.arity);
        }
        if(shared) {check_table(table,&t,t.count,t.work);lean_dec(table);}
        lean_dec(result);
        /* `lean_hex_groebner_combine_next` from a cell holding the table and
           `a` plus one: the same result, written into the cell when it is
           exclusive. */
        table=build(&t);
        shared=next_random()%4==0;
        if(shared) lean_inc(table);
        lean_object *cell=lean_alloc_ctor(0,2,0);
        lean_ctor_set(cell,0,table);lean_ctor_set(cell,1,lean_box(a+1));
        int cell_shared=next_random()%4==0;
        if(cell_shared) lean_inc(cell);
        result=lean_hex_groebner_combine_next(cell,operation,lean_box(b),
            lean_box(100),lean_box(1000000),lean_box(1000000),1);
        assert(lean_obj_tag(result)==0 && lean_ctor_num_objs(result)==2);
        assert(cell_shared ? result!=cell : result==cell);
        if(outcome==2) {
            assert(lean_ctor_get(result,0)==table && lean_ctor_get(result,1)==lean_box(0));
        } else {
            assert(lean_ctor_get(result,1)==lean_box(id+1));
            model_table m=t;
            if(outcome==1) {memcpy(m.exponent[m.count],v,sizeof v);++m.count;}
            check_table_with(lean_ctor_get(result,0),&m,m.count,work+t.arity,t.arity*4+28);
            check_prepared(lean_ctor_get(result,0),v,t.arity);
        }
        if(cell_shared) {
            assert(lean_ctor_get(cell,0)==table && lean_ctor_get(cell,1)==lean_box(a+1));
            lean_dec(cell);
        }
        if(shared) {check_table(table,&t,t.count,t.work);lean_dec(table);}
        lean_dec(result);
        /* A batch: products of support identifiers with `right`, repeated so
           that later terms meet earlier planned insertions. */
        random_table(&t);
        if(next_random()%2) t.empty_tag=(uint32_t)next_random();
        uint64_t right=next_random()%t.count,terms=1+next_random()%MAX_TERMS,ids[MAX_TERMS]={0};
        uint8_t support_bytes[4*MAX_TERMS];
        for(uint64_t k=0;k<terms;++k) {
            uint64_t g=next_random()%3==0 && k?hit_read32(support_bytes+4*(next_random()%k)):next_random()%t.count;
            put(support_bytes+4*k,4,g);
        }
        model_table m=t;
        uint64_t total=t.work,planned=0;
        int defer=0;
        for(uint64_t k=0;k<terms && !defer;++k) {
            uint64_t g=hit_read32(support_bytes+4*k),p[MAX_ARITY]={0},before=m.work;
            for(uint64_t i=0;i<m.arity;++i) {p[i]=t.exponent[g][i]+t.exponent[right][i];defer|=p[i]>0xffffffffULL;}
            if(defer) break;
            unsigned o=model_intern(&m,p,100,1000000,1000000,&ids[k],&work);
            if(o==2) {defer=1;break;}
            total+=work-before+m.arity;m.work=work;
            if(o==1) {memcpy(m.exponent[m.count],p,sizeof p);++m.count;++planned;}
        }
        lean_object *support=bytes_of(support_bytes,4*terms);
        table=build(&t);
        shared=next_random()%4==0;
        if(shared) lean_inc(table);
        uint64_t visited=0;
        result=products_hits(table,support,lean_box(right),lean_box(0),lean_box(terms),
            lean_box(100),lean_box(1000000),lean_box(1000000),1,&visited);
        /* The flat `lean_hex_monomial_products_hit` result of the same batch:
           ProductHit (table, output), with an empty output when deferred. */
        lean_object *flat_table=build(&t);
        lean_object *flat=lean_hex_monomial_products_hit(flat_table,support,lean_box(right),lean_box(0),
            lean_box(terms),lean_box(100),lean_box(1000000),lean_box(1000000));
        assert(lean_obj_tag(flat)==0 && lean_ctor_num_objs(flat)==2 &&
               lean_object_byte_size(flat)==sizeof(lean_ctor_object)+2*sizeof(void*));
        /* The nested `lean_hex_monomial_products_attempt` result. */
        lean_object *nested=lean_hex_monomial_products_attempt(build(&t),support,lean_box(right),
            lean_box(0),lean_box(terms),lean_box(100),lean_box(1000000),lean_box(1000000),1);
        if(defer) {
            assert(!result);
            if(shared) lean_dec(table);
            check_table(table,&t,t.count,t.work);lean_dec(table);
            assert(lean_ctor_get(flat,0)==flat_table && lean_sarray_size(lean_ctor_get(flat,1))==0);
            assert(lean_obj_tag(nested)==1);check_table(lean_ctor_get(nested,0),&t,t.count,t.work);
            lean_dec(flat);lean_dec(nested);
            ++batch_deferred;
        } else {
            assert(result && lean_ctor_num_objs(result)==2);
            lean_object *got=lean_ctor_get(result,1);
            assert(lean_sarray_size(got)==4*terms);
            for(uint64_t k=0;k<terms;++k) assert(hit_read32(lean_sarray_cptr(got)+4*k)==ids[k]);
            assert(visited==total-t.work);
            check_table_with(lean_ctor_get(result,0),&m,m.count,total,t.arity*4+28);
            lean_object *flat_got=lean_ctor_get(flat,1);
            assert(lean_sarray_size(flat_got)==4*terms);
            for(uint64_t k=0;k<terms;++k) assert(hit_read32(lean_sarray_cptr(flat_got)+4*k)==ids[k]);
            check_table_with(lean_ctor_get(flat,0),&m,m.count,total,t.arity*4+28);
            assert(lean_obj_tag(nested)==0);
            lean_object *pr=lean_ctor_get(nested,0);
            assert(lean_obj_tag(lean_ctor_get(pr,0))==1);
            lean_object *nested_got=lean_ctor_get(lean_ctor_get(pr,0),0);
            assert(lean_sarray_size(nested_got)==4*terms);
            for(uint64_t k=0;k<terms;++k) assert(hit_read32(lean_sarray_cptr(nested_got)+4*k)==ids[k]);
            check_table_with(lean_ctor_get(pr,1),&m,m.count,total,t.arity*4+28);
            lean_dec(flat);lean_dec(nested);
            if(shared) {check_table(table,&t,t.count,t.work);assert(lean_is_exclusive(table));lean_dec(table);}
            lean_dec(result);
            ++batch_accepted;batch_planned+=planned>1;
            /* The work allowance is exact: the batch's total charge is admitted
               and one unit less defers the whole batch. */
            for(uint64_t edge=0;edge<2;++edge) {
                lean_object *again=build(&t);
                uint64_t seen=0;
                lean_object *bounded=products_hits(again,support,lean_box(right),lean_box(0),lean_box(terms),
                    lean_box(100),lean_box(1000000),lean_box(total-edge),1,&seen);
                if(edge) {assert(!bounded);check_table(again,&t,t.count,t.work);lean_dec(again);continue;}
                assert(bounded && seen==total-t.work);
                lean_object *ids_again=lean_ctor_get(bounded,1);
                for(uint64_t k=0;k<terms;++k) assert(hit_read32(lean_sarray_cptr(ids_again)+4*k)==ids[k]);
                lean_dec(bounded);
            }
        }
        lean_dec(support);
    }
    assert(op_hits>1000 && op_appends>1000 && op_deferred>1000);
    assert(batch_accepted>1000 && batch_planned>1000 && batch_deferred>1000);
    printf("owned products: %u hits, %u appends, %u deferred; batches: %u accepted (%u with several insertions), %u deferred\n",
        op_hits,op_appends,op_deferred,batch_accepted,batch_planned,batch_deferred);
}

/* `MonomialIndex.zeroBytes`: a fresh array of exactly `n` zero bytes. */
static void check_zero_bytes(void) {
    size_t sizes[3]={0,8,128};
    for(unsigned i=0;i<3;++i) {
        lean_object *bytes=lean_hex_groebner_zero_bytes(lean_box(sizes[i]));
        assert(lean_is_exclusive(bytes) && lean_sarray_size(bytes)==sizes[i]);
        for(size_t k=0;k<sizes[i];++k) assert(lean_sarray_cptr(bytes)[k]==0);
        lean_dec(bytes);
    }
}

/* `sort_radix` against the stable merge `sort_keys` on keys that vary in a
   random subset of their bytes, including duplicates and constant bytes. */
static void check_sort_radix(void) {
    for(unsigned round=0;round<2000;++round) {
        size_t n=1+next_random()%3000;
        unsigned varying=next_random()%17;
        sort_key *a=malloc(4*n*sizeof *a),*b=a+2*n;
        assert(a);
        uint64_t hi0=next_random(),lo0=next_random();
        for(size_t i=0;i<n;++i) {
            uint64_t hi=hi0,lo=lo0;
            for(unsigned k=0;k<varying;++k) {
                unsigned byte=next_random()%16;
                uint64_t v=next_random()%(next_random()%4==0?2:256);
                if(byte<8) lo=(lo&~(UINT64_C(0xff)<<(8*byte)))|v<<(8*byte);
                else hi=(hi&~(UINT64_C(0xff)<<(8*(byte-8))))|v<<(8*(byte-8));
            }
            a[i]=(sort_key){hi,lo,(uint32_t)i};b[i]=a[i];
        }
        sort_key *x=sort_radix(a,a+n,n),*y=sort_keys(b,b+n,n);
        for(size_t i=0;i<n;++i) assert(x[i].hi==y[i].hi && x[i].lo==y[i].lo && x[i].id==y[i].id);
        free(a);
    }
}

int main(void) {
    lean_initialize_runtime_module();
    check_zero_bytes();
    check_operations();
    unsigned checks=0,hits=0,appends=0,deferred=0;
    model_table t;
    for(unsigned round=0;round<200000;++round) {
        random_table(&t);
        uint64_t v[MAX_ARITY];
        unsigned kind=next_random()%4;
        if(kind==0) memcpy(v,t.exponent[next_random()%t.count],sizeof v);
        else for(uint64_t i=0;i<t.arity;++i) {
            uint64_t r=next_random()%9;
            v[i]=r<6?r%3:r==6?256:r==7?65536:0xffffffffULL;
        }
        /* Empty slots whose high words carry the query's tag, or another value. */
        unsigned noise=next_random()%4;
        if(noise) {
            uint64_t d,m,h;
            summary(&t,v,&d,&m,&h);
            t.empty_tag=noise==1?(uint32_t)(mix(h)>>32):(uint32_t)next_random();
        }
        /* The vector is copy `k` of a packed buffer, sometimes cut short. */
        uint64_t k=next_random()%3,copies=k+1;
        size_t size=copies*t.arity*4;
        if(next_random()%16==0) size-=1+next_random()%4;
        uint8_t buffer[3*MAX_ARITY*4];
        for(size_t b=0;b<sizeof buffer;++b) buffer[b]=(uint8_t)next_random();
        for(uint64_t i=0;i<t.arity;++i) put(buffer+(k*t.arity+i)*4,4,v[i]);
        lean_object *exps=bytes_of(buffer,size);
        uint64_t arity=next_random()%16==0?t.arity+1:t.arity;
        uint64_t reserve=t.arity*4+28,ws=t.workspace>reserve?t.workspace:reserve;
        uint64_t bytes=t.count*t.arity*t.width+t.count*24+ws+t.capacity*8;
        uint64_t peak=(t.count+1)*(t.arity*t.width+24)+ws+8*t.capacity;
        uint64_t limits[4]={bytes-1,bytes,peak-1,peak};
        uint64_t max_bytes=next_random()%3==0?limits[next_random()%4]:1000000;
        uint64_t max_count=next_random()%4==0?t.count+next_random()%2:100;
        uint64_t span=(t.count+1)*(t.arity+1)+t.arity+4;
        uint64_t max_work=next_random()%2?t.work+next_random()%(span+t.arity):1000000;
        uint64_t id=0,work=0;
        unsigned outcome=model_intern(&t,v,max_count,max_bytes,max_work,&id,&work);
        if(arity!=t.arity || size<copies*t.arity*4) outcome=2;
        lean_object *table=build(&t);
        int shared=next_random()%2;
        if(shared) lean_inc(table);
        unsigned calls=portable_calls;
        lean_object *result=lean_hex_groebner_intern_packed(table,exps,lean_box(arity),lean_box(k),
            lean_box(max_count),lean_box(max_bytes),lean_box(max_work));
        if(outcome==2) {
            assert(result==lean_box(11) && portable_calls==calls+1 && last_table==table &&
                last_exps==exps && last_arity==lean_box(arity) && last_k==lean_box(k) &&
                last_count==lean_box(max_count) && last_bytes==lean_box(max_bytes) &&
                last_work==lean_box(max_work));
            ++deferred;
        } else {
            assert(portable_calls==calls);
            lean_object *r=lean_ctor_get(result,0),*out=lean_ctor_get(result,1);
            assert(lean_obj_tag(r)==1 && lean_ctor_get(r,0)==lean_box(id));
            if(outcome==1) {
                memcpy(t.exponent[t.count],v,sizeof v);
                check_table(out,&t,t.count+1,work);
                ++appends;
            } else {check_table(out,&t,t.count,work); ++hits;}
            lean_dec(result);
        }
        if(shared) {
            check_table(table,&t,t.count,t.work);
            assert(outcome==2 || lean_is_exclusive(table));
            lean_dec(table);
        }
        lean_dec(exps);
        ++checks;
    }
    /* Malformed tables and non-scalar arguments reach the portable definition. */
    random_table(&t);
    while(t.count<9) random_table(&t);
    for(unsigned bad=0;bad<14;++bad) {
        lean_object *table=build(&t);
        lean_object *arg[7]={NULL,lean_box(t.arity),lean_box(0),lean_box(100),lean_box(1000000),
            lean_box(1000000),NULL};
        switch(bad) {
        case 0: lean_dec(lean_ctor_get(table,2)); lean_ctor_set(table,2,lean_alloc_sarray(1,0,0)); break;
        case 1: lean_dec(lean_ctor_get(table,1)); lean_ctor_set(table,1,lean_alloc_sarray(1,1,1)); break;
        case 2: lean_dec(lean_ctor_get(table,5)); lean_ctor_set(table,5,lean_alloc_sarray(1,0,0)); break;
        case 3: {
            /* A slot array whose size is not a multiple of eight. */
            lean_object *slots=lean_ctor_get(table,5);
            size_t n=lean_sarray_size(slots)+4;
            lean_object *odd=lean_alloc_sarray(1,n,n);
            memset(lean_sarray_cptr(odd),0,n); memcpy(lean_sarray_cptr(odd),lean_sarray_cptr(slots),n-4);
            lean_dec(slots); lean_ctor_set(table,5,odd); break;
        }
        case 4: lean_ctor_set(table,7,lean_cstr_to_nat("100000000000000000000000")); break;
        case 5: arg[2]=lean_cstr_to_nat("100000000000000000000000"); break;
        case 6: arg[5]=lean_cstr_to_nat("100000000000000000000000"); break;
        case 7: lean_ctor_set(table,6,lean_box(65)); break;
        case 8: arg[1]=lean_box(0); break;
        case 9: {
            /* A power-of-two capacity below four slots per identifier. */
            model_table small=t; small.capacity=16;
            lean_dec(table); table=build(&small); break;
        }
        case 10: {
            /* Equal hashes fill the `count` slots from home slot 0; a copy of the
               first identifier in the slot after them makes the probe end after
               `count` visits at an occupied slot, a storage error. */
            model_table cluster=t; cluster.bits=0;
            lean_dec(table); table=build(&cluster);
            uint8_t *slots=lean_sarray_cptr(lean_ctor_get(table,5));
            put(slots+8*t.count,4,1); put(slots+8*t.count+4,4,0);
            break;
        }
        case 11: {
            /* An out-of-range identifier at the home slot of every hash. */
            model_table cluster=t; cluster.bits=0;
            lean_dec(table); table=build(&cluster);
            put(lean_sarray_cptr(lean_ctor_get(table,5)),4,t.count+1);
            break;
        }
        case 12: {
            /* A capacity that is not a power of two. */
            model_table wide=t; wide.capacity=64;
            lean_dec(table); table=build(&wide);
            lean_object *slots=lean_ctor_get(table,5);
            lean_object *cut=bytes_of(lean_sarray_cptr(slots),48*8);
            lean_dec(slots); lean_ctor_set(table,5,cut); break;
        }
        case 13: {
            /* No empty slot: a full array of copies of the first identifier. */
            uint8_t *slots=lean_sarray_cptr(lean_ctor_get(table,5));
            for(uint64_t pos=0;pos<t.capacity;++pos) {put(slots+8*pos,4,1); put(slots+8*pos+4,4,0);}
            break;
        }
        }
        uint8_t fresh[24];
        for(unsigned i=0;i<6;++i) put(fresh+4*i,4,bad>=10?200:0);
        lean_object *exps=bytes_of(fresh,24);
        unsigned calls=portable_calls;
        lean_object *result=lean_hex_groebner_intern_packed(table,exps,arg[1],arg[2],arg[3],arg[4],arg[5]);
        assert(result==lean_box(11) && portable_calls==calls+1 && last_table==table);
        lean_dec(exps); ++checks;
    }
    assert(hits>1000 && appends>1000 && deferred>1000 && wraps>100);
    check_sort_radix();
    printf("intern-packed self-test: %u checks (%u hits, %u appends, %u deferred, %u wrapped probes)\n",
        checks,hits,appends,deferred,wraps);
    return 0;
}
