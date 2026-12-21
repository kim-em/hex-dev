/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Self-test of the native symbolic closure attempt (`lean_hex_groebner_close_attempt`
   in `close_attempt.c`) against an independent model of `SymbolicMatrix.step` on
   reducer choices: closed skips, quotients that hit or append, constant
   quotients, products, cached products that match or do not, support queueing
   and bitmap growth, fuel, and declined iterations (no or non-dividing choice
   without a packed view, unsupported orders, disabled native monomials,
   mismatched arities, exponent widening and the work, byte and monomial
   allowances on both sides of their admission bounds). The exported Lean
   definitions the attempt calls are stubbed by C models; the quotient and
   product references append through the same model. Every completed iteration
   must match the model exactly, and a declined iteration must leave its state
   unchanged. The remembered reducers (`ReducerCache.remember`) are checked
   against a model of the cache's `leads` bytes, unshared or shared. The
   attempt's generation lookups go to a model (`CL_FIND`); the native index
   itself (`cl_probe`, `cl_find`, `lean_hex_groebner_cache_place`) is checked
   separately against its contract over random indexes. */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <lean/lean.h>
void lean_initialize_runtime_module(void);
static lean_object *model_find(lean_object *g,uint64_t key);
#define CL_FIND model_find
#include "close_attempt.c"

#define MAXC 512
#define MAXA 4
#define MAXB 4

static uint64_t state=0x9e3779b97f4a7c15ULL;
static uint64_t next_random(void) {
    state^=state<<13; state^=state>>7; state^=state<<17;
    return state;
}

typedef struct {
    unsigned width;
    uint64_t arity,count,capacity,bits,work,workspace;
    uint64_t e[MAXC][MAXA];
} model_table;

static void put(uint8_t *p,unsigned width,uint64_t v) {
    for(unsigned k=0;k<width;++k) p[k]=(uint8_t)(v>>(8*k));
}
static uint64_t get(const uint8_t *p,unsigned width) {
    uint64_t v=0;
    for(unsigned k=0;k<width;++k) v|=(uint64_t)p[k]<<(8*k);
    return v;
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
static uint64_t degree_of(const model_table *t,uint64_t id) {
    uint64_t d,m,h; summary(t,t->e[id],&d,&m,&h); return d;
}

static lean_object *bytes_of(const uint8_t *data,size_t n) {
    lean_object *out=lean_alloc_sarray(1,n,n);
    if(n) memcpy(lean_sarray_cptr(out),data,n);
    return out;
}
static int same_bytes(b_lean_obj_arg a,const uint8_t *b,size_t n) {
    return lean_sarray_size(a)==n && (n==0 || memcmp(lean_sarray_cptr(a),b,n)==0);
}

static uint8_t exps_buf[MAXC*MAXA*4],meta_buf[MAXC*24];
/* Open-addressed index slots: identifier plus one, then the tag `mix(hash)>>32`. */
static uint32_t slots_buf[2*16*MAXC];

/* The arena bytes and the index after inserting the identifiers in increasing
   order, each into the first empty slot from its home `mix(hash)&(capacity-1)`. */
static void encode(const model_table *t) {
    for(uint64_t id=0;id<t->count;++id) {
        for(uint64_t i=0;i<t->arity;++i) put(exps_buf+(id*t->arity+i)*t->width,t->width,t->e[id][i]);
        uint64_t d,m,h; summary(t,t->e[id],&d,&m,&h);
        put(meta_buf+id*24,8,d); put(meta_buf+id*24+8,8,m); put(meta_buf+id*24+16,8,h);
    }
    assert(t->capacity<=16*MAXC && t->capacity>=4*t->count);
    memset(slots_buf,0,t->capacity*8);
    for(uint64_t id=0;id<t->count;++id) {
        uint64_t d,m,h; summary(t,t->e[id],&d,&m,&h);
        size_t slot=(size_t)(mix(h)&(t->capacity-1));
        while(slots_buf[2*slot]) slot=(slot+1)%t->capacity;
        slots_buf[2*slot]=(uint32_t)(id+1); slots_buf[2*slot+1]=(uint32_t)(mix(h)>>32);
    }
}

static lean_object *build(const model_table *t) {
    encode(t);
    uint8_t zeros[64]={0};
    /* `MonomialIndex` is a single-field structure: field 5 is the slot array. */
    lean_object *index=bytes_of((const uint8_t *)slots_buf,t->capacity*8);
    lean_object *table=lean_alloc_ctor(0,8,1);
    lean_ctor_set(table,0,lean_box(t->arity));
    lean_ctor_set(table,1,bytes_of(exps_buf,t->count*t->arity*t->width));
    lean_ctor_set(table,2,bytes_of(meta_buf,t->count*24));
    lean_ctor_set(table,3,lean_box(t->count));
    lean_ctor_set(table,4,bytes_of(zeros,t->workspace));
    lean_ctor_set(table,5,index);
    lean_ctor_set(table,6,lean_box(t->bits));
    lean_ctor_set(table,7,lean_box(t->work));
    lean_ctor_set_uint8(table,8*sizeof(void*),(uint8_t)(t->width==1?0:t->width==2?1:2));
    return table;
}

/* The model of a table object (its monomials, capacity and counters). */
static void decode(b_lean_obj_arg table,model_table *t) {
    uint8_t tag=lean_ctor_get_uint8(table,8*sizeof(void*));
    t->width=tag==0?1:tag==1?2:4;
    t->arity=lean_unbox(lean_ctor_get(table,0));
    t->count=lean_unbox(lean_ctor_get(table,3));
    assert(t->count<=MAXC && t->arity<=MAXA);
    t->capacity=lean_sarray_size(lean_ctor_get(table,5))/8;
    t->bits=lean_unbox(lean_ctor_get(table,6));
    t->work=lean_unbox(lean_ctor_get(table,7));
    t->workspace=lean_sarray_size(lean_ctor_get(table,4));
    const uint8_t *a=lean_sarray_cptr(lean_ctor_get(table,1));
    for(uint64_t id=0;id<t->count;++id)
        for(uint64_t i=0;i<t->arity;++i) t->e[id][i]=get(a+(id*t->arity+i)*t->width,t->width);
}

/* Identifier of `v`, appending it (and doubling the index, to at least 16
   slots, past quarter load). */
static uint64_t intern(model_table *t,const uint64_t *v) {
    for(uint64_t id=0;id<t->count;++id)
        if(!memcmp(t->e[id],v,t->arity*sizeof(uint64_t))) return id;
    assert(t->count<MAXC);
    memcpy(t->e[t->count],v,t->arity*sizeof(uint64_t));
    if(4*(t->count+1)>t->capacity) t->capacity=t->capacity*2<16?16:t->capacity*2;
    return t->count++;
}

/* The table object holds exactly the model's monomials, a consistent index and
   the model's fixed fields. */
static void check_table(b_lean_obj_arg table,const model_table *t) {
    model_table got; decode(table,&got);
    assert(got.width==t->width && got.arity==t->arity && got.count==t->count && got.bits==t->bits);
    for(uint64_t id=0;id<t->count;++id) assert(!memcmp(got.e[id],t->e[id],t->arity*sizeof(uint64_t)));
    encode(&got);
    assert(same_bytes(lean_ctor_get(table,2),meta_buf,t->count*24));
    assert(got.capacity==t->capacity);
    assert(same_bytes(lean_ctor_get(table,5),(const uint8_t *)slots_buf,got.capacity*8));
}

/* Stubbed exports. Choices, the closed set and the cache are C models. */
static int64_t choice[MAXC];
static int no_choices,closed_set[MAXC];
/* The cache: a `ReducerCache` object whose context is the marker 41. */
static int is_cache(b_lean_obj_arg cache) {
    return !lean_is_scalar(cache) && lean_ctor_num_objs(cache)==CL_LEADS+1 &&
        lean_ctor_get(cache,0)==lean_box(41);
}
static lean_object *cache_young_hit,*cache_old_hit,*young_generation,*old_generation;
static unsigned keeps,binds,references;
/* Hit bytes counted through `lean_hex_groebner_cache_hit`. */
static uint64_t hit_bytes;

uint8_t lean_hex_groebner_closed_contains(lean_obj_arg closed,lean_obj_arg m) {
    lean_dec(closed);
    assert(lean_is_scalar(m) && lean_unbox(m)<MAXC);
    return (uint8_t)closed_set[lean_unbox(m)];
}
uint8_t lean_hex_groebner_choices_empty(lean_obj_arg choices) {lean_dec(choices);return (uint8_t)no_choices;}
lean_object *lean_hex_groebner_choice_find(lean_obj_arg choices,lean_obj_arg m) {
    lean_dec(choices);
    assert(lean_is_scalar(m) && lean_unbox(m)<MAXC);
    return lean_box((size_t)(choice[lean_unbox(m)]+1));
}
/* The model lookup: the planted hit of the generation asked about, for every key. */
static lean_object *model_find(lean_object *g,uint64_t key) {
    (void)key;assert(cl_generation(g) && (g==young_generation || g==old_generation));
    return g==young_generation?cache_young_hit:cache_old_hit;
}
/* An empty generation: no entries and no slots. */
static lean_object *empty_generation(void) {
    lean_object *g=lean_alloc_ctor(0,2,0);
    lean_ctor_set(g,0,lean_alloc_array(0,0));lean_ctor_set(g,1,lean_alloc_sarray(1,0,0));
    return g;
}
lean_object *lean_hex_groebner_cache_bind(lean_obj_arg cache,lean_obj_arg context) {
    assert(is_cache(cache));lean_dec(context);++binds;return cache;
}
lean_object *lean_hex_groebner_cache_hit(lean_obj_arg cache,lean_obj_arg bytes) {
    assert(is_cache(cache) && lean_is_scalar(bytes) && lean_unbox(bytes)>0);
    hit_bytes+=lean_unbox(bytes);return cache;
}
lean_object *lean_hex_groebner_cache_keep(lean_obj_arg cache,uint64_t key,lean_obj_arg base,lean_obj_arg product) {
    (void)key;assert(is_cache(cache));lean_dec(base);lean_dec(product);++keeps;return cache;
}
lean_object *lean_hex_groebner_combine_reference(lean_obj_arg table,lean_obj_arg a,lean_obj_arg b,
        lean_obj_arg mc,lean_obj_arg mb,lean_obj_arg mw) {
    ++references;
    static model_table t; decode(table,&t);lean_dec(table);
    uint64_t v[MAXA];
    for(uint64_t i=0;i<t.arity;++i) {
        assert(t.e[lean_unbox(a)][i]>=t.e[lean_unbox(b)][i]);
        v[i]=t.e[lean_unbox(a)][i]-t.e[lean_unbox(b)][i];
    }
    uint64_t id=intern(&t,v);++t.work;
    lean_dec(mc);lean_dec(mb);lean_dec(mw);
    lean_object *ok=lean_alloc_ctor(1,1,0);lean_ctor_set(ok,0,lean_box(id));
    lean_object *r=lean_alloc_ctor(0,2,0);lean_ctor_set(r,0,ok);lean_ctor_set(r,1,build(&t));
    return r;
}
lean_object *lean_hex_groebner_products_reference(lean_obj_arg table,lean_obj_arg support,
        lean_obj_arg monomial,lean_obj_arg start,lean_obj_arg count,lean_obj_arg mc,lean_obj_arg mb,
        lean_obj_arg mw) {
    ++references;
    static model_table t; decode(table,&t);lean_dec(table);
    size_t terms=lean_sarray_size(support)/4,s=lean_unbox(start),n=lean_unbox(count);
    if(s+n>terms) n=terms-s;
    lean_object *ids=lean_alloc_sarray(1,n*4,n*4);
    for(size_t k=0;k<n;++k) {
        uint64_t g=hit_read32(lean_sarray_cptr(support)+(s+k)*4),v[MAXA];
        for(uint64_t i=0;i<t.arity;++i) v[i]=t.e[g][i]+t.e[lean_unbox(monomial)][i];
        hit_write32(lean_sarray_cptr(ids)+k*4,intern(&t,v));
    }
    ++t.work;
    lean_dec(support);lean_dec(mc);lean_dec(mb);lean_dec(mw);
    lean_object *ok=lean_alloc_ctor(1,1,0);lean_ctor_set(ok,0,ids);
    lean_object *r=lean_alloc_ctor(0,2,0);lean_ctor_set(r,0,ok);lean_ctor_set(r,1,build(&t));
    return r;
}
lean_object *lean_hex_groebner_intern_packed_portable(lean_obj_arg table,lean_obj_arg exps,
        lean_obj_arg arity,lean_obj_arg k,lean_obj_arg max_count,lean_obj_arg max_bytes,
        lean_obj_arg max_work) {
    (void)table;(void)exps;(void)arity;(void)k;(void)max_count;(void)max_bytes;(void)max_work;
    abort();
}

/* One basis element: support identifiers (leading first), coefficient bytes, sugar. */
typedef struct {uint64_t terms,id[8],sugar;} model_basis;

typedef struct {
    model_table t;
    model_basis g[MAXB];
    uint64_t nbasis,queue[4*MAXC],qsize,cursor,bits_bytes;
    uint8_t seen[MAXC];
} model_state;

typedef struct {uint64_t basis,multiplier,terms,sugar,ids[8];int cached;} model_row;

static int divides(const model_table *t,uint64_t a,uint64_t m) {
    for(uint64_t i=0;i<t->arity;++i) if(t->e[a][i]>t->e[m][i]) return 0;
    return 1;
}

static uint64_t table_bytes(const model_table *t) {
    uint64_t res=(t->count && t->arity>0 && t->arity<=4096)?t->arity*4+28:0;
    return t->count*t->arity*t->width+t->count*24+(t->workspace>res?t->workspace:res)+
        t->capacity*8;
}

typedef struct {uint64_t max_work,max_bytes,max_count,work,allocated,vars;int graded,native,seeded;} model_limits;

/* `SymbolicMatrix.admits` for an iteration whose reducer is the choice `r`,
   given the work before it. Returns 0 when declined. */
static int model_admits(const model_state *s,const model_limits *l,uint64_t m,uint64_t work,uint64_t allocated) {
    const model_table *t=&s->t;
    if(!l->native || !l->graded || t->arity!=l->vars) return 0;
    if(no_choices || choice[m]<0) return 0;
    uint64_t r=(uint64_t)choice[m];
    if(work>l->max_work || l->vars+1>l->max_work-work) return 0;
    uint64_t w=work+l->vars+1;
    if(r>=s->nbasis || !divides(t,s->g[r].id[0],m)) return 0;
    uint64_t terms=s->g[r].terms,deg=degree_of(t,m);
    if((t->width==1 && deg>255) || (t->width==2 && deg>65535)) return 0;
    if(t->count+terms+1>=l->max_count) return 0;
    uint64_t batch=PRODUCT_QUANTUM/(3*t->arity+4);if(batch>PRODUCT_TERMS) batch=PRODUCT_TERMS;
    if(batch<=1) return 0;
    uint64_t per=(t->count+terms+2)*(t->arity+1)+4096,bits=(t->count+terms+1+7)/8;
    uint64_t need_work=(terms+2)*per+1+terms*4+terms*4+terms+bits+4*t->capacity+28*(t->count+terms+1);
    if(w>l->max_work || need_work>l->max_work-w) return 0;
    uint64_t tb=table_bytes(t);
    uint64_t need_bytes=terms*4+8+bits+(terms+1)*(t->arity*t->width+28)+t->arity*4+28+64+
        24*t->capacity+96*(t->count+terms+1);
    if(allocated+tb>l->max_bytes || need_bytes>l->max_bytes-allocated-tb) return 0;
    return 1;
}

static lean_object *poly_object(const model_basis *g) {
    uint8_t sup[32],coef[32];
    for(uint64_t k=0;k<g->terms;++k) {hit_write32(sup+k*4,g->id[k]);hit_write32(coef+k*4,(uint32_t)(k*7+1));}
    lean_object *p=lean_alloc_ctor(0,2,0);
    lean_ctor_set(p,0,bytes_of(sup,g->terms*4));lean_ctor_set(p,1,bytes_of(coef,g->terms*4));
    return p;
}

/* A random state: monomials over `arity` variables, a basis whose leading
   monomials divide most queued monomials, choices and a closed set. */
static void random_state(model_state *s) {
    model_table *t=&s->t;
    unsigned widths[3]={1,2,4};
    t->width=widths[next_random()%3];
    t->arity=1+next_random()%MAXA;
    t->count=0;t->capacity=16;
    unsigned bits[3]={0,3,64};
    t->bits=bits[next_random()%3];
    t->work=0;t->workspace=next_random()%2?t->arity*4+28:0;
    s->nbasis=1+next_random()%MAXB;
    for(uint64_t b=0;b<s->nbasis;++b) {
        model_basis *g=&s->g[b];
        g->terms=1+next_random()%5;g->sugar=next_random()%4;
        uint64_t used=0;
        for(uint64_t k=0;k<g->terms;++k) {
            uint64_t v[MAXA];
            for(uint64_t i=0;i<t->arity;++i) v[i]=next_random()%3;
            uint64_t id=intern(t,v),dup=0;
            for(uint64_t j=0;j<used;++j) if(g->id[j]==id) dup=1;
            if(!dup) g->id[used++]=id;
        }
        g->terms=used;
        /* The leading monomial has the largest degree, as under a graded order. */
        for(uint64_t k=1;k<g->terms;++k)
            if(degree_of(t,g->id[k])>degree_of(t,g->id[0])) {uint64_t x=g->id[0];g->id[0]=g->id[k];g->id[k]=x;}
    }
    /* Targets: multiples of leading monomials, and a few unrelated monomials. */
    s->qsize=0;s->cursor=0;
    memset(s->seen,0,sizeof s->seen);
    unsigned targets=1+next_random()%6;
    for(unsigned k=0;k<targets;++k) {
        uint64_t v[MAXA],lead=s->g[next_random()%s->nbasis].id[0];
        int wide=next_random()%40==0;
        for(uint64_t i=0;i<t->arity;++i)
            v[i]=next_random()%4==0?next_random()%3:t->e[lead][i]+next_random()%3;
        if(wide && t->width==1 && t->arity>=2) {v[0]=200;v[1]=60+t->e[lead][1];}
        uint64_t id=intern(t,v);
        if(!s->seen[id]) {s->seen[id]=1;s->queue[s->qsize++]=id;}
    }
    if(next_random()%3==0) t->capacity=4;
    while(4*t->count>t->capacity) t->capacity*=2;
    no_choices=next_random()%12==0;
    for(uint64_t m=0;m<MAXC;++m) {
        choice[m]=-1;closed_set[m]=0;
        if(m<t->count) {
            uint64_t r=next_random()%(s->nbasis+1);
            if(next_random()%8) for(uint64_t b=0;b<s->nbasis;++b) if(divides(t,s->g[b].id[0],m)) r=b;
            if(next_random()%10) choice[m]=(int64_t)r;
            closed_set[m]=next_random()%5==0;
        }
    }
    s->bits_bytes=next_random()%2?(t->count+7)/8:0;
    if(s->bits_bytes==0) for(uint64_t i=0;i<s->qsize;++i) s->seen[s->queue[i]]=0;
}

static unsigned checks,admitted,declined,cached_rows,skipped;

static void run(model_state *s,model_limits *l,uint64_t fuel,int cache_mode) {
    model_table *t=&s->t;
    lean_object *basis=lean_alloc_array(s->nbasis,s->nbasis);
    lean_object *polys[MAXB];
    for(uint64_t b=0;b<s->nbasis;++b) {
        lean_object *e=lean_alloc_ctor(0,2,0);polys[b]=poly_object(&s->g[b]);
        lean_inc(polys[b]);lean_ctor_set(e,0,polys[b]);lean_ctor_set(e,1,lean_box(s->g[b].sugar));
        lean_array_set_core(basis,b,e);
    }
    /* A cached product: an existing support with the base's bytes, or with other bytes. */
    lean_object *cached=NULL;
    cache_young_hit=cache_old_hit=NULL;
    model_basis cached_model={0};
    if(cache_mode) {
        cached_model.terms=1+next_random()%3;
        for(uint64_t k=0;k<cached_model.terms;++k) cached_model.id[k]=next_random()%t->count;
        lean_object *product=poly_object(&cached_model);
        uint64_t b=next_random()%s->nbasis;
        /* The base itself, an equal copy, another support, or equal support with
           other coefficients. */
        unsigned kind=next_random()%5;
        lean_object *base;
        if(kind<2) {base=polys[b];lean_inc(base);}
        else if(kind==2) base=poly_object(&s->g[b]);
        else if(kind==3) base=poly_object(&s->g[(b+1)%s->nbasis]);
        else {
            base=poly_object(&s->g[b]);
            lean_object *c=lean_ctor_get(base,1);
            if(lean_sarray_size(c)) lean_sarray_cptr(c)[0]^=1;
        }
        cached=lean_alloc_ctor(0,2,8);lean_ctor_set(cached,0,base);lean_ctor_set(cached,1,product);
        lean_ctor_set_uint64(cached,2*sizeof(void*),next_random());
        if(cache_mode==1) cache_young_hit=cached;else cache_old_hit=cached;
    }
    lean_object *context=lean_alloc_ctor(0,2,8);
    lean_ctor_set(context,0,lean_box(l->vars));
    lean_ctor_set(context,1,lean_box(l->graded?1+next_random()%2:0));
    lean_ctor_set_uint64(context,2*sizeof(void*),7);
    lean_object *limits=lean_alloc_ctor(0,3,8);
    lean_ctor_set(limits,0,lean_box(l->max_work));lean_ctor_set(limits,1,lean_box(l->max_bytes));
    lean_ctor_set(limits,2,lean_box(l->max_count));
    memset((uint8_t *)lean_ctor_obj_cptr(limits)+3*sizeof(void*),0,8);
    lean_ctor_set_uint8(limits,3*sizeof(void*)+6,(uint8_t)l->native);
    lean_object *index=lean_alloc_ctor(0,3,0);lean_ctor_set(index,0,lean_box(0));lean_ctor_set(index,1,lean_box(0));
    lean_ctor_set(index,2,lean_alloc_sarray(1,0,0));
    uint8_t bitmap[MAXC/8+1]={0};
    for(uint64_t i=0;i<s->qsize;++i) if(s->queue[i]/8<s->bits_bytes) bitmap[s->queue[i]/8]|=(uint8_t)(1u<<(s->queue[i]%8));
    lean_object *queue=lean_alloc_array(s->qsize,s->qsize);
    for(uint64_t i=0;i<s->qsize;++i) lean_array_set_core(queue,i,lean_box(s->queue[i]));
    lean_object *support=lean_alloc_ctor(0,2,0);
    lean_object *bits_o=bytes_of(bitmap,s->bits_bytes);
    lean_ctor_set(support,0,bits_o);lean_ctor_set(support,1,queue);
    lean_object *statistics=lean_alloc_ctor(0,2,0);
    lean_ctor_set(statistics,0,lean_box(l->work));lean_ctor_set(statistics,1,lean_box(l->allocated));
    lean_object *table=build(t);
    int shared=next_random()%3==0;
    if(shared) lean_inc(table);
    lean_object *ws=lean_alloc_ctor(0,3,0);
    lean_ctor_set(ws,0,table);lean_ctor_set(ws,1,statistics);lean_ctor_set(ws,2,support);
    lean_object *reducers=lean_alloc_array(0,4);
    lean_object *r2=lean_alloc_ctor(0,2,0);lean_ctor_set(r2,0,lean_box(0));lean_ctor_set(r2,1,reducers);
    /* Remembered reducers: any size and bytes, and a shared array is left unchanged. */
    static uint8_t leads[8*MAXC+16],leads_in[8*MAXC+16];
    size_t leads_size=next_random()%4==0?0:next_random()%(8*MAXC+16);
    for(size_t i=0;i<leads_size;++i) leads[i]=(uint8_t)next_random();
    size_t leads_in_size=leads_size;memcpy(leads_in,leads,leads_size);
    lean_object *leads_o=bytes_of(leads,leads_size);
    int leads_shared=next_random()%3==0;
    if(leads_shared) lean_inc(leads_o);
    lean_object *cache=lean_alloc_ctor(0,CL_LEADS+1,0);
    lean_ctor_set(cache,0,lean_box(41));
    young_generation=empty_generation();old_generation=empty_generation();
    lean_ctor_set(cache,1,young_generation);lean_ctor_set(cache,2,old_generation);
    for(unsigned i=3;i<CL_LEADS;++i) lean_ctor_set(cache,i,lean_box(0));
    lean_ctor_set(cache,CL_LEADS,leads_o);
    lean_object *st=lean_alloc_ctor(0,2,0);lean_ctor_set(st,0,cache);lean_ctor_set(st,1,r2);
    lean_object *fuel_o=fuel==UINT64_MAX?lean_cstr_to_nat("100000000000000000000000"):lean_box(fuel);
    uint64_t initial_count=t->count;
    static model_table before;before=*t;
    unsigned keeps0=keeps;
    hit_bytes=0;

    lean_object *out=lean_hex_groebner_close_attempt(context,limits,index,basis,lean_box(0),
        (uint8_t)l->seeded,lean_box(0),fuel_o,st,ws);

    /* The model: iterations until the fuel, the end of the queue or a declined
       one. Later admissions depend on the charged work, which this model does not
       track, so with an allowance near its bound only the first admitted
       iteration is modelled. */
    int tight=l->max_work<(UINT64_C(1)<<40) || l->max_bytes<(UINT64_C(1)<<40),cut=0;
    model_row rows[64];uint64_t nrows=0,steps=0;
    while(steps<fuel && s->cursor<s->qsize) {
        uint64_t m=s->queue[s->cursor];
        if(l->native && l->graded && l->seeded && closed_set[m]) {++s->cursor;++steps;++skipped;continue;}
        if(tight && nrows) {cut=1;break;}
        if(!model_admits(s,l,m,l->work,l->allocated)) break;
        uint64_t r=(uint64_t)choice[m],lead=s->g[r].id[0],v[MAXA];
        for(uint64_t i=0;i<t->arity;++i) v[i]=t->e[m][i]-t->e[lead][i];
        uint64_t q=intern(t,v);
        assert(nrows<64);
        /* `remember m (r+1)`: in place, or grown to max(4m+4, 2 size) with zeros. */
        if(4*m+4>leads_size) {
            size_t grown=2*leads_size;if(grown<4*m+4) grown=4*m+4;
            assert(grown<=sizeof leads);
            memset(leads+leads_size,0,grown-leads_size);leads_size=grown;
        }
        hit_write32(leads+4*m,(uint32_t)(r+1));
        model_row *row=&rows[nrows++];
        row->basis=r;row->multiplier=q;row->sugar=s->g[r].sugar+degree_of(t,q);row->cached=0;
        if(degree_of(t,q)==0) {
            row->terms=s->g[r].terms;memcpy(row->ids,s->g[r].id,sizeof row->ids);
        } else {
            lean_object *eb=cached?lean_ctor_get(cached,0):NULL;
            int hit=cached && (eb==polys[r] || (
                same_bytes(lean_ctor_get(eb,0),lean_sarray_cptr(lean_ctor_get(polys[r],0)),lean_sarray_size(lean_ctor_get(polys[r],0))) &&
                same_bytes(lean_ctor_get(eb,1),lean_sarray_cptr(lean_ctor_get(polys[r],1)),lean_sarray_size(lean_ctor_get(polys[r],1)))));
            if(hit) {
                row->terms=cached_model.terms;memcpy(row->ids,cached_model.id,sizeof row->ids);
                row->cached=1;
            } else {
                row->terms=s->g[r].terms;
                for(uint64_t k=0;k<row->terms;++k) {
                    uint64_t p[MAXA];
                    for(uint64_t i=0;i<t->arity;++i) p[i]=t->e[s->g[r].id[k]][i]+t->e[q][i];
                    row->ids[k]=intern(t,p);
                }
            }
        }
        for(uint64_t k=0;k<row->terms;++k)
            if(!s->seen[row->ids[k]]) {s->seen[row->ids[k]]=1;s->queue[s->qsize++]=row->ids[k];}
        ++s->cursor;++steps;
    }
    uint64_t got_steps=lean_unbox(lean_ctor_get(out,0));
    lean_object *c_out=lean_ctor_get(out,1),*w_out=lean_ctor_get(out,2);
    lean_object *got_rows=lean_ctor_get(lean_ctor_get(c_out,1),1);
    /* Exactly the model, or (when the model stopped at a later admission it does
       not decide) at least its prefix. */
    if(cut) assert(got_steps>=steps && lean_array_size(got_rows)>=nrows);
    else {
        assert(got_steps==steps && lean_array_size(got_rows)==nrows);
        assert(lean_ctor_get(lean_ctor_get(c_out,1),0)==lean_box(s->cursor));
    }
    lean_object *c_cache=lean_ctor_get(c_out,0);
    assert(is_cache(c_cache));
    assert(lean_ctor_get(c_cache,1)==young_generation && lean_ctor_get(c_cache,2)==old_generation);
    for(unsigned i=3;i<CL_LEADS;++i) assert(lean_ctor_get(c_cache,i)==lean_box(0));
    /* Every cached row is one hit, counted with its base's payload. */
    {
        uint64_t expected=0;
        for(uint64_t k=0;k<nrows;++k) if(rows[k].cached) {
            lean_object *b=polys[rows[k].basis];
            expected+=lean_sarray_size(lean_ctor_get(b,0))+lean_sarray_size(lean_ctor_get(b,1));
        }
        if(!cut) assert(hit_bytes==expected);
        else assert(hit_bytes>=expected);
    }
    if(!cut) assert(same_bytes(lean_ctor_get(c_cache,CL_LEADS),leads,leads_size));
    if(leads_shared) {assert(same_bytes(leads_o,leads_in,leads_in_size));lean_dec(leads_o);}
    for(uint64_t k=0;k<nrows;++k) {
        lean_object *row=lean_array_get_core(got_rows,k),*p=lean_ctor_get(row,2);
        assert(lean_ctor_get(row,0)==lean_box(rows[k].basis));
        assert(lean_ctor_get(row,1)==lean_box(rows[k].multiplier));
        assert(lean_ctor_get(row,3)==lean_box(rows[k].sugar));
        assert(lean_sarray_size(lean_ctor_get(p,0))==rows[k].terms*4);
        for(uint64_t j=0;j<rows[k].terms;++j) assert(hit_read32(lean_sarray_cptr(lean_ctor_get(p,0))+j*4)==rows[k].ids[j]);
        if(rows[k].cached) {assert(p==lean_ctor_get(cached,1));++cached_rows;}
        else assert(same_bytes(lean_ctor_get(p,1),lean_sarray_cptr(lean_ctor_get(polys[rows[k].basis],1)),
            lean_sarray_size(lean_ctor_get(polys[rows[k].basis],1))));
    }
    lean_object *got_table=lean_ctor_get(w_out,0),*got_stats=lean_ctor_get(w_out,1),*got_support=lean_ctor_get(w_out,2);
    uint64_t got_work=lean_unbox(lean_ctor_get(got_stats,0)),got_alloc=lean_unbox(lean_ctor_get(got_stats,1));
    if(got_steps==steps) {
        check_table(got_table,t);
        lean_object *gq=lean_ctor_get(got_support,1);
        assert(lean_array_size(gq)==s->qsize);
        for(uint64_t i=0;i<s->qsize;++i) assert(lean_array_get_core(gq,i)==lean_box(s->queue[i]));
        lean_object *gb=lean_ctor_get(got_support,0);
        for(uint64_t id=0;id<t->count;++id) {
            if(id/8<lean_sarray_size(gb)) assert(((lean_sarray_cptr(gb)[id/8]>>(id%8))&1)==s->seen[id]);
            else assert(!s->seen[id]);
        }
    }
    if(got_steps==0) {
        assert(got_work==l->work && got_alloc==l->allocated && t->count==initial_count && keeps==keeps0);
        assert(lean_ctor_get(lean_ctor_get(c_out,1),0)==lean_box(0));
        ++declined;
    } else {
        assert(got_work>=l->work && got_work<=l->max_work && got_alloc<=l->max_bytes);
        admitted+=steps;
    }
    /* A shared input table is left unchanged. */
    if(shared) check_table(table,&before);
    lean_dec(out);
    lean_dec(context);lean_dec(limits);lean_dec(index);lean_dec(basis);
    for(uint64_t b=0;b<s->nbasis;++b) lean_dec(polys[b]);
    if(cached) lean_dec(cached);
    if(shared) lean_dec(table);
    lean_dec(fuel_o);
    ++checks;
}

/* The native generation index against its contract: in an index of a power of
   two slots holding at most half as many distinct keys, placed with
   `lean_hex_groebner_cache_place`, every placed key probes to its value, the
   latest when placed again, and an absent key to zero, also when it sits just
   past an empty slot on its walk; a full index still answers, and a buffer of
   no slot finds nothing and is not written; a shared buffer is copied, not
   written;
   `cl_find` returns an entry only when its position is in range and the entry
   holds the key. */
static unsigned probe_checks;
static void check_index(void) {
    for(unsigned round=0;round<20000;++round) {
        unsigned shift=next_random()%8;
        size_t count=next_random()%16==0?0:(size_t)1<<shift;
        size_t extra=next_random()%4==0?next_random()%8:0;
        size_t full=count && next_random()%8==0;
        size_t n=full?count:(count?next_random()%(count/2+1):0);
        lean_object *slots=lean_alloc_sarray(1,8*count+extra,8*count+extra);
        memset(lean_sarray_cptr(slots),0,8*count+extra);
        uint64_t keys[128];
        for(size_t i=0;i<n;++i) {
            /* Distinct keys, often sharing a leading half or a multiplier. */
            for(;;) {
                uint64_t lead=next_random()%3==0?next_random():next_random()%4,q=next_random()%3==0?next_random():next_random()%8;
                keys[i]=lead<<32|(q&0xffffffffu);
                int fresh=1;for(size_t j=0;j<i;++j) fresh&=keys[j]!=keys[i];
                if(fresh) break;
            }
            int shared=next_random()%16==0;
            lean_object *before=slots;
            if(shared) lean_inc(slots);
            lean_object *after=lean_hex_groebner_cache_place(slots,keys[i],i+1);
            if(shared) {
                assert(after!=before && cl_probe(before,keys[i])==0);
                lean_dec(before);
            }
            slots=after;
        }
        for(size_t i=0;i<n;++i) {assert(cl_probe(slots,keys[i])==i+1);++probe_checks;}
        if(n) {
            /* Placing a key again replaces its value and leaves the others. */
            size_t r=next_random()%n;
            slots=lean_hex_groebner_cache_place(slots,keys[r],1000+r);
            for(size_t i=0;i<n;++i) {assert(cl_probe(slots,keys[i])==(i==r?1000+r:i+1));++probe_checks;}
            slots=lean_hex_groebner_cache_place(slots,keys[r],r+1);
        }
        for(unsigned k=0;k<4;++k) {
            uint64_t key=next_random();int fresh=1;
            for(size_t j=0;j<n;++j) fresh&=keys[j]!=key;
            if(fresh) {assert(cl_probe(slots,key)==0);++probe_checks;}
        }
        if(!count) {
            uint64_t key=next_random();
            lean_object *same=lean_hex_groebner_cache_place(slots,key,1);
            assert(same==slots && cl_probe(slots,key)==0);
        } else if(n<count) {
            /* A probe stops at the first empty slot: an absent key stored just
               past an empty slot on its walk is not found. */
            uint64_t key;int fresh;
            do {key=next_random();fresh=1;for(size_t j=0;j<n;++j) fresh&=keys[j]!=key;} while(!fresh);
            uint64_t mask=count-1,h=key*11400714819323198485ull,i=(h^(h>>32))&mask;
            uint8_t *base=lean_sarray_cptr(slots);
            while(hit_read32(base+8*i+4)) i=(i+1)&mask;
            uint64_t past=(i+1)&mask;
            if(!hit_read32(base+8*past+4) && count>1) {
                hit_write32(base+8*past,h>>32);hit_write32(base+8*past+4,1);
                assert(cl_probe(slots,key)==0);++probe_checks;
                hit_write32(base+8*past,0);hit_write32(base+8*past+4,0);
            }
        }
        /* cl_find over entries holding the placed keys, some replaced by another key or missing. */
        size_t m=n&&next_random()%4==0?next_random()%n:n;
        lean_object *entries=lean_alloc_array(0,m);
        int wrong[128]={0};
        for(size_t i=0;i<m;++i) {
            lean_object *e=lean_alloc_ctor(0,2,8);
            lean_ctor_set(e,0,poly_object(&(model_basis){0}));lean_ctor_set(e,1,poly_object(&(model_basis){0}));
            wrong[i]=next_random()%8==0;
            lean_ctor_set_uint64(e,2*sizeof(void*),wrong[i]?keys[i]^1:keys[i]);
            entries=lean_array_push(entries,e);
        }
        lean_object *g=lean_alloc_ctor(0,2,0);lean_ctor_set(g,0,entries);lean_ctor_set(g,1,slots);
        assert(cl_generation(g));
        for(size_t i=0;i<n;++i) {
            lean_object *e=cl_find(g,keys[i]);
            if(i>=m || wrong[i]) assert(!e);
            else assert(e==lean_array_get_core(entries,i));
            ++probe_checks;
        }
        lean_dec(g);
    }
}

int main(void) {
    lean_initialize_runtime_module();
    check_index();
    static model_state s;
    for(unsigned round=0;round<100000;++round) {
        random_state(&s);
        model_limits l={0};
        l.vars=next_random()%30==0?s.t.arity+1:s.t.arity;
        l.graded=next_random()%20!=0;l.native=next_random()%20!=0;l.seeded=next_random()%2;
        l.work=next_random()%4;l.allocated=next_random()%8;
        l.max_count=next_random()%10==0?s.t.count+1+next_random()%8:1000000;
        l.max_work=UINT64_C(1)<<50;l.max_bytes=UINT64_C(1)<<50;
        unsigned tight=next_random()%4;
        if(tight && l.native && l.graded && l.vars==s.t.arity && s.qsize) {
            /* An allowance at its admission bound for the first iteration, or one below it. */
            uint64_t m=s.queue[0];
            if(!(l.seeded && closed_set[m]) && !no_choices && choice[m]>=0 && (uint64_t)choice[m]<s.nbasis) {
                model_limits probe=l;
                uint64_t lo=0,hi=UINT64_C(1)<<40;
                int which=tight==1?0:1;
                while(lo<hi) {
                    uint64_t mid=lo+(hi-lo)/2;
                    if(which==0) probe.max_work=mid;else probe.max_bytes=mid;
                    if(model_admits(&s,&probe,m,l.work,l.allocated)) hi=mid;else lo=mid+1;
                }
                if(lo<(UINT64_C(1)<<40)) {
                    uint64_t at=next_random()%2?lo:lo-1;
                    if(which==0) l.max_work=at;else l.max_bytes=at;
                }
            }
        }
        uint64_t fuels[4]={0,1,3,UINT64_MAX};
        uint64_t fuel=fuels[next_random()%4];
        run(&s,&l,fuel,(int)(next_random()%6==0?1+next_random()%2:0));
    }
    printf("close_attempt_selftest: %u index checks, %u checks, %u iterations, %u declined, %u cached rows, %u closed skips, %u reference calls\n",
        probe_checks,checks,admitted,declined,cached_rows,skipped,references);
    return 0;
}
