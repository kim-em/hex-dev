/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Self-test of the native reducer-row attempt (`lean_hex_groebner_reducer_rows`
   in `reducer_rows.c`) against an independent model of `Signature.reducerStep`:
   positions without a reducer, quotients and signature products that hit or
   append, signatures not below the largest one (dropped and counted), constant
   quotients, products, cached products that match or do not, support queueing
   and bitmap growth, fuel, starting positions, and declined iterations
   (unsupported orders, disabled native monomials, mismatched arities,
   out-of-range reducers, non-dividing leading monomials, exponent widening and
   the work, byte and monomial allowances on both sides of their admission
   bounds). The monomial-table model, the stubbed Lean references and the cache
   model are those of `close_attempt_selftest.c`, which also includes the
   shared `close_attempt.c`. Every completed iteration must match the model
   exactly, and a declined iteration must leave its state unchanged. */
#define main close_attempt_selftest_main
#include "close_attempt_selftest.c"
#undef main
#define RR_SELFTEST
#include "reducer_rows.c"

/* `combineReference .product`: the sum, appended through the model. */
lean_object *lean_hex_groebner_product_reference(lean_obj_arg table,lean_obj_arg a,lean_obj_arg b,
        lean_obj_arg mc,lean_obj_arg mb,lean_obj_arg mw) {
    ++references;
    static model_table t; decode(table,&t);lean_dec(table);
    uint64_t v[MAXA];
    for(uint64_t i=0;i<t.arity;++i) v[i]=t.e[lean_unbox(a)][i]+t.e[lean_unbox(b)][i];
    uint64_t id=intern(&t,v);++t.work;
    lean_dec(mc);lean_dec(mb);lean_dec(mw);
    lean_object *ok=lean_alloc_ctor(1,1,0);lean_ctor_set(ok,0,lean_box(id));
    lean_object *r=lean_alloc_ctor(0,2,0);lean_ctor_set(r,0,ok);lean_ctor_set(r,1,build(&t));
    return r;
}

#define MAXW 12

/* The wave, its reducer positions (`found`, zero for none), the reducer
   elements, the labels and the largest signature. */
typedef struct {
    uint64_t nwave,wave[MAXW],found[MAXW],nel,elements[MAXB+1],index[MAXB],schreyer[MAXB];
    uint64_t lidx,lsc,start;
    int short_found,short_labels;
} model_wave;

/* `MonomialTable.compare` for a graded order, from the model's exponents. */
static int model_compare(const model_table *t,int grevlex,uint64_t a,uint64_t b) {
    uint64_t da=degree_of(t,a),db=degree_of(t,b);
    if(da!=db) return da<db?-1:1;
    for(uint64_t k=0;k<t->arity;++k) {
        uint64_t i=grevlex?t->arity-1-k:k,x=t->e[a][i],y=t->e[b][i];
        if(x!=y) return grevlex?(y<x?-1:1):(x<y?-1:1);
    }
    return 0;
}

/* `Signature.admits` at position `j` (the reducer-free and declined cases are
   distinguished by the caller), given the work before it. */
static int rr_admits(const model_state *s,const model_wave *w,const model_limits *l,uint64_t j,
        uint64_t work,uint64_t allocated) {
    const model_table *t=&s->t;
    if(!l->native || !l->graded) return 0;
    if(j>=w->nwave || (w->short_found && j==w->nwave-1)) return 0;
    uint64_t k=w->found[j];
    if(!k) return 1;
    if(k-1>=w->nel) return 0;
    uint64_t d=w->elements[k-1];
    if(d>=s->nbasis || (w->short_labels && d==s->nbasis-1)) return 0;
    const model_basis *g=&s->g[d];
    uint64_t m=w->wave[j],lead=g->id[0],sc=w->schreyer[d],count=t->count;
    if(t->arity!=l->vars || m>=count || lead>=count || sc>=count || w->lsc>=count) return 0;
    if(!divides(t,lead,m)) return 0;
    uint64_t cap=t->width==1?255:t->width==2?65535:UINT32_MAX;
    if(degree_of(t,m)+degree_of(t,sc)>cap) return 0;
    if(count+g->terms+3>=l->max_count) return 0;
    uint64_t batch=PRODUCT_QUANTUM/(3*t->arity+4);if(batch>PRODUCT_TERMS) batch=PRODUCT_TERMS;
    if(batch<=1) return 0;
    uint64_t terms=g->terms,per=(count+terms+4)*(t->arity+1)+4096,bits=(count+terms+3+7)/8;
    uint64_t need_work=(terms+4)*per+2*(l->vars+1)+2+terms*4+terms*4+terms+bits+4*t->capacity+
        28*(count+terms+3);
    if(work>l->max_work || need_work>l->max_work-work) return 0;
    uint64_t tb=table_bytes(t);
    uint64_t need_bytes=terms*4+8+bits+(terms+3)*(t->arity*t->width+28)+t->arity*4+28+64+
        24*t->capacity+96*(count+terms+3);
    if(allocated+tb>l->max_bytes || need_bytes>l->max_bytes-allocated-tb) return 0;
    return 1;
}

/* A random wave over the state's monomials: mostly multiples of the leading
   monomial of their reducer, signatures on both sides of the largest. */
static void random_wave(model_state *s,model_wave *w) {
    model_table *t=&s->t;
    w->nel=s->nbasis+(next_random()%8==0);
    for(uint64_t k=0;k<w->nel;++k) w->elements[k]=next_random()%16==0?s->nbasis:next_random()%s->nbasis;
    for(uint64_t d=0;d<s->nbasis;++d) {
        w->index[d]=next_random()%3;
        /* Signature multipliers of low degree, so the signature degree stays small. */
        uint64_t best=next_random()%t->count;
        for(unsigned tries=0;tries<4;++tries) {
            uint64_t c=next_random()%t->count;
            if(degree_of(t,c)<degree_of(t,best)) best=c;
        }
        w->schreyer[d]=best;
    }
    w->nwave=next_random()%MAXW;
    for(uint64_t j=0;j<w->nwave;++j) {
        w->found[j]=next_random()%5==0?0:1+next_random()%(w->nel+(next_random()%10==0));
        uint64_t m=next_random()%t->count;
        if(w->found[j] && w->found[j]-1<w->nel && w->elements[w->found[j]-1]<s->nbasis && next_random()%6) {
            /* A monomial divisible by the reducer's leading monomial, when one is in the table. */
            uint64_t lead=s->g[w->elements[w->found[j]-1]].id[0];
            for(uint64_t c=0;c<t->count;++c) {
                uint64_t x=(c+m)%t->count;
                if(divides(t,lead,x)) {m=x;break;}
            }
        }
        w->wave[j]=m;
    }
    /* A monomial of degree 250 with a signature multiplier of degree 60: each
       fits one-byte exponents, their product's degree does not. */
    if(w->nwave && t->width==1 && t->arity>=2 && next_random()%8==0) {
        uint64_t d=next_random()%s->nbasis,lead=s->g[d].id[0],v[MAXA],u[MAXA]={0};
        for(uint64_t i=0;i<t->arity;++i) v[i]=t->e[lead][i];
        v[0]+=250-degree_of(t,lead);u[1]=60;
        uint64_t j=next_random()%w->nwave;
        w->wave[j]=intern(t,v);w->schreyer[d]=intern(t,u);
        w->elements[0]=d;w->found[j]=1;
    }
    w->lidx=next_random()%3;
    w->lsc=next_random()%t->count;
    for(uint64_t c=0;c<t->count && next_random()%2;++c)
        if(degree_of(t,c)>degree_of(t,w->lsc)) w->lsc=c;
    w->start=w->nwave&&next_random()%3==0?next_random()%(w->nwave+1):0;
    w->short_found=w->nwave && next_random()%25==0;
    w->short_labels=next_random()%25==0;
}

static unsigned rr_checks,rr_admitted,rr_declined,rr_dropped,rr_cached,rr_empty;

static lean_object *u32_bytes(const uint64_t *v,size_t n) {
    lean_object *out=lean_alloc_sarray(1,4*n,4*n);
    for(size_t i=0;i<n;++i) hit_write32(lean_sarray_cptr(out)+4*i,(uint32_t)v[i]);
    return out;
}

static void rr_run(model_state *s,model_wave *w,model_limits *l,uint64_t fuel,int cache_mode,int grevlex) {
    model_table *t=&s->t;
    lean_object *basis=lean_alloc_array(s->nbasis,s->nbasis);
    lean_object *polys[MAXB];
    for(uint64_t b=0;b<s->nbasis;++b) {
        lean_object *e=lean_alloc_ctor(0,2,0);polys[b]=poly_object(&s->g[b]);
        lean_inc(polys[b]);lean_ctor_set(e,0,polys[b]);lean_ctor_set(e,1,lean_box(s->g[b].sugar));
        lean_array_set_core(basis,b,e);
    }
    lean_object *cached=NULL;
    cache_young_hit=cache_old_hit=NULL;
    model_basis cached_model={0};
    if(cache_mode) {
        cached_model.terms=1+next_random()%3;
        for(uint64_t k=0;k<cached_model.terms;++k) cached_model.id[k]=next_random()%t->count;
        lean_object *product=poly_object(&cached_model);
        uint64_t b=next_random()%s->nbasis;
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
    lean_ctor_set(context,1,lean_box(l->graded?1+(uint64_t)grevlex:0));
    lean_ctor_set_uint64(context,2*sizeof(void*),7);
    lean_object *limits=lean_alloc_ctor(0,3,8);
    lean_ctor_set(limits,0,lean_box(l->max_work));lean_ctor_set(limits,1,lean_box(l->max_bytes));
    lean_ctor_set(limits,2,lean_box(l->max_count));
    memset((uint8_t *)lean_ctor_obj_cptr(limits)+3*sizeof(void*),0,8);
    lean_ctor_set_uint8(limits,3*sizeof(void*)+6,(uint8_t)l->native);
    lean_object *index=u32_bytes(w->index,s->nbasis-(uint64_t)w->short_labels);
    lean_object *schreyer=u32_bytes(w->schreyer,s->nbasis);
    lean_object *elements=lean_alloc_array(w->nel,w->nel);
    for(uint64_t k=0;k<w->nel;++k) lean_array_set_core(elements,k,lean_box(w->elements[k]));
    lean_object *largest=lean_alloc_ctor(0,2,0);
    lean_ctor_set(largest,0,lean_box(w->lidx));lean_ctor_set(largest,1,lean_box(w->lsc));
    lean_object *wave=lean_alloc_array(w->nwave,w->nwave);
    for(uint64_t j=0;j<w->nwave;++j) lean_array_set_core(wave,j,lean_box(w->wave[j]));
    lean_object *found=u32_bytes(w->found,w->nwave-(uint64_t)w->short_found);
    uint8_t bitmap[MAXC/8+1]={0};
    for(uint64_t i=0;i<s->qsize;++i) if(s->queue[i]/8<s->bits_bytes) bitmap[s->queue[i]/8]|=(uint8_t)(1u<<(s->queue[i]%8));
    lean_object *queue=lean_alloc_array(s->qsize,s->qsize);
    for(uint64_t i=0;i<s->qsize;++i) lean_array_set_core(queue,i,lean_box(s->queue[i]));
    lean_object *support=lean_alloc_ctor(0,2,0);
    lean_ctor_set(support,0,bytes_of(bitmap,s->bits_bytes));lean_ctor_set(support,1,queue);
    uint64_t dropped0=next_random()%3;
    lean_object *sg=lean_alloc_ctor(0,18,0);
    for(unsigned i=0;i<18;++i) lean_ctor_set(sg,i,lean_box(i==12?dropped0:i));
    lean_object *statistics=lean_alloc_ctor(0,17,0);
    lean_ctor_set(statistics,0,lean_box(l->work));lean_ctor_set(statistics,1,lean_box(l->allocated));
    for(unsigned i=2;i<16;++i) lean_ctor_set(statistics,i,lean_box(100+i));
    lean_ctor_set(statistics,16,sg);
    lean_object *table=build(t);
    int shared=next_random()%3==0;
    if(shared) lean_inc(table);
    lean_object *ws=lean_alloc_ctor(0,3,0);
    lean_ctor_set(ws,0,table);lean_ctor_set(ws,1,statistics);lean_ctor_set(ws,2,support);
    lean_object *cache=lean_alloc_ctor(0,CL_LEADS+1,0);
    lean_ctor_set(cache,0,lean_box(41));
    young_generation=empty_generation();old_generation=empty_generation();
    lean_inc(young_generation);lean_inc(old_generation);
    lean_ctor_set(cache,1,young_generation);lean_ctor_set(cache,2,old_generation);
    for(unsigned i=3;i<CL_LEADS;++i) lean_ctor_set(cache,i,lean_box(0));
    lean_ctor_set(cache,CL_LEADS,lean_alloc_sarray(1,0,0));
    /* Rows already present: placeholders the attempt only appends to. */
    uint64_t rows0=next_random()%3;
    lean_object *rows=lean_alloc_array(0,rows0+1);
    for(uint64_t k=0;k<rows0;++k) rows=lean_array_push(rows,lean_box(900+k));
    int rows_shared=rows0 && next_random()%3==0;
    if(rows_shared) lean_inc(rows);
    lean_object *st=lean_alloc_ctor(0,2,0);lean_ctor_set(st,0,cache);lean_ctor_set(st,1,rows);
    lean_object *fuel_o=fuel==UINT64_MAX?lean_cstr_to_nat("100000000000000000000000"):lean_box(fuel);
    uint64_t initial_count=t->count;
    static model_table before;before=*t;
    unsigned keeps0=keeps,binds0=binds;
    hit_bytes=0;

    lean_object *out=lean_hex_groebner_reducer_rows(context,limits,basis,index,schreyer,elements,
        largest,wave,found,lean_box(0),fuel_o,lean_box(w->start),st,ws);

    /* The model: iterations until the fuel or a declined one. Later admissions
       depend on the charged work, which this model does not track, so with an
       allowance near its bound only the first admitted iteration is modelled. */
    int tight=l->max_work<(UINT64_C(1)<<40) || l->max_bytes<(UINT64_C(1)<<40),cut=0;
    model_row mrows[MAXW];
    uint64_t sigs[MAXW][2],nrows=0,steps=0,drops=0,j=w->start,performed=0;
    while(steps<fuel) {
        if(tight && performed) {cut=1;break;}
        if(!rr_admits(s,w,l,j,l->work,l->allocated)) break;
        ++steps;
        uint64_t k=w->found[j];
        if(!k) {++j;++rr_empty;continue;}
        ++performed;
        uint64_t m=w->wave[j],d=w->elements[k-1],lead=s->g[d].id[0],v[MAXA];
        for(uint64_t i=0;i<t->arity;++i) v[i]=t->e[m][i]-t->e[lead][i];
        uint64_t q=intern(t,v);
        for(uint64_t i=0;i<t->arity;++i) v[i]=t->e[q][i]+t->e[w->schreyer[d]][i];
        uint64_t sc=intern(t,v);
        int c=model_compare(t,grevlex,sc,w->lsc);
        if(!c) c=w->index[d]<w->lidx?-1:w->index[d]>w->lidx?1:0;
        ++j;
        if(c>=0) {++drops;continue;}
        model_row *row=&mrows[nrows];
        sigs[nrows][0]=w->index[d];sigs[nrows][1]=sc;++nrows;
        row->basis=d;row->multiplier=q;row->cached=0;
        if(degree_of(t,q)==0) {
            row->terms=s->g[d].terms;memcpy(row->ids,s->g[d].id,sizeof row->ids);
        } else {
            lean_object *eb=cached?lean_ctor_get(cached,0):NULL;
            int hit=cached && (eb==polys[d] || (
                same_bytes(lean_ctor_get(eb,0),lean_sarray_cptr(lean_ctor_get(polys[d],0)),lean_sarray_size(lean_ctor_get(polys[d],0))) &&
                same_bytes(lean_ctor_get(eb,1),lean_sarray_cptr(lean_ctor_get(polys[d],1)),lean_sarray_size(lean_ctor_get(polys[d],1)))));
            if(hit) {
                row->terms=cached_model.terms;memcpy(row->ids,cached_model.id,sizeof row->ids);
                row->cached=1;
            } else {
                row->terms=s->g[d].terms;
                for(uint64_t i=0;i<row->terms;++i) {
                    uint64_t p[MAXA];
                    for(uint64_t a=0;a<t->arity;++a) p[a]=t->e[s->g[d].id[i]][a]+t->e[q][a];
                    row->ids[i]=intern(t,p);
                }
            }
        }
        for(uint64_t i=0;i<row->terms;++i)
            if(!s->seen[row->ids[i]]) {s->seen[row->ids[i]]=1;s->queue[s->qsize++]=row->ids[i];}
    }
    uint64_t got_next=lean_unbox(lean_ctor_get(out,0));
    lean_object *pair=lean_ctor_get(out,1),*w_out=lean_ctor_get(out,2);
    lean_object *c_cache=lean_ctor_get(pair,0),*got_rows=lean_ctor_get(pair,1);
    if(cut) assert(got_next>=j && lean_array_size(got_rows)>=rows0+nrows);
    else assert(got_next==j && lean_array_size(got_rows)==rows0+nrows);
    for(uint64_t k=0;k<rows0;++k) assert(lean_array_get_core(got_rows,k)==lean_box(900+k));
    if(rows_shared) {assert(lean_array_size(rows)==rows0);lean_dec(rows);}
    assert(is_cache(c_cache));
    assert(lean_ctor_get(c_cache,1)==young_generation && lean_ctor_get(c_cache,2)==old_generation);
    for(unsigned i=3;i<CL_LEADS;++i) assert(lean_ctor_get(c_cache,i)==lean_box(0));
    assert(lean_sarray_size(lean_ctor_get(c_cache,CL_LEADS))==0);
    {
        uint64_t expected=0;
        for(uint64_t k=0;k<nrows;++k) if(mrows[k].cached) {
            lean_object *b=polys[mrows[k].basis];
            expected+=lean_sarray_size(lean_ctor_get(b,0))+lean_sarray_size(lean_ctor_get(b,1));
        }
        if(!cut) assert(hit_bytes==expected);
        else assert(hit_bytes>=expected);
    }
    /* The cache is bound once, at the first kept row. */
    if(!cut) assert(binds-binds0==(nrows?1u:0u));
    for(uint64_t k=0;k<nrows;++k) {
        lean_object *row=lean_array_get_core(got_rows,rows0+k);
        assert(!lean_is_scalar(row) && lean_ctor_num_objs(row)==4);
        lean_object *sig=lean_ctor_get(row,0),*p=lean_ctor_get(row,1);
        assert(lean_ctor_get(sig,0)==lean_box(sigs[k][0]) && lean_ctor_get(sig,1)==lean_box(sigs[k][1]));
        assert(lean_ctor_get(row,2)==lean_box(mrows[k].basis));
        assert(lean_ctor_get(row,3)==lean_box(mrows[k].multiplier));
        assert(lean_ctor_get_uint8(row,4*sizeof(void*))==0 && lean_ctor_get_uint8(row,4*sizeof(void*)+1)==0);
        assert(lean_sarray_size(lean_ctor_get(p,0))==mrows[k].terms*4);
        for(uint64_t i=0;i<mrows[k].terms;++i) assert(hit_read32(lean_sarray_cptr(lean_ctor_get(p,0))+i*4)==mrows[k].ids[i]);
        if(mrows[k].cached) {assert(p==lean_ctor_get(cached,1));++rr_cached;}
        else {
            if(degree_of(t,mrows[k].multiplier)==0) assert(p==polys[mrows[k].basis]);
            assert(same_bytes(lean_ctor_get(p,1),lean_sarray_cptr(lean_ctor_get(polys[mrows[k].basis],1)),
                lean_sarray_size(lean_ctor_get(polys[mrows[k].basis],1))));
        }
    }
    lean_object *got_table=lean_ctor_get(w_out,0),*got_stats=lean_ctor_get(w_out,1),*got_support=lean_ctor_get(w_out,2);
    uint64_t got_work=lean_unbox(lean_ctor_get(got_stats,0)),got_alloc=lean_unbox(lean_ctor_get(got_stats,1));
    for(unsigned i=2;i<16;++i) assert(lean_ctor_get(got_stats,i)==lean_box(100+i));
    lean_object *got_sg=lean_ctor_get(got_stats,16);
    for(unsigned i=0;i<18;++i) if(i!=12) assert(lean_ctor_get(got_sg,i)==lean_box(i));
    uint64_t got_dropped=lean_unbox(lean_ctor_get(got_sg,12));
    if(!cut) {
        assert(got_dropped==dropped0+drops);
        check_table(got_table,t);
        lean_object *gq=lean_ctor_get(got_support,1);
        assert(lean_array_size(gq)==s->qsize);
        for(uint64_t i=0;i<s->qsize;++i) assert(lean_array_get_core(gq,i)==lean_box(s->queue[i]));
        lean_object *gb=lean_ctor_get(got_support,0);
        for(uint64_t id=0;id<t->count;++id) {
            if(id/8<lean_sarray_size(gb)) assert(((lean_sarray_cptr(gb)[id/8]>>(id%8))&1)==s->seen[id]);
            else assert(!s->seen[id]);
        }
    } else assert(got_dropped>=dropped0+drops);
    rr_dropped+=drops;
    if(!performed && !cut) {
        assert(got_work==l->work && got_alloc==l->allocated && t->count==initial_count && keeps==keeps0);
        if(!steps) ++rr_declined;
    } else {
        assert(got_work>l->work && got_work<=l->max_work && got_alloc<=l->max_bytes);
        rr_admitted+=performed;
    }
    if(shared) check_table(table,&before);
    lean_dec(out);
    /* No reference is leaked: once the result is released, the inputs and the
       cache's generations are held only here. */
    assert(lean_is_exclusive(young_generation) && lean_is_exclusive(old_generation));
    lean_dec(young_generation);lean_dec(old_generation);
    assert(lean_is_exclusive(context) && lean_is_exclusive(limits) && lean_is_exclusive(index) &&
        lean_is_exclusive(schreyer) && lean_is_exclusive(elements) && lean_is_exclusive(largest) &&
        lean_is_exclusive(wave) && lean_is_exclusive(found));
    lean_dec(context);lean_dec(limits);lean_dec(basis);lean_dec(index);lean_dec(schreyer);
    lean_dec(elements);lean_dec(largest);lean_dec(wave);lean_dec(found);
    if(cached) {
        assert(lean_is_exclusive(cached) && lean_is_exclusive(lean_ctor_get(cached,1)));
        lean_dec(cached);
    }
    for(uint64_t b=0;b<s->nbasis;++b) {assert(lean_is_exclusive(polys[b]));lean_dec(polys[b]);}
    if(shared) lean_dec(table);
    lean_dec(fuel_o);
    ++rr_checks;
}

int main(void) {
    lean_initialize_runtime_module();
    static model_state s;
    static model_wave w;
    for(unsigned round=0;round<100000;++round) {
        random_state(&s);
        random_wave(&s,&w);
        model_limits l={0};
        l.vars=next_random()%30==0?s.t.arity+1:s.t.arity;
        l.graded=next_random()%20!=0;l.native=next_random()%20!=0;
        l.work=next_random()%4;l.allocated=next_random()%8;
        l.max_count=next_random()%10==0?s.t.count+3+next_random()%8:1000000;
        l.max_work=UINT64_C(1)<<50;l.max_bytes=UINT64_C(1)<<50;
        unsigned tight=next_random()%4;
        /* An allowance at its admission bound for the first position with a
           reducer, or one below it. */
        uint64_t j=w.start;
        while(j<w.nwave && !w.found[j]) ++j;
        if(tight && j<w.nwave && rr_admits(&s,&w,&l,j,l.work,l.allocated)) {
            model_limits probe=l;
            uint64_t lo=0,hi=UINT64_C(1)<<40;
            int which=tight==1?0:1;
            while(lo<hi) {
                uint64_t mid=lo+(hi-lo)/2;
                if(which==0) probe.max_work=mid;else probe.max_bytes=mid;
                if(rr_admits(&s,&w,&probe,j,l.work,l.allocated)) hi=mid;else lo=mid+1;
            }
            uint64_t at=next_random()%2?lo:lo-1;
            if(which==0) l.max_work=at;else l.max_bytes=at;
        }
        uint64_t fuels[5]={0,1,2,5,UINT64_MAX};
        uint64_t fuel=fuels[next_random()%5];
        rr_run(&s,&w,&l,fuel,(int)(next_random()%6==0?1+next_random()%2:0),(int)(next_random()%2));
    }
    printf("reducer_rows_selftest: %u checks, %u iterations, %u empty positions, %u dropped, %u declined, %u cached rows, %u reference calls\n",
        rr_checks,rr_admitted,rr_empty,rr_dropped,rr_declined,rr_cached,references);
    return 0;
}
