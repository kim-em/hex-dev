/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Native iterations of `Signature.reducerStep`, the loop of
   `Signature.addReducers`: each iteration is admitted before it changes any
   state, and then performed completely. Refused native interning runs the
   exported Lean references. The shared helpers come from `close_attempt.c`,
   whose exported functions are renamed here, since `close_attempt.o` is linked
   alongside; `reducer_rows_selftest.c` includes `close_attempt.c` itself first
   (`RR_SELFTEST`). */
#ifndef RR_SELFTEST
#define lean_hex_groebner_close_attempt rr_close_attempt_unused
#define lean_hex_groebner_cache_probe rr_cache_probe_unused
#define lean_hex_groebner_cache_place rr_cache_place_unused
#include "close_attempt.c"
#undef lean_hex_groebner_close_attempt
#undef lean_hex_groebner_cache_probe
#undef lean_hex_groebner_cache_place
#endif

extern lean_object *lean_hex_groebner_product_reference(lean_obj_arg table,lean_obj_arg a,
    lean_obj_arg b,lean_obj_arg mc,lean_obj_arg mb,lean_obj_arg mw);

/* `Computation.combine limits .product a b` on an exclusive table. */
static lean_object *rr_product(lean_object *table,uint64_t a,uint64_t b,
        uint64_t mc,uint64_t mb,uint64_t mw,uint64_t *id) {
    lean_object *t=hit_combine(table,1,lean_box(a),lean_box(b),
        lean_uint64_to_nat(mc),lean_uint64_to_nat(mb),lean_uint64_to_nat(mw),1,id);
    if(*id!=UINT64_MAX) return t;
    return cl_intern(lean_hex_groebner_product_reference(t,lean_box(a),lean_box(b),
        lean_uint64_to_nat(mc),lean_uint64_to_nat(mb),lean_uint64_to_nat(mw)),id);
}

/* `MonomialTable.compare` for a graded order (1 grlex, 2 grevlex). */
static int rr_compare(const uint8_t *md,const uint8_t *arena,uint64_t arity,unsigned width,
        int grevlex,uint64_t a,uint64_t b) {
    if(a==b) return 0;
    uint64_t da=hit_read64(md+a*24),db=hit_read64(md+b*24);
    if(da!=db) return da<db?-1:1;
    for(uint64_t k=0;k<arity;++k) {
        uint64_t i=grevlex?arity-1-k:k;
        uint64_t x=read_le(arena+(a*arity+i)*width,width),y=read_le(arena+(b*arity+i)*width,width);
        if(x!=y) return grevlex?(y<x?-1:1):(x<y?-1:1);
    }
    return 0;
}

static inline uint64_t rr_u32(b_lean_obj_arg bytes,uint64_t k) {
    return 4*k+4<=lean_sarray_size(bytes)?hit_read32(lean_sarray_cptr(bytes)+4*k):0;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_reducer_rows(b_lean_obj_arg context,b_lean_obj_arg limits,
        b_lean_obj_arg basis,b_lean_obj_arg lindex,b_lean_obj_arg lsch,b_lean_obj_arg elements,
        b_lean_obj_arg largest,b_lean_obj_arg wave,b_lean_obj_arg found,b_lean_obj_arg step,
        b_lean_obj_arg fuel_arg,lean_obj_arg start_o,lean_obj_arg st,lean_obj_arg ws) {
    /* `step` is the Lean reference iteration; admitted iterations are performed
       here instead. Rows = (cache, rows); Sig: index, schreyer; Workspace:
       table, statistics, support. `Statistics` has sixteen counters, then the
       signature counters (eighteen objects, droppedReducers thirteenth); the
       route is a scalar. `Limits` has at least its three leading objects and
       seven scalar bytes, `Context` its two objects. */
    (void)step;
    if(!cl_array(basis) || !cl_bytes(lindex) || !cl_bytes(lsch) || !cl_array(elements) ||
       !cl_ctor(largest,2,0) || !cl_array(wave) || !cl_bytes(found) ||
       !cl_ctor(st,2,0) || !cl_cache(lean_ctor_get(st,0)) || !cl_array(lean_ctor_get(st,1)) ||
       !cl_ctor(ws,3,0) || !cl_ctor(lean_ctor_get(ws,1),17,0) ||
       !cl_ctor(lean_ctor_get(lean_ctor_get(ws,1),16),18,0) || !cl_ctor(lean_ctor_get(ws,2),2,0) ||
       !cl_bytes(lean_ctor_get(lean_ctor_get(ws,2),0)) || !cl_array(lean_ctor_get(lean_ctor_get(ws,2),1)) ||
       !cl_ctor(limits,3,7) || !cl_ctor(context,2,0)) cl_fail("reducer rows argument shape");
    lean_object *cache=cl_field(st,0),*rows=cl_field(st,1);lean_dec(st);
    lean_object *table=cl_field(ws,0),*statistics=cl_field(ws,1),*support=cl_field(ws,2);lean_dec(ws);
    lean_object *bits=cl_field(support,0),*queue=cl_field(support,1);lean_dec(support);
    uint64_t j=lean_is_scalar(start_o)?lean_unbox(start_o):UINT64_MAX,j0=j;
    uint64_t work=0,allocated=0,dropped=0;
    lean_object *work_o=lean_ctor_get(statistics,0),*alloc_o=lean_ctor_get(statistics,1);
    unsigned limit_objs=lean_ctor_num_objs(limits);
    uint8_t native=lean_ctor_get_uint8(limits,limit_objs*sizeof(void*)+6);
    lean_object *mw_o=lean_ctor_get(limits,0),*mb_o=lean_ctor_get(limits,1),*mc_o=lean_ctor_get(limits,2);
    lean_object *order=lean_ctor_get(context,1),*vars_o=lean_ctor_get(context,0);
    lean_object *lidx_o=lean_ctor_get(largest,0),*lsc_o=lean_ctor_get(largest,1);
    if(!native || !lean_is_scalar(order) || (lean_unbox(order)!=1 && lean_unbox(order)!=2) ||
       !cl_small(mw_o) || !cl_small(mb_o) || !cl_small(mc_o) || !cl_small(vars_o) ||
       !cl_small(work_o) || !cl_small(alloc_o) || !cl_small(lidx_o) || !cl_small(lsc_o) ||
       j==UINT64_MAX || !hit_layout(table)) goto finish;
    {
    unsigned positions[4]={0,3,6,7};
    for(unsigned i=0;i<4;++i) if(!lean_is_scalar(lean_ctor_get(table,positions[i]))) goto finish;
    int grevlex=lean_unbox(order)==2;
    uint64_t max_work=lean_unbox(mw_o),packed=lean_unbox(mb_o),max_count=lean_unbox(mc_o);
    uint64_t vars=lean_unbox(vars_o),lidx=lean_unbox(lidx_o),lsc=lean_unbox(lsc_o);
    uint64_t fuel=lean_is_scalar(fuel_arg)?lean_unbox(fuel_arg):UINT64_MAX,steps=0;
    work=lean_unbox(work_o);allocated=lean_unbox(alloc_o);
    size_t nbasis=lean_array_size(basis),nwave=lean_array_size(wave),nel=lean_array_size(elements);
    int bound=0;
    uint64_t hits=0;
    table=cl_exclusive(table);
    for(;j<nwave && steps<fuel;++j,++steps) {
        lean_object *mo=lean_array_get_core(wave,j);
        if(!lean_is_scalar(mo)) break;
        uint64_t m=lean_unbox(mo);
        if(4*j+4>lean_sarray_size(found)) break;
        uint64_t k=hit_read32(lean_sarray_cptr(found)+4*j);
        if(!k) continue;
        if(k-1>=nel) break;
        lean_object *d_o=lean_array_get_core(elements,k-1);
        if(!lean_is_scalar(d_o)) break;
        uint64_t d=lean_unbox(d_o);
        if(d>=nbasis || 4*d+4>lean_sarray_size(lindex) || 4*d+4>lean_sarray_size(lsch)) break;
        lean_object *elem=lean_array_get_core(basis,(size_t)d);
        if(!cl_element(elem)) break;
        lean_object *g=lean_ctor_get(elem,0),*gs=lean_ctor_get(g,0),*gc=lean_ctor_get(g,1);
        size_t gbytes=lean_sarray_size(gs),terms=gbytes/4;
        if(!terms || gbytes%4) break;
        uint64_t lead=hit_read32(lean_sarray_cptr(gs));
        uint64_t sch=rr_u32(lsch,d),idx=rr_u32(lindex,d);
        uint64_t arity=lean_unbox(lean_ctor_get(table,0)),count=lean_unbox(lean_ctor_get(table,3));
        uint8_t tag=lean_ctor_get_uint8(table,8*sizeof(void*));
        unsigned width=tag==0?1:tag==1?2:4;
        const uint8_t *arena=lean_sarray_cptr(lean_ctor_get(table,1)),*md=lean_sarray_cptr(lean_ctor_get(table,2));
        if(count>UINT32_MAX || arity!=vars || !arity || m>=count || lead>=count || sch>=count || lsc>=count) break;
        if(!hit_divides(md,arena,arity,width,lead,m)) break;
        uint64_t dm=hit_read64(md+m*24),ds=hit_read64(md+sch*24);
        uint64_t cap_width=width==1?255:width==2?65535:UINT32_MAX;
        if(dm>cap_width || ds>cap_width-dm) break;
        if(count+terms+3>=max_count) break;
        uint64_t batch=PRODUCT_QUANTUM/(3*arity+4);if(batch>PRODUCT_TERMS) batch=PRODUCT_TERMS;
        if(batch<=1) break;
        uint64_t capacity=lean_sarray_size(lean_ctor_get(table,5))/8;
        uint64_t per=(count+terms+4)*(arity+1)+4096,bit_bytes=(count+terms+3+7)/8;
        uint64_t need_work=(terms+4)*per+2*(vars+1)+2+gbytes+lean_sarray_size(gc)+terms+bit_bytes+
            4*capacity+28*(count+terms+3);
        if(work>max_work || need_work>max_work-work) break;
        uint64_t tb=cl_table_bytes(table);
        uint64_t need_bytes=gbytes+8+bit_bytes+(terms+3)*(arity*width+28)+arity*4+28+64+
            24*capacity+96*(count+terms+3);
        if(allocated+tb>packed || need_bytes>packed-allocated-tb) break;
        /* Admitted. */
        uint64_t w=work,q,sc;
        cl_set_nat(table,7,w);
        table=cl_quotient(table,m,lead,max_count,packed-allocated,max_work,&q);
        if(!hit_layout(table)) cl_fail("quotient table");
        table=cl_exclusive(table);
        table=rr_product(table,q,sch,max_count,packed-allocated,max_work,&sc);
        if(!hit_layout(table)) cl_fail("product table");
        table=cl_exclusive(table);
        w=lean_unbox(lean_ctor_get(table,7));
        w+=2*(vars+1);
        arena=lean_sarray_cptr(lean_ctor_get(table,1));md=lean_sarray_cptr(lean_ctor_get(table,2));
        int c=rr_compare(md,arena,arity,width,grevlex,sc,lsc);
        if(!c) c=idx<lidx?-1:idx>lidx?1:0;
        if(c>=0) {++dropped;work=w;continue;}
        if(!bound) {
            lean_inc(context);cache=lean_hex_groebner_cache_bind(cache,context);bound=1;
            if(!cl_cache(cache)) cl_fail("bound cache");
        }
        uint64_t qdeg=hit_read64(md+q*24);
        lean_object *product=NULL;
        if(qdeg==0) {product=g;lean_inc(g);}
        else {
            w+=1;
            int cacheable=q<=UINT32_MAX && lead<=UINT32_MAX,store=0;
            uint64_t key=lead<<32|q;
            if(cacheable) {
                lean_object *y=CL_FIND(lean_ctor_get(cache,1),key);
                if(y) {
                    lean_object *eb=lean_ctor_get(y,0),*ep=lean_ctor_get(y,1);
                    w+=gbytes+lean_sarray_size(gc);
                    if(cl_same_bytes(lean_ctor_get(eb,0),gs) && cl_same_bytes(lean_ctor_get(eb,1),gc)) {
                        product=ep;lean_inc(ep);
                        hits+=gbytes+lean_sarray_size(gc);
                    }
                } else {
                    lean_object *o=CL_FIND(lean_ctor_get(cache,2),key);
                    if(o) {
                        lean_object *eb=lean_ctor_get(o,0),*ep=lean_ctor_get(o,1);
                        w+=gbytes+lean_sarray_size(gc);
                        if(cl_same_bytes(lean_ctor_get(eb,0),gs) && cl_same_bytes(lean_ctor_get(eb,1),gc)) {
                            product=ep;lean_inc(ep);
                            hits+=gbytes+lean_sarray_size(gc);
                            if(allocated+cl_table_bytes(table)+8<=packed) {
                                allocated+=8;lean_inc(eb);lean_inc(ep);
                                cache=cl_hits(cache,&hits);
                                cache=lean_hex_groebner_cache_keep(cache,key,eb,ep);
                                if(!cl_cache(cache)) cl_fail("kept cache");
                            }
                        }
                    }
                }
                store=product==NULL;
            }
            if(!product) {
                product=cl_multiply(&table,g,q,&w,&allocated,packed,max_count,max_work);
                if(store && allocated+cl_table_bytes(table)+8<=packed) {
                    cache=cl_hits(cache,&hits);
                    allocated+=8;lean_inc(g);lean_inc(product);
                    cache=lean_hex_groebner_cache_keep(cache,key,g,product);
                    if(!cl_cache(cache)) cl_fail("kept cache");
                }
            }
        }
        lean_object *sig=lean_alloc_ctor(0,2,0);
        lean_ctor_set(sig,0,lean_box(idx));lean_ctor_set(sig,1,lean_box(sc));
        lean_object *row=lean_alloc_ctor(0,4,2);
        lean_ctor_set(row,0,sig);lean_ctor_set(row,1,product);
        lean_ctor_set(row,2,lean_box((size_t)d));lean_ctor_set(row,3,lean_box(q));
        lean_ctor_set_uint8(row,4*sizeof(void*),0);lean_ctor_set_uint8(row,4*sizeof(void*)+1,0);
        rows=lean_array_push(rows,row);
        lean_object *ps=lean_ctor_get(product,0);
        size_t pbytes=lean_sarray_size(ps);
        if(pbytes%4) cl_fail("support size");
        w+=pbytes/4;
        if(pbytes) {
            uint64_t now=lean_unbox(lean_ctor_get(table,3)),size=(now+7)/8,old=lean_sarray_size(bits);
            if(old<size) {
                w+=size-old;allocated+=size-old;
                bits=hit_extend(bits,size);
                memset(lean_sarray_cptr(bits)+old,0,size-old);
            } else bits=lean_sarray_ensure_exclusive(bits);
            uint8_t *target=lean_sarray_cptr(bits);
            const uint8_t *ids=lean_sarray_cptr(ps);
            size_t words=lean_sarray_capacity(bits)/4,n=pbytes/4;
            for(size_t i=0;(i=support_scan(target,words,ids,i,n,now))<n;) {
                for(size_t end=n-i<16?n:i+16;i<end;++i) {
                    uint64_t id=hit_read32(ids+i*4);
                    if(id>=now) cl_fail("support identifier");
                    uint8_t mask=(uint8_t)(1u<<(id%8));
                    if(!(target[id/8]&mask)) {
                        target[id/8]|=mask;
                        queue=lean_array_push(queue,lean_box(id));
                    }
                }
            }
        }
        if(w>max_work || allocated>packed) cl_fail("allowance");
        work=w;
    }
    cache=cl_hits(cache,&hits);
    if(j!=j0) {
        statistics=cl_exclusive(statistics);
        cl_set_nat(statistics,0,work);cl_set_nat(statistics,1,allocated);
        if(dropped) {
            lean_object *sg=cl_exclusive(cl_field(statistics,16));
            lean_object *old=lean_ctor_get(sg,12);
            lean_ctor_set(sg,12,lean_nat_add(old,lean_uint64_to_nat(dropped)));lean_dec(old);
            lean_dec(lean_ctor_get(statistics,16));lean_ctor_set(statistics,16,sg);
        }
    }
    }
finish:;
    lean_object *sp=lean_alloc_ctor(0,2,0);lean_ctor_set(sp,0,bits);lean_ctor_set(sp,1,queue);
    lean_object *w_out=lean_alloc_ctor(0,3,0);
    lean_ctor_set(w_out,0,table);lean_ctor_set(w_out,1,statistics);lean_ctor_set(w_out,2,sp);
    lean_object *pair=lean_alloc_ctor(0,2,0);lean_ctor_set(pair,0,cache);lean_ctor_set(pair,1,rows);
    lean_object *out=lean_alloc_ctor(0,3,0);
    if(j==UINT64_MAX) lean_ctor_set(out,0,start_o);
    else {lean_dec(start_o);lean_ctor_set(out,0,lean_uint64_to_nat(j));}
    lean_ctor_set(out,1,pair);lean_ctor_set(out,2,w_out);
    return out;
}
