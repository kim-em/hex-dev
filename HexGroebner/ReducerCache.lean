/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Polynomial

public section

namespace Hex.Groebner
open Computation

private structure ReducerProduct where
  base : Polynomial
  product : Polynomial

/-- Multiplied reducers over one monomial arena produced by the interning API.
F4 retains this cache in its sealed checkpoint. A pair priority that spans
several batches works in a wider cache of its own (`enter`). The context binds
field and order, and complete base payloads identify each basis polynomial.
Product identifiers are not re-checked on a hit: a nonempty cache is trusted to
come from the workspace it is used with, exactly like the polynomials and
initial reducers passed alongside it. Every cache built by the F4 drivers meets
this by construction (`HexGroebnerTheory.Refines.Cache.Valid`); a raw caller
that pairs a cache with another arena gets products of that other arena. -/
structure ReducerCache where
  private mk ::
  private context : Option Context
  private rows : Std.HashMap UInt64 ReducerProduct
  private wide : Bool

namespace ReducerCache

/-- An empty cache can be associated with any monomial arena. -/
def empty : ReducerCache := ⟨none, {}, false⟩

instance : Inhabited ReducerCache := ⟨empty⟩

/-- The cache for a batch. `same` says whether the previous batch had the same
pair priority, and `more` whether further pairs of this priority remain queued.
A priority seen to span several batches starts from an empty wide cache, and the
first priority after it from an empty cache of the usual size. Otherwise the
cache is unchanged. -/
def enter (cache : ReducerCache) (same more : Bool) : ReducerCache :=
  if same && (cache.wide || !more) then cache
  else if more then ⟨cache.context, {}, true⟩
  else if cache.wide then ⟨cache.context, {}, false⟩
  else cache

/-- Entries retained: 65536, or 131072 in a wide cache. -/
def capacity (cache : ReducerCache) : Nat := if cache.wide then 131072 else 65536

private def bind (cache : ReducerCache) (context : Context) : ReducerCache :=
  match cache.context with
  | some previous => if decide (previous = context) then cache else ⟨some context, {}, cache.wide⟩
  | none => ⟨some context, {}, cache.wide⟩

private def sameBytes (left right : @& ByteArray) : Bool := Id.run do
  if left.size != right.size then return false
  let mut start := 0
  for _ in [:(left.size+4095)/4096] do
    let count := min 4096 (left.size-start)
    if !Native.Bytes.equal left right start count then return false
    start := start+count
  return true

/-- Multiply a valid nonzero reducer by an arena monomial, reusing an exact
previous product. Stable leading/multiplier IDs fit in one 64-bit key. A hit
compares the complete base polynomial in bounded native slices and returns the
stored product without re-reading its exponents, so the cache must come from
this workspace (see `ReducerCache`).

At most `capacity` entries are retained. Each insertion charges eight logical key bytes; base/product payloads share already charged immutable buffers. Lookup
and comparison work consumes the parent allowance. When key storage would not
fit, the computed product is returned without caching. Object headers and map
capacity follow the same exclusion as the other computation metadata. -/
def multiply (context : Context) (limits : Limits) (cache : ReducerCache)
    (base : Polynomial) (multiplier : Nat) : Computation (Polynomial × ReducerCache) := do
  let cache := cache.bind context
  if (← get).table.degree multiplier == 0 then return (base, cache)
  spend limits 1
  let leading := base.monomial 0
  -- Wider future identifiers must bypass this exact u32-pair cache key.
  if multiplier > 4294967295 || leading > 4294967295 then
    return (← base.multiply context limits multiplier, cache)
  let key := leading.toUInt64 <<< 32 ||| multiplier.toUInt64
  if let some entry := cache.rows[key]? then
    spend limits (base.support.size + base.coefficients.size)
    if sameBytes entry.base.support base.support && sameBytes entry.base.coefficients base.coefficients then
      return (entry.product, cache)
  let product ← base.multiply context limits multiplier
  let state ← get
  if (cache.rows.size < cache.capacity || cache.rows.contains key) && state.statistics.allocatedBytes + state.table.bytes + 8 ≤ limits.packedBytes then
    allocate limits 8
    return (product, ⟨some context, cache.rows.insert key ⟨base, product⟩, cache.wide⟩)
  return (product, cache)

private def sameProducts (table : MonomialTable) (native : Bool)
    (base product : Polynomial) (multiplier : Nat) : Bool := Id.run do
  if base.size != product.size then return false
  if table.arity == 0 || table.arity > 4096 || table.count > 4294967295 then
    for i in [:base.size] do
      let a := base.monomial i
      let b := product.monomial i
      if a ≥ table.count || b ≥ table.count || multiplier ≥ table.count then return false
      for j in [:table.arity] do
        if table.exponent a j + table.exponent multiplier j != table.exponent b j then return false
    return true
  let quantum := 4096 / table.arity
  let mut start := 0
  for _ in [:(base.size+quantum-1)/quantum] do
    let terms := min quantum (base.size-start)
    let valid := if native then
      Native.Monomial.products table.width.bytes.toUInt8 table.arity.toUInt64 table.count.toUInt64
        multiplier.toUInt64 start.toUInt64 terms.toUInt64 table.exponents base.support product.support
    else
      Native.Monomial.productsPortable table.width.bytes.toUInt8 table.arity.toUInt64 table.count.toUInt64
        multiplier.toUInt64 start.toUInt64 terms.toUInt64 table.exponents base.support product.support
    if !valid then return false
    start := start+terms
  return true

/-- Retained entries. -/
def size (cache : ReducerCache) : Nat := cache.rows.size

/-- Whether every entry is the product of its base by its multiplier over
`table`: the key holds the base's leading identifier and the multiplier, the
product keeps the base's coefficients, and every product exponent is the sum of
the base's and the multiplier's (in bounded native slices when `native`). A hit
does not perform this check (`multiply`); conformance uses it to audit the
caches the drivers build. -/
def consistent (cache : ReducerCache) (table : MonomialTable) (native := true) : Bool :=
  cache.rows.fold (init := true) fun (ok : Bool) (key : UInt64) (entry : ReducerProduct) =>
    ok && entry.base.size != 0 && (entry.base.monomial 0).toUInt64 == key >>> 32 &&
      entry.product.coefficients == entry.base.coefficients &&
      sameProducts table native entry.base entry.product (key &&& 4294967295).toNat

end ReducerCache
end Hex.Groebner
