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

/-- Multiplied reducers over one monomial arena produced by the interning API,
in two generations. F4 keeps one cache for the whole pair phase and its final
interreduction, so rows formed in one round are found again in later ones.
New products enter the young generation; when its product payload would pass
the budget (512 MiB in `empty`), it becomes the old generation and the previous
old one is dropped, so each generation holds at most the budget in product
payload or a single larger product. A hit in the old generation moves the entry back into
the young one. When the hits served while the young generation filled returned
less than a sixteenth of its product payload, the cache is rarely reused: aging
then drops both generations and halves a budget above 32 MiB, never below it. The context binds field and order, and complete base payloads identify each
basis polynomial. Product identifiers are not re-checked on a hit: a nonempty
cache is trusted to come from the workspace it is used with, exactly like the
polynomials and initial reducers passed alongside it. Every cache built by the
F4 drivers meets this by construction (`HexGroebnerTheory.Refines.Cache.Valid`);
a raw caller that pairs a cache with another arena gets products of that other
arena. -/
structure ReducerCache where
  private mk ::
  private context : Option Context
  private rows : Std.HashMap UInt64 ReducerProduct
  private old : Std.HashMap UInt64 ReducerProduct
  /-- Product payload bytes of the young generation. -/
  private bytes : Nat
  /-- Product payload bytes of one generation before it ages. -/
  private budget : Nat
  /-- Payload bytes of the polynomials whose products were found by hits since the
  young generation started (equal to the products' payload). -/
  private hits : Nat := 0
  /-- For each monomial identifier, a little-endian `u32` word: the basis
  identifier plus one of the reducer last chosen for it, or zero when none is
  remembered. Only a lookup hint (`ReducerIndex.seed`, `ReducerIndex.find`):
  every use is checked against the current index and table, so any content is
  sound. -/
  leads : ByteArray := {}

namespace ReducerCache

/-- An empty cache whose generations age after `budget` bytes of product
payload. It can be associated with any monomial arena. -/
def ofBudget (budget : Nat) : ReducerCache := ⟨none, {}, {}, 0, budget, 0, {}⟩

/-- The empty cache used by the drivers, with 512 MiB generations. -/
def empty : ReducerCache := ofBudget 536870912

instance : Inhabited ReducerCache := ⟨empty⟩

/-- The remembered reducer plus one for `monomial`, or zero. -/
def hint (cache : ReducerCache) (monomial : Nat) : Nat :=
  if 4*monomial+4 ≤ cache.leads.size then (Packed.read .u32 cache.leads monomial).toNat else 0

/-- `bytes` followed by `count` zero bytes. -/
private def zeros (bytes : ByteArray) : Nat → ByteArray
  | 0 => bytes
  | count+1 => zeros (bytes.push 0) count

/-- Remember `value` (a reducer plus one, or zero) for `monomial`. Words beyond
the buffer are zero, so storing a zero value there changes nothing; a nonzero
value first extends the buffer to at least twice its size. Values that do not
fit a word are not stored. -/
def remember (cache : ReducerCache) (monomial value : Nat) : ReducerCache :=
  if value > 4294967295 then cache
  else if 4*monomial+4 ≤ cache.leads.size then
    { cache with leads := Packed.set .u32 cache.leads monomial value.toUInt64 }
  else if value == 0 then cache
  else
    let size := max (4*monomial+4) (2*cache.leads.size)
    { cache with leads := Packed.set .u32 (zeros cache.leads (size-cache.leads.size)) monomial value.toUInt64 }

private def bind (cache : ReducerCache) (context : Context) : ReducerCache :=
  match cache.context with
  | some previous => if decide (previous = context) then cache else ⟨some context, {}, {}, 0, cache.budget, 0, cache.leads⟩
  | none => ⟨some context, {}, {}, 0, cache.budget, 0, cache.leads⟩

/-- Enter `entry` under `key` in the young generation, which first ages when its
product payload would pass the budget: into the old one, or, when its hits
returned less than a sixteenth of its payload, out of the cache together with
the old one, halving a budget above 32 MiB (never below it). -/
private def keep (cache : ReducerCache) (key : UInt64) (entry : ReducerProduct) : ReducerCache :=
  let size := entry.product.support.size + entry.product.coefficients.size
  if cache.bytes + size > cache.budget && !cache.rows.isEmpty then
    if 16 * cache.hits < cache.bytes then
      ⟨cache.context, ({} : Std.HashMap UInt64 ReducerProduct).insert key entry, {}, size,
        max (cache.budget / 2) (min cache.budget 33554432), 0, cache.leads⟩
    else
      ⟨cache.context, ({} : Std.HashMap UInt64 ReducerProduct).insert key entry, cache.rows, size,
        cache.budget, 0, cache.leads⟩
  else
    ⟨cache.context, cache.rows.insert key entry, cache.old, cache.bytes + size, cache.budget, cache.hits,
      cache.leads⟩

/-- Count `bytes` of product payload returned by hits. -/
private def hit (cache : ReducerCache) (bytes : Nat) : ReducerCache :=
  { cache with hits := cache.hits + bytes }

/-- Keep `entry` under `key` when its eight-byte key charge fits the packed
allowance; otherwise leave the cache unchanged. -/
private def store (cache : ReducerCache) (limits : Limits) (key : UInt64) (entry : ReducerProduct) :
    Computation ReducerCache := do
  let state ← get
  if state.statistics.allocatedBytes + state.table.bytes + 8 ≤ limits.packedBytes then
    allocate limits 8
    return cache.keep key entry
  return cache

private def sameBytes (left right : @& ByteArray) : Bool := Id.run do
  if left.size != right.size then return false
  if left.size ≤ 4096 then return Native.Bytes.equal left right 0 left.size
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

A hit in the old generation moves the entry to the young one. Each insertion
(`store`) charges eight logical key bytes; base/product payloads share already
charged immutable buffers. Lookup and comparison work consumes the parent
allowance. When key storage would not
fit, the computed product is returned without caching. Object headers and map
capacity follow the same exclusion as the other computation metadata. -/
@[inline] def multiply (context : Context) (limits : Limits) (cache : ReducerCache)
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
      return (entry.product, cache.hit (base.support.size + base.coefficients.size))
  else if let some entry := cache.old[key]? then
    spend limits (base.support.size + base.coefficients.size)
    if sameBytes entry.base.support base.support && sameBytes entry.base.coefficients base.coefficients then
      let cache := cache.hit (base.support.size + base.coefficients.size)
      return (entry.product, ← cache.store limits key entry)
  let product ← base.multiply context limits multiplier
  return (product, ← cache.store limits key ⟨base, product⟩)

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

/-- Exports for the native closure attempt (`SymbolicMatrix.attempt`): the
young and old entries under a key, binding and insertion. A lookup returns the
stored entry itself, or `missing` when the key is absent, so it allocates
nothing. The native caller passes the object it obtained from `missingExport`
and recognizes a miss by that object's identity: every stored entry is
constructed by `keep`, so none is that object. -/
@[export lean_hex_groebner_cache_missing]
private def missingExport (_ : Unit) : ReducerProduct := ⟨{}, {}⟩

@[export lean_hex_groebner_cache_young]
private def youngFind (cache : ReducerCache) (key : UInt64) (missing : ReducerProduct) : ReducerProduct :=
  cache.rows.getD key missing

@[export lean_hex_groebner_cache_old]
private def oldFind (cache : ReducerCache) (key : UInt64) (missing : ReducerProduct) : ReducerProduct :=
  cache.old.getD key missing

@[export lean_hex_groebner_cache_bind]
def bindExport (cache : ReducerCache) (context : Context) : ReducerCache := cache.bind context

@[export lean_hex_groebner_cache_hit]
def hitExport (cache : ReducerCache) (bytes : Nat) : ReducerCache := cache.hit bytes

@[export lean_hex_groebner_cache_keep]
def keepExport (cache : ReducerCache) (key : UInt64) (base product : Polynomial) : ReducerCache :=
  cache.keep key ⟨base, product⟩

/-- Retained entries, in both generations. -/
def size (cache : ReducerCache) : Nat := cache.rows.size + cache.old.size

/-- Retained entries of the young generation. -/
def young (cache : ReducerCache) : Nat := cache.rows.size

/-- Whether every entry is the product of its base by its multiplier over
`table`: the key holds the base's leading identifier and the multiplier, the
product keeps the base's coefficients, and every product exponent is the sum of
the base's and the multiplier's (in bounded native slices when `native`). A hit
does not perform this check (`multiply`); conformance uses it to audit the
caches the drivers build. -/
def consistent (cache : ReducerCache) (table : MonomialTable) (native := true) : Bool :=
  let check (ok : Bool) (key : UInt64) (entry : ReducerProduct) : Bool :=
    ok && entry.base.size != 0 && (entry.base.monomial 0).toUInt64 == key >>> 32 &&
      entry.product.coefficients == entry.base.coefficients &&
      sameProducts table native entry.base entry.product (key &&& 4294967295).toNat
  cache.old.fold check (cache.rows.fold check true)

end ReducerCache
end Hex.Groebner
