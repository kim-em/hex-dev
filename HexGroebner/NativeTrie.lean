/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Native

@[expose] public section

namespace Hex.Groebner.Native.Trie

/-- One little-endian u32 word. -/
def word (bytes : @& ByteArray) (i : Nat) : Nat := Native.read bytes 4 (i*4)

/-- Check a bounded rooted tree and all packed spans before creating its witness.
Node records contain depth, edge start/count, reducer-plus-one, priority and
leading monomial. A leaf has positive priority. A branch stores zero (unknown)
or the minimum positive priority of all its children; a cached branch may
only have cached children. Depths make this a valid descendant-leaf bound.
A branch's leading word is unchecked; `encode` stores the largest reducer key
below it, which lookup reads only as a pruning hint.
Edges contain exponent/child pairs, in an order lookup relies on but this
check does not test (`encode` sorts them by exponent). Every nonroot has exactly
one parent; depths increase along edges. -/
def validPortable (arity : Nat) (nodes edges : ByteArray) (maxLeading : UInt64) : Bool := Id.run do
  let n := nodes.size/24
  let e := edges.size/8
  if arity > 4096 || nodes.size%24 != 0 || n == 0 || n > 1048576 ||
      edges.size%8 != 0 || e+1 != n || maxLeading.toNat > 4294967295 || word nodes 0 != 0 then return false
  let mut parents := Array.replicate n 0
  let mut cursor := 0
  for i in [:n] do
    let depth := word nodes (6*i)
    let start := word nodes (6*i+1)
    let count := word nodes (6*i+2)
    let key := word nodes (6*i+3)
    let priority := word nodes (6*i+4)
    let leading := word nodes (6*i+5)
    if depth > arity || start != cursor || start+count > e ||
        (depth == arity && count != 0) then return false
    if key != 0 && (depth != arity || priority == 0 || leading > maxLeading.toNat) then return false
    let mut lower := 0
    for k in [:count] do
      let child := word edges (2*(start+k)+1)
      if child == 0 || child ≥ n || word nodes (6*child) != depth+1 then return false
      if key == 0 && priority != 0 then
        let bound := word nodes (6*child+4)
        if bound == 0 then return false
        lower := if lower == 0 then bound else min lower bound
      parents := parents.modify child (·+1)
      if parents[child]! != 1 then return false
    if key == 0 && priority != 0 && priority != lower then return false
    cursor := cursor+count
  if cursor != e || parents[0]! != 0 then return false
  for i in [1:n] do
    if parents[i]! != 1 then return false
  return true

/-- The same bounded representation check without boxed per-node temporaries. -/
@[extern "lean_hex_groebner_validate_trie"]
def valid (arity : @& Nat) (nodes edges : @& ByteArray) (maxLeading : UInt64) : Bool :=
  validPortable arity nodes edges maxLeading

/-- The executable validator establishes the representation witness. -/
structure View where
  arity : Nat
  nodes : ByteArray
  edges : ByteArray
  maxLeading : UInt64
  lawful : validPortable arity nodes edges maxLeading = true

namespace View

def check (arity : Nat) (nodes edges : ByteArray) (maxLeading : UInt64) : Option View :=
  if h : valid arity nodes edges maxLeading = true then some ⟨arity,nodes,edges,maxLeading,h⟩ else none

end View

/-- Status 1 is complete, 2 exhausts work, and 3 declines an unsupported query.
All work is charged before the corresponding visit or edge scan. A walk that
would exceed the 32768-unit quantum declines, and the caller then runs the
ordinary traversal; trees of at most 16384 nodes never reach the quantum. -/
structure Result where
  reducer : Option Nat := none
  work : Nat := 0
  status : UInt8 := 1

def degree (metadata : @& ByteArray) (id : Nat) : Nat := Native.read metadata 8 (24*id)
def mask (metadata : @& ByteArray) (id : Nat) : UInt64 := (Native.read metadata 8 (24*id+8)).toUInt64

/-- Read-only bounded lookup chooses the least explicit priority among dividing
leaves. Equal priorities retain the first leaf in LIFO traversal order. The
priority values are data; reducer-selection policy is assigned by the Lean caller.
A nonzero `seed` is a key (reducer plus one) whose leaf has priority `priority`;
the walk starts with it as its current choice, so it visits only subtrees that
can hold a smaller priority and returns the same least-priority leaf as the
unseeded walk whenever the seed is a dividing leaf of this view. While it holds
a choice, a walk with a nonzero `since` also omits every branch whose largest
key is at most `since`, and every leaf of such a key: the caller passes the
largest key of the view in which it chose the seed, whose leaves the seed
already beat. A node's edge scan stops at the first exponent above the query's;
`encode` sorts every node's edges by exponent, so no bounded child is missed. -/
def lookupFromPortable (view : @& View) (width : UInt8) (count monomial : UInt64)
    (arena metadata : @& ByteArray) (remaining seed priority since : UInt64) : Result := Id.run do
  let n := view.nodes.size/24
  let w := width.toNat
  if (w != 1 && w != 2 && w != 4) || count.toNat > 4294967295 ||
      monomial ≥ count || view.maxLeading ≥ count ||
      arena.size != count.toNat*view.arity*w || metadata.size != count.toNat*24 ||
      seed > 4294967295 || priority > 4294967295 || since > 4294967295 then
    return { status := 3 }
  let query := monomial.toNat
  let queryDegree := degree metadata query
  let queryMask := mask metadata query
  let mut pending := #[0]
  let mut out : Result := { reducer := if seed == 0 then none else some (seed.toNat-1) }
  let mut bestPriority := priority.toNat
  let lower := word view.nodes 4
  for _ in [:n] do
    if pending.isEmpty then break
    let node := pending.back!
    pending := pending.pop
    if out.work ≥ 32768 then return { status := 3 }
    if out.work+1 > remaining.toNat then return { out with status := 2 }
    out := { out with work := out.work+1 }
    let bound := word view.nodes (6*node+4)
    if out.reducer.isSome && bound != 0 && bound ≥ bestPriority then continue
    -- The largest key at or below `node`: a leaf's own key, else the branch word.
    let key := word view.nodes (6*node+3)
    let newest := word view.nodes (6*node+5)
    if out.reducer.isSome && since != 0 && (key != 0 && key ≤ since.toNat ||
        key == 0 && newest != 0 && newest ≤ since.toNat) then continue
    let depth := word view.nodes (6*node)
    if depth == view.arity then
      let key := word view.nodes (6*node+3)
      if key != 0 then
        let priority := word view.nodes (6*node+4)
        let leading := word view.nodes (6*node+5)
        if degree metadata leading ≤ queryDegree && mask metadata leading &&& queryMask == mask metadata leading then
          if out.reducer.isNone || priority < bestPriority then
            out := { out with reducer := some (key-1) }
            bestPriority := priority
            if lower != 0 && priority == lower then return out
    else
      let start := word view.nodes (6*node+1)
      let count := word view.nodes (6*node+2)
      if out.work+count > 32768 then return { status := 3 }
      if out.work+count > remaining.toNat then return { out with status := 2 }
      out := { out with work := out.work+count }
      let exponent := Native.read arena w ((query*view.arity+depth)*w)
      -- `encode` sorts each node's edges by exponent.
      for i in [:count] do
        if word view.edges (2*(start+i)) ≤ exponent then
          pending := pending.push (word view.edges (2*(start+i)+1))
        else break
  return out

/-- Native lookup consumes only the validated tree witness and borrowed arenas.
The format admits at most 2^20 nodes and 2^20-1 edges, each inspected once by
validation. A walk that would exceed the 32768-unit node/edge quantum declines.
Unsupported shapes decline before traversal.
`arena` has exactly `count*arity*width` little-endian exponent bytes; metadata
has `count` records of 24 bytes (u64 degree, support mask and hash). Leaves and
leading identifiers belong to the same immutable basis/arena snapshot; append
and widening preserve IDs. -/
@[extern "lean_hex_groebner_lookup_trie_from"]
def lookupFrom (view : @& View) (width : UInt8) (count monomial : UInt64)
    (arena metadata : @& ByteArray) (remaining seed priority since : UInt64) : Result :=
  lookupFromPortable view width count monomial arena metadata remaining seed priority since

/-- The unseeded lookup. -/
def lookupPortable (view : @& View) (width : UInt8) (count monomial : UInt64)
    (arena metadata : @& ByteArray) (remaining : UInt64) : Result :=
  lookupFromPortable view width count monomial arena metadata remaining 0 0 0

/-- Native `lookupPortable` (`lean_hex_groebner_lookup_trie`). -/
@[extern "lean_hex_groebner_lookup_trie"]
def lookup (view : @& View) (width : UInt8) (count monomial : UInt64)
    (arena metadata : @& ByteArray) (remaining : UInt64) : Result :=
  lookupPortable view width count monomial arena metadata remaining

end Hex.Groebner.Native.Trie
