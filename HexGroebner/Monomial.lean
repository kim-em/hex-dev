/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.MonomialIndex
public import HexGroebner.Native
public import HexMvPoly.BlockOrder
public import Std.Data.HashMap

public section

/-! Packed monomial hash-consing. Identifiers index append-only metadata, never
index slots. Hashes and divisibility masks are filters; equality and division
always inspect every exponent. Width changes preserve identifiers and hashes. -/

namespace Hex.Groebner

/-- Component order of one variable block of a `TermOrder.block`. -/
inductive BaseOrder where
  | lex | grlex | grevlex
  deriving BEq, Repr, DecidableEq, Inhabited

/-- The mathematical comparator of a component order. -/
@[expose] def BaseOrder.cmp (order : BaseOrder) (n : Nat) : Mono n → Mono n → Ordering :=
  match order with
  | .lex => Mono.lex
  | .grlex => Mono.grlex
  | .grevlex => Mono.grevlex

/-- Component orders carry all global monomial-order laws. -/
instance (order : BaseOrder) (n : Nat) : IsMonomialOrder (order.cmp n) := by
  cases order <;> dsimp [BaseOrder.cmp] <;> infer_instance

/-- Block descriptors are admissible when there is at least one block and
every block has positive size. Every comparison then visits at most one block
per variable, and block names never coincide with component names. -/
@[expose] def validBlocks (blocks : List (BaseOrder × Nat)) : Bool :=
  !blocks.isEmpty && blocks.all (0 < ·.2)

/-- Supported global orders, with their existing Hex order laws.

`block blocks rest` is the product (elimination) order of consecutive
variable blocks: `blocks` lists `(component, size)` from the most
significant block, starting at variable `0`, and `rest` orders all remaining
variables. Coverage is complete by construction. The first block on which two
monomials differ decides; Singular's `(dp(k),dp(n-k))` and msolve's
elimination order are `block [(.grevlex, k)] .grevlex`. Blocks are clipped to
the arity, so a block past it is empty. The descriptors must satisfy
`validBlocks`, checked by `decide` for literal orders. -/
inductive TermOrder where
  /-- Lexicographic order, with variable `0` largest. -/
  | lex
  /-- Total degree first, then lexicographic order. -/
  | grlex
  /-- Total degree first, then reverse lexicographic order. -/
  | grevlex
  /-- The product order of consecutive variable blocks. -/
  | block (blocks : List (BaseOrder × Nat)) (rest : BaseOrder)
      (valid : validBlocks blocks = true := by decide)
  deriving Repr, DecidableEq, Inhabited

/-- Product comparator of consecutive blocks from variable `start`, each clipped
to the arity. The final
`lex` tie-break never fires on distinct monomials, because the blocks cover
every variable, but it makes the laws independent of that coverage argument. -/
@[expose] def TermOrder.blockCmp (n : Nat) : Nat → List (BaseOrder × Nat) → BaseOrder →
    Mono n → Mono n → Ordering
  | start, [], rest => compareLex (Mono.onBlock start (n - start) (rest.cmp _)) Mono.lex
  | start, (order, size) :: blocks, rest =>
      compareLex (Mono.onBlock start (min size (n - start)) (order.cmp _))
        (blockCmp n (start + min size (n - start)) blocks rest)

/-- The mathematical comparator carried by a named order. -/
@[expose] def TermOrder.cmp (order : TermOrder) (n : Nat) : Mono n → Mono n → Ordering :=
  match order with
  | .lex => Mono.lex
  | .grlex => Mono.grlex
  | .grevlex => Mono.grevlex
  | .block blocks rest _ => TermOrder.blockCmp n 0 blocks rest

/-- Name of a component order. -/
def BaseOrder.name : BaseOrder → String
  | .lex => "lex"
  | .grlex => "grlex"
  | .grevlex => "grevlex"

/-- Parse a component-order name. -/
def BaseOrder.ofName? : String → Option BaseOrder
  | "lex" => some .lex
  | "grlex" => some .grlex
  | "grevlex" => some .grevlex
  | _ => none

/-- Interchange name: `lex`, `grlex`, `grevlex`, or comma-separated blocks
`name(size)` followed by the remaining-variable component, for example
`grevlex(2),grevlex`. -/
def TermOrder.name : TermOrder → String
  | .lex => "lex"
  | .grlex => "grlex"
  | .grevlex => "grevlex"
  | .block blocks rest _ =>
      String.intercalate "," (blocks.map (fun (o, k) => s!"{o.name}({k})") ++ [rest.name])

/-- Parse an interchange name produced by `TermOrder.name`. -/
def TermOrder.ofName? (name : String) : Option TermOrder :=
  match name with
  | "lex" => some .lex
  | "grlex" => some .grlex
  | "grevlex" => some .grevlex
  | _ => do
    let parts := name.splitOn ","
    let rest ← BaseOrder.ofName? parts.getLast!
    let blocks ← (parts.dropLast).mapM fun part => do
      let [o, k] := part.splitOn "(" | none
      guard (k.endsWith ")")
      let size ← (k.dropEnd 1).toString.toNat?
      return (← BaseOrder.ofName? o, size)
    if h : validBlocks blocks then return .block blocks rest h else none

/-- Block comparators are lawful monomial orders. -/
instance TermOrder.instBlockCmp (n start : Nat) (blocks : List (BaseOrder × Nat))
    (rest : BaseOrder) : IsMonomialOrder (TermOrder.blockCmp n start blocks rest) := by
  induction blocks generalizing start with
  | nil => dsimp [TermOrder.blockCmp]; infer_instance
  | cons block blocks ih =>
      obtain ⟨order, size⟩ := block
      dsimp [TermOrder.blockCmp]
      have := ih (start + size)
      infer_instance

/-- Named orders carry all global monomial-order laws, including well-foundedness. -/
instance (order : TermOrder) (n : Nat) : IsMonomialOrder (order.cmp n) := by
  cases order <;> dsimp [TermOrder.cmp] <;> infer_instance

/-- A leading block order eliminates its first block: a monomial not above a
monomial free of those variables is free of them too. -/
theorem TermOrder.freeOf_of_block {n size : Nat} {order : BaseOrder}
    {blocks : List (BaseOrder × Nat)} {rest : BaseOrder} {valid} {a b : Mono n}
    (ha : Mono.FreeOf size a)
    (hb : (TermOrder.block ((order, size) :: blocks) rest valid).cmp n b a ≠ .gt) :
    Mono.FreeOf size b :=
  (Mono.freeOf_min size b).mp
    (((Mono.freeOf_min size a).mpr ha).of_block_le (order.cmp _) _ hb)

/-- Representation errors are distinct from the caller's resource allowance. -/
inductive MonomialError where
  | arity | index | exponent | degree | address | storage
  | monomials | packedBytes | work
  deriving BEq, Repr

/-- Failed monomial operations retain their charged work, including validation
and collision scans before a representation or allocation bound is reached. -/
structure MonomialFailure where
  error : MonomialError
  work : Nat
  deriving BEq, Repr

/-- Cached degree, support mask and semantic hash occupy 24 bytes per monomial.
Operations require arenas and index slots produced by this API; raw
record fabrication does not establish these internal invariants. The native
binding in `ffi/monomial_hit.c` mirrors the eight object fields in declaration
order and the trailing `Width` byte. Object-count guards cannot detect scalar
layout changes or reordered fields; update the complete binding on any change. -/
structure MonomialTable where
  arity : Nat
  width : Width := .u8
  exponents : ByteArray := {}
  metadata : ByteArray := {}
  count : Nat := 0
  /-- Reusable prepared-coordinate buffer, included in packed payload bounds. -/
  workspace : ByteArray := {}
  index : MonomialIndex := {}
  /-- Reducing hash bits is useful for exact-collision conformance tests. -/
  hashBits : Nat := 64
  /-- Cumulative work: one unit per visited exponent or occupied probed slot,
  two per insertion, and `capacity + 3 * count` when rebuilding the packed index.
  Validation, preparation and widening each charge their exponent visits. -/
  work : Nat := 0

/-- Owned operations always return the table, on success and failure. This
avoids retaining a rollback alias while growing its packed buffers and index.
On failure, `MonomialFailure.work` is the full charged counter; `table.work`
retains the portable interning boundary's counter. -/
structure InternResult where
  result : Except MonomialFailure Nat
  table : MonomialTable

/-- A monomial-product slice retains the complete table on success or failure. -/
structure ProductResult where
  result : Except MonomialFailure ByteArray
  table : MonomialTable

/-- Comparison of one clipped variable block `[start, stop)` of two exponent
vectors read through `x` and `y`. -/
@[inline] def BaseOrder.compareOn (order : BaseOrder) (x y : Nat → Nat) (start stop : Nat) :
    Ordering := Id.run do
  if order != .lex then
    let mut d := 0
    let mut e := 0
    for i in [start:stop] do
      d := d + x i
      e := e + y i
    let c := Ord.compare d e
    if c != .eq then return c
  for k in [:stop - start] do
    let i := if order == .grevlex then stop - 1 - k else start + k
    if x i != y i then
      return if order == .grevlex then Ord.compare (y i) (x i) else Ord.compare (x i) (y i)
  return .eq

/-- Block-order comparison of two `n`-variable exponent vectors: consecutive
clipped blocks, then the remaining variables, then the full lexicographic
tie-break of `TermOrder.blockCmp`. Blocks past the arity are empty and are not
visited; with `validBlocks`, at most one block per variable is visited. -/
@[inline] def TermOrder.compareBlocksOn (blocks : List (BaseOrder × Nat)) (rest : BaseOrder)
    (n : Nat) (x y : Nat → Nat) : Ordering := Id.run do
  let mut start := 0
  for (order, size) in blocks do
    if start ≥ n then break
    let stop := start + min size (n - start)
    let d := order.compareOn x y start stop
    if d != .eq then return d
    start := stop
  let d := rest.compareOn x y start n
  if d != .eq then return d
  return BaseOrder.lex.compareOn x y 0 n

/-- Comparison of two exponent vectors of equal length in the chosen order;
it agrees with `MonomialTable.compare` on the interned monomials. -/
def TermOrder.compareExponents (order : TermOrder) (x y : Array Nat) : Ordering :=
  let get := fun (v : Array Nat) i => v[i]!
  match order with
  | .lex => BaseOrder.lex.compareOn (get x) (get y) 0 x.size
  | .grlex => BaseOrder.grlex.compareOn (get x) (get y) 0 x.size
  | .grevlex => BaseOrder.grevlex.compareOn (get x) (get y) 0 x.size
  | .block blocks rest _ => compareBlocksOn blocks rest x.size (get x) (get y)

namespace MonomialTable

private def metaWord (bytes : @& ByteArray) (index : Nat) : UInt64 :=
  Packed.read64 bytes (index*8)

@[inline] private def reserve (arity : Nat) : Nat :=
  if arity > 0 && arity ≤ 4096 then arity * 4 + 28 else 0

@[inline] private def workspaceBytes (table : @& MonomialTable) : Nat :=
  max table.workspace.size (if table.count == 0 then 0 else reserve table.arity)

/-- Packed arenas plus a common workspace reservation in both backends. The
reservation begins with the first monomial and remains after a failed operation,
even if the physical workspace must be recreated. -/
@[inline] def bytes (table : @& MonomialTable) : Nat :=
  table.exponents.size + table.metadata.size + table.workspaceBytes + table.index.bytes

@[inline] private def shape (table : @& MonomialTable) : Bool :=
  table.exponents.size == table.count * table.arity * table.width.bytes &&
    table.metadata.size == table.count * 24 && table.index.shape table.count

private def push64 (bytes : ByteArray) (value : UInt64) : ByteArray :=
  Packed.push .u32 (Packed.push .u32 bytes (value &&& 0xffffffff)) (value >>> 32)

/-- Read one exponent; callers must supply valid identifiers and variable indices. -/
@[inline] def exponent (table : @& MonomialTable) (id coordinate : Nat) : UInt64 :=
  Packed.read table.width table.exponents (id * table.arity + coordinate)

/-- Cached total degree. -/
@[inline] def degree (table : @& MonomialTable) (id : Nat) : Nat :=
  (metaWord table.metadata (3 * id)).toNat

/-- Cached support mask. A failed subset test disproves divisibility. -/
@[inline] def mask (table : @& MonomialTable) (id : Nat) : UInt64 :=
  metaWord table.metadata (3 * id + 1)

/-- Cached hash, independent of the selected exponent width. -/
@[inline] def hashAt (table : @& MonomialTable) (id : Nat) : UInt64 :=
  metaWord table.metadata (3 * id + 2)

/-- Decode only at an interchange boundary. Hot operations read packed exponents. -/
def exponentsAt (table : MonomialTable) (id : Nat) : Array Nat :=
  (Array.range table.arity).map fun i => (table.exponent id i).toNat

/-- Exact divisibility after the cheap degree and support-mask filters. -/
def divides (table : @& MonomialTable) (a b : Nat) : Bool := Id.run do
  if a ≥ table.count || b ≥ table.count then return false
  if table.degree a > table.degree b || table.mask a &&& table.mask b != table.mask a then
    return false
  if let some result := Native.Monomial.divides table.width.bytes.toUInt8 table.arity a b table.exponents then
    return result
  for i in [:table.arity] do
    if table.exponent a i > table.exponent b i then return false
  return true

/-- Direct packed comparison in the chosen global order. Columns use its
decreasing order, while identifiers retain insertion order. -/
def compare (table : @& MonomialTable) (order : TermOrder) (a b : Nat) : Ordering := Id.run do
  if a == b then return .eq
  if let .block blocks rest _ := order then
    return TermOrder.compareBlocksOn blocks rest table.arity
      (fun i => (table.exponent a i).toNat) (fun i => (table.exponent b i).toNat)
  if order != .lex then
    let d := Ord.compare (table.degree a) (table.degree b)
    if d != .eq then return d
  if let some result := Native.Monomial.compare (order == .grevlex)
      table.width.bytes.toUInt8 table.arity a b table.exponents then return result
  for k in [:table.arity] do
    let i := if order == .grevlex then table.arity - 1 - k else k
    let x := table.exponent a i
    let y := table.exponent b i
    if x != y then
      return if order == .grevlex then Ord.compare y x else Ord.compare x y
  return .eq

private def equal (table : @& MonomialTable) (id : Nat) (values : @& Array UInt64) : Bool := Id.run do
  for i in [:table.arity] do
    if table.exponent id i != values[i]! then return false
  return true

private def widen (table : MonomialTable) (width : Width) : MonomialTable := Id.run do
  let mut exponents := ByteArray.emptyWithCapacity (table.count * table.arity * width.bytes)
  for id in [:table.count] do
    for i in [:table.arity] do
      exponents := Packed.push width exponents (table.exponent id i)
  return { table with width, exponents }

/-- Shared checked append for array and packed-coordinate interning. -/
@[specialize] private def append (table : MonomialTable) (width : Width)
    (degree mask hash : UInt64) (coordinate : Nat → UInt64)
    (work maxCount maxBytes maxWork : Nat) : InternResult := Id.run do
  if table.count ≥ maxCount then return ⟨.error ⟨.monomials, work⟩, table⟩
  if table.count + 1 > 4294967295 then return ⟨.error ⟨.index, work⟩, table⟩
  let size := (table.count + 1) * table.arity * width.bytes + (table.count + 1) * 24
  let peak := size + max table.workspace.size (reserve table.arity) + table.index.peak table.count +
    if width != table.width then table.exponents.size else 0
  if peak > maxBytes then return ⟨.error ⟨.packedBytes, work⟩, table⟩
  if peak ≥ USize.size then return ⟨.error ⟨.address, work⟩, table⟩
  let work := work + table.arity + table.index.work table.count +
    if width != table.width then table.count * table.arity else 0
  if work > maxWork then return ⟨.error ⟨.work, maxWork⟩, table⟩
  let table := if width == table.width then table else table.widen width
  let id := table.count
  let arity := table.arity
  let exponents := table.exponents
  let metadata := table.metadata
  let index := table.index
  -- Move mutable payloads out before growing them. The hash accessor borrows
  -- metadata only during reindexing, before its own append.
  let table := { table with exponents := {}, metadata := {}, index := {} }
  let index := index.insert id hash (fun i => metaWord metadata (3*i+2))
  let metadata := push64 (push64 (push64 metadata degree) mask) hash
  let mut exponents := exponents
  for i in [:arity] do exponents := Packed.push width exponents (coordinate i)
  return ⟨.ok id, { table with exponents, metadata, index, count := id + 1, work }⟩

/-- Hash-cons exponents with checked widening and exact collision handling.
The byte allowance bounds both old and new arenas during re-encoding, excluding
hash-table/array headers. The count allowance is checked before append. -/
def internOwned (table : MonomialTable) (values : Array UInt64)
    (maxCount maxBytes : Nat) (maxWork : Nat := 100000000) :
    InternResult := Id.run do
  if values.size != table.arity then return ⟨.error ⟨.arity, table.work⟩, table⟩
  if !table.shape then return ⟨.error ⟨.storage, table.work⟩, table⟩
  let mut work := table.work + values.size
  if work > maxWork then return ⟨.error ⟨.work, maxWork⟩, table⟩
  if table.bytes > maxBytes then return ⟨.error ⟨.packedBytes, work⟩, table⟩
  let mut width := table.width
  let mut degree : Nat := 0
  let mut mask : UInt64 := 0
  let mut hash : UInt64 := 0
  for i in [:values.size] do
    let x := values[i]!
    -- `> 0xffffffff` avoids per-visit Nat-literal parsing (lean4#16007).
    if x > 4294967295 then return ⟨.error ⟨.exponent, work⟩, table⟩
    if x > 65535 then width := .u32
    else if x > 255 && width == .u8 then width := .u16
    degree := degree + x.toNat
    if x != 0 then mask := mask ||| ((1 : UInt64) <<< (i % 64).toUInt64)
    hash := hash + x * Native.Monomial.hashWeight i
  if degree ≥ 2 ^ 64 then return ⟨.error ⟨.degree, work⟩, table⟩
  if table.hashBits < 64 then hash := hash &&& (((1 : UInt64) <<< table.hashBits.toUInt64) - 1)
  let key := MonomialIndex.tag hash
  let mut pos := table.index.home hash
  let mut link := table.index.entry pos
  for _ in [:table.count] do
    if link == 0 then break
    let id := link - 1
    work := work + 1
    if work > maxWork then return ⟨.error ⟨.work, maxWork⟩, table⟩
    if id ≥ table.count then return ⟨.error ⟨.storage, work⟩, table⟩
    let stored := table.index.tagAt pos
    pos := table.index.succ pos
    link := table.index.entry pos
    if stored != key then continue
    work := work + table.arity
    if work > maxWork then return ⟨.error ⟨.work, maxWork⟩, table⟩
    if id ≥ table.count then return ⟨.error ⟨.storage, work⟩, table⟩
    if table.equal id values then return ⟨.ok id, { table with work }⟩
  if link != 0 then return ⟨.error ⟨.storage, work⟩, table⟩
  return append table width degree.toUInt64 mask hash (fun i => values[i]!)
    work maxCount maxBytes maxWork

/-- Non-resumable convenience projection. Performance-sensitive callers use
`internOwned` and install its returned table before inspecting the status. -/
def intern (table : MonomialTable) (values : Array UInt64)
    (maxCount maxBytes : Nat) (maxWork : Nat := 100000000) :
    Except MonomialFailure (Nat × MonomialTable) :=
  let outcome := internOwned table values maxCount maxBytes maxWork
  outcome.result.map fun id => (id, outcome.table)

/-- `internOwned` of the `k`-th packed `u32` vector of `arity` coordinates of
`exps`: the reference for `internPacked`. -/
@[expose, export lean_hex_groebner_intern_packed_portable]
def internPackedPortable (table : MonomialTable) (exps : ByteArray) (arity k : Nat)
    (maxCount maxBytes maxWork : Nat) : InternResult :=
  table.internOwned ((Array.range arity).map fun v => Packed.read .u32 exps (k * arity + v))
    maxCount maxBytes maxWork

/-- Native `internPackedPortable` (`ffi/monomial_hit.c`): a hit, or an append
that neither widens the arena nor grows the index, is computed directly; every
other input reaches the reference. Borrows `exps`. -/
@[expose, extern "lean_hex_groebner_intern_packed"]
def internPacked (table : MonomialTable) (exps : @& ByteArray) (arity k : Nat)
    (maxCount maxBytes maxWork : Nat) : InternResult :=
  internPackedPortable table exps arity k maxCount maxBytes maxWork

/-- Checked LCM, product or quotient on stable identifiers. For quotient,
the first argument is the dividend; a nondivisor is an explicit error. -/
inductive Operation where
  | lcm | product | quotient
  deriving BEq

/-- Perform a packed exponent operation and intern its result. -/
private def combinePortable (table : MonomialTable) (operation : Operation) (a b : Nat)
    (maxCount maxBytes maxWork work : Nat) : InternResult := Id.run do
  let mut values := Array.emptyWithCapacity table.arity
  for i in [:table.arity] do
    let x := table.exponent a i
    let y := table.exponent b i
    -- Packed coordinates are at most 2^32-1, so their UInt64 sum cannot wrap.
    if operation == .product && x + y > 4294967295 then
      return ⟨.error ⟨.exponent, work⟩, table⟩
    if operation == .quotient && y > x then
      return ⟨.error ⟨.exponent, work⟩, table⟩
    let z := match operation with
      | .lcm => max x y
      | .product => x + y
      | .quotient => x - y
    values := values.push z
  return { table with work }.internOwned values maxCount maxBytes maxWork

private def zeros (size : Nat) : ByteArray := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity size
  for _ in [:size] do bytes := bytes.push 0
  return bytes

private def combinePacked (table : MonomialTable) (operation : Operation) (a b : Nat)
    (maxCount maxBytes maxWork initialWork : Nat) : InternResult := Id.run do
  let mut work := initialWork
  let size := table.arity * 4 + 28
  let workspace := if table.workspace.size == size then table.workspace else zeros size
  -- Move the reusable buffer out before the native call, preserving ownership.
  let table := { table with workspace := {} }
  let code : UInt8 := match operation with | .lcm => 0 | .product => 1 | .quotient => 2
  let some prepared := Native.Monomial.prepare code table.width.bytes.toUInt8 table.arity.toUInt64
      table.count.toUInt64 a.toUInt64 b.toUInt64 table.exponents workspace
    | return ⟨.error ⟨.exponent, work⟩, table⟩
  -- Product metadata combines the two immutable cached rows. For reduced
  -- hash widths, retain the full prepared hash so workspace bytes still agree.
  -- The table contract requires API-produced degree/mask/hash metadata.
  let prepared := if operation == .product then Id.run do
    let degree := metaWord table.metadata (3*a) + metaWord table.metadata (3*b)
    let mask := table.mask a ||| table.mask b
    let prepared := Native.write prepared 8 (table.arity*4) degree.toNat
    let prepared := Native.write prepared 8 (table.arity*4+8) mask.toNat
    return if table.hashBits == 64 then
      Native.write prepared 8 (table.arity*4+16) (table.hashAt a+table.hashAt b).toNat
    else prepared
  else prepared
  -- Match the portable call's state when entering its intern operation.
  let table := { table with work }
  work := work + table.arity
  if work > maxWork then return ⟨.error ⟨.work, maxWork⟩, { table with workspace := prepared }⟩
  let degree := Packed.read64 prepared (table.arity * 4)
  let mask := Packed.read64 prepared ((table.arity + 2) * 4)
  let mut hash := Packed.read64 prepared ((table.arity + 4) * 4)
  let largest := Packed.read .u32 prepared (table.arity + 6)
  let width := if largest > 65535 then Width.u32 else
    if largest > 255 && table.width == .u8 then Width.u16 else table.width
  if table.hashBits < 64 then hash := hash &&& (((1 : UInt64) <<< table.hashBits.toUInt64) - 1)
  let key := MonomialIndex.tag hash
  let mut pos := table.index.home hash
  let mut missed := false
  let mut remaining := table.count + 1
  for _ in [:table.count+1] do
    let quantum := min remaining (4096 / table.arity)
    let found := Native.Monomial.search table.width.bytes.toUInt8 table.arity.toUInt64
      table.count.toUInt64 key pos.toUInt64 quantum.toUInt64 table.exponents
      table.index.slots prepared (maxWork-work)
    work := work + found.work
    if found.status == 1 then return ⟨.ok found.id, { table with work, workspace := prepared }⟩
    if found.status == 2 then
      missed := true
      break
    if found.status == 3 then return ⟨.error ⟨.work, maxWork⟩, { table with workspace := prepared }⟩
    if found.status == 4 then return ⟨.error ⟨.storage, work⟩, { table with workspace := prepared }⟩
    pos := found.pos
    remaining := remaining - quantum
    if remaining == 0 then break
  if !missed then return ⟨.error ⟨.storage, work⟩, { table with workspace := prepared }⟩
  return append { table with workspace := prepared } width degree mask hash
    (fun i => Packed.read .u32 prepared i) work maxCount maxBytes maxWork

/-- Portable packed operation used after a bounded native attempt defers. -/
def packedReference (table : MonomialTable) (operation : Operation) (a b : Nat)
    (maxCount maxBytes maxWork work : Nat) : InternResult :=
  combinePacked table operation a b maxCount maxBytes maxWork work

/-- Packed native preparation and exact comparison for arities 1 through 4096.
Larger arities, zero variables and `native := false` retain the portable
coordinate-array route. A bounded workspace reservation is counted in both backends alongside the
arenas; exponent/degree overflow and collision handling remain exact. -/
def combineReference (table : MonomialTable) (operation : Operation) (a b : Nat)
    (maxCount maxBytes : Nat) (maxWork : Nat := 100000000) (native := true) : InternResult :=
  if a ≥ table.count || b ≥ table.count then ⟨.error ⟨.index, table.work⟩, table⟩ else
  if !table.shape then ⟨.error ⟨.storage, table.work⟩, table⟩ else
  let work := table.work + table.arity
  if work > maxWork then ⟨.error ⟨.work, maxWork⟩, table⟩ else
  if table.bytes > maxBytes then ⟨.error ⟨.packedBytes, work⟩, table⟩ else
  if table.bytes ≥ USize.size then ⟨.error ⟨.address, work⟩, table⟩ else
  if native && table.arity > 0 && table.arity ≤ 4096 && table.count ≤ 4294967295 then
    packedReference table operation a b maxCount maxBytes maxWork work
  else combinePortable table operation a b maxCount maxBytes maxWork work

/-- A native attempt either completes the exact operation or returns its
unchanged input. Deferred reference work begins after the native call returns. -/
inductive Attempt where
  | accepted (result : InternResult)
  | deferred (table : MonomialTable)

/-- Portable model of the bounded native fast path. Eligibility is deliberately
restricted to successful operations whose complete reference state fits the
same exponent width, index capacity and bounded work quantum. -/
@[expose] def attemptPortable (table : MonomialTable) (operation : Operation) (a b : Nat)
    (maxCount maxBytes maxWork : Nat) (native : Bool) : Attempt := Id.run do
  let small := fun n : Nat => n < USize.size / 2
  let shape := table.exponents.size == table.count * table.arity * table.width.bytes &&
    table.metadata.size == table.count * 24 && table.index.shape table.count
  if !native || !small table.arity || !small table.count || !small table.hashBits ||
      !small table.work || !small a || !small b || !small maxBytes || !small maxWork ||
      table.arity == 0 || table.arity > 2047 || table.count == 0 || table.count > 4294967295 ||
      table.hashBits > 64 || a ≥ table.count || b ≥ table.count || !shape ||
      table.work + table.arity > maxWork || table.bytes > maxBytes ||
      table.bytes + 1 ≥ USize.size then return .deferred table
  let outcome := table.combineReference operation a b maxCount maxBytes maxWork true
  match outcome.result with
  | .error _ => return .deferred table
  | .ok _ =>
    if outcome.table.width != table.width ||
        outcome.table.index.slots.size != table.index.slots.size ||
        outcome.table.work - (table.work + table.arity) > 4096 ||
        (outcome.table.count != table.count &&
          (!small maxCount || outcome.table.bytes + 1 ≥ USize.size)) then
      return .deferred table
    return .accepted outcome

/-- The reference model accepts exactly its reference outcome or defers the
unchanged table. Native conformance separately checks the C provider. -/
theorem attemptPortable_spec (table : MonomialTable) (operation : Operation) (a b : Nat)
    (maxCount maxBytes maxWork : Nat) (native : Bool) :
    match attemptPortable table operation a b maxCount maxBytes maxWork native with
    | .accepted result => result = table.combineReference operation a b maxCount maxBytes maxWork true
    | .deferred returned => returned = table := by
  unfold attemptPortable
  simp only [Id.run, pure]
  split <;> rename_i h
  all_goals
    repeat' first | split at h | (cases h <;> rfl)

/-- Bounded native validation, exact lookup and insertion. All unsupported cases
return the original table for the caller's ordinary Lean reference computation. -/
@[extern "lean_hex_groebner_combine_owned"]
def attempt (table : MonomialTable) (operation : Operation) (a b : Nat)
    (maxCount maxBytes maxWork : Nat) (native : Bool) : Attempt :=
  attemptPortable table operation a b maxCount maxBytes maxWork native

/-- Ownership-preserving operation with bounded native attempts and explicit
portable fallback outside the native frame. -/
def combineOwned (table : MonomialTable) (operation : Operation) (a b : Nat)
    (maxCount maxBytes : Nat) (maxWork : Nat := 100000000) (native := true) : InternResult :=
  if !native then table.combineReference operation a b maxCount maxBytes maxWork false else
  match attempt table operation a b maxCount maxBytes maxWork true with
  | .accepted result => result
  | .deferred table => table.combineReference operation a b maxCount maxBytes maxWork native

/-- The executable wrapper retains the complete reference state and failure
contract. This proves the pure model; native provider equality is tested. -/
theorem combineOwned_spec (table : MonomialTable) (operation : Operation) (a b : Nat)
    (maxCount maxBytes maxWork : Nat) (native : Bool) :
    combineOwned table operation a b maxCount maxBytes maxWork native =
      table.combineReference operation a b maxCount maxBytes maxWork native := by
  cases native with
  | false => rfl
  | true =>
    change (match attempt table operation a b maxCount maxBytes maxWork true with
      | .accepted result => result
      | .deferred returned => returned.combineReference operation a b maxCount maxBytes maxWork true) = _
    have contract := attemptPortable_spec table operation a b maxCount maxBytes maxWork true
    change (match attempt table operation a b maxCount maxBytes maxWork true with
      | .accepted result => result = table.combineReference operation a b maxCount maxBytes maxWork true
      | .deferred returned => returned = table) at contract
    cases h : attempt table operation a b maxCount maxBytes maxWork true with
    | accepted result => simpa only [h] using contract
    | deferred returned =>
      have eq : returned = table := by simpa only [h] using contract
      simp only [eq]

/-- info: 'Hex.Groebner.MonomialTable.combineOwned_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms combineOwned_spec

/-- A native attempt as one flat object of two fields: the returned table and
`code`, which is zero for a refused attempt and otherwise one more than the
identifier of the exact result. -/
structure Hit where
  table : MonomialTable
  code : Nat

/-- Portable model of `hit`: an accepted successful attempt, or the unchanged
table. -/
@[expose] def hitPortable (table : MonomialTable) (operation : Operation) (a b : Nat)
    (maxCount maxBytes maxWork : Nat) (native : Bool) : Hit :=
  match attemptPortable table operation a b maxCount maxBytes maxWork native with
  | .accepted ⟨.ok id, returned⟩ => ⟨returned, id+1⟩
  | _ => ⟨table, 0⟩

/-- `attempt` without its nested result objects. -/
@[extern "lean_hex_groebner_combine_hit"]
def hit (table : MonomialTable) (operation : Operation) (a b : Nat)
    (maxCount maxBytes maxWork : Nat) (native : Bool) : Hit :=
  hitPortable table operation a b maxCount maxBytes maxWork native

/-- `hit` on the returned table of `h` with first operand `h.code - 1`; the
native implementation reuses the cell of `h` for the result. -/
@[expose, extern "lean_hex_groebner_combine_next"]
def Hit.next (h : Hit) (operation : Operation) (b : Nat) (maxCount maxBytes maxWork : Nat)
    (native : Bool) : Hit :=
  hit h.table operation (h.code - 1) b maxCount maxBytes maxWork native

/-- Compiled `combineOwned` (`combineOwned_eq_combineFlat`), through `hit`. -/
@[expose, inline] def combineFlat (table : MonomialTable) (operation : Operation) (a b : Nat)
    (maxCount maxBytes : Nat) (maxWork : Nat := 100000000) (native := true) : InternResult :=
  if !native then table.combineReference operation a b maxCount maxBytes maxWork false else
  let h := hit table operation a b maxCount maxBytes maxWork true
  if h.code != 0 then ⟨.ok (h.code-1), h.table⟩
  else h.table.combineReference operation a b maxCount maxBytes maxWork true

/-- An accepted `hitPortable` is the reference result; a refused one returns
the unchanged table. -/
theorem hitPortable_spec (table : MonomialTable) (operation : Operation) (a b : Nat)
    (maxCount maxBytes maxWork : Nat) :
    ∀ h, hitPortable table operation a b maxCount maxBytes maxWork true = h →
    (h.code ≠ 0 →
      (⟨.ok (h.code-1), h.table⟩ : InternResult) =
        table.combineReference operation a b maxCount maxBytes maxWork true) ∧
    (h.code = 0 → h.table = table) := by
  intro h e
  subst e
  have contract := attemptPortable_spec table operation a b maxCount maxBytes maxWork true
  unfold hitPortable
  revert contract
  cases table.attemptPortable operation a b maxCount maxBytes maxWork true with
  | deferred returned => intro _; exact ⟨fun h => (nomatch h), fun _ => rfl⟩
  | accepted result =>
    obtain ⟨r, returned⟩ := result
    cases r with
    | error e => intro _; exact ⟨fun h => (nomatch h), fun _ => rfl⟩
    | ok id => intro contract; exact ⟨fun _ => contract, fun h => (nomatch h)⟩

@[csimp] theorem combineOwned_eq_combineFlat : @combineOwned = @combineFlat := by
  funext table operation a b maxCount maxBytes maxWork native
  rw [combineOwned_spec]
  cases native with
  | false => rfl
  | true =>
    obtain ⟨hy, hn⟩ := hitPortable_spec table operation a b maxCount maxBytes maxWork
      (hit table operation a b maxCount maxBytes maxWork true) rfl
    simp only [combineFlat, Bool.not_true, Bool.false_eq_true, ite_false]
    split
    · rename_i hacc; exact (hy (by simpa using hacc)).symm
    · rename_i hacc; rw [hn (by simpa using hacc)]

/-- Reference multiplication of a bounded support slice by one interned monomial.
Input identifiers use little-endian UInt32 storage. A failure retains exactly the
same charged table prefix as the corresponding scalar operations. -/
@[expose]
def productsReference (table : MonomialTable) (support : ByteArray)
    (monomial start count maxCount maxBytes maxWork : Nat) (native : Bool) : ProductResult := Id.run do
  let stop := min (support.size / 4) (start+count)
  let mut table := table
  let mut output := ByteArray.emptyWithCapacity ((stop-start)*4)
  for i in [start:stop] do
    let next := table.combineOwned .product (Packed.read .u32 support i).toNat monomial
      maxCount maxBytes maxWork native
    table := next.table
    match next.result with
    | .error failure => return ⟨.error failure,table⟩
    | .ok id => output := Packed.push .u32 output id.toUInt64
  return ⟨.ok output,table⟩

/-- A batch either returns its complete successful scalar result or leaves the
owned table unchanged for ordinary Lean fallback. -/
inductive ProductAttempt where
  | accepted (result : ProductResult)
  | deferred (table : MonomialTable)

/-- The most identifiers one native product batch returns. A multiplied support
is normally one batch. -/
@[expose] def productTerms : Nat := 65536

/-- The most work units one native product batch charges. -/
@[expose] def productQuantum : Nat := 4194304

/-- A bounded batch may look up or insert stable identifiers without rehashing
or widening. All input identifiers belong to the initial table, at most
`productTerms` are returned, and all charged visits and insertions fit within
`productQuantum` units. -/
@[expose] def productsAttemptPortable (table : MonomialTable) (support : ByteArray)
    (monomial start count maxCount maxBytes maxWork : Nat) (native : Bool) : ProductAttempt := Id.run do
  let small := fun n : Nat => n < USize.size / 2
  let stop := min (support.size / 4) (start+count)
  let shape := table.exponents.size == table.count * table.arity * table.width.bytes &&
    table.metadata.size == table.count * 24 && table.index.shape table.count
  if !native || !small table.arity || !small table.count || !small table.hashBits ||
      !small table.work || !small monomial || !small start || !small count ||
      !small maxBytes || !small maxWork || table.arity == 0 || table.arity > 2047 ||
      table.count == 0 || table.count > 4294967295 || table.hashBits > 64 ||
      monomial ≥ table.count || start ≥ stop || stop-start > productTerms || !shape ||
      table.work > maxWork || table.bytes > maxBytes then return .deferred table
  if !(List.range (stop-start)).all (fun i =>
      (Packed.read .u32 support (start+i)).toNat < table.count) then return .deferred table
  let outcome := table.productsReference support monomial start count maxCount maxBytes maxWork true
  match outcome.result with
  | .error _ => return .deferred table
  | .ok _ =>
    if outcome.table.width != table.width ||
        outcome.table.index.slots.size != table.index.slots.size ||
        outcome.table.count > 4294967295 || outcome.table.work-table.work > productQuantum ||
        (outcome.table.count != table.count &&
          (!small maxCount || outcome.table.bytes+1 ≥ USize.size)) then
      return .deferred table
    return .accepted outcome

/-- The pure attempt completes the scalar result or preserves its input. -/
theorem productsAttemptPortable_spec (table : MonomialTable) (support : ByteArray)
    (monomial start count maxCount maxBytes maxWork : Nat) (native : Bool) :
    match productsAttemptPortable table support monomial start count maxCount maxBytes maxWork native with
    | .accepted result => result = table.productsReference support monomial start count maxCount maxBytes maxWork true
    | .deferred returned => returned = table := by
  unfold productsAttemptPortable
  simp only [Id.run, pure]
  split <;> rename_i h
  all_goals
    repeat' first | split at h | (cases h <;> rfl)

/-- Bounded lookup/insertion batch. The native ABI consumes the eight-object
field table (trailing Width byte), borrows little-endian UInt32 support ids,
and returns the complete scalar result or the unchanged owned table. Planning
uses bounded private scratch; success acquires each arena once, preserving
shared snapshots and support aliases. Unsupported widths, index growth, limits
or slices defer before publishing any mutation. -/
@[expose, extern "lean_hex_monomial_products_attempt"]
def productsAttempt (table : MonomialTable) (support : @& ByteArray)
    (monomial start count maxCount maxBytes maxWork : Nat) (native : Bool) : ProductAttempt :=
  productsAttemptPortable table support monomial start count maxCount maxBytes maxWork native

/-- Multiply a support slice with portable work outside the native frame. -/
@[expose] def productsWith (table : MonomialTable) (support : ByteArray)
    (monomial start count maxCount maxBytes maxWork : Nat) (native : Bool) : ProductResult :=
  if !native then productsReference table support monomial start count maxCount maxBytes maxWork false
  else match productsAttempt table support monomial start count maxCount maxBytes maxWork true with
    | .accepted result => result
    | .deferred returned => returned.productsReference support monomial start count maxCount maxBytes maxWork true

/-- The wrapper preserves the scalar result and complete failure state.
Agreement of the C provider with its pure attempt model is tested separately. -/
theorem productsWith_spec (table : MonomialTable) (support : ByteArray)
    (monomial start count maxCount maxBytes maxWork : Nat) (native : Bool) :
    productsWith table support monomial start count maxCount maxBytes maxWork native =
      productsReference table support monomial start count maxCount maxBytes maxWork native := by
  cases native with
  | false => rfl
  | true =>
    change (match productsAttempt table support monomial start count maxCount maxBytes maxWork true with
      | .accepted result => result
      | .deferred returned => returned.productsReference support monomial start count maxCount maxBytes maxWork true) = _
    have contract := productsAttemptPortable_spec table support monomial start count maxCount maxBytes maxWork true
    change (match productsAttempt table support monomial start count maxCount maxBytes maxWork true with
      | .accepted result => result = table.productsReference support monomial start count maxCount maxBytes maxWork true
      | .deferred returned => returned = table) at contract
    cases h : productsAttempt table support monomial start count maxCount maxBytes maxWork true with
    | accepted result => simpa only [h] using contract
    | deferred returned =>
      have eq : returned = table := by simpa only [h] using contract
      simp only [eq]

/-- A native product batch as one flat object: the returned table and the
product identifiers, empty for a deferred batch. -/
structure ProductHit where
  table : MonomialTable
  output : ByteArray

/-- Portable model of `productsHit`: an accepted nonempty batch, or the
unchanged table with no identifiers. -/
@[expose] def productsHitPortable (table : MonomialTable) (support : ByteArray)
    (monomial start count maxCount maxBytes maxWork : Nat) : ProductHit :=
  match productsAttemptPortable table support monomial start count maxCount maxBytes maxWork true with
  | .accepted ⟨.ok output, returned⟩ => if output.size = 0 then ⟨table, .empty⟩ else ⟨returned, output⟩
  | _ => ⟨table, .empty⟩

/-- `productsAttempt` without its nested result objects. -/
@[extern "lean_hex_monomial_products_hit"]
def productsHit (table : MonomialTable) (support : @& ByteArray)
    (monomial start count maxCount maxBytes maxWork : Nat) : ProductHit :=
  productsHitPortable table support monomial start count maxCount maxBytes maxWork

/-- A nonempty `productsHit` batch is the reference result; an empty one
returns the unchanged table. -/
theorem productsHit_spec (table : MonomialTable) (support : ByteArray)
    (monomial start count maxCount maxBytes maxWork : Nat) :
    ∀ h, productsHit table support monomial start count maxCount maxBytes maxWork = h →
    (h.output.size ≠ 0 →
      (⟨.ok h.output, h.table⟩ : ProductResult) =
        table.productsReference support monomial start count maxCount maxBytes maxWork true) ∧
    (h.output.size = 0 → h.table = table) := by
  intro h e
  subst e
  have contract := productsAttemptPortable_spec table support monomial start count maxCount maxBytes
    maxWork true
  unfold productsHit productsHitPortable
  split
  · rename_i output returned heq
    rw [heq] at contract
    split
    · exact ⟨fun h => absurd ByteArray.size_empty h, fun _ => rfl⟩
    · exact ⟨fun _ => contract, fun h => absurd h ‹_›⟩
  · exact ⟨fun h => absurd ByteArray.size_empty h, fun _ => rfl⟩

/-- Merge the decreasing runs `source[left:middle]` and `source[right:stop]` into
`destination[out:stop]`, preferring the left run on ties. Explicit arguments
replace the `for` loop's tuple of mutable state. -/
@[expose] def mergeRuns (table : @& MonomialTable) (order : TermOrder) (source : @& Array Nat)
    (middle stop : Nat) (destination : Array Nat) (left right out : Nat) : Array Nat :=
  if out < stop then
    if left < middle && (right ≥ stop || table.compare order source[left]! source[right]! != .lt) then
      mergeRuns table order source middle stop (destination.set! out source[left]!) (left+1) right (out+1)
    else
      mergeRuns table order source middle stop (destination.set! out source[right]!) left (right+1) (out+1)
  else destination
termination_by stop - out

/-- Bottom-up stable merge sort of identifiers into decreasing order. It never
allocates exponent vectors. This is the reference for `sortAttempt`. -/
@[expose] def sortPortable (table : MonomialTable) (order : TermOrder) (ids : Array Nat) :
    Array Nat := Id.run do
  let mut source := ids
  let mut destination := Array.replicate ids.size 0
  let mut width := 1
  for _ in [:ids.size.log2 + 1] do
    if width ≥ ids.size then break
    for block in [:((ids.size + 2 * width - 1) / (2 * width))] do
      let start := block * 2 * width
      let middle := min (start + width) ids.size
      let stop := min (start + 2 * width) ids.size
      destination := mergeRuns table order source middle stop destination start middle start
    let old := source
    source := destination
    destination := old
    width := width * 2
  return source

/-- Inputs of the native sort: a lex, grlex or grevlex order, at most 4096
variables and 2^32 - 1 monomials, a well-shaped arena and at most 2^22 valid
identifiers with `ids.size * (arity + 1) ≤ 2^27`. Then every comparison of
`compare` is the cached degree followed by one packed comparison of at most
`arity` coordinates, so one native call reads at most about `2^27 · 23`
coordinates. -/
@[expose] def sortAdmits (table : @& MonomialTable) (order : @& TermOrder) (ids : @& Array Nat) :
    Bool :=
  (match order with | .block .. => false | _ => true) &&
    table.arity ≤ 4096 && table.count ≤ 4294967295 && ids.size ≤ 4194304 &&
    ids.size * (table.arity + 1) ≤ 134217728 &&
    table.exponents.size == table.count * table.arity * table.width.bytes &&
    table.metadata.size == table.count * 24 && ids.all (· < table.count)

/-- Bounded native stable sort into decreasing order. Admitted inputs are sorted
by packed keys of the cached degree and exponents, ties keeping input order;
every other input returns `none` for the portable merge sort. The table, order
and identifiers are borrowed; the result is a fresh array. -/
@[expose, extern "lean_hex_groebner_sort_ids"]
def sortAttempt (table : @& MonomialTable) (order : @& TermOrder) (ids : @& Array Nat) :
    Option (Array Nat) :=
  if sortAdmits table order ids then some (sortPortable table order ids) else none

/-- Stable decreasing sort, natively when admitted. -/
@[expose] def sortDescending (table : MonomialTable) (order : TermOrder) (ids : Array Nat) :
    Array Nat :=
  match sortAttempt table order ids with
  | some sorted => sorted
  | none => sortPortable table order ids

/-- The native attempt only selects a provider for the portable merge sort.
Agreement of the C provider with `sortAttempt` is tested separately. -/
theorem sortDescending_eq (table : MonomialTable) (order : TermOrder) (ids : Array Nat) :
    sortDescending table order ids = sortPortable table order ids := by
  unfold sortDescending sortAttempt
  split <;> rename_i h <;> split at h <;> simp_all

/-- Convenience projection of the ownership-preserving monomial operation. -/
def combine (table : MonomialTable) (operation : Operation) (a b : Nat)
    (maxCount maxBytes : Nat) (maxWork : Nat := 100000000) :
    Except MonomialFailure (Nat × MonomialTable) :=
  let outcome := combineOwned table operation a b maxCount maxBytes maxWork
  outcome.result.map fun id => (id, outcome.table)

end MonomialTable
end Hex.Groebner
