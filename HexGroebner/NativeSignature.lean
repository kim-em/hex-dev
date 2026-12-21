/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Native

@[expose] public section

/-! Bounded native frames of signature-based F4: ordered elimination of the
rows of one round (F4-RB). Each frame has a portable Lean reference, which is
the definition of its result; the native implementation in
`ffi/signature.h` returns the same value. -/

namespace Hex.Groebner.Native.Signature

/-- Row modes of ordered elimination. -/
abbrev reducerMode : UInt8 := 0
abbrev selectedMode : UInt8 := 1
abbrev duplicateMode : UInt8 := 2

/-- Row outcomes of ordered elimination. -/
abbrev zeroKind : UInt8 := 0
abbrev installedKind : UInt8 := 1
abbrev reducedKind : UInt8 := 2
abbrev skippedKind : UInt8 := 3

/-- One bounded call of ordered elimination. `kinds` has one byte per processed
row `start ≤ r < next`; each row of kind `installed` or `reduced` contributes
one monic pivot to `columns`/`values`, in row order. Status 1 is success and 0
rejects invalid input, returning no rows. `subs` counts the multiply-adds of
the pivot applications as msolve's signature F4 counts them (`nsubs` in
`src/neogb/sigf4.c`): each applied pivot's entries, its leading entry included,
times the rows applying it. `stop` is `0` while `subs` stays within the call's
bound `cap`; once a band, or a single row, takes it past `cap`, the call ends
after that band and `stop` is the row after the band's first row: msolve tests
its bound before each row, and charges a band at its first row. -/
structure Step where
  kinds : ByteArray := {}
  columns : Array ByteArray := #[]
  values : Array ByteArray := #[]
  next : Nat := 0
  work : Nat := 0
  reductions : Nat := 0
  subs : Nat := 0
  stop : Nat := 0
  status : UInt8 := 0
  deriving Inhabited

/-- Admission bounds of one frame: at most `2^20` columns and `2^24` rows and pivots. -/
def admitted (columns rows pivots : Nat) : Bool :=
  columns ≤ 1048576 && rows ≤ 16777216 && pivots ≤ 16777216

/-- Whether a packed row is canonical: u32 columns strictly increasing below
`columns` and nonzero residues below `p` of width `w`. -/
def canonical (p w columns : Nat) (cs vs : @& ByteArray) : Bool := Id.run do
  let n := cs.size / 4
  if cs.size % 4 != 0 || vs.size != n * w then return false
  let mut previous := 0
  for i in [:n] do
    let c := read cs 4 (4*i)
    let v := read vs w (w*i)
    if c ≥ columns || (i > 0 && c ≤ previous) || v == 0 || v ≥ p then return false
    previous := c
  return true

/-- Modular inverse of a nonzero residue modulo the prime `p`, by Fermat. -/
def inverse (p a : Nat) : Nat := Id.run do
  let mut result := 1
  let mut base := a % p
  let mut e := p - 2
  for _ in [:64] do
    if e == 0 then break
    if e % 2 == 1 then result := result * base % p
    base := base * base % p
    e := e / 2
  return result

/-- Scale a canonical row by `factor`. -/
def scale (p w : Nat) (vs : @& ByteArray) (factor : Nat) : ByteArray := Id.run do
  if factor == 1 then return vs
  let n := vs.size / w
  let mut out := ByteArray.emptyWithCapacity vs.size
  for i in [:n] do
    let v := read vs w (w*i) * factor % p
    for b in [:w] do out := out.push (UInt8.ofNat (v / 256^b))
  return out

def push32 (bytes : ByteArray) (value : Nat) : ByteArray :=
  bytes.push (UInt8.ofNat value) |>.push (UInt8.ofNat (value/256))
    |>.push (UInt8.ofNat (value/65536)) |>.push (UInt8.ofNat (value/16777216))

def pushValue (w : Nat) (bytes : ByteArray) (value : Nat) : ByteArray := Id.run do
  let mut out := bytes
  for b in [:w] do out := out.push (UInt8.ofNat (value / 256^b))
  return out

/-- Rows reduced together in one band: 32 over an odd `p < 2^16`, whose
residues the native kernel keeps in 32 UInt16 lanes of one 64-byte column, and
16 otherwise, in 16 u32 lanes. -/
abbrev bandRows (p : Nat) : Nat := if p < 65536 && p % 2 == 1 then 32 else 16

/-- Reduce the band rows `band` together, each as if one after the other: by
the pivots, and by the band rows before it. At a column with a pivot, every
band row with a nonzero entry there subtracts that multiple of the pivot. At a
column without pivot, the band rows are taken in order: the entry of row `b`,
corrected by its multiples `rel[b][a]` of earlier band rows `a`, either is
taken as the leading entry of the first band row without one, which then owns
the column, or, if an earlier band row owns the column, makes `b` subtract that
multiple of the owner. Returns each row's remainder entries, the work (the
scanned columns from the least leading column to the last column reached, for
each applied pivot its entries times the rows applying it, and one unit per
entry corrected by an earlier band row), the number of row-pivot
applications, a band row reduced by an earlier one included, and the
multiply-adds `Step.subs` of the applied pivots. -/
def bandPortable (p columns : Nat) (pivots pivotVs : Array ByteArray) (slot : ByteArray) (w : Nat)
    (band : Array (ByteArray × ByteArray)) : Array (Array (Nat × Nat)) × Nat × Nat × Nat := Id.run do
  let nb := band.size
  let mut dense : Array (Array Nat) := Array.replicate nb (Array.replicate columns 0)
  let mut first := columns
  let mut last := 0
  for b in [:nb] do
    let (cs, vs) := band[b]!
    let n := cs.size / 4
    for i in [:n] do
      dense := dense.modify b (·.set! (read cs 4 (4*i)) (read vs w (w*i)))
    first := min first (read cs 4 0)
    last := max last (read cs 4 (4*(n-1)))
  let mut rel : Array (Array Nat) := Array.replicate nb (Array.replicate nb 0)
  let mut e : Array Nat := Array.replicate nb 0
  let mut inv : Array Nat := Array.replicate nb 0
  let mut lead : Array Bool := Array.replicate nb false
  let mut out : Array (Array (Nat × Nat)) := Array.replicate nb #[]
  let mut work := 0
  let mut reductions := 0
  let mut subs := 0
  for k in [first:columns] do
    if k > last then break
    if (Array.range nb).all fun b => dense[b]![k]! == 0 then continue
    let s := read slot 4 (4*k)
    if s != 0 then
      let pc := pivots[s-1]!
      let pv := pivotVs[s-1]!
      let m := pc.size / 4
      let mut nz := 0
      for b in [:nb] do
        let v := dense[b]![k]!
        dense := dense.modify b (·.set! k 0)
        if v == 0 then continue
        nz := nz + 1
        for i in [1:m] do
          let j := read pc 4 (4*i)
          dense := dense.modify b fun d => d.set! j ((d[j]! + (p - v) * read pv w (w*i)) % p)
      work := work + m * nz
      subs := subs + m * nz
      reductions := reductions + nz
      last := max last (read pc 4 (4*(m-1)))
      continue
    let mut owner := nb
    for b in [:nb] do
      let mut v := dense[b]![k]!
      dense := dense.modify b (·.set! k 0)
      for a in [:b] do
        if rel[b]![a]! != 0 && e[a]! != 0 then
          v := (v + p - rel[b]![a]! * e[a]! % p) % p
          work := work + 1
      if v != 0 && owner < b then
        rel := rel.modify b (·.set! owner (v * inv[owner]! % p))
        reductions := reductions + 1
        v := 0
      else if v != 0 && !lead[b]! then
        lead := lead.set! b true
        owner := b
        inv := inv.set! b (inverse p v)
      e := e.set! b v
      if v != 0 then out := out.modify b (·.push (k, v))
  return (out, work + (last + 1 - first), reductions, subs)

/-- Portable reference of ordered elimination over the prime `p < 2^31`, with
residues of width `Native.width p`. Rows `start, start+1, …` are processed in
order against the given monic pivots, `slots` holding for each column the
pivot index plus one or zero (u32 words). A row of mode `reducer` or
`duplicate` whose leading column has no pivot is installed as a pivot without
reduction (kind `installed`); otherwise a `duplicate` row is skipped (kind
`skipped`), and any other row is reduced in leading and tail terms by the
pivots, those of earlier rows included, and becomes a monic pivot (kind
`reduced`) or reduces to zero (kind `zero`). The result does not depend on how
rows are grouped, since a remainder modulo pivots of distinct leading columns
is unique; the counters do. A row to be reduced starts a band of at most
`bandRows p` rows reduced together by `bandPortable`: it and the next rows to be
reduced, skipping duplicate rows whose leading column has a pivot, up to an
empty row or a row whose leading column has no pivot and would be installed,
so bands do not depend on how calls are bounded. Work is one unit per row plus
its entries, and `bandPortable`'s work per band. The call stops before the
first row, or band, at which the work has reached `budget`, taken to be at most
`2^40`, and after the band whose multiply-adds take `subs` past `cap`, taken to
be at most `2^62`, recording `stop`. Invalid
geometry, a noncanonical row or pivot, a pivot that is not monic or not the
pivot of its slot's column, a mode above 2, or a leading residue `v` with
`v · v^(p-2) ≢ 1` (possible only for composite `p`, where units can be
rejected too), rejects the call. -/
def stepCore (p : UInt64) (columns : Nat) (rows values : Array ByteArray)
    (modes : ByteArray) (start : Nat) (pivotColumns pivotValues : Array ByteArray)
    (slots : ByteArray) (budget cap : Nat) : Step := Id.run do
  let p := p.toNat
  let w := width p
  let budget := min budget (2^40)
  let cap := min cap (2^62)
  if p < 3 || p ≥ 2147483648 ||
      values.size != rows.size || modes.size != rows.size || start > rows.size ||
      pivotValues.size != pivotColumns.size || slots.size != 4 * columns then return {}
  for i in [:pivotColumns.size] do
    if !canonical p w columns pivotColumns[i]! pivotValues[i]! || pivotColumns[i]!.size == 0 ||
        read pivotValues[i]! w 0 != 1 then return {}
    if read slots 4 (4 * read pivotColumns[i]! 4 0) != i + 1 then return {}
  for c in [:columns] do
    let s := read slots 4 (4*c)
    if s > pivotColumns.size || (s != 0 && read pivotColumns[s-1]! 4 0 != c) then return {}
  let mut pivots := pivotColumns
  let mut pivotVs := pivotValues
  let mut slot := slots
  let mut kinds : ByteArray := ByteArray.mk (Array.replicate (rows.size - start) 0)
  let mut work := 0
  let mut reductions := 0
  let mut subs := 0
  let mut stop := 0
  let mut next := rows.size
  let mut r := start
  for _ in [:rows.size + 1] do
    if r ≥ rows.size then break
    if r > start && work ≥ budget then
      next := r
      break
    let cs := rows[r]!
    let vs := values[r]!
    let mode := modes[r]!
    if mode > 2 || !canonical p w columns cs vs then return {}
    let n := cs.size / 4
    if n == 0 then
      work := work + 1
      r := r + 1
      continue
    work := work + n + 1
    let head := read cs 4 0
    if mode != selectedMode && read slot 4 (4*head) == 0 then
      let inv := inverse p (read vs w 0)
      if read vs w 0 * inv % p != 1 then return {}
      let out := scale p w vs inv
      slot := write slot 4 (4*head) (pivots.size + 1)
      pivots := pivots.push cs
      pivotVs := pivotVs.push out
      kinds := kinds.set! (r - start) installedKind
      r := r + 1
      continue
    if mode == duplicateMode then
      kinds := kinds.set! (r - start) skippedKind
      r := r + 1
      continue
    let mut band : Array Nat := #[r]
    let mut l := r + 1
    for _ in [:rows.size] do
      if band.size ≥ bandRows p || l ≥ rows.size then break
      let c2 := rows[l]!
      let v2 := values[l]!
      let m2 := modes[l]!
      if m2 > 2 || !canonical p w columns c2 v2 then return {}
      let n2 := c2.size / 4
      if n2 == 0 || (m2 != selectedMode && read slot 4 (4 * read c2 4 0) == 0) then break
      work := work + n2 + 1
      if m2 == duplicateMode then
        kinds := kinds.set! (l - start) skippedKind
      else
        band := band.push l
      l := l + 1
    let (outs, bandWork, bandReductions, bandSubs) :=
      bandPortable p columns pivots pivotVs slot w (band.map fun b => (rows[b]!, values[b]!))
    work := work + bandWork
    reductions := reductions + bandReductions
    subs := subs + bandSubs
    for b in [:band.size] do
      let entries := outs[b]!
      if entries.isEmpty then continue
      let inv := inverse p entries[0]!.2
      if entries[0]!.2 * inv % p != 1 then return {}
      let mut oc : ByteArray := {}
      let mut ov : ByteArray := {}
      for (c, v) in entries do
        oc := push32 oc c
        ov := pushValue w ov (v * inv % p)
      slot := write slot 4 (4 * entries[0]!.1) (pivots.size + 1)
      pivots := pivots.push oc
      pivotVs := pivotVs.push ov
      kinds := kinds.set! (band[b]! - start) reducedKind
    if subs > cap then
      stop := r + 1
      next := l
      break
    r := l
  let fresh := pivotColumns.size
  return { kinds := kinds.extract 0 (next - start),
           columns := pivots.extract fresh pivots.size, values := pivotVs.extract fresh pivotVs.size,
           next, work, reductions, subs, stop, status := 1 }

/-- `stepCore` on frames within `admitted`; any other frame is rejected. -/
def stepPortable (p : UInt64) (columns : @& Nat) (rows values : @& Array ByteArray)
    (modes : @& ByteArray) (start : @& Nat) (pivotColumns pivotValues : @& Array ByteArray)
    (slots : @& ByteArray) (budget cap : @& Nat) : Step :=
  if admitted columns rows.size pivotColumns.size then
    stepCore p columns rows values modes start pivotColumns pivotValues slots budget cap
  else {}

/-- Native ordered elimination in `ffi/signature.h`, equal to `stepPortable`.
All arguments are borrowed; the frame allocates a private band accumulator of
`64 * columns` bytes and its outputs, mutates no Lean object and retains no
pointer. Over an odd `p < 2^16` a column holds 32 canonical UInt16 residues,
updated by Montgomery multiplication; otherwise it holds 16 u32 residues
below `2p`, updated by Shoup multiplication and reduced on reading. Bands of at
most 8 rows hold 8 `u64` residues per column instead, which accumulate lazily
below `2^63` and are reduced on reading. Over an odd `p < 2^16` consecutive
bands, with the rows between them that set the pivot of their free leading
column, are reduced together in one pass and charged band by band as
`stepPortable` charges them.
Its work is that of `stepPortable`: at most `budget` plus one band's work. -/
@[extern "lean_hex_groebner_signature_step"]
def step (p : UInt64) (columns : @& Nat) (rows values : @& Array ByteArray)
    (modes : @& ByteArray) (start : @& Nat) (pivotColumns pivotValues : @& Array ByteArray)
    (slots : @& ByteArray) (budget cap : @& Nat) : Step :=
  stepPortable p columns rows values modes start pivotColumns pivotValues slots budget cap


/-! # Syzygy signatures and pair installation

Members of a syzygy set are packed as `arity` little-endian u32 words; queries
as `arity` little-endian u64 words, so that a signature with an exponent above
`2^32 - 1` can still be tested, as the criterion requires before it is
represented. -/

/-- Divisor mask of an exponent vector of `arity` words of width `w` at
`offset`: with `n ≤ 64` variables each variable owns `64/n` bits, bit `j` set
when its exponent exceeds `j`; beyond 64 variables bit `i mod 64` marks a
nonzero exponent. If `a` divides `b`, the mask of `a` is a subset of that of `b`. -/
def divmask (arity w : Nat) (e : @& ByteArray) (offset : Nat) : UInt64 := Id.run do
  let mut mask : UInt64 := 0
  if arity == 0 then return 0
  if arity > 64 then
    for i in [:arity] do
      if read e w (offset + w*i) != 0 then mask := mask ||| ((1 : UInt64) <<< (i % 64).toUInt64)
    return mask
  let width := 64 / arity
  for i in [:arity] do
    let x := read e w (offset + w*i)
    for j in [:min x width] do
      mask := mask ||| ((1 : UInt64) <<< (i * width + j).toUInt64)
  return mask

/-- Whether the vector of width-`aw` words at `a`/`ao` divides the one of
width-`bw` words at `b`/`bo`. -/
def dividesAt (arity : Nat) (a : @& ByteArray) (aw ao : Nat) (b : @& ByteArray) (bw bo : Nat) :
    Bool := Id.run do
  for i in [:arity] do
    if read a aw (ao + aw*i) > read b bw (bo + bw*i) then return false
  return true

/-- A minimal set of syzygy signatures of one index: packed exponent vectors of
their module monomials' Schreyer monomials, with their divisor masks as u64 words. -/
structure Syzygies where
  exps : ByteArray := {}
  masks : ByteArray := {}
  deriving Inhabited

namespace Syzygies

def size (set : Syzygies) : Nat := set.masks.size / 8

/-- Well-formed for `arity`: one mask per vector. -/
def valid (arity : Nat) (set : Syzygies) : Bool :=
  set.masks.size % 8 == 0 && set.exps.size == set.size * 4 * arity

/-- Syzygy criterion: whether a member divides the u64 query at `q`/`qo`.
Work is one unit per member visited plus `arity` per mask hit. -/
def find (arity : Nat) (set : Syzygies) (q : @& ByteArray) (qo : Nat) : Bool × Nat := Id.run do
  let mask := divmask arity 8 q qo
  let mut work := 0
  for i in [:set.size] do
    work := work + 1
    let m := (read set.masks 8 (8*i)).toUInt64
    if m &&& mask == m then
      work := work + arity
      if dividesAt arity set.exps 4 (4*arity*i) q 8 qo then return (true, work)
  return (false, work)

/-- `find`'s scan for a query of divisor mask `mask`, from work `work`: the
answer, the work and the member that divided, `hint` when none did. -/
def findFrom (arity : Nat) (set : Syzygies) (mask : UInt64) (q : @& ByteArray) (qo work hint : Nat) :
    Bool × Nat × Nat := Id.run do
  let mut work := work
  for i in [:set.size] do
    work := work + 1
    let m := (read set.masks 8 (8*i)).toUInt64
    if m &&& mask == m then
      work := work + arity
      if dividesAt arity set.exps 4 (4*arity*i) q 8 qo then return (true, work, i)
  return (false, work, hint)

/-- `find`, first trying member `hint` (in an installation, the member of this
set that divided last), at the cost of one member of the scan. Returns the
answer, the work and the next hint: the member that divided, `hint` when the
trial did or none did. -/
def findHint (arity : Nat) (set : Syzygies) (hint : Nat) (q : @& ByteArray) (qo : Nat) :
    Bool × Nat × Nat :=
  let mask := divmask arity 8 q qo
  if hint < set.size then
    let m := (read set.masks 8 (8*hint)).toUInt64
    if m &&& mask == m then
      if dividesAt arity set.exps 4 (4*arity*hint) q 8 qo then (true, 1 + arity, hint)
      else set.findFrom arity mask q qo (1 + arity) hint
    else set.findFrom arity mask q qo 1 hint
  else set.findFrom arity mask q qo 0 hint

/-- Insert the u64 query unless a member divides it, removing the members it
divides; members keep their order and the query is appended. Returns whether
it was inserted and the work, `find`'s plus `size * (arity + 1)` on insertion;
`none` if it is to be inserted but has an exponent above `2^32 - 1`. -/
def insert (arity : Nat) (set : Syzygies) (q : @& ByteArray) (qo : Nat) :
    Option (Syzygies × Bool × Nat) := Id.run do
  let (found, work) := find arity set q qo
  if found then return some (set, false, work)
  let mut packed : ByteArray := ByteArray.emptyWithCapacity (4*arity)
  for i in [:arity] do
    let x := read q 8 (qo + 8*i)
    if x ≥ 2^32 then return none
    packed := push32 packed x
  let mask := divmask arity 4 packed 0
  let mut kept : Syzygies := {}
  for i in [:set.size] do
    let m := (read set.masks 8 (8*i)).toUInt64
    if m &&& mask != mask || !dividesAt arity packed 4 0 set.exps 4 (4*arity*i) then
      kept := { exps := set.exps.copySlice (4*arity*i) kept.exps kept.exps.size (4*arity)
                masks := set.masks.copySlice (8*i) kept.masks kept.masks.size 8 }
  let exps := kept.exps ++ packed
  let masks := write (kept.masks.append (ByteArray.mk (Array.replicate 8 0))) 8 kept.masks.size mask.toNat
  return some ({ exps, masks }, true, work + set.size * (arity + 1))

end Syzygies

/-- Largest arity of the native syzygy, installation and reducer frames;
callers use the cores (`Syzygies.find`, `Syzygies.insert`, `installCore`,
`leadTableCore`, `reducersOnCore`) beyond it. -/
abbrev maxArity : Nat := 4096

/-- Portable single syzygy test of a u64 query, `none` on invalid geometry. -/
def isSyzygyPortable (arity : @& Nat) (set : @& Syzygies) (q : @& ByteArray) : Option (Bool × Nat) :=
  if arity == 0 || arity > maxArity || !set.valid arity || q.size != 8*arity then none
  else some (set.find arity q 0)

/-- Native `isSyzygyPortable`; borrows every argument. -/
@[extern "lean_hex_groebner_signature_is_syzygy"]
def isSyzygy (arity : @& Nat) (set : @& Syzygies) (q : @& ByteArray) : Option (Bool × Nat) :=
  isSyzygyPortable arity set q

/-- Portable single syzygy insertion of a u64 query, `none` on invalid geometry
or an exponent above `2^32 - 1` in a query to be inserted. -/
def addSyzygyPortable (arity : @& Nat) (set : @& Syzygies) (q : @& ByteArray) :
    Option (Syzygies × Bool × Nat) :=
  if arity == 0 || arity > maxArity || !set.valid arity || q.size != 8*arity then none
  else set.insert arity q 0

/-- Native `addSyzygyPortable`; borrows every argument and allocates the new set. -/
@[extern "lean_hex_groebner_signature_add_syzygy"]
def addSyzygy (arity : @& Nat) (set : @& Syzygies) (q : @& ByteArray) :
    Option (Syzygies × Bool × Nat) :=
  addSyzygyPortable arity set q

/-- Whether copies `j` and `k` of a pending batch (see `screenCore`) have the
same vector; callers compare their indices first. -/
def samePending (arity : Nat) (exps : @& ByteArray) (j k : Nat) : Bool := Id.run do
  for v in [:arity] do
    if read exps 4 (4*(arity*j+v)) != read exps 4 (4*(arity*k+v)) then return false
  return true

/-- Hash of copy `k` of a pending batch with index `ix`, for `screenCore`'s
repeat table. -/
def pendingHash (arity : Nat) (exps : @& ByteArray) (ix k : Nat) : UInt64 := Id.run do
  let mut h : UInt64 := ix.toUInt64 * 0x9e3779b97f4a7c15
  for v in [:arity] do
    h := (h ^^^ (read exps 4 (4*(arity*k+v))).toUInt64) * 0x100000001b3
  return h ^^^ (h >>> 29)

/-- Slots of `screenCore`'s repeat table for `count` copies: the least power of
two, at least 16, that is at least `2 * count`. -/
def screenSlots (count : Nat) : Nat := Id.run do
  let mut cap := 16
  for _ in [:64] do
    if cap ≥ 2 * count then break
    cap := 2 * cap
  return cap

/-- Whether `screenCore` admits `count` copies against `sets`: at most `2^24`
copies and the bound `count * (arity + 1) * (members + count + 2)` on its work
below `2^62`, for `members` the largest set. Each copy scans one set, hashes,
and probes at most every earlier copy. -/
def screenAdmits (arity : Nat) (sets : Array Syzygies) (count : Nat) : Bool :=
  let members := sets.foldl (fun m s => max m s.size) 0
  count ≤ 16777216 && count * (arity + 1) * (members + count + 2) < 2^62

/-- Syzygy criterion and repeats on a batch of pending signatures: copy `k`
has the u32 index at `4k` of `index` and the packed u32 Schreyer exponent
vector `k` of `exps`. Byte `k` of the result is `1` when a member of its index's
set divides copy `k`; otherwise `2` when it repeats an earlier copy of byte `0`
(same index and vector), else `0`. Repeats are found by linear probing in a
table of `screenSlots count` slots keyed by `pendingHash`. Work is
`Syzygies.find`'s for every copy, plus for each copy no member divides `arity +
1`, one per occupied slot probed and `arity` per probed copy of the same index.
`none` on invalid geometry, an index without a set, or a batch `screenAdmits`
rejects. -/
def screenCore (arity : Nat) (sets : Array Syzygies) (index exps : ByteArray) :
    Option (ByteArray × Nat) := Id.run do
  let count := index.size / 4
  if index.size % 4 != 0 || exps.size != count * 4 * arity || sets.any (!·.valid arity) ||
      !screenAdmits arity sets count then return none
  let cap := screenSlots count
  let mut slots : Array Nat := Array.replicate cap 0
  let mut out := ByteArray.emptyWithCapacity count
  let mut work := 0
  for k in [:count] do
    let ix := read index 4 (4*k)
    let some set := sets[ix]? | return none
    let mut q := ByteArray.emptyWithCapacity (8*arity)
    for v in [:arity] do q := write (q ++ ByteArray.mk (Array.replicate 8 0)) 8 (8*v) (read exps 4 (4*(arity*k+v)))
    let (found, w) := set.find arity q 0
    work := work + w
    if found then
      out := out.push 1
      continue
    work := work + arity + 1
    let mut i := (pendingHash arity exps ix k).toNat % cap
    let mut repeat_ := false
    for _ in [:cap] do
      let j := slots[i]!
      if j == 0 then break
      work := work + 1
      if read index 4 (4*(j-1)) == ix then
        work := work + arity
        if samePending arity exps (j-1) k then
          repeat_ := true
          break
      i := (i + 1) % cap
    if repeat_ then
      out := out.push 2
    else
      slots := slots.set! i (k + 1)
      out := out.push 0
  return some (out, work)

/-- `screenCore` for arities `1 ≤ arity ≤ maxArity`; `none` for any other arity. -/
def screenPortable (arity : @& Nat) (sets : @& Array Syzygies) (index exps : @& ByteArray) :
    Option (ByteArray × Nat) :=
  if arity == 0 || arity > maxArity then none else screenCore arity sets index exps

/-- Native `screenPortable` in `ffi/signature.h`; borrows every argument. -/
@[extern "lean_hex_groebner_signature_screen"]
def screen (arity : @& Nat) (sets : @& Array Syzygies) (index exps : @& ByteArray) :
    Option (ByteArray × Nat) :=
  screenPortable arity sets index exps

/-- Outcome of installing the pairs of one new element. -/
structure Install where
  sets : Array Syzygies := #[]
  /-- Index and packed Schreyer exponent vector of each new pending signature, in pair order. -/
  pendingIndex : ByteArray := {}
  pendingExps : ByteArray := {}
  singular : Nat := 0
  coprime : Nat := 0
  syzygy : Nat := 0
  inserted : Nat := 0
  work : Nat := 0
  status : UInt8 := 0
  deriving Inhabited

/-- Bound on the work of one installation: `n` pairs, each testing or
inserting against a set of at most its members plus `n` insertions. -/
def installBound (arity n members : Nat) : Nat := 2 * (n + 1) * (members + n + 1) * (arity + 1)

/-- Pairs of element `n` with every earlier element `i < n` (SPEC, signature
F4, pair installation). Elements have packed leading exponent vectors `leads`,
packed Schreyer exponent vectors `sigs`, u32 indices `index` and ratio ranks
`rank`. Equal ranks are a singular pair, not formed. Otherwise the pair
signature is `lcm(lx, ly)/lx · sig(x)` for the element `x` of larger rank: a
coprime pair inserts it into the syzygy set of its index, a signature that set
divides is discarded (`Syzygies.findHint`, each set trying the member that
divided last first), and any other becomes pending. Work is `arity + 1` per
pair plus the syzygy tests and insertions. Status 0 rejects invalid geometry,
a rank that is not below `2^63`, a work bound `installBound` of `2^62` or more,
or a signature exponent above `2^32 - 1` that is inserted or becomes pending. -/
def installCore (arity n : Nat) (leads sigs index : ByteArray) (rank : Array Nat)
    (sets : Array Syzygies) : Install := Id.run do
  let count := index.size / 4
  if index.size % 4 != 0 || n ≥ count || count > 16777216 ||
      leads.size != count * 4 * arity || sigs.size != count * 4 * arity || rank.size < count ||
      rank.any (· ≥ 2^63) || sets.any (!·.valid arity) ||
      installBound arity n (sets.foldl (· + ·.size) 0) ≥ 2^62 then return {}
  for k in [:count] do
    if read index 4 (4*k) ≥ sets.size then return {}
  let mut sets := sets
  let mut out : Install := { status := 1 }
  let mut q : ByteArray := ByteArray.mk (Array.replicate (8*arity) 0)
  let mut hints : Array Nat := Array.replicate sets.size 0
  for i in [:n] do
    out := { out with work := out.work + arity + 1 }
    if rank[i]! == rank[n]! then
      out := { out with singular := out.singular + 1 }
      continue
    let (x, y) := if rank[i]! > rank[n]! then (i, n) else (n, i)
    let ix := read index 4 (4*x)
    let mut coprime := true
    let mut wide := false
    for v in [:arity] do
      let a := read leads 4 (4*(arity*x+v))
      let b := read leads 4 (4*(arity*y+v))
      if a != 0 && b != 0 then coprime := false
      let e := read sigs 4 (4*(arity*x+v)) + max a b - a
      if e ≥ 2^32 then wide := true
      q := write q 8 (8*v) e
    if coprime then
      let some (set, inserted, work) := sets[ix]!.insert arity q 0 | return {}
      sets := sets.set! ix set
      let added := if inserted then 1 else 0
      out := { out with coprime := out.coprime + 1, work := out.work + work, inserted := out.inserted + added }
    else
      let (found, work, hint) := sets[ix]!.findHint arity hints[ix]! q 0
      hints := hints.set! ix hint
      out := { out with work := out.work + work }
      if found then
        out := { out with syzygy := out.syzygy + 1 }
      else
        if wide then return {}
        let pendingIndex := write (out.pendingIndex ++ ByteArray.mk #[0,0,0,0]) 4 out.pendingIndex.size ix
        let mut packed := out.pendingExps
        for v in [:arity] do packed := push32 packed (read q 8 (8*v))
        out := { out with pendingIndex, pendingExps := packed }
  return { out with sets }

/-- `installCore` for arities `1 ≤ arity ≤ maxArity`; any other arity is rejected. -/
def installPortable (arity : @& Nat) (n : @& Nat) (leads sigs index : @& ByteArray)
    (rank : @& Array Nat) (sets : @& Array Syzygies) : Install :=
  if arity == 0 || arity > maxArity then {} else installCore arity n leads sigs index rank sets

/-- Native `installPortable` in `ffi/signature.h`. Borrows every argument;
allocates only the changed syzygy sets and the outputs. -/
@[extern "lean_hex_groebner_signature_install"]
def install (arity : @& Nat) (n : @& Nat) (leads sigs index : @& ByteArray)
    (rank : @& Array Nat) (sets : @& Array Syzygies) : Install :=
  installPortable arity n leads sigs index rank sets

/-! # Reducer lookup -/

/-- Packed u32 exponent vector of arena monomial `id`, the arena storing
`arity` little-endian exponents of width `w` per monomial. -/
def arenaVector (w arity : Nat) (arena : @& ByteArray) (id : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (4 * arity)
  for i in [:arity] do out := push32 out (read arena w ((id * arity + i) * w))
  return out

/-- The leads of a reducer lookup, converted once for every lookup against them:
their u32 arena identifiers, their packed u32 exponent vectors (`4 * arity`
bytes each) and their divisor masks (`divmask arity 4`, one little-endian u64
word each). -/
structure LeadTable where
  ids : ByteArray := {}
  vectors : ByteArray := {}
  masks : ByteArray := {}
  deriving Inhabited

/-- The lead table of `leads` (u32 identifiers into `arena`). `none` rejects
invalid geometry, an identifier past the arena (any identifier names the empty
vector when `arity = 0`), or more than `2^24` leads. -/
def leadTableCore (width : UInt8) (arity : Nat) (arena leads : ByteArray) :
    Option LeadTable := Id.run do
  let w := width.toNat
  if (w != 1 && w != 2 && w != 4) || arena.size % (arity * w) != 0 ||
      leads.size % 4 != 0 || leads.size > 4 * 16777216 then return none
  let count := arena.size / (arity * w)
  let mut vectors : ByteArray := {}
  let mut masks : ByteArray := {}
  for k in [:leads.size / 4] do
    let id := read leads 4 (4*k)
    if arity > 0 && id ≥ count then return none
    let v := arenaVector w arity arena id
    vectors := vectors ++ v
    masks := pushValue 8 masks (divmask arity 4 v 0).toNat
  return some { ids := leads, vectors, masks }

/-- `leadTableCore` for arities `1 ≤ arity ≤ maxArity`; `none` for any other arity. -/
def leadTablePortable (width : UInt8) (arity : @& Nat) (arena leads : @& ByteArray) :
    Option LeadTable :=
  if arity == 0 || arity > maxArity then none else leadTableCore width arity arena leads

/-- Native `leadTablePortable`; borrows every argument. -/
@[extern "lean_hex_groebner_signature_lead_table"]
def leadTable (width : UInt8) (arity : @& Nat) (arena leads : @& ByteArray) : Option LeadTable :=
  leadTablePortable width arity arena leads

/-- For each query monomial (u32 identifiers in `queries`), the position plus
one of the first lead of `table` dividing it, or zero: the first `k` whose mask
is a submask of the query's and whose vector divides it. Work is `arity + 1`
per query, one unit per lead visited and `arity` per divisor-mask hit. `none`
rejects invalid geometry or query identifiers, more than `2^24` leads or
queries, and a table that is not one of `leads`: its identifiers must be
`leads`, with one vector and one mask per lead. -/
def reducersOnCore (width : UInt8) (arity : Nat) (arena : ByteArray) (table : LeadTable)
    (leads queries : ByteArray) : Option (ByteArray × Nat) := Id.run do
  let w := width.toNat
  if (w != 1 && w != 2 && w != 4) || arena.size % (arity * w) != 0 ||
      leads.size % 4 != 0 || queries.size % 4 != 0 || leads.size > 4 * 16777216 ||
      queries.size > 4 * 16777216 || table.ids.data != leads.data ||
      table.vectors.size != 4 * arity * (leads.size / 4) ||
      table.masks.size != 8 * (leads.size / 4) then return none
  let count := arena.size / (arity * w)
  let nl := leads.size / 4
  let mut out : ByteArray := {}
  let mut work := 0
  for j in [:queries.size / 4] do
    let id := read queries 4 (4*j)
    if arity > 0 && id ≥ count then return none
    let q := arenaVector w arity arena id
    let mask := divmask arity 4 q 0
    work := work + arity + 1
    let mut found := 0
    for k in [:nl] do
      work := work + 1
      let m := (read table.masks 8 (8*k)).toUInt64
      if m &&& mask == m then
        work := work + arity
        if dividesAt arity table.vectors 4 (4*arity*k) q 4 0 then
          found := k + 1
          break
    out := push32 out found
  return some (out, work)

/-- `reducersOnCore` for arities `1 ≤ arity ≤ maxArity`; `none` for any other arity. -/
def reducersOnPortable (width : UInt8) (arity : @& Nat) (arena : @& ByteArray)
    (table : @& LeadTable) (leads queries : @& ByteArray) : Option (ByteArray × Nat) :=
  if arity == 0 || arity > maxArity then none
  else reducersOnCore width arity arena table leads queries

/-- Native `reducersOnPortable`; borrows every argument. -/
@[extern "lean_hex_groebner_signature_reducers_on"]
def reducersOn (width : UInt8) (arity : @& Nat) (arena : @& ByteArray) (table : @& LeadTable)
    (leads queries : @& ByteArray) : Option (ByteArray × Nat) :=
  reducersOnPortable width arity arena table leads queries

/-! # Divisible leading monomials -/

/-- Support mask of the u32 vector at `offset`: bit `i mod 64` is set when word
`i` is nonzero, as in the arena's cached mask (`MonomialTable.mask`). -/
def supportMask (arity : Nat) (e : @& ByteArray) (offset : Nat) : UInt64 := Id.run do
  let mut mask : UInt64 := 0
  for i in [:arity] do
    if read e 4 (offset + 4*i) != 0 then mask := mask ||| ((1 : UInt64) <<< (i % 64).toUInt64)
  return mask

/-- For each query monomial (u32 identifiers in `queries`), whether one of the
first `old` packed u32 vectors of `leads` divides it, scanning them in order,
and the support-mask hits of the scan up to that divisor: the u64 word
`2 * hits + found`. `none` rejects invalid geometry or identifiers, or fewer
than `old` vectors. -/
def divisibleCore (width : UInt8) (arity old : Nat) (arena leads queries : ByteArray) :
    Option ByteArray := Id.run do
  let w := width.toNat
  if (w != 1 && w != 2 && w != 4) || arena.size % (arity * w) != 0 || queries.size % 4 != 0 ||
      leads.size < old * (4 * arity) then return none
  let count := arena.size / (arity * w)
  let masks := (Array.range old).map fun k => supportMask arity leads (4 * arity * k)
  let mut out : ByteArray := {}
  for j in [:queries.size / 4] do
    let id := read queries 4 (4*j)
    if id ≥ count then return none
    let q := arenaVector w arity arena id
    let mask := supportMask arity q 0
    let mut hits := 0
    let mut found := 0
    for k in [:old] do
      if masks[k]! &&& mask == masks[k]! then
        hits := hits + 1
        if dividesAt arity leads 4 (4*arity*k) q 4 0 then
          found := 1
          break
    out := pushValue 8 out (2 * hits + found)
  return some out

/-- `divisibleCore` for arities `1 ≤ arity ≤ maxArity`; `none` for any other arity. -/
def divisiblePortable (width : UInt8) (arity old : @& Nat) (arena leads queries : @& ByteArray) :
    Option ByteArray :=
  if arity == 0 || arity > maxArity then none else divisibleCore width arity old arena leads queries

/-- Native `divisiblePortable`; borrows every argument. -/
@[extern "lean_hex_groebner_signature_divisible"]
def divisible (width : UInt8) (arity old : @& Nat) (arena leads queries : @& ByteArray) :
    Option ByteArray :=
  divisiblePortable width arity old arena leads queries

end Hex.Groebner.Native.Signature
