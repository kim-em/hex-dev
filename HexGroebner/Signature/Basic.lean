/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Symbolic
public import HexGroebner.Signature.Native
public import Std.Data.TreeMap

public section

/-! Signatures, the Schreyer signature order and sig-lead ratios for
signature-based F4 (SPEC `## Signature-based F4`).

The indexed generators `f₀, …, fₘ₋₁` have fixed indices. A module monomial
`t·eᵢ` is stored as its index and its multiplier `t`, with its Schreyer monomial
`t·lm(fᵢ)` cached as a stable arena identifier. The Schreyer order compares the
Schreyer monomials in the selected monomial order, then the indices, with
`eᵢ > eⱼ` for `i > j`. Within one index the map `t ↦ t·lm(fᵢ)` is injective
and preserves the order and divisibility, so the comparisons, the syzygy
criterion and the rewrite criterion read only the index and the Schreyer
monomial. Signatures are untrusted producer data: acceptance never reads them. -/

namespace Hex.Groebner
namespace Signature
open Computation

/-- A signature `t·eᵢ`, identified by its index `i` and Schreyer monomial `t·lm(fᵢ)`. -/
structure Sig where
  index : Nat
  schreyer : Nat
  deriving BEq, Inhabited

/-- A pending signature of index `index` whose Schreyer monomial is
`lcmShift table a b c`, that is `lcm(a, b)·c / a`. It is interned only when it is
selected and passes the syzygy criterion, and only when its whole degree class
is taken at once (see `F4.select`). A signature that already has an identifier,
such as one returned by `F4.settle`, is pending as
`⟨s.index, s.schreyer, s.schreyer, s.schreyer⟩`. -/
structure Pending where
  index : Nat
  a : Nat
  b : Nat
  c : Nat
  deriving BEq, Inhabited

/-- Labels of the labelled basis, as parallel packed `UInt32` buffers: element
`k` has signature `multiplier[k]·e_{index[k]}` with Schreyer monomial
`schreyer[k]`. -/
structure Labels where
  index : ByteArray := {}
  multiplier : ByteArray := {}
  schreyer : ByteArray := {}
  deriving Inhabited

namespace Labels

@[inline] def size (labels : Labels) : Nat := labels.index.size / 4
@[inline] def indexAt (labels : Labels) (k : Nat) : Nat := (Packed.read .u32 labels.index k).toNat
@[inline] def multiplierAt (labels : Labels) (k : Nat) : Nat :=
  (Packed.read .u32 labels.multiplier k).toNat
@[inline] def schreyerAt (labels : Labels) (k : Nat) : Nat :=
  (Packed.read .u32 labels.schreyer k).toNat
@[inline] def sig (labels : Labels) (k : Nat) : Sig := ⟨labels.indexAt k, labels.schreyerAt k⟩

/-- Append one label. Identifiers above the `UInt32` range are a representation error. -/
def push (limits : Limits) (labels : Labels) (index multiplier schreyer : Nat) :
    Computation Labels := do
  if index > 4294967295 || multiplier > 4294967295 || schreyer > 4294967295 then
    throw (.representation .index)
  allocate limits 12
  return { index := Packed.push .u32 labels.index index.toUInt64
           multiplier := Packed.push .u32 labels.multiplier multiplier.toUInt64
           schreyer := Packed.push .u32 labels.schreyer schreyer.toUInt64 }

end Labels

/-- Exponent vector `Σ plus − Σ minus`; callers guarantee every coordinate is nonnegative. -/
def values (table : MonomialTable) (plus minus : Array Nat) : Array UInt64 := Id.run do
  let mut out := Array.emptyWithCapacity table.arity
  for i in [:table.arity] do
    let mut e : Nat := 0
    for a in plus do e := e + (table.exponent a i).toNat
    for a in minus do e := e - (table.exponent a i).toNat
    out := out.push e.toUInt64
  return out

/-- Exponent vector of `lcm(a, b)·c / a`. -/
def lcmShift (table : MonomialTable) (a b c : Nat) : Array UInt64 := Id.run do
  let mut out := Array.emptyWithCapacity table.arity
  for i in [:table.arity] do
    let x := table.exponent a i
    out := out.push (table.exponent c i + max x (table.exponent b i) - x)
  return out

/-- Total degree of `lcm(a, b)·c / a`, read from the arena, or `none` when a
coordinate exceeds `2^32 - 1`, the representation bound interning enforces. -/
def shiftDegree (table : MonomialTable) (a b c : Nat) : Option Nat := Id.run do
  let mut d := 0
  for i in [:table.arity] do
    let x := table.exponent a i
    let e := table.exponent c i + max x (table.exponent b i) - x
    if e > 4294967295 then return none
    d := d + e.toNat
  return some d

/-- Compare two exponent vectors of equal length in a term order, as
`TermOrder.compareExponents` does. -/
def compareValues (order : TermOrder) (a b : Array UInt64) : Ordering :=
  let get := fun (v : Array UInt64) i => v[i]!.toNat
  match order with
  | .lex => BaseOrder.lex.compareOn (get a) (get b) 0 a.size
  | .grlex => BaseOrder.grlex.compareOn (get a) (get b) 0 a.size
  | .grevlex => BaseOrder.grevlex.compareOn (get a) (get b) 0 a.size
  | .block blocks rest _ => TermOrder.compareBlocksOn blocks rest a.size (get a) (get b)

/-- Compare an exponent vector of length `table.arity` with an arena monomial,
reading the monomial's exponents from the arena. -/
def compareWith (table : MonomialTable) (order : TermOrder) (a : Array UInt64) (b : Nat) : Ordering :=
  let x := fun i => a[i]!.toNat
  let y := fun i => (table.exponent b i).toNat
  match order with
  | .lex => BaseOrder.lex.compareOn x y 0 a.size
  | .grlex => BaseOrder.grlex.compareOn x y 0 a.size
  | .grevlex => BaseOrder.grevlex.compareOn x y 0 a.size
  | .block blocks rest _ => TermOrder.compareBlocksOn blocks rest a.size x y

/-- Whether the arena monomial `a` divides the exponent vector `b`. -/
def dividesValues (table : MonomialTable) (a : Nat) (b : Array UInt64) : Bool := Id.run do
  for i in [:table.arity] do
    if table.exponent a i > b[i]! then return false
  return true

export Native.Signature (maskBits)

/-- Divisor mask: with `n ≤ 64` variables each variable owns `64/n` bits, bit `j`
set when its exponent exceeds `j`; beyond 64 variables bit `i mod 64` marks a
nonzero exponent. If `a` divides `b`, the mask of `a` is a subset of that of `b`. -/
def divmask (values : Array UInt64) : UInt64 := Id.run do
  let n := values.size
  let mut mask : UInt64 := 0
  if n == 0 then return 0
  if n > 64 then
    for i in [:n] do
      if values[i]! != 0 then mask := mask ||| ((1 : UInt64) <<< (i % 64).toUInt64)
    return mask
  let width := 64 / n
  for i in [:n] do
    mask := mask ||| maskBits width i values[i]!
  return mask

/-- `divmask` of an arena monomial, read from the arena. -/
def divmaskAt (table : MonomialTable) (m : Nat) : UInt64 := Id.run do
  let n := table.arity
  let mut mask : UInt64 := 0
  if n == 0 then return 0
  if n > 64 then
    for i in [:n] do
      if table.exponent m i != 0 then mask := mask ||| ((1 : UInt64) <<< (i % 64).toUInt64)
    return mask
  let width := 64 / n
  for i in [:n] do
    mask := mask ||| maskBits width i (table.exponent m i)
  return mask

/-- Whether two arena monomials share no variable. -/
def coprime (table : MonomialTable) (a b : Nat) : Bool := Id.run do
  if table.mask a &&& table.mask b == 0 then return true
  for i in [:table.arity] do
    if table.exponent a i != 0 && table.exponent b i != 0 then return false
  return true

/-- The Schreyer order on signatures. -/
def compareSig (table : MonomialTable) (order : TermOrder) (a b : Sig) : Ordering :=
  (table.compare order a.schreyer b.schreyer).then (Ord.compare a.index b.index)

/-- The Schreyer order between an exponent-vector signature and a stored one. -/
def compareSigValues (table : MonomialTable) (order : TermOrder) (index : Nat)
    (schreyer : Array UInt64) (b : Sig) : Ordering :=
  (compareWith table order schreyer b.schreyer).then (Ord.compare index b.index)

/-- Ratio comparison of labelled polynomials `(u, g)` and `(v, h)`:
`ratio(g) < ratio(h)` iff `lm(h)·sig(u) < lm(g)·sig(v)`. In Schreyer form this
compares `lm(h)·sc(u)` with `lm(g)·sc(v)`, then the indices. -/
def compareRatio (table : MonomialTable) (order : TermOrder) (a b : Sig) (la lb : Nat) : Ordering :=
  -- The products' exponents, read from the arena rather than materialized.
  let x := fun i => (table.exponent a.schreyer i).toNat + (table.exponent lb i).toNat
  let y := fun i => (table.exponent b.schreyer i).toNat + (table.exponent la i).toNat
  let n := table.arity
  let c := match order with
    | .lex => BaseOrder.lex.compareOn x y 0 n
    | .grlex => BaseOrder.grlex.compareOn x y 0 n
    | .grevlex => BaseOrder.grevlex.compareOn x y 0 n
    | .block blocks rest _ => TermOrder.compareBlocksOn blocks rest n x y
  c.then (Ord.compare a.index b.index)

export Native.Signature (Syzygies)

/-- The labelled basis, the syzygy signatures and the pending signatures. -/
structure State where
  /-- Leading monomials of the indexed generators. -/
  leading : Array Nat := #[]
  /-- Identifier of the unit monomial, so `lcmShift table unit b c` is `b·c`. -/
  unit : Nat := 0
  basis : Array BasisElement := #[]
  /-- Leading monomial of each element as a packed `UInt32` word, for the native
  pair plan; like `rank` and `classes` it is bookkeeping, not charged payload. -/
  leads : ByteArray := {}
  labels : Labels := {}
  /-- Rank of each element's ratio class: elements compare by ratio as their ranks. -/
  rank : Array Nat := #[]
  /-- Elements by increasing ratio. -/
  classes : Array Nat := #[]
  /-- Elements of each index. -/
  members : Array (Array Nat) := #[]
  /-- One minimal set of syzygy Schreyer monomials per index. -/
  syzygies : Array Syzygies := #[]
  /-- Pending signatures by selection degree. -/
  pending : Std.TreeMap Nat (Array Pending) := {}
  deriving Inhabited

namespace State

/-- Number of indexed generators. -/
@[inline] def generators (state : State) : Nat := state.leading.size

@[inline] def leadingAt (state : State) (k : Nat) : Nat := state.basis[k]!.polynomial.monomial 0

/-- Ratio comparison of two elements. -/
def ratio (table : MonomialTable) (order : TermOrder) (state : State) (a b : Nat) : Ordering :=
  compareRatio table order (state.labels.sig a) (state.labels.sig b) (state.leadingAt a) (state.leadingAt b)

private def gap : Nat := 4294967296

/-- Rank the newest element `n` by binary search over the ratio classes: an
equal class shares its rank, otherwise it takes the middle of its neighbours'
ranks, renumbering every class with equal gaps when there is no room. -/
def rankNewest (context : Context) (limits : Limits) (state : State) : Computation State := do
  let n := state.basis.size - 1
  let table := (← get).table
  -- Move the rank buffers out of the state so that they grow in place.
  let classes := state.classes
  let rank := state.rank
  let state := { state with classes := #[], rank := #[] }
  let mut lo := 0
  let mut hi := classes.size
  let mut equal : Option Nat := none
  for _ in [:classes.size.log2 + 2] do
    if lo ≥ hi then break
    spend limits (3 * (context.variables + 1))
    let mid := (lo + hi) / 2
    match state.ratio table context.order n classes[mid]! with
    | .eq => equal := some mid; break
    | .gt => lo := mid + 1
    | .lt => hi := mid
  spend limits (classes.size + 1)
  if let some mid := equal then
    let r := rank[classes[mid]!]!
    return { state with rank := rank.push r, classes := classes.insertIdxIfInBounds mid n }
  let below := if lo > 0 then rank[classes[lo - 1]!]! else 0
  let above := if lo < classes.size then rank[classes[lo]!]! else below + 2 * gap
  let classes := classes.insertIdxIfInBounds lo n
  if above - below ≥ 2 then
    return { state with rank := rank.push ((below + above) / 2), classes }
  -- Renumber all classes with equal gaps.
  spend limits (classes.size * (3 * (context.variables + 1)))
  let mut rank := rank.push 0
  let mut current := 0
  for i in [:classes.size] do
    if i == 0 || state.ratio table context.order classes[i]! classes[i-1]! != .eq then
      current := current + gap
    rank := rank.set! classes[i]! current
  return { state with rank, classes }

end State
end Signature
end Hex.Groebner
