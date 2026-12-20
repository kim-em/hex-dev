/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Polynomial
public meta import HexGroebner.Polynomial

public section

namespace Hex.Groebner.PolynomialBatchConformance
open Computation

/-- The scalar multiplication loop preceding support batching. -/
private def reference (limits : Limits) (p : Polynomial) (monomial : Nat) :
    Computation Polynomial := do
  if (← get).table.degree monomial == 0 then return p
  allocate limits p.support.size
  let mut support := ByteArray.emptyWithCapacity p.support.size
  for i in [:p.size] do
    let id ← combine limits .product (p.monomial i) monomial
    support := Packed.push .u32 support id.toUInt64
  return { p with support }

private def sameTable (a b : MonomialTable) : Bool :=
  a.arity == b.arity && a.width == b.width && a.count == b.count &&
    a.exponents == b.exponents && a.metadata == b.metadata && a.workspace == b.workspace &&
    a.index.slots == b.index.slots &&
    a.hashBits == b.hashBits && a.work == b.work

private def check (context : Context) (limits : Limits) (workspace : Workspace)
    (p : Polynomial) (monomial : Nat) : Bool :=
  let (actual,s) := (p.multiply context limits monomial).run workspace
  let (expected,t) := (reference limits p monomial).run workspace
  let result := match actual,expected with
    | .ok x,.ok y => x.support == y.support && x.coefficients == y.coefficients
    | .error x,.error y => x == y
    | _,_ => false
  result && sameTable s.table t.table && s.statistics == t.statistics

/-- Compare all returned bytes and workspace counters with the original scalar
loop, including successful lookups, insertions, allowance prefixes and overflow. -/
def checks (seed : Nat) (full := true) : Bool := Id.run do
  let field : PrimeField := ⟨7,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩
  for arity in (if full then [1,3,21,22] else [1,3,22]) do
    let context : Context := ⟨field,arity,.grevlex⟩
    for n in (if full then [0,1,2,63,64,65,129] else [1,2,65]) do
      for step in ([1,257,65537] : List Nat) do
        let mut table : MonomialTable := { arity,hashBits := if seed%3 == 0 then 0 else 64 }
        for id in [:n+4] do
          let next := table.internOwned (Array.replicate arity (id*step).toUInt64)
            1000 10000000 1000000000
          let .ok _ := next.result | return false
          table := next.table
        let statistics : Statistics := { work := 17, allocatedBytes := 11, pairs := 7, rounds := 3, matrixCalls := 2 }
        let workspace : Workspace := { table,statistics }
        let mut p : Polynomial := {}
        for i in [:n] do
          p := ⟨Packed.push .u32 p.support (n-1-i).toUInt64,
            Packed.push field.width p.coefficients (1+seed%6).toUInt64⟩
        for monomial in [0,1,3,n+3] do
          for native in [false,true] do
            let limits : Limits := { route := .f4, work := 1000000000, packedBytes := 1000000000, monomials := 1000000, nativeMonomials := native }
            let total := ((reference limits p monomial).run workspace).2.statistics.work
            for work in [0,16,17,18,19,total-1,total,total+1,2^90] do
              if !check context { limits with work } workspace p monomial then return false
            for packedBytes in [0,11+table.bytes+p.support.size-1,
                11+table.bytes+p.support.size,11+table.bytes+p.support.size+1,2^90] do
              if !check context { limits with packedBytes } workspace p monomial then return false
            for monomials in [0,table.count,table.count+1,2^90] do
              if !check context { limits with monomials } workspace p monomial then return false
            if n ≤ 2 then
              for work in [:total+1] do
                if !check context { limits with work } workspace p monomial then return false
  let mut table : MonomialTable := { arity := 1 }
  for exponent in ([0,4294967295] : List UInt64) do
    let next := table.internOwned #[exponent] 100 1000000
    let .ok _ := next.result | return false
    table := next.table
  let p : Polynomial := ⟨Packed.push .u32 {} 1,Packed.push field.width {} 1⟩
  for work in [:12] do
    if !check ⟨field,1,.grevlex⟩ { work } { table } p 1 then return false
  -- Large arities, and at 2047 variables a support of two slices.
  for (arity,terms) in [(681,65),(682,65),(1365,65),(1366,65),(2047,700)] do
    let mut largeTable : MonomialTable := { arity }
    for id in [:terms+3] do
      let next := largeTable.internOwned (Array.replicate arity id.toUInt64) 1000 100000000 1000000000
      let .ok _ := next.result | return false
      largeTable := next.table
    let mut largeP : Polynomial := {}
    for i in [:terms] do
      largeP := ⟨Packed.push .u32 largeP.support (terms-1-i).toUInt64,Packed.push field.width largeP.coefficients 1⟩
    if !check ⟨field,arity,.grevlex⟩ { work := 1000000000 } { table := largeTable } largeP 1 then return false
  return true

/-- A real 128-term polynomial uses adaptive multi-term native slices at 22
variables. Its provider acceptance is checked separately by the native harness. -/
def wide (seed : Nat) : Bool := Id.run do
  let field : PrimeField := ⟨7,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩
  let mut table : MonomialTable := { arity := 22 }
  for id in [:132] do
    let next := table.internOwned (Array.replicate 22 id.toUInt64) 1000 10000000 1000000000
    let .ok _ := next.result | return false
    table := next.table
  let mut p : Polynomial := {}
  for i in [:128] do
    p := ⟨Packed.push .u32 p.support (127-i).toUInt64,
      Packed.push field.width p.coefficients (1+seed%6).toUInt64⟩
  return check ⟨field,22,.grevlex⟩ { work := 1000000000 } { table } p 1

#guard wide 0

#guard checks 0 false

/-- Compiled `toRaw` equals direct decoding through the native provider and,
above its arity ceiling, through the portable fallback; the provider declines
exactly outside `Native.Raw.fits`. Interning steps of
1, 257 and 65537 select one-, two- and four-byte exponents; the fields select
each coefficient width. Empty polynomials are included, and at arity zero every
term repeats the one monomial. -/
def rawChecks (seed : Nat) : Bool := Id.run do
  let fields : List PrimeField := [⟨7,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩,
    ⟨65521,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩,
    ⟨2147483647,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩]
  for field in fields do
    for arity in [0,1,3,22] do
      for step in ([1,257,65537] : List Nat) do
        let mut table : MonomialTable := { arity }
        for id in [:40] do
          let next := table.internOwned ((Array.range arity).map fun j => (id*step+j+seed%5).toUInt64)
            1000 10000000 1000000000
          let .ok _ := next.result | return false
          table := next.table
        for n in [0,1,7,33] do
          let mut p : Polynomial := {}
          for i in [:n] do
            let id := if arity == 0 then 0 else (n-1-i+seed)%table.count
            p := ⟨Packed.push .u32 p.support id.toUInt64,
              Packed.push field.width p.coefficients ((i*7919+seed)%(field.modulus.toNat-1)+1).toUInt64⟩
          let expected := (Array.range p.size).map fun i =>
            (⟨(Array.range arity).map fun j => (table.exponent (p.monomial i) j).toNat,
              p.coefficient field i⟩ : RawTerm)
          if Polynomial.toRaw field table p != expected then return false
          if USize.size == 2^64 then
            if !(Native.Raw.fits field table p.support p.coefficients) then return false
            if Native.Raw.decode field table p.support p.coefficients != some expected then return false
  if USize.size != 2^64 then return true
  -- Each bound of `fits`: a missing coefficient byte and an identifier past the table.
  let field : PrimeField := ⟨65521,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩
  let next := ({ arity := 3 } : MonomialTable).internOwned #[1,2,3] 1000 10000000 1000000000
  let table := next.table
  let p : Polynomial := ⟨Packed.push .u32 {} 0, Packed.push field.width {} (seed%9+1).toUInt64⟩
  if Native.Raw.decode field table p.support p.coefficients != some #[⟨#[1,2,3], (seed%9+1).toUInt64⟩] then return false
  if (Native.Raw.decode field table p.support (p.coefficients.extract 0 1)).isSome ||
      (Native.Raw.decode field table (Packed.push .u32 {} 1) p.coefficients).isSome then
    return false
  -- Above the native arity ceiling `toRaw` takes the portable decoding.
  let arity := 2^20+1
  let wide := ({ arity } : MonomialTable).internOwned (Array.replicate arity 1) 1000 (2^24) (2^24)
  let .ok id := wide.result | return false
  let p : Polynomial := ⟨Packed.push .u32 {} id.toUInt64, Packed.push field.width {} 5⟩
  if (Native.Raw.decode field wide.table p.support p.coefficients).isSome then return false
  return Polynomial.toRaw field wide.table p == #[⟨Array.replicate arity 1, 5⟩]

/-- The interchange text of a basis, built independently of `Native.Raw.encode`
from `Nat.repr` and `String.intercalate`. -/
private def text (basis : Array RawPolynomial) : String :=
  let list := fun (items : List String) => "[" ++ ",".intercalate items ++ "]"
  list (basis.toList.map fun p => list (p.toList.map fun t =>
    "[" ++ list (t.exponents.toList.map Nat.repr) ++ "," ++ t.coefficient.toNat.repr ++ "]"))

/-- `Native.Raw.encode` appends exactly `text` to its prefix: on the empty basis,
empty polynomials, arity zero, the boundaries of the scalar range and far
beyond it, the largest coefficient, and bases large enough to grow the native
buffer several times. -/
def encodeChecks (seed : Nat) : Bool := Id.run do
  let check := fun (head : String) (basis : Array RawPolynomial) =>
    Native.Raw.encode head.toUTF8 basis == (head ++ text basis).toUTF8
  let wide : List Nat := [0, 9, 10, 99, 2^63-1, 2^63, 2^64-1, 2^64, 10^18-1, 10^18, 10^19,
    10^36, 10^36+7, 3^100+seed]
  let edge : Array RawPolynomial := #[#[⟨wide.toArray, 0⟩, ⟨#[], (2^64-1 : Nat).toUInt64⟩],
    #[], #[⟨#[], 1⟩], #[]]
  if !(check "" #[] && check "{\"basis\":" #[] && check "" #[#[]] && check "x" edge) then
    return false
  for (count, arity) in [(1, 0), (7, 1), (300, 3), (2000, 30)] do
    let basis : Array RawPolynomial := (Array.range (count / 50 + 1)).map fun i =>
      (Array.range (count % 97 + i)).map fun j =>
        ⟨(Array.range arity).map fun k => (i * 7919 + j * 104729 + k * k + seed) % (10 ^ (k % 12 + 1)),
          ((i + j + seed) * 2654435761 % 2^31).toUInt64⟩
    if !check "{\"kind\":\"unchecked_candidate\"," basis then return false
  return true

/-- `text` of one polynomial: its basis entry without the enclosing brackets. -/
private def termsText (polynomial : RawPolynomial) : String :=
  (((text #[polynomial]).drop 1).dropEnd 1).toString

/-- `Polynomial.encodeRaw` writes `termsText` of the polynomial's interchange terms
after its prefix, through the packed native encoder where `Native.Raw.fits`
holds and the portable encoding elsewhere: every coefficient width, exponent
width and arity, empty polynomials, and both bounds of `fits`. -/
def packedChecks (seed : Nat) : Bool := Id.run do
  let fields : List PrimeField := [⟨7,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩,
    ⟨65521,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩,
    ⟨2147483647,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩]
  let head := "{\"basis\":["
  for field in fields do
    for arity in [0,1,3,22] do
      for step in ([1,257,65537,4294967295/40] : List Nat) do
        let mut table : MonomialTable := { arity }
        for id in [:40] do
          let next := table.internOwned ((Array.range arity).map fun j => (id*step+j+seed%5).toUInt64)
            1000 10000000 1000000000
          let .ok _ := next.result | return false
          table := next.table
        for n in [0,1,7,33] do
          let mut p : Polynomial := {}
          for i in [:n] do
            let id := if arity == 0 then 0 else (n-1-i+seed)%table.count
            let c := if i == 0 then field.modulus.toNat-1 else (i*7919+seed)%(field.modulus.toNat-1)+1
            p := ⟨Packed.push .u32 p.support id.toUInt64, Packed.push field.width p.coefficients c.toUInt64⟩
          let raw := Polynomial.toRaw field table p
          let expected := (head ++ termsText raw).toUTF8
          if p.encodeRaw field table head.toUTF8 != expected then return false
          if USize.size == 2^64 &&
              Native.Raw.encodePacked head.toUTF8 field table p.support p.coefficients != some expected then
            return false
  -- Each bound of `fits` yields `none`, and `encodeRaw` falls back to the portable text.
  let field : PrimeField := ⟨65521,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩
  let next := ({ arity := 3 } : MonomialTable).internOwned #[1,2,3] 1000 10000000 1000000000
  let table := next.table
  let p : Polynomial := ⟨Packed.push .u32 {} 0, Packed.push field.width {} (seed%9+1).toUInt64⟩
  if (Native.Raw.encodePacked {} field table p.support (p.coefficients.extract 0 1)).isSome ||
      (Native.Raw.encodePacked {} field table (Packed.push .u32 {} 1) p.coefficients).isSome then
    return false
  let arity := 2^20+1
  let wide := ({ arity } : MonomialTable).internOwned (Array.replicate arity 1) 1000 (2^24) (2^24)
  let .ok id := wide.result | return false
  let p : Polynomial := ⟨Packed.push .u32 {} id.toUInt64, Packed.push field.width {} 5⟩
  if (Native.Raw.encodePacked {} field wide.table p.support p.coefficients).isSome then return false
  return p.encodeRaw field wide.table {} == (termsText (Polynomial.toRaw field wide.table p)).toUTF8

end Hex.Groebner.PolynomialBatchConformance
