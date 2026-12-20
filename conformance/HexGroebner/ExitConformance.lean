/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Exit
public meta import HexModArith.Residue
public meta import HexGroebner.ExitKernel
public meta import HexGroebner.Exit

public section

/-! The certified-exit kernels against their Lean references: `mulReduce`
against `reduce` of the product, over prime and composite moduli with right
and wrong Barrett inverses, `krylov` against `sequences`, on its dense path
and on inputs that leave it, `heads` against `series` and `invert` against
`euclid`. -/

namespace Hex.Groebner.Exit.KernelTest

/-- A xorshift stream. -/
def step (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

/-- `n` words below `bound` (any word when `bound = 0`), and the next state. -/
def words (s : UInt64) (n : Nat) (bound : UInt64) : Array UInt64 × UInt64 := Id.run do
  let mut s := s
  let mut out := #[]
  for _ in [:n] do
    s := step s
    out := out.push (if bound == 0 then s else s % bound)
  return (out, s)

/-- Whether `mulReduce` matches its reference on `trials` random inputs of
size below `size`, monic moduli every other trial. -/
def reduceAgrees (p : Nat) [ZMod64.Bounds p] (seed : UInt64) (trials size : Nat) : Bool := Id.run do
  let mut s := seed
  for t in [:trials] do
    s := step s
    let n := (s % size.toUInt64).toNat + 1
    let (m, s1) := words s (n + 1) p.toUInt64
    let m := if t % 2 == 0 then m.set! n 1 else m
    let (i, s2) := words s1 ((s1 % (n + 2).toUInt64).toNat) p.toUInt64
    let (a, s3) := words s2 ((s2 % (n + 2).toUInt64).toNat + (if t % 5 == 0 then n else 0)) p.toUInt64
    let (b, s4) := words s3 ((s3 % (n + 2).toUInt64).toNat) p.toUInt64
    s := s4
    let M : FpPoly p := poly m
    let I : FpPoly p := poly i
    let A : FpPoly p := poly a
    let B : FpPoly p := poly b
    if mulReduce M I A B != reduce M I (FpPoly.mulFast A B) then return false
  return true

instance : ZMod64.Bounds 2 := ⟨by decide, by decide⟩
instance : ZMod64.Bounds 6 := ⟨by decide, by decide⟩
instance : ZMod64.Bounds 65521 := ⟨by decide, by decide⟩
instance : ZMod64.Bounds 2147483647 := ⟨by decide, by decide⟩

#guard reduceAgrees 2 1 200 20
#guard reduceAgrees 6 2 200 20
#guard reduceAgrees 65521 3 200 30
#guard reduceAgrees 2147483647 4 200 30
#guard reduceAgrees 2147483647 5 6 200

-- With the Barrett inverse of a monic modulus the reduced product is a remainder.
#guard
  let M : FpPoly 65521 := poly #[3, 0, 5, 1]
  let I : FpPoly 65521 := poly #[1, 65516, 25]
  let r := mulReduce M I (poly #[7, 1, 2]) (poly #[1, 4, 0, 9])
  r.size ≤ 3 && r == reduce M I (FpPoly.mulFast (poly #[7, 1, 2]) (poly #[1, 4, 0, 9]))

/-- Random forms: `count` sparse vectors over positions below `range`, with
`wide` values and `big` positions when `wild`. -/
def forms (s : UInt64) (count range terms : Nat) (bound : UInt64) (wild : Bool) :
    Array Sparse × UInt64 := Id.run do
  let mut s := s
  let mut out := #[]
  for _ in [:count] do
    s := step s
    let n := (s % (terms + 1).toUInt64).toNat
    let mut pos := #[]
    for _ in [:n] do
      s := step s
      pos := pos.push (if wild && s % 17 == 0 then 2 ^ 70 + s.toNat else (s % range.toUInt64).toNat)
    let (vals, s') := words s (if wild then (s % (n + 3).toUInt64).toNat else n)
      (if wild && s % 3 == 0 then 0 else bound)
    s := s'
    out := out.push (pos, vals)
  return (out, s)

/-- Whether `krylov` matches `sequences` on one random input. -/
def krylovAgrees (p : UInt64) (seed : UInt64) (N nvars : Nat) (wild : Bool) : Bool := Id.run do
  let s := step seed
  let bound := if p == 0 || p > (4294967296 : UInt64) then (4294967296 : UInt64) else p
  let (fs, s) := forms s (N + 3) (N + (if wild then 3 else 0) + 1) (N + 4) bound wild
  let (u, s) := words s (if wild then N + (s % 3).toNat else N) (if wild && s % 2 == 0 then 0 else bound)
  let mut s := s
  let mut next := #[]
  for _ in [:N] do
    s := step s
    next := next.push (if wild && s % 19 == 0 then 2 ^ 80 else (s % (2 * N + 5).toUInt64).toNat)
  let mut vars := #[]
  for _ in [:nvars] do
    s := step s
    vars := vars.push (if wild && s % 7 == 0 then 2 ^ 65 else (s % (2 * N + 5).toUInt64).toNat)
  return krylov p next vars fs u == sequences p next vars fs u

#guard krylovAgrees 65521 1 12 3 false
#guard krylovAgrees 2147483647 2 40 5 false
#guard krylovAgrees 4294967291 3 17 2 false
#guard krylovAgrees 4294967296 4 9 2 false
#guard krylovAgrees 3 5 25 4 false
#guard krylovAgrees 0 6 10 3 true
#guard krylovAgrees 1 7 10 3 true
#guard krylovAgrees 4294967311 8 10 3 true
#guard krylovAgrees 18446744073709551557 9 10 3 true
#guard krylovAgrees 65521 10 14 3 true
#guard krylovAgrees 7 11 0 2 true
#guard krylovAgrees 7 12 1 0 false

/-- Whether `heads` matches `series` and `invert` matches `euclid` on one
random input with words below `bound` (any word for `0`). -/
def wordsAgree (p bound seed : UInt64) (N : Nat) : Bool :=
  let (c, s) := words seed (N + 1) bound
  let (q, s) := words s (2 * N) bound
  let (a, s) := words s (N + (s % 3).toNat) bound
  let (m, _) := words s N bound
  let m := if seed % 2 == 0 then m.push 1 else m
  heads p c q N == series p c q N && invert p a m == euclid p a m &&
    invert p (series p c q N) c == euclid p (series p c q N) c

#guard wordsAgree 32003 32003 1 40
#guard wordsAgree 2147483647 2147483647 2 60
#guard wordsAgree 2147483647 0 3 20
#guard wordsAgree 6 6 4 30
#guard wordsAgree 4294967296 0 5 15
#guard wordsAgree 4294967311 0 6 15
#guard wordsAgree 0 0 7 12
#guard wordsAgree 1 0 8 12
#guard wordsAgree 3 3 9 0

end Hex.Groebner.Exit.KernelTest
