/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexPolyFp.NttMul

public section

/-! # The certified early exit: native kernels

Two kernels of the certified exit, each a pure Lean reference with a C
implementation (`ffi/exit_kernels.c`, linked by the carrier
`HexGroebnerExitNative`) that must return the reference value.

* `mulReduce`, the product of two plan values reduced modulo `χ`, is used by
  `Exit.check`; the checker trusts the C to match the reference.
* `krylov` (the scalar sequences of the transposed Krylov iteration), `heads`
  (the polynomial parts of their generating series) and `invert` (an inverse
  modulo `χ`) are used only by the witness search, so a wrong value
  can only make the search fail. -/

namespace Hex.Groebner
namespace Exit

section
variable {p : Nat} [ZMod64.Bounds p]

/-- The Barrett quotient of `a` by the monic `modulus` of degree `N`, from
`inverse = rev(modulus)⁻¹ mod t^N`, for `deg a < 2N`; zero otherwise. Its
correctness is not needed: `reduce` is congruent to `a` for every quotient. -/
@[expose] def quotient (modulus inverse a : FpPoly p) : FpPoly p :=
  let n := modulus.size - 1
  if a.size ≤ n || n == 0 then 0 else
  let d := a.size - 1
  let m := d - n
  if m ≥ n then 0 else
  let top := DensePoly.ofCoeffs ((Array.range (m + 1)).map fun k => a.coeff (d - k))
  let low := DensePoly.ofCoeffs (inverse.toArray.extract 0 (m + 1))
  let product := FpPoly.mulFast top low
  DensePoly.ofCoeffs ((Array.range (m + 1)).map fun k => product.coeff (m - k))

/-- `a − Q · modulus` for the Barrett quotient `Q`: congruent to `a` modulo
`modulus`, and its remainder when the inverse is right. -/
@[expose] def reduce (modulus inverse a : FpPoly p) : FpPoly p :=
  a - FpPoly.mulFast (quotient modulus inverse a) modulus

/-- `a · b` reduced by `reduce`. The C (`lean_hex_exit_mul_reduce`) computes
the product, the Barrett quotient and the difference on unboxed words. -/
@[expose, extern "lean_hex_exit_mul_reduce"]
def mulReduce (modulus inverse a b : @& FpPoly p) : FpPoly p :=
  reduce modulus inverse (FpPoly.mulFast a b)

/-- `mulReduce` is the reduced product. -/
theorem mulReduce_eq (modulus inverse a b : FpPoly p) :
    mulReduce modulus inverse a b = reduce modulus inverse (FpPoly.mulFast a b) := rfl

end

/-- A sparse residue vector: positions and values. -/
abbrev Sparse := Array Nat × Array UInt64

/-- `⟨a, u⟩ mod p` for a sparse `a`, reading missing entries as `0`. -/
@[expose] def sparseDot (p : UInt64) (a : Sparse) (u : Array UInt64) : UInt64 :=
  ((List.range a.1.size).foldl
    (fun acc k => acc + (a.2.getD k 0).toNat * (u.getD (a.1.getD k 0) 0).toNat) 0
    % p.toNat).toUInt64

/-- Entry `j` of the iterate `u` extended by the forms: `u[j]` for `j < N`,
otherwise `⟨forms[j - N], u⟩`. -/
@[expose] def entry (p : UInt64) (N : Nat) (forms : Array Sparse) (u : Array UInt64)
    (j : Nat) : UInt64 :=
  if j < N then u.getD j 0 else sparseDot p (forms.getD (j - N) (#[], #[])) u

/-- **The transposed Krylov sequences.** With `N = next.size`, iterate
`u ↦ (entry u (next[b]))_b` from `u` for `2N` steps, recording `u[0]` before
each step, and before each of the first `N` steps `entry u (vars[i])` for every
`i`. -/
@[expose] def sequences (p : UInt64) (next vars : Array Nat) (forms : Array Sparse)
    (u : Array UInt64) : Array UInt64 × Array (Array UInt64) := Id.run do
  let N := next.size
  let mut u := u
  let mut s : Array UInt64 := #[]
  let mut sx : Array (Array UInt64) := Array.replicate vars.size #[]
  for k in [:2 * N] do
    s := s.push (u.getD 0 0)
    if k < N then
      for i in [:vars.size] do
        sx := sx.modify i (·.push (entry p N forms u (vars.getD i 0)))
    u := next.map (entry p N forms u)
  return (s, sx)

/-- `sequences`, computed by the C (`lean_hex_exit_krylov`) on densified forms. -/
@[expose, extern "lean_hex_exit_krylov"]
def krylov (p : UInt64) (next vars : @& Array Nat) (forms : @& Array Sparse)
    (u : @& Array UInt64) : Array UInt64 × Array (Array UInt64) :=
  sequences p next vars forms u

/-! Word polynomials for the search: coefficient arrays, low degree first. -/

/-- `a` without its trailing zeros. -/
@[expose] def trim (a : Array Nat) : Array Nat := Id.run do
  let mut a := a
  for _ in [:a.size] do
    if a.back? == some 0 then a := a.pop else break
  return a

/-- `c^(q-2) mod q`, the inverse of `c` modulo a prime `q ≥ 2`. -/
@[expose] def fermat (q c : Nat) : Nat := Id.run do
  let mut result := 1 % q
  let mut base := c % q
  let mut e := q - 2
  for _ in [:64] do
    if e % 2 == 1 then result := result * base % q
    base := base * base % q
    e := e / 2
  return result

/-- `a - b` modulo `q`, for `a`, `b` below `q`, trimmed. -/
@[expose] def sub (q : Nat) (a b : Array Nat) : Array Nat :=
  trim ((Array.range (max a.size b.size)).map fun k => (a.getD k 0 + q - b.getD k 0) % q)

/-- `a · b` modulo `q`, trimmed. -/
@[expose] def mul (q : Nat) (a b : Array Nat) : Array Nat :=
  if a.isEmpty || b.isEmpty then #[] else
  trim ((Array.range (a.size + b.size - 1)).map fun k =>
    (List.range a.size).foldl (fun acc i =>
      if i ≤ k && k - i < b.size then (acc + a[i]! * b[k - i]!) % q else acc) 0)

/-- Long division of `a` by the nonzero `b` modulo `q`: quotient and the low
`deg b` coefficients of the final remainder, trimmed. -/
@[expose] def divide (q : Nat) (a b : Array Nat) : Array Nat × Array Nat := Id.run do
  let db := b.size
  let lead := fermat q (b.getD (db - 1) 0)
  let mut r := a
  let mut quo := Array.replicate (a.size + 1 - db) 0
  let mut top := r.size
  for _ in [:a.size + 1] do
    if top < db then break
    let c := r.getD (top - 1) 0 * lead % q
    let shift := top - db
    quo := quo.set! shift c
    for j in [:db] do
      r := r.set! (shift + j) ((r.getD (shift + j) 0 + q - c * b.getD j 0 % q) % q)
    top := top - 1
  return (trim quo, trim (r.extract 0 (db - 1)))

/-- **The inverse of `a` modulo `m`** over `𝔽_q` for `q = p`, by the extended
Euclidean algorithm with Fermat inverses: empty when the last nonzero
remainder is not a constant, or `p < 2` or `p > 2^32`. Inputs are reduced
modulo `p` first. -/
@[expose] def euclid (p : UInt64) (a m : Array UInt64) : Array UInt64 := Id.run do
  if p < 2 || p > 4294967296 then return #[]
  let q := p.toNat
  let m := trim (m.map (·.toNat % q))
  let mut r0 := m
  let mut r1 := trim (a.map (·.toNat % q))
  let mut s0 : Array Nat := #[]
  let mut s1 : Array Nat := #[1]
  for _ in [:m.size + 2] do
    if r1.isEmpty then break
    let (quo, r) := divide q r0 r1
    r0 := r1
    r1 := r
    let s := sub q s0 (mul q quo s1)
    s0 := s1
    s1 := s
  if r0.size != 1 then return #[]
  let c := fermat q r0[0]!
  return (trim (s0.map (· * c % q))).map Nat.toUInt64

/-- `euclid`, computed by the C (`lean_hex_exit_invert`). -/
@[expose, extern "lean_hex_exit_invert"]
def invert (p : UInt64) (a m : @& Array UInt64) : Array UInt64 := euclid p a m

/-- `head[j] = Σ_{k < N - j} c[j + k + 1] · s[k] mod p` for `j < N`: the
polynomial part of `c(w) Σₖ sₖ w^{-k-1}` for `c` of degree `N`. -/
@[expose] def series (p : UInt64) (c s : Array UInt64) (N : Nat) : Array UInt64 :=
  (Array.range N).map fun j =>
    ((List.range (N - j)).foldl
      (fun acc k => acc + (c.getD (j + k + 1) 0).toNat * (s.getD k 0).toNat) 0 % p.toNat).toUInt64

/-- `series`, computed by the C (`lean_hex_exit_heads`). -/
@[expose, extern "lean_hex_exit_heads"]
def heads (p : UInt64) (c s : @& Array UInt64) (N : @& Nat) : Array UInt64 := series p c s N

end Exit
end Hex.Groebner
