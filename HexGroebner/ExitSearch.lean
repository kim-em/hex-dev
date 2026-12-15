/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Exit
public import HexGroebner.Symbolic

public section

/-! # The certified early exit: the witness search

An untrusted search for the witness of `Exit.check`, by sparse FGLM. Nothing
here is needed for soundness: a wrong witness fails the check.

1. The staircase `B` of the leading monomials, by breadth-first search, with
   the reasons of `Exit.covers`.
2. The normal forms of `ℓ · b` for `ℓ = x_v` and `b ∈ B` with `ℓ · b ∉ B`, and of
   the variables outside `B`, by one shared symbolic reduction.
3. The scalar sequences `sₖ = ⟨u, Mᵏ 1⟩` and `sₖ⁽ⁱ⁾ = ⟨u, Mᵏ xᵢ⟩` for the
   multiplication matrix `M` of `ℓ` and a fixed pseudo-random `u`, by transposed
   products `uₖ₊₁ = Mᵀ uₖ`.
4. Berlekamp–Massey gives `χ`, the minimal polynomial of `(sₖ)`; the search
   fails unless `deg χ = |B|`.
5. With `Q_a(w)` the polynomial part of `χ(w) Σₖ sₖ⁽ᵃ⁾ w^{-k-1}`, the point is
   `qᵢ = Q_{xᵢ} · Q_1⁻¹ mod χ`.
6. The Barrett inverse of `χ`, and an evaluation plan with term hints.

The search runs on a scratch copy of the workspace, under fixed internal
allowances; its work is charged to the caller. -/

namespace Hex.Groebner
namespace Exit

/-- Largest staircase the search attempts. -/
def maxStaircase : Nat := 2048

/-- The search runs only when at least `pendingRatio` pending pairs remain per
staircase monomial, so the rounds it saves are likely to outweigh its cost
(about `N²` work per evaluation step and `N` times the multiplication matrix). -/
def pendingRatio : Nat := 8

/-- Internal allowances of the search. They do not depend on the caller's. -/
def searchLimits (limits : Limits) : Limits :=
  { limits with work := 1 <<< 60, packedBytes := 1 <<< 40, monomials := 1 <<< 31,
                pairs := 1 <<< 40, rounds := 1 <<< 40, matrixEntries := 1 <<< 50,
                matrixRows := 1 <<< 40, basis := 1 <<< 31, variables := 1 <<< 31,
                batchSize := 1024, threads := 1, batchProbe := 500 }

/-- Exponent vectors of the leading monomials. -/
def leadExponents (table : MonomialTable) (basis : Array BasisElement) : Array (Array Nat) :=
  basis.map fun g => table.exponentsAt (g.polynomial.monomial 0)

/-- Whether every variable has a pure power among the leading monomials, so
that the staircase is finite. -/
def finite (n : Nat) (leads : Array (Array Nat)) : Bool := Id.run do
  let mut seen := Array.replicate n false
  for e in leads do
    let mut support := 0
    let mut last := 0
    for i in [:e.size] do
      if e[i]! != 0 then
        support := support + 1
        last := i
    if support == 1 then seen := seen.set! last true
  return seen.all id

/-- A basis entry whose leading monomial divides `v`. -/
private def divisor (leads : Array (Array Nat)) (degrees : Array Nat) (v : Array Nat)
    (degree : Nat) : Option Nat := Id.run do
  for j in [:leads.size] do
    if degrees[j]! ≤ degree then
      let e := leads[j]!
      let mut ok := true
      for c in [:e.size] do
        if e[c]! > v[c]! then
          ok := false
          break
      if ok then return some j
  return none

/-- The staircase, at most `cap` monomials in breadth-first order from `0`, with
its reasons and position index. -/
def staircase (n cap : Nat) (leads : Array (Array Nat)) :
    Option (Array (Array Nat) × Array Nat × Std.HashMap (Array Nat) Nat) := Id.run do
  let degrees := leads.map fun e => e.foldl (· + ·) 0
  let zero := Array.replicate n 0
  if (divisor leads degrees zero 0).isSome then return none
  let mut B : Array (Array Nat) := #[zero]
  let mut index : Std.HashMap (Array Nat) Nat := ({} : Std.HashMap (Array Nat) Nat).insert zero 0
  let mut reasons : Array Nat := #[]
  for k in [:cap] do
    if k ≥ B.size then break
    let b := B[k]!
    let degree := b.foldl (· + ·) 0 + 1
    for i in [:n] do
      let v := b.modify i (· + 1)
      match index[v]? with
      | some j => reasons := reasons.push (2 * j)
      | none =>
        match divisor leads degrees v degree with
        | some j => reasons := reasons.push (2 * j + 1)
        | none =>
          if B.size ≥ cap then return none
          index := index.insert v B.size
          reasons := reasons.push (2 * B.size)
          B := B.push v
  if reasons.size != B.size * n then return none
  return some (B, reasons, index)

/-! Dense arithmetic over `𝔽_p` on words. -/

/-- Modular product of residues below `2^31`. -/
@[inline] private def mulMod (p a b : UInt64) : UInt64 := a * b % p

/-- The Berlekamp–Massey connection polynomial `1 + c₁ z + ⋯ + c_L z^L` of a
sequence, with its length `L`. -/
private def massey (p : UInt64) (s : Array UInt64) : Array UInt64 × Nat := Id.run do
  let inv (a : UInt64) : UInt64 := Id.run do
    -- Fermat inverse.
    let mut result : UInt64 := 1
    let mut base := a % p
    let mut e := p - 2
    while e > 0 do
      if e &&& 1 == 1 then result := mulMod p result base
      base := mulMod p base base
      e := e >>> 1
    return result
  let mut c : Array UInt64 := #[1]
  let mut b : Array UInt64 := #[1]
  let mut L := 0
  let mut m := 1
  let mut bd : UInt64 := 1
  for k in [:s.size] do
    let mut d := s[k]!
    for j in [1:L + 1] do
      d := (d + mulMod p (c.getD j 0) s[k - j]!) % p
    if d == 0 then
      m := m + 1
    else
      let coef := mulMod p d (inv bd)
      let t := c
      let size := max c.size (b.size + m)
      let mut next := c ++ Array.replicate (size - c.size) 0
      for j in [:b.size] do
        next := next.set! (j + m) ((next[j + m]! + p - mulMod p coef b[j]!) % p)
      c := next
      if 2 * L ≤ k then
        L := k + 1 - L
        b := t
        bd := d
        m := 1
      else
        m := m + 1
  return (c, L)

variable {p : Nat} [ZMod64.Bounds p]

/-- Words to a coefficient array. -/
private def ofWords (a : Array UInt64) : FpPoly p := poly a

/-- Coefficients of a polynomial as words, padded to `size`. -/
private def words (f : FpPoly p) (size : Nat) : Array UInt64 :=
  (Array.range size).map fun k => (f.coeff k).val

/-- Long division remainder and quotient. -/
private def divMod (a b : FpPoly p) : FpPoly p × FpPoly p := Id.run do
  let db := b.size
  if db == 0 then return (0, a)
  let lead := (b.coeff (db - 1))⁻¹
  let mut r := a.toArray
  let mut q := Array.replicate (a.size + 1 - db) (0 : ZMod64 p)
  let mut top := r.size
  while top ≥ db do
    let c := r.getD (top - 1) 0 * lead
    let shift := top - db
    if c != 0 then
      q := q.set! shift c
      for j in [:db] do
        r := r.set! (shift + j) (r.getD (shift + j) 0 - c * b.coeff j)
    top := top - 1
  return (DensePoly.ofCoeffs q, DensePoly.ofCoeffs (r.extract 0 (db - 1)))

/-- The inverse of `a` modulo `m`, by the extended Euclidean algorithm. -/
private def inverseMod (a m : FpPoly p) : Option (FpPoly p) := Id.run do
  let mut r0 := m
  let mut r1 := a
  let mut s0 : FpPoly p := 0
  let mut s1 : FpPoly p := 1
  for _ in [:m.size + 2] do
    if r1.isZero then break
    let (q, r) := divMod r0 r1
    r0 := r1
    r1 := r
    let s := s0 - FpPoly.mulFast q s1
    s0 := s1
    s1 := s
  if r0.size != 1 then return none
  let c := (r0.coeff 0)⁻¹
  return some (FpPoly.mulFast (DensePoly.C c) s0)

/-- `rev(χ)⁻¹ mod t^N` for monic `χ` of degree `N`. -/
private def barrett (chi : FpPoly p) : FpPoly p := Id.run do
  let n := chi.size - 1
  let r := fun j => chi.coeff (n - j)
  let mut h : Array (ZMod64 p) := #[1]
  for k in [1:n] do
    let mut acc : ZMod64 p := 0
    for j in [1:k + 1] do
      acc := acc + r j * h.getD (k - j) 0
    h := h.push (0 - acc)
  return DensePoly.ofCoeffs h

/-- An evaluation plan reaching every monomial of `polys`, with term hints.
Monomials are built in increasing degree, each from a known divisor when one
is a single step away (preferring `x_v`). Otherwise the walk down strips `x_v`
first, so the part in the other variables is built and shared first; a step by
`x_v` multiplies by `t`, which is cheap. -/
private def plan (n v : Nat) (polys : Array RawPolynomial) : Array (Nat × Nat) × Array (Array Nat) :=
  Id.run do
  let zero := Array.replicate n 0
  let mut index : Std.HashMap (Array Nat) Nat := ({} : Std.HashMap (Array Nat) Nat).insert zero 0
  let mut steps : Array (Nat × Nat) := #[]
  let mut all : Array (Array Nat) := #[]
  for f in polys do
    for t in f do
      if t.exponents.size == n then all := all.push t.exponents
  let sorted := all.qsort fun a b => a.foldl (· + ·) 0 < b.foldl (· + ·) 0
  let order := v :: (List.range n).filter (· != v)
  for e in sorted do
    -- Walk down to a known monomial, then build back up.
    let mut path : Array (Array Nat × Nat) := #[]
    let mut cur := e
    for _ in [:e.foldl (· + ·) 0 + 1] do
      if index.contains cur then break
      match order.find? (fun i => cur[i]! != 0 && index.contains (cur.modify i (· - 1))) with
      | some i =>
        path := path.push (cur, i)
        cur := cur.modify i (· - 1)
        break
      | none =>
        let i := order.find? (fun i => cur[i]! != 0) |>.getD 0
        path := path.push (cur, i)
        cur := cur.modify i (· - 1)
    let mut parent := index.getD cur 0
    for (m, i) in path.reverse do
      steps := steps.push (parent, i)
      parent := steps.size
      index := index.insert m parent
  let hints := polys.map fun f => f.map fun t => index.getD t.exponents 0
  return (steps, hints)

/-- The point and modulus from the scalar sequences: `χ` from Berlekamp–Massey
on `s`, then `qᵢ = Q_{xᵢ} · Q_1⁻¹ mod χ`. -/
private def point (n N : Nat) (s : Array UInt64) (sx : Array (Array UInt64)) :
    Option (FpPoly p × FpPoly p × Array (FpPoly p)) := do
  let pw := (p : Nat).toUInt64
  let (c, L) := massey pw s
  if L != N then none
  -- χ(t) = t^L + c₁ t^{L-1} + ⋯ + c_L.
  let chi : FpPoly p := ofWords ((Array.range (N + 1)).map fun j => c.getD (N - j) 0)
  if chi.size != N + 1 then none
  let inverse := barrett chi
  let Q := fun (seq : Array UInt64) =>
    ofWords (p := p) ((Array.range N).map fun j => Id.run do
      let mut acc : UInt64 := 0
      for k in [:N - j] do
        acc := (acc + mulMod pw (chi.coeff (j + k + 1)).val seq[k]!) % pw
      return acc)
  let inv1 ← inverseMod (Q s) chi
  let q := sx.map fun seq => reduce chi inverse (FpPoly.mulFast (Q seq) inv1)
  if q.size != n then none
  return (chi, inverse, q)

end Exit

namespace Exit
open Computation

/-- A sparse residue vector: positions and canonical values. -/
abbrev Sparse := Array Nat × Array UInt64

/-- `⟨a, u⟩ mod p` for a sparse `a`. -/
private def sparseDot (p : UInt64) (a : Sparse) (u : Array UInt64) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for k in [:a.1.size] do
    acc := acc + a.2[k]! * u[a.1[k]!]!
    if acc ≥ ((1 : UInt64) <<< 63) then acc := acc % p
  return acc % p

/-- The remainders over the staircase identifiers `ids`, as sparse vectors;
`none` if a remainder leaves the staircase. -/
private def decode (field : PrimeField) (count : Nat) (ids : Array Nat)
    (remainders : Array BasisElement) : Option (Array Sparse) := Id.run do
  let mut position : Array Nat := Array.replicate count 0
  for j in [:ids.size] do position := position.set! ids[j]! (j + 1)
  let mut forms := Array.emptyWithCapacity remainders.size
  for r in remainders do
    let p := r.polynomial
    let mut idx : Array Nat := Array.emptyWithCapacity p.size
    let mut val : Array UInt64 := Array.emptyWithCapacity p.size
    for i in [:p.size] do
      let j := position.getD (p.monomial i) 0
      if j == 0 then return none
      idx := idx.push (j - 1)
      val := val.push (p.coefficient field i)
    forms := forms.push (idx, val)
  return some forms

/-- Normal forms of `targets` over the staircase `B`, as sparse vectors. -/
private def normalForms (context : Context) (limits : Limits) (basis : Array BasisElement)
    (cache : ReducerCache) (B : Array (Array Nat)) (targets : Array (Array Nat)) :
    Computation (Option (Array Sparse)) := do
  if targets.isEmpty then return some #[]
  let mut elements : Array BasisElement := #[]
  for e in targets do
    let id ← intern limits (e.map Nat.toUInt64)
    let polynomial : Polynomial := {
      support := Packed.push .u32 .empty id.toUInt64
      coefficients := Packed.push context.field.width .empty 1 }
    elements := elements.push ⟨polynomial, e.foldl (· + ·) 0⟩
  -- Staircase positions by identifier.
  let mut ids : Array Nat := #[]
  for b in B do ids := ids.push (← intern limits (b.map Nat.toUInt64))
  let reducers ← ReducerIndex.build context limits basis
  let matrix ← SymbolicMatrix.prepareWith context limits reducers basis elements cache
  let remainders ← matrix.reduce context limits
  return decode context.field ((← get).table.count) ids remainders

/-- The work units charged for the dense part of the search. -/
private def denseWork (N border n : Nat) : Nat := 2 * N * (border * N + N + n * N) + 4 * N * N

/-- **The witness search** for `ℓ = x_v`, on the current workspace. Returns
the witness, if found, and the work of the dense part. -/
def search (context : Context) (limits : Limits) (generators : Array RawPolynomial)
    (basis : Array BasisElement) (cache : ReducerCache) (pending v : Nat) :
    Computation (Option Witness × Nat) := do
  let n := context.variables
  if v ≥ n then return (none, 0)
  let leads := leadExponents (← get).table basis
  -- The gate: a staircase of at most `pending / pendingRatio` monomials. A
  -- gated-out attempt charges nothing, so the statistics change only when the
  -- search runs.
  let some (B, reasons, index) := staircase n (min maxStaircase (pending / pendingRatio)) leads
    | return (none, 0)
  let N := B.size
  -- Targets: `x_v · b` outside `B`, then the variables outside `B`.
  let mut next : Array Nat := #[]
  let mut targets : Array (Array Nat) := #[]
  for b in B do
    let m := b.modify v (· + 1)
    match index[m]? with
    | some j => next := next.push j
    | none =>
      next := next.push (N + targets.size)
      targets := targets.push m
  let border := targets.size
  let mut variables : Array (Option Nat) := #[]
  for i in [:n] do
    let m := (Array.replicate n 0).set! i 1
    match index[m]? with
    | some j => variables := variables.push (some j)
    | none =>
      variables := variables.push none
      targets := targets.push m
  let some forms ← normalForms context limits basis cache B targets | return (none, 0)
  if forms.size != targets.size then return (none, 0)
  let pw := context.field.modulus
  -- Transposed Krylov sequence.
  let mut u : Array UInt64 := #[]
  let mut seed : UInt64 := 0x9e3779b97f4a7c15
  for _ in [:N] do
    seed := seed ^^^ (seed <<< 13)
    seed := seed ^^^ (seed >>> 7)
    seed := seed ^^^ (seed <<< 17)
    u := u.push (seed % pw)
  let xs : Array (Option Nat × Sparse) := (Array.range n).map fun i =>
    match variables[i]! with
    | some j => (some j, (#[], #[]))
    | none =>
      let k := border + ((List.range i).filter fun c => variables[c]!.isNone).length
      (none, forms.getD k (#[], #[]))
  let mut s : Array UInt64 := #[]
  let mut sx : Array (Array UInt64) := Array.replicate n #[]
  for k in [:2 * N] do
    s := s.push u[0]!
    if k < N then
      for i in [:n] do
        let value := match xs[i]! with
          | (some j, _) => u[j]!
          | (none, f) => sparseDot pw f u
        sx := sx.modify i (·.push value)
    let mut w : Array UInt64 := Array.emptyWithCapacity N
    for b in [:N] do
      let j := next[b]!
      w := w.push (if j < N then u[j]! else sparseDot pw (forms.getD (j - N) (#[], #[])) u)
    u := w
  let work := denseWork N border n
  have : ZMod64.Bounds pw.toNat := bounds context.field
  let some (chi, inverse, q) := point (p := pw.toNat) n N s sx | return (none, work)
  let form : RawPolynomial := #[⟨(Array.replicate n 0).set! v 1, 1⟩]
  let (steps, hints) := plan n v (generators.push form)
  return (some {
    staircase := B
    reasons
    modulus := words chi (N + 1)
    inverse := words inverse N
    point := q.map fun f => words f N
    form
    plan := steps
    hints }, work + steps.size * 3 * N * N)

/-- The verdict and work of the certified exit for the basis `basis` of the
ideal of `generators`, from the workspace values `scratch` (the arena without
its work counter, and the support scratch): run the search on `scratch` and
check its witness against the arena. -/
def outcome (context : Context) (limits : Limits) (generators : Array RawPolynomial)
    (basis : Array BasisElement) (cache : ReducerCache) (pending : Nat)
    (scratch : Workspace) : Bool × Nat :=
  let leads := basis.map (·.polynomial.monomial 0)
  if !finite context.variables (leadExponents scratch.table basis) then (false, 0) else
  match (search context (searchLimits limits) generators basis cache
      pending (context.variables - 1)).run scratch with
  | (.ok (some w, dense), after) =>
    (check context scratch.table leads generators w, after.statistics.work + dense)
  | (.ok (none, dense), after) => (false, after.statistics.work + dense)
  | (.error _, after) => (false, after.statistics.work)

/-- **The certified exit attempt**: charge the work of `outcome` and return
its verdict. Only the work counter changes, and the verdict depends only on the
arena, the support scratch and the flags of `limits`. -/
def attempt (context : Context) (limits : Limits) (generators : Array RawPolynomial)
    (basis : Array BasisElement) (cache : ReducerCache) (pending : Nat) : Computation Bool := do
  let s ← get
  let (ok, amount) := outcome context limits generators basis cache pending
    { table := { s.table with work := 0 }, support := s.support }
  spend limits amount
  return ok

end Exit
end Hex.Groebner
