/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexBasic.Rand
public import HexMvGcd.Fast

@[expose] public section

/-!
Zippel's sparse interpolation over a word-sized prime field.

The interpolated polynomial `H` is reached only through an image oracle,
which returns the coefficients of `H` in the main variable at a point of
the remaining variables, or `none` at a bad point. Variables are added one
at a time. The support found so far, the *skeleton*, fixes the unknowns
for the next variable: at each new value of that variable the coefficients
of each main-variable degree solve a transposed Vandermonde system whose
nodes are the skeleton monomials evaluated at a random point, using the
images at the successive powers of that point. Dense interpolation in the
new variable then extends the skeleton. One image beyond the size of the
largest system checks every solve, and a failed check, a repeated node or
an image of the wrong degree abandons the attempt.

Nothing here is trusted. A polynomial assembled from these images reaches
a caller only as a gcd candidate, which `checkedCandidate?` and `checkGcd`
then accept or reject.
-/

namespace Hex.MvPoly.Zippel

open Hex

variable {p : Nat} [ZMod64.Bounds p]

/-! # Linear factors and Vandermonde systems -/

/-- `(z - k) · m` for coefficient arrays, lowest degree first. -/
def mulLinear (m : Array (ZMod64 p)) (k : ZMod64 p) : Array (ZMod64 p) :=
  (List.range (m.size + 1)).toArray.map fun e =>
    (if e = 0 then 0 else m.getD (e - 1) 0) - k * m.getD e 0

/-- The quotient of `M` by `z - k`, dropping the remainder. -/
def divLinear (M : Array (ZMod64 p)) (k : ZMod64 p) : Array (ZMod64 p) :=
  let t := M.size - 1
  let run := (List.range t).foldl
    (fun (state : ZMod64 p × List (ZMod64 p)) i =>
      let q := M.getD (t - i) 0 + k * state.1
      (q, q :: state.2))
    ((0 : ZMod64 p), ([] : List (ZMod64 p)))
  run.2.toArray

/-- Horner evaluation of a coefficient array, lowest degree first. -/
def horner (q : Array (ZMod64 p)) (k : ZMod64 p) : ZMod64 p :=
  q.foldr (fun c acc => c + k * acc) 0

/-- `∏ (z - k)` over the nodes. -/
def master (nodes : Array (ZMod64 p)) : Array (ZMod64 p) :=
  nodes.foldl mulLinear #[1]

variable [ZMod64.PrimeModulus p]

/-- Solve the transposed Vandermonde system `∑ᵢ cᵢ kᵢ^e = vₑ` for
`e < nodes.size`, with `kᵢ` the nodes and `vₑ` the values. With
`q_i = master / (z - kᵢ)`, the pairing `∑ₑ q_{i,e} vₑ` is `cᵢ qᵢ(kᵢ)`, so
each unknown costs one division by a linear factor. A repeated node
makes `qᵢ(kᵢ) = 0` and the system singular, and gives `none`. -/
def vandermondeSolve? (nodes values : Array (ZMod64 p)) :
    Option (Array (ZMod64 p)) :=
  if values.size < nodes.size then none
  else
    let M := master nodes
    nodes.mapM fun k =>
      let q := divLinear M k
      let denom := horner q k
      if denom == 0 then none
      else
        let num := (List.range q.size).foldl
          (fun s e => s + q.getD e 0 * values.getD e 0) 0
        some (num * denom⁻¹)

/-- Coefficients, lowest degree first, of the polynomial of degree below
`points.size` through `(points[i], values[i])`, by Lagrange's formula with
the same linear-factor quotients. A repeated point gives `none`. -/
def interpolate? (points values : Array (ZMod64 p)) :
    Option (Array (ZMod64 p)) :=
  let M := master points
  (List.range points.size).foldlM
    (fun (acc : Array (ZMod64 p)) i =>
      let x := points.getD i 0
      let q := divLinear M x
      let denom := horner q x
      if denom == 0 then none
      else
        let s := values.getD i 0 * denom⁻¹
        some ((List.range acc.size).toArray.map fun e =>
          acc.getD e 0 + s * q.getD e 0))
    (Array.replicate points.size 0)

/-! # Points and monomials -/

/-- Value of a monomial at a point. -/
def monoValue {n : Nat} (a : Array (ZMod64 p)) (m : Mono n) : ZMod64 p :=
  (List.range n).foldl (fun acc j =>
    let e := m.toArray.getD j 0
    if e = 0 then acc else acc * a.getD j 0 ^ e) 1

/-- Value at a point of a polynomial in the non-main variables given by its
integer terms, reduced modulo `p`. -/
def evalTerms {n : Nat} (a : Array (ZMod64 p)) (terms : List (Mono n × Int)) :
    ZMod64 p :=
  terms.foldl (fun acc term =>
    acc + ZMod64.intCast p term.2 * monoValue a term.1) 0

/-- `count` independent nonzero residues. -/
def nonzeroSample (count : Nat) (r : Rand) : Option (Array (ZMod64 p) × Rand) :=
  (List.range count).foldlM
    (fun (state : Array (ZMod64 p) × Rand) _ =>
      match state.2.nat (p - 1) 8 with
      | .ok (v, r') => some (state.1.push (ZMod64.ofNat p (v + 1)), r')
      | .error _ => none)
    (#[], r)

/-! # The gcd image oracle -/

/-- A polynomial in the main variable whose coefficients are integer
polynomials in the other `n` variables, as term lists. The last entry
is nonzero. -/
abbrev Coeffs (n : Nat) := Array (List (Mono n × Int))

/-- The image of `γ · gcd(f, h) / lc(gcd(f, h))` at a point: the univariate
gcd of the images, scaled so that its leading coefficient is `γ(a)`. It is
`none` when a degree of `f` or `h` in the main variable drops or `γ(a)`
vanishes. Whenever `lc(gcd)` divides `γ`, this is the image of one fixed
polynomial at every point where the univariate gcd has the true degree. -/
def gcdImage? {n : Nat} (f h : Coeffs n) (gamma : List (Mono n × Int))
    (a : Array (ZMod64 p)) : Option (Array (ZMod64 p)) :=
  let fa := DensePoly.ofList (f.toList.map (evalTerms a))
  let ha := DensePoly.ofList (h.toList.map (evalTerms a))
  let ga := evalTerms a gamma
  if fa.size != f.size || ha.size != h.size || ga == 0 then none
  else
    let g := DensePoly.gcd fa ha
    if g.size = 0 then none
    else
      let s := ga * (g.coeff (g.size - 1))⁻¹
      some ((List.range g.size).toArray.map fun d => s * g.coeff d)

/-! # Variable-by-variable interpolation -/

/-- Support of the interpolated polynomial found so far, with the
coefficients at the current point, indexed by degree in the main
variable. -/
abbrev Skeleton (n : Nat) (p : Nat) [ZMod64.Bounds p] :=
  Array (Array (Mono n × ZMod64 p))

/-- Images at the points `θ^(e+1)` for `e ≤ T`: the first `j` coordinates
are powers of `θ`, coordinate `j` is `β`, and the rest come from the
anchor. The exponents start at one so that no image is taken at the point
whose powered coordinates are all `1`. Every image must have exactly `size`
coefficients. -/
def powerImages? (image : Array (ZMod64 p) → Option (Array (ZMod64 p)))
    (n j size T : Nat) (theta anchor : Array (ZMod64 p)) (beta : ZMod64 p) :
    Option (Array (Array (ZMod64 p))) :=
  (List.range (T + 1)).toArray.mapM fun e =>
    let point := (List.range n).toArray.map fun idx =>
      if idx < j then theta.getD idx 0 ^ (e + 1)
      else if idx = j then beta else anchor.getD idx 0
    match image point with
    | none => none
    | some coeffs => if coeffs.size = size then some coeffs else none

/-- Solve every main-degree block from one set of power images and check
each solve against the remaining images. The images at `θ^(e+1)` give the
Vandermonde system in the unknowns `cᵢ kᵢ`, and the nodes are nonzero. -/
def solveBlocks? {n : Nat} (skel : Skeleton n p) (nodes : Array (Array (ZMod64 p)))
    (images : Array (Array (ZMod64 p))) : Option (Array (Array (ZMod64 p))) :=
  (List.range skel.size).toArray.mapM fun d =>
    let ks := nodes.getD d #[]
    let values := images.map fun img => img.getD d 0
    let solved :=
      if ks.size = 0 then some #[]
      else vandermondeSolve? ks values
    match solved with
    | none => none
    | some scaled =>
        if ks.any (· == 0) then none
        else
          let cs := (List.range ks.size).toArray.map fun i =>
            scaled.getD i 0 * (ks.getD i 0)⁻¹
          let consistent := (List.range values.size).all fun e =>
            let lhs := (List.range ks.size).foldl
              (fun s i => s + cs.getD i 0 * ks.getD i 0 ^ (e + 1)) 0
            lhs == values.getD e 0
          if consistent then some cs else none

/-- Exponent vector with `e` added in coordinate `j`. -/
def bump {n : Nat} (m : Mono n) (j e : Nat) : Mono n :=
  if h : j < n then m.set j (m[j] + e) h else m

/-- Add variable `j`, of degree at most `bound` in the interpolated
polynomial, to the skeleton. `anchor` holds the current values of the
variables not yet added; coordinate `j` of it is the first interpolation
point. -/
def addVariable? {n : Nat} (image : Array (ZMod64 p) → Option (Array (ZMod64 p)))
    (j bound : Nat) (anchor : Array (ZMod64 p)) (skel : Skeleton n p)
    (r : Rand) : Option (Skeleton n p × Rand) := do
  if bound = 0 then return (skel, r)
  let (theta, r) ← nonzeroSample n r
  let (betas, r) ← nonzeroSample bound r
  -- Interpolation in `x_j` needs distinct values, whatever the skeleton.
  let points := #[anchor.getD j 0] ++ betas
  if (List.range points.size).any (fun i =>
      (List.range i).any fun k => points.getD k 0 == points.getD i 0) then
    none
  let nodes := skel.map fun block => block.map fun term => monoValue theta term.1
  let T := skel.foldl (fun acc block => max acc block.size) 0
  let solutions ← betas.mapM fun beta => do
    let images ← powerImages? image n j skel.size T theta anchor beta
    solveBlocks? skel nodes images
  let extended ← (List.range skel.size).toArray.mapM fun d =>
    let block := skel.getD d #[]
    (List.range block.size).foldlM
      (fun (acc : Array (Mono n × ZMod64 p)) i => do
        let values := #[(block.getD i (0, 0)).2] ++
          solutions.map fun sol => (sol.getD d #[]).getD i 0
        let coeffs ← interpolate? points values
        let m := (block.getD i (0, 0)).1
        pure <| (List.range coeffs.size).foldl (fun acc e =>
          let c := coeffs.getD e 0
          if c == 0 then acc else acc.push (bump m j e, c)) acc)
      #[]
  return (extended, r)

/-- Interpolate the polynomial behind `image` in all `n` non-main
variables, given a degree bound for each. The image at a random anchor
fixes the degree in the main variable and the first skeleton. -/
def interpolateAll? {n : Nat} (image : Array (ZMod64 p) → Option (Array (ZMod64 p)))
    (bounds : Array Nat) (r : Rand) : Option (Skeleton n p × Rand) := do
  let (anchor, r) ← nonzeroSample n r
  let first ← image anchor
  let skel : Skeleton n p := first.map fun c =>
    if c == 0 then #[] else #[(Mono.zero, c)]
  (List.range n).foldlM
    (fun (state : Skeleton n p × Rand) j =>
      addVariable? image j (bounds.getD j 0) anchor state.1 state.2)
    (skel, r)

/-- Coefficients of a known skeleton at a fresh prime or point, from one set
of power images in all variables: the step that reuses a skeleton across
primes. -/
def solveSkeleton? {n : Nat} (image : Array (ZMod64 p) → Option (Array (ZMod64 p)))
    (support : Array (Array (Mono n))) (r : Rand) :
    Option (Array (Array (ZMod64 p)) × Rand) := do
  let (theta, r) ← nonzeroSample n r
  let skel : Skeleton n p := support.map fun block => block.map fun m => (m, 0)
  let nodes := support.map fun block => block.map (monoValue theta)
  let T := support.foldl (fun acc block => max acc block.size) 0
  let images ← powerImages? image n n support.size T theta #[] 0
  let solved ← solveBlocks? skel nodes images
  return (solved, r)

/-! # Assembly -/

/-- Symmetric integer representative of a residue. -/
def symmetric (c : ZMod64 p) : Int :=
  let v := c.toNat
  if 2 * v > p then Int.ofNat v - Int.ofNat p else Int.ofNat v

/-- The polynomial with the skeleton's terms, the main variable placed
first, and coefficients lifted by `lift`. -/
def assemble {n : Nat} {α : Type} {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp] (lift : α → Int) (skel : Array (Array (Mono n × α))) :
    MvPoly (n + 1) Int cmp :=
  ofTerms <| (List.range skel.size).flatMap fun d =>
    (skel.getD d #[]).toList.map fun term =>
      (((#v[d] ++ term.1).cast (Nat.add_comm 1 n) : Mono (n + 1)), lift term.2)

end Hex.MvPoly.Zippel
