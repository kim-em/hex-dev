/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexBasic.Rand
public import HexModular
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
a caller only as a gcd candidate, which `intCheckedCandidate?` and
`checkGcd` then accept or reject.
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
coefficients. The image oracle runs in `m`, so a caller can interleave a tick with each
image. -/
def powerImagesM {m : Type → Type v} [Monad m]
    (image : Array (ZMod64 p) → m (Option (Array (ZMod64 p))))
    (n j size T : Nat) (theta anchor : Array (ZMod64 p)) (beta : ZMod64 p) :
    OptionT m (Array (Array (ZMod64 p))) :=
  (List.range (T + 1)).toArray.mapM fun e => do
    let point := (List.range n).toArray.map fun idx =>
      if idx < j then theta.getD idx 0 ^ (e + 1)
      else if idx = j then beta else anchor.getD idx 0
    let coeffs ← OptionT.mk (image point)
    if coeffs.size = size then pure coeffs else failure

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
def addVariableM {m : Type → Type v} [Monad m] {n : Nat}
    (image : Array (ZMod64 p) → m (Option (Array (ZMod64 p))))
    (j bound : Nat) (anchor : Array (ZMod64 p)) (skel : Skeleton n p)
    (r : Rand) : OptionT m (Skeleton n p × Rand) := do
  if bound = 0 then return (skel, r)
  let (theta, r) ← OptionT.mk (pure (nonzeroSample n r))
  let (betas, r) ← OptionT.mk (pure (nonzeroSample bound r))
  -- Interpolation in `x_j` needs distinct values, whatever the skeleton.
  let points := #[anchor.getD j 0] ++ betas
  if (List.range points.size).any (fun i =>
      (List.range i).any fun k => points.getD k 0 == points.getD i 0) then
    failure
  let nodes := skel.map fun block => block.map fun term => monoValue theta term.1
  let T := skel.foldl (fun acc block => max acc block.size) 0
  let solutions ← betas.mapM fun beta => do
    let images ← powerImagesM image n j skel.size T theta anchor beta
    OptionT.mk (pure (solveBlocks? skel nodes images))
  let extended ← OptionT.mk <| pure <| (List.range skel.size).toArray.mapM fun d =>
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
def interpolateAllM {m : Type → Type v} [Monad m] {n : Nat}
    (image : Array (ZMod64 p) → m (Option (Array (ZMod64 p))))
    (bounds : Array Nat) (r : Rand) : OptionT m (Skeleton n p × Rand) := do
  let (anchor, r) ← OptionT.mk (pure (nonzeroSample n r))
  let first ← OptionT.mk (image anchor)
  let skel : Skeleton n p := first.map fun c =>
    if c == 0 then #[] else #[(Mono.zero, c)]
  (List.range n).foldlM
    (fun (state : Skeleton n p × Rand) j =>
      addVariableM image j (bounds.getD j 0) anchor state.1 state.2)
    (skel, r)

/-- `interpolateAllM` with a pure image oracle. -/
def interpolateAll? {n : Nat} (image : Array (ZMod64 p) → Option (Array (ZMod64 p)))
    (bounds : Array Nat) (r : Rand) : Option (Skeleton n p × Rand) :=
  Id.run (interpolateAllM (fun a => pure (image a)) bounds r).run

/-- Coefficients of a known skeleton at a fresh prime or point, from one set
of power images in all variables: the step that reuses a skeleton across
primes. -/
def solveSkeletonM {m : Type → Type v} [Monad m] {n : Nat}
    (image : Array (ZMod64 p) → m (Option (Array (ZMod64 p))))
    (support : Array (Array (Mono n))) (r : Rand) :
    OptionT m (Array (Array (ZMod64 p)) × Rand) := do
  let (theta, r) ← OptionT.mk (pure (nonzeroSample n r))
  let skel : Skeleton n p := support.map fun block => block.map fun m => (m, 0)
  let nodes := support.map fun block => block.map (monoValue theta)
  let T := support.foldl (fun acc block => max acc block.size) 0
  let images ← powerImagesM image n n support.size T theta #[] 0
  let solved ← OptionT.mk (pure (solveBlocks? skel nodes images))
  return (solved, r)

/-- `solveSkeletonM` with a pure image oracle. -/
def solveSkeleton? {n : Nat} (image : Array (ZMod64 p) → Option (Array (ZMod64 p)))
    (support : Array (Array (Mono n))) (r : Rand) :
    Option (Array (Array (ZMod64 p)) × Rand) :=
  Id.run (solveSkeletonM (fun a => pure (image a)) support r).run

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

namespace Hex.MvPoly

open Zippel

/-! # The integer layer -/

/-- The leading-coefficient multiple used to normalize images: the single
term among the leading coefficients of `f` and `h` in the main variable,
or the monomial and integer gcd of both when both are single terms. -/
def zippelGamma? {n : Nat} (f h : Coeffs n) : Option (List (Mono n × Int)) :=
  match f.back?.getD [], h.back?.getD [] with
  | [a], [b] =>
      some [(Vector.zipWith min a.1 b.1, Int.ofNat (Int.gcd a.2 b.2))]
  | [a], _ => some [a]
  | _, [b] => some [b]
  | _, _ => none

/-- Coefficients in variable zero, as term lists in the other variables. -/
def zippelCoeffs {n : Nat} {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp] (f : MvPoly (n + 1) Int cmp) : Coeffs n :=
  (toUnivariate (0 : Fin (n + 1)) Mono.lex f).toArray.map termsList

/-- CRT state over one support. -/
structure ZippelCrt (n : Nat) where
  /-- The monomial support of each coefficient in the main variable, shared by every prime folded in
  so far. -/
  support : Array (Array (Mono n))
  /-- The running CRT accumulator for each coefficient of each support monomial. -/
  coeffs : Array (Array Modular.Crt)
  /-- The symmetric CRT values before the most recent prime was folded in, used to detect that the
  lift has stabilized. -/
  previous : Option (Array (Array Int))

/-- Interpolate at one prime, reusing `support?` when it is given and
solves; otherwise the full variable-by-variable interpolation runs. Each
attempt draws from a generator seeded by a fresh word, so a failed attempt
never hands its draws on. `tick` runs before each image GCD. -/
def zippelAtPrimeM {m : Type → Type v} [Monad m] (tick : m PUnit)
    {n : Nat} (P : ZMod64.Prime) (f h : Coeffs n)
    (gamma : List (Mono n × Int)) (bounds : Array Nat)
    (support? : Option (Array (Array (Mono n)))) (r : Rand) :
    m (Option (Array (Array (Mono n)) × Array (Array Int)) × Rand) :=
  letI : ZMod64.Bounds P.m := P.bounds
  letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
  let image := fun a => do tick; pure (gcdImage? (p := P.m) f h gamma a)
  let lift := fun (c : ZMod64 P.m) => Int.ofNat c.toNat
  let full := fun (r : Rand) => do
    let (seed, r') := r.next
    match ← (interpolateAllM (n := n) image bounds ⟨seed⟩).run with
    | none => pure (none, r')
    | some (skel, _) =>
        pure (some (skel.map (·.map (·.1)), skel.map (·.map fun t => lift t.2)), r')
  match support? with
  | none => full r
  | some support => do
      let (seed, r') := r.next
      match ← (solveSkeletonM image support ⟨seed⟩).run with
      | some (cs, _) => pure (some (support, cs.map (·.map lift)), r')
      | none => full r'

/-- Fold one prime's residues into the CRT state, starting afresh when the
support changed. -/
def ZippelCrt.offer {n : Nat} (state? : Option (ZippelCrt n)) (modulus : Nat)
    (support : Array (Array (Mono n))) (residues : Array (Array Int)) :
    Option (ZippelCrt n) :=
  let start := do
    let coeffs ← residues.mapM (·.mapM fun c => Modular.Crt.init.push c modulus)
    pure (ZippelCrt.mk support coeffs none)
  match state? with
  | some state =>
      if state.support == support then
        match (state.coeffs.zip residues).mapM
            (fun (pair : Array Modular.Crt × Array Int) =>
              (pair.1.zip pair.2).mapM fun (q : Modular.Crt × Int) =>
                q.1.push q.2 modulus) with
        | some coeffs =>
            some (ZippelCrt.mk state.support coeffs
              (some (state.coeffs.map fun cs => cs.map (·.value))))
        | none => start
      else start
  | none => start

/-- The integer candidate from symmetric CRT values: the polynomial with
the main variable first, its monomial and integer content removed. -/
def zippelCandidate {n : Nat} {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp] (support : Array (Array (Mono n)))
    (values : Array (Array Int)) : MvPoly (n + 1) Int cmp :=
  let raw : MvPoly (n + 1) Int cmp := assemble id
    ((support.zip values).map fun (ms, cs) => ms.zip cs)
  let terms := raw.termsList
  match terms with
  | [] => raw
  | first :: rest =>
      let low := rest.foldl (fun m t => Vector.zipWith min m t.1) first.1
      let g := terms.foldl (fun g t => Int.gcd g t.2) 0
      polyNormalize <| ofTerms <| terms.map fun t =>
        (Vector.zipWith (· - ·) t.1 low, t.2 / Int.ofNat g)

/-- Integer Zippel loop over word primes with variable zero as the main
variable.  A candidate is offered to `accept` once the accumulated CRT
lifts of two successive primes agree on the same support; a rejected
candidate lets the loop go on to the next prime.  When the primes run out
the last accumulated lift is offered once more, unless it had already stabilized (and so was
already offered).  `tick` runs
before each prime, so a caller in `CoreM` can raise the heartbeat error
between them. -/
def intZippelLoopM {m : Type → Type v} [Monad m] (tick : m PUnit)
    {n : Nat} {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp] {β : Type} (accept : MvPoly (n + 1) Int cmp → m (Option β))
    (fC hC : Coeffs n) (gamma : List (Mono n × Int)) (bounds : Array Nat) :
    List ZMod64.Prime → Option (ZippelCrt n) → Rand → m (Option β × Rand)
  | [], state?, r =>
      match state? with
      | some state =>
          let values := state.coeffs.map (·.map (·.value))
          if state.previous == some values then pure (none, r)
          else return (← accept (zippelCandidate state.support values), r)
      | none => pure (none, r)
  | P :: primes, state?, r => do
      tick
      let run ← zippelAtPrimeM tick P fC hC gamma bounds
        (state?.map (·.support)) r
      match run.1 with
      | none => intZippelLoopM tick accept fC hC gamma bounds primes state? run.2
      | some (support, residues) =>
          match ZippelCrt.offer state? P.m support residues with
          | none => intZippelLoopM tick accept fC hC gamma bounds primes state? run.2
          | some state =>
              let values := state.coeffs.map (·.map (·.value))
              let accepted ←
                if state.previous == some values then
                  accept (zippelCandidate state.support values)
                else pure none
              match accepted with
              | some result => pure (some result, run.2)
              | none =>
                  intZippelLoopM tick accept fC hC gamma bounds primes (some state) run.2

/-- Involution exchanging variable zero and `main`. -/
def zippelSwap {n : Nat} (main : Fin n) : Fin n → Fin n :=
  let zero : Fin n := ⟨0, Nat.zero_lt_of_lt main.isLt⟩
  fun i => if i = zero then main else if i = main then zero else i

/-- The main variable: among the variables of positive degree in both
inputs at which one of the two leading coefficients is a single term, the
one of smallest larger degree. -/
def zippelMain? {n : Nat} {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp] (f h : MvPoly (n + 1) Int cmp) : Option (Fin (n + 1)) :=
  (List.finRange (n + 1)).foldl (fun best i =>
    let df := degreeOf i f
    let dh := degreeOf i h
    if df = 0 || dh = 0 then best
    else
      let single := fun (q : MvPoly (n + 1) Int cmp) (d : Nat) =>
        (q.termsList.filter fun t => t.1[i] == d).length == 1
      if !(single f df || single h dh) then best
      else match best with
        | none => some i
        | some j =>
            if max df dh < max (degreeOf j f) (degreeOf j h) then some i
            else best) none

/-- Monomials of a dense polynomial with the same degrees, capped. -/
def denseCount {n : Nat} {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    (f : MvPoly n Int cmp) (cap : Nat) : Nat :=
  (List.finRange n).foldl (fun acc i => min cap (acc * (degreeOf i f + 1))) 1

/-- Word primes tried by the integer Zippel route. -/
def zippelPrimeFuel : Nat := 8

/-- Main variables tried by the constant-leading-coefficient attempt of
`intZippelCertM`. -/
def zippelConstLeadTries : Nat := 3

/-- The candidate main variables of the constant-leading-coefficient attempt:
those of positive degree in both inputs whose degree bounds under a constant
`γ`, and whose own larger degree, fit the sparse budget of `intZippelAtMainM`,
lowest larger degree first. The second condition bounds the dense images the probes
build. -/
def zippelConstLeadMains {n : Nat} {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp] (f h : MvPoly (n + 1) Int cmp) : List (Fin (n + 1)) :=
  let small := fun (i : Fin (n + 1)) => min (degreeOf i f) (degreeOf i h)
  let total := (List.finRange (n + 1)).foldl (fun s i => s + small i) 0
  let budget := 4 * (f.termsList.length + h.termsList.length) + 64
  let key := fun (i : Fin (n + 1)) => max (degreeOf i f) (degreeOf i h)
  let fits := fun (i : Fin (n + 1)) =>
    small i != 0 && total - small i ≤ budget && key i ≤ budget
  ((List.finRange (n + 1)).filter fits).mergeSort fun i j => key i ≤ key j

/-- Whether the monic gcd image at `a`, with `main` as the main variable,
has positive degree. A gcd of degree zero in `main` has a constant image
at almost every point, from which no candidate can be interpolated. -/
def zippelMonicProbe {k : Nat} {cmp : Mono (k + 1) → Mono (k + 1) → Ordering}
    [IsMonomialOrder cmp] {q : Nat} [ZMod64.Bounds q] (a : Array (ZMod64 q))
    (f h : MvPoly (k + 1) Int cmp) (main : Fin (k + 1)) : Bool :=
  let swap := zippelSwap main
  match gcdImage? (p := q) (zippelCoeffs (rename cmp swap f))
      (zippelCoeffs (rename cmp swap h)) [(Mono.zero, 1)] a with
  | some g => g.size > 1
  | none => false

/-- Zippel at the main variable `main` with images normalized by `gamma`,
over `primes`: the main variable is swapped to position zero, the degree
bounds are those of `gamma` plus the smaller input degree, and the run
declines when they exceed the sparse budget. -/
def intZippelAtMainM {m : Type → Type v} [Monad m] (tick : m PUnit)
    {k : Nat} {cmp : Mono (k + 1) → Mono (k + 1) → Ordering} [IsMonomialOrder cmp]
    (f h : MvPoly (k + 1) Int cmp) (main : Fin (k + 1))
    (gamma : Coeffs k → Coeffs k → Option (List (Mono k × Int)))
    (primeFuel : Nat) (r : Rand) : m (Option (GcdCert (k + 1) Int cmp) × Rand) :=
  let swap := zippelSwap main
  let f' := rename cmp swap f
  let h' := rename cmp swap h
  let fC := zippelCoeffs f'
  let hC := zippelCoeffs h'
  match gamma fC hC with
  | none => pure (none, r)
  | some gamma =>
      let gammaPoly : MvPoly k Int Mono.lex := ofTerms gamma
      let bounds := (List.finRange k).toArray.map fun j =>
        degreeOf j gammaPoly + min (degreeOf j.succ f') (degreeOf j.succ h')
      -- Each prime costs at least one image per unit of degree bound;
      -- beyond the input size that is no longer sparse work.
      let budget := 4 * (f.termsList.length + h.termsList.length) + 64
      if bounds.foldl (· + ·) 0 > budget then pure (none, r) else
      -- Primes dividing a leading coefficient's scalar or `γ`'s
      -- give no image, so they are skipped without charge.  A
      -- supply within `wordPrimes` is its prefix, so the usual call
      -- repeats none of the trial division that generated it.
      let scalars := [(gamma.head?.map (·.2)).getD 1,
        ((fC.back?.bind List.head?).map (·.2)).getD 1,
        ((hC.back?.bind List.head?).map (·.2)).getD 1]
      let supply :=
        if primeFuel + 8 ≤ wordPrimes.length then
          wordPrimes.take (primeFuel + 8)
        else (ZMod64.primesBelow (2 ^ 31 - 1) (primeFuel + 8)).toList
      let primes :=
        (supply.filter
          fun P => scalars.all fun c => c % Int.ofNat P.m != 0).take primeFuel
      let accept := fun (candidate : MvPoly (k + 1) Int cmp) =>
        intCheckedCandidateM tick f h (rename cmp swap candidate)
      intZippelLoopM tick accept fC hC gamma bounds primes none r

/-- The constant multiple of the gcd's leading coefficient used by the
constant-leading-coefficient attempt: the integer gcd of the contents of the two
leading coefficients. When the gcd's leading coefficient is a constant it divides
both contents, hence this. -/
def zippelConstGamma? {n : Nat} (f h : Coeffs n) : Option (List (Mono n × Int)) :=
  let content := fun (c : List (Mono n × Int)) => c.foldl (fun g t => Int.gcd g t.2) 0
  some [(Mono.zero, Int.ofNat (Nat.gcd (content (f.back?.getD []))
    (content (h.back?.getD []))))]

/-- The constant-leading-coefficient attempt: Zippel with the constant `γ` of
`zippelConstGamma?` at each of `mains` in turn, on at most one prime each, returning the
first certificate found. A variable gets no prime when its degree bounds exceed the sparse
budget, or when every word prime in the supply divides `γ` or a leading scalar. Its images
are the univariate gcds scaled to leading coefficient `γ`. When the gcd's leading
coefficient in the main variable is a constant, this normalization is valid at good images;
unlucky images and reconstruction from a single prime can still make the attempt at that
variable decline. A candidate is accepted only if it passes the checker
`intCheckedCandidateM`; otherwise the next main variable is tried. -/
def intZippelConstLeadLoopM {m : Type → Type v} [Monad m] (tick : m PUnit)
    {k : Nat} {cmp : Mono (k + 1) → Mono (k + 1) → Ordering} [IsMonomialOrder cmp]
    (f h : MvPoly (k + 1) Int cmp) :
    List (Fin (k + 1)) → Rand → m (Option (GcdCert (k + 1) Int cmp) × Rand)
  | [], r => pure (none, r)
  | main :: rest, r => do
      let run ← intZippelAtMainM tick f h main zippelConstGamma? 1 r
      match run.1 with
      | some cert => pure (some cert, run.2)
      | none => intZippelConstLeadLoopM tick f h rest run.2

/-- Up to `count` of `mains`, in order: the first ones passing `zippelMonicProbe` at `a`, with
`tick` before each probe. Fewer are returned when fewer pass. -/
def zippelConstLeadSelectM {m : Type → Type v} [Monad m] (tick : m PUnit)
    {k : Nat} {cmp : Mono (k + 1) → Mono (k + 1) → Ordering} [IsMonomialOrder cmp]
    {q : Nat} [ZMod64.Bounds q] (a : Array (ZMod64 q)) (f h : MvPoly (k + 1) Int cmp) :
    Nat → List (Fin (k + 1)) → m (List (Fin (k + 1)))
  | 0, _ => pure []
  | _, [] => pure []
  | count + 1, main :: rest => do
      tick
      if zippelMonicProbe a f h main then
        return main :: (← zippelConstLeadSelectM tick a f h count rest)
      else zippelConstLeadSelectM tick a f h (count + 1) rest

/-- The constant-leading-coefficient attempt over at most
`zippelConstLeadTries` main variables: the first ones of `zippelConstLeadMains`
whose monic image at one random point has positive degree, tried in order. It is
opportunistic: a probe can veto a usable variable at an unlucky point, or pass
one whose gcd has degree zero in it. `tick` runs before each probe, prime and
image. -/
def intZippelConstLeadM {m : Type → Type v} [Monad m] (tick : m PUnit)
    {k : Nat} {cmp : Mono (k + 1) → Mono (k + 1) → Ordering} [IsMonomialOrder cmp]
    (f h : MvPoly (k + 1) Int cmp) (r : Rand) :
    m (Option (GcdCert (k + 1) Int cmp) × Rand) :=
  match wordPrimes with
  | [] => pure (none, r)
  | P :: _ =>
      letI : ZMod64.Bounds P.m := P.bounds
      match nonzeroSample (p := P.m) k r with
      | none => pure (none, r)
      | some (a, r') => do
          let mains ←
            zippelConstLeadSelectM tick a f h zippelConstLeadTries (zippelConstLeadMains f h)
          intZippelConstLeadLoopM tick f h mains r'

/-- Zippel's sparse modular gcd for route-0-reduced integer inputs.  It
declines on dense inputs, which stay with Brown.  When some leading
coefficient in a variable is a single term, that term is a known multiple of
the gcd's leading coefficient and normalizes the images.  Otherwise the
constant-leading-coefficient attempt (`intZippelConstLeadM`) tries a constant
`γ`, which can find the gcd when its leading coefficient in one of the tried
main variables is a constant. The candidate is accepted only through `intCheckedCandidateM`, and
`tick` runs before each prime and image. -/
def intZippelCertM {m : Type → Type v} [Monad m] (tick : m PUnit)
    {n : Nat} (cmp : Mono n → Mono n → Ordering)
    [order : IsMonomialOrder cmp]
    (primeFuel : Nat) (f h : MvPoly n Int cmp) (r : Rand) :
    m (Option (GcdCert n Int cmp) × Rand) :=
  match n, cmp, order, f, h with
  | 0, _, _, _, _ => pure (none, r)
  | k + 1, cmp, _, f, h =>
      let sparse := fun (q : MvPoly (k + 1) Int cmp) =>
        4 * q.termsList.length ≤ denseCount q (4 * q.termsList.length + 1)
      if !(sparse f && sparse h) then pure (none, r)
      else
        match zippelMain? f h with
        | none => intZippelConstLeadM tick f h r
        | some main => intZippelAtMainM tick f h main zippelGamma? primeFuel r

/-- Zippel's sparse route: `intZippelCertM` with no tick. -/
def intZippelCert? {n : Nat} (cmp : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp]
    (primeFuel : Nat) (f h : MvPoly n Int cmp) (r : Rand) :
    Option (GcdCert n Int cmp) × Rand :=
  Id.run (intZippelCertM (pure PUnit.unit) cmp primeFuel f h r)

end Hex.MvPoly
