/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexBasic.Float
public import HexRoots.Bisection
public import HexRoots.Cauchy

public section

/-!
Floating-point seeding for the complex root isolator.

`Seed.approx` runs the Aberth–Ehrlich simultaneous iteration in binary64
arithmetic and returns one estimate per root, each with an error radius.
`Seed.work?` uses the estimates to guide the coarse levels of the
subdivision: starting from the root-bound square, it splits every square and
keeps a child only when some estimate lies within the child's circumscribed
disc enlarged by that estimate's error radius. A square near an estimate whose
error radius exceeds the square's half-width is not split further. Only
children below precision `seedPrec` are discarded this way.

Nothing about the floating-point values is trusted. A wrong estimate can only
discard a square that contains a root, or retain one that does not. The
isolator certifies each guided component exactly, checks the collected atoms
with `Seed.accepts` (one per degree, at the target precision, pairwise
disjoint discs), and otherwise falls back to the exact pipeline.
-/
namespace Hex

namespace Seed

/-- A floating-point root estimate `re + im·i` with error radius `err`. -/
structure Approx where
  /-- Real part. -/
  re : Float
  /-- Imaginary part. -/
  im : Float
  /-- Heuristic distance to the nearest root. -/
  err : Float
deriving Inhabited

/-- The precision below which floating-point estimates may discard squares. -/
@[expose] def seedPrec : Int := 32

private abbrev C := Float × Float

@[inline] private def add (a b : C) : C := (a.1 + b.1, a.2 + b.2)
@[inline] private def sub (a b : C) : C := (a.1 - b.1, a.2 - b.2)
@[inline] private def mul (a b : C) : C :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
/-- Modulus, scaled so that no intermediate square overflows. -/
@[inline] private def abs (a : C) : Float :=
  let m := max a.1.abs a.2.abs
  if m == 0 then 0 else
    let x := a.1 / m
    let y := a.2 / m
    m * Float.sqrt (x * x + y * y)
@[inline] private def div (a b : C) : C :=
  let d := b.1 * b.1 + b.2 * b.2
  ((a.1 * b.1 + a.2 * b.2) / d, (a.2 * b.1 - a.1 * b.2) / d)

/-- `c · 2^(-shift)` in binary64, keeping the top 60 bits of `c`. -/
private def scaled (c : Int) (shift : Nat) : Float :=
  let a := c.natAbs
  let drop := a.log2 - 60
  let m := Float.scaleB (Float.ofNat (a >>> drop)) ((drop : Int) - shift)
  if c < 0 then -m else m

/-- The value, derivative and absolute-value bound `Σ |cⱼ| |z|ʲ` of the
polynomial with coefficients `cs` at `z`. -/
private def eval (cs : Array Float) (z : C) : C × C × Float := Id.run do
  let az := abs z
  let mut v : C := (0, 0)
  let mut d : C := (0, 0)
  let mut b : Float := 0
  for jr in [0:cs.size] do
    let c := cs[cs.size - 1 - jr]!
    d := add (mul d z) v
    v := add (mul v z) (c, 0)
    b := b * az + c.abs
  return (v, d, b)

/-- Number of Aberth iterations. Convergence is cubic near simple roots, so
the cap only matters for inputs whose estimates are later discarded. -/
private def iterations : Nat := 400

/-- Aberth–Ehrlich estimates for the roots of `p`, or `#[]` when `p` is
constant, when normalising by the leading coefficient loses a nonzero
coefficient, or when some value is not finite. The heuristic error radius is
`n·|p(z)|/|p′(z)|` (a root lies within it in exact arithmetic) with `|p(z)|`
raised by `ε·Σ |cⱼ| |z|ʲ`, the scale of the evaluation's rounding error. -/
def approx (p : ZPoly) : Array Approx := Id.run do
  let n := p.natDegree
  if n = 0 then return #[]
  let shift := p.leadingCoeff.natAbs.log2
  let lead := scaled p.leadingCoeff shift
  let cs : Array Float := (Array.range p.size).map fun i => scaled (p.coeff i) shift / lead
  let r : Float := Float.scaleB 1 ((rootBoundExp p : Int) - 1)
  let lost := (Array.range p.size).any fun i =>
    let c := cs[i]!
    !c.isFinite || (c == 0 && p.coeff i != 0)
  if lost || !r.isFinite then return #[]
  let mut z : Array C := (Array.range n).map fun i =>
    let t := 6.283185307179586 * (Float.ofNat i + 0.25) / Float.ofNat n + 0.4
    (r * Float.cos t, r * Float.sin t)
  for _ in [0:iterations] do
    let mut step : Float := 0
    let mut z' := z
    for i in [0:n] do
      let (v, d, _) := eval cs z[i]!
      let ratio := div v d
      let mut s : C := (0, 0)
      for j in [0:n] do
        if j != i then s := add s (div (1, 0) (sub z[i]! z[j]!))
      let w := div ratio (sub (1, 0) (mul ratio s))
      let zi := sub z[i]! w
      step := max step (abs w / (1 + abs zi))
      z' := z'.set! i zi
    z := z'
    if step < 1e-15 then break
  let nf := Float.ofNat n
  let out := z.map fun zi =>
    let (v, d, b) := eval cs zi
    { re := zi.1, im := zi.2, err := nf * (abs v + 2.220446049250313e-16 * b) / abs d }
  if out.all (fun a => a.re.isFinite && a.im.isFinite && a.err.isFinite) then out else #[]

/-- A dyadic as a binary64 value. -/
private def toFloat : Dyadic → Float
  | .zero => 0
  | .ofOdd n k _ => Float.scaleB (Float.ofLargeInt n) (-k)

/-- The estimate `a` lies within the disc about the centre of `s` of radius
`1.5` times its half-width (just over the circumscribed radius), enlarged by
the estimate's error radius and a small relative margin. -/
private def near (a : Approx) (s : DyadicSquare) : Bool :=
  let c : C := (toFloat s.re, toFloat s.im)
  let z : C := (a.re, a.im)
  !(abs (sub c z) > 1.5 * Float.scaleB 1 (-s.prec) + a.err + 1e-12 * (1 + abs z))

/-- Whether `s` is near an estimate whose error radius exceeds the half-width
of `s`. Such squares are not split further: the estimates cannot tell their
children apart. -/
private def frozen (rs : Array Approx) (s : DyadicSquare) : Bool :=
  rs.any fun a => Float.scaleB 1 (-s.prec) < a.err && near a s

/-- Survivor budget for the guided descent: past it, the remaining levels are
left to the exact pipeline. -/
private def budget (n : Nat) : Nat := 64 * n + 64

/-- One guided level: frozen squares are kept as they are; every other square
is split and keeps the children near some estimate. -/
private def step (rs : Array Approx) (s : DyadicSquare) : Array DyadicSquare :=
  if frozen rs s then #[s]
  else s.subdivide.filter fun t => rs.any (near · t)

/-- Guided subdivision for at most `fuel` levels. The descent stops early,
returning its current squares, when every square is frozen or the survivors
would exceed the budget. -/
private def descend (rs : Array Approx) (cap : Nat) :
    Nat → Array DyadicSquare → Array DyadicSquare
  | 0, sqs => sqs
  | fuel + 1, sqs =>
    if sqs.all (frozen rs) then sqs else
    let next := sqs.flatMap (step rs)
    if cap < next.size then sqs else descend rs cap fuel next

/-- Root bounds above `2^maxBoundExp` are left to the exact pipeline, so
binary64 square centres and estimates stay far from overflow. -/
private def maxBoundExp : Nat := 512

/-- An estimate the descent can use: finite coordinates and a finite,
nonnegative error radius. -/
private def usable (a : Approx) : Bool :=
  a.re.isFinite && a.im.isFinite && a.err.isFinite && 0 ≤ a.err

/-- Precision lost by the first certificate: an atom certified on a component
of precision `d` usually has precision `2d - certLoss`, and each later
refinement round maps `e` to `2e - certLoss` in the same way. -/
private def certLoss : Int := 5

/-- Descent depth for an isolation to precision `target`: a depth at most
`seedPrec - 1` whose modelled chain `d ↦ 2d - certLoss`, taken at least once,
reaches `target` with the least overshoot. The model is approximate, and the
search gives up after 64 halvings and returns `seedPrec - 1`. Descending to a
fixed depth `seedPrec - 1` overshoots small targets (precision 57 for target
36), and every consumer of the atoms carries the extra digits. This only
chooses where the heuristic stops; the result is still checked by
`Seed.accepts`. -/
def depth (target : Int) : Int :=
  go 64 ((target - certLoss + 1) / 2)
where
  go : Nat → Int → Int
    | 0, m => min (seedPrec - 1) (m + certLoss)
    | fuel + 1, m =>
      if m + certLoss ≤ seedPrec - 1 then m + certLoss else go fuel ((m + 1) / 2)

/-- The guided coarse worklist: from the root-bound square of `p` down to at
most precision `min depth (seedPrec - 1)`, so every discarded child is below
`seedPrec`, then glued into components. Frozen squares stay coarser than the
rest; gluing only joins squares of equal precision, so every component has one
precision. `none` when there is not one usable estimate per root, when the
root bound is huge, or when the descent ends with no squares or with the
starting squares unchanged. -/
def work? (p : ZPoly) (hd : 0 < p.natDegree) (rs : Array Approx) (depth : Int) :
    Option (Array Component) :=
  if rs.size = p.natDegree && rs.all usable && rootBoundExp p ≤ maxBoundExp then
    let start := (Component.cauchy p hd).squares
    let fuel := (min depth (seedPrec - 1) + (rootBoundExp p : Int)).toNat
    let sqs := descend rs (budget p.natDegree) fuel start
    if sqs.isEmpty || sqs == start then none
    else some ((glueCovered sqs).map fun ss => { squares := ss, candidateK := 1 })
  else none

end Seed

end Hex
