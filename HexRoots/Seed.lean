/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexBasic.Float
public import HexRoots.Bisection
public import HexRoots.Cauchy
public import HexRoots.TickedBase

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

/-- A binary64 complex number `(re, im)`. -/
abbrev C := Float × Float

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
/-- Smith's complex division. It never squares a component of `b`. -/
@[inline] private def div (a b : C) : C :=
  if b.2.abs ≤ b.1.abs then
    let r := b.2 / b.1
    let t := b.1 + b.2 * r
    ((a.1 + a.2 * r) / t, (a.2 - a.1 * r) / t)
  else
    let r := b.1 / b.2
    let t := b.1 * r + b.2
    ((a.1 * r + a.2) / t, (a.2 * r - a.1) / t)

/-- Smith's complex reciprocal `1 / b`, with two real divisions. -/
@[inline] private def inv (b : C) : C :=
  if b.2.abs ≤ b.1.abs then
    let r := b.2 / b.1
    let t := 1 / (b.1 + b.2 * r)
    (t, -(r * t))
  else
    let r := b.1 / b.2
    let t := 1 / (b.1 * r + b.2)
    (r * t, -t)

/-- `1 / b` by the textbook formula `conj b / |b|²`, with no branch. It loses
accuracy when `|b|²` leaves the normal binary64 range, so `approx` reruns with
Smith's reciprocal when an output is not finite or an estimate is tiny. -/
@[inline] private def recip (b : C) : C :=
  let d := b.1 * b.1 + b.2 * b.2
  (b.1 / d, -b.2 / d)

/-- `z` with a component set to zero when its modulus is below `2^-500` and
at most `2^-200` times the other one, so far below the binary64 spacing at
`|z|`. The iteration would otherwise carry such a component into the range
where its products are subnormal, and so slow. -/
@[inline] private def flush (z : C) : C :=
  let t := Float.scaleB 1 (-200)
  let tiny := Float.scaleB 1 (-500)
  if z.2.abs < tiny && z.2.abs ≤ t * z.1.abs then (z.1, 0)
  else if z.1.abs < tiny && z.1.abs ≤ t * z.2.abs then (0, z.2)
  else z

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

/-- Machine epsilon of binary64, `2^-52`. -/
private def eps : Float := 2.220446049250313e-16

/-- The Newton quotient `q(w)/q′(w)` of the polynomial `q` with coefficients
`cs` (and reversed coefficients `rs`) as a numerator and denominator, together
with the rounding slack `ε·Σ|qⱼ||w|ʲ` of the numerator. For `|w| > 1` the
values come from the reversed polynomial `q̃(u) = uⁿ q(1/u)` at `u = 1/w`, using
`q(w) = wⁿ q̃(u)` and `q′(w) = wⁿ⁻¹ (n q̃(u) − u q̃′(u))`, so in exact arithmetic
the Horner values are bounded by `n·Σ|qⱼ|` on both sides of the unit circle. -/
private def newton (cs rs : Array Float) (w : C) : C × C × Float :=
  if w.1 * w.1 + w.2 * w.2 ≤ 1 then
    let (v, d, b) := eval cs w
    (v, d, eps * b)
  else
    let nf := Float.ofNat (cs.size - 1)
    let u := inv w
    let (v, d, b) := eval rs u
    (mul w v, sub (nf * v.1, nf * v.2) (mul u d), abs w * eps * b)

/-- Cap on Aberth iterations. The loop stops earlier once the computed maximum
over the iterates of `|w| / (2^-R + |z|)` is below `10⁻¹⁵`, where `w` is the
Aberth correction and `z` the new iterate in the scaled coordinates. -/
private def iterations : Nat := 400

/-- One Aberth sweep from `z`: the new iterates and the largest relative step. -/
@[specialize] private def sweep (rcp : C → C) (cs rs : Array Float) (n : Nat)
    (unit : Float) (z : Array C) : Array C × Float := Id.run do
  let mut step : Float := 0
  let mut z' := z
  for i in [0:n] do
    let (v, d, _) := newton cs rs z[i]!
    let ratio := div v d
    let mut s : C := (0, 0)
    for j in [0:n] do
      if j != i then s := add s (rcp (sub z[i]! z[j]!))
    let w := div ratio (sub (1, 0) (mul ratio s))
    let zi := flush (sub z[i]! w)
    step := max step (abs w / (unit + abs zi))
    z' := z'.set! i zi
  return (z', step)

/-- At most `fuel` Aberth sweeps from `z`, stopping after the first sweep whose
largest relative step is below `10⁻¹⁵`. -/
@[specialize] private def sweeps (rcp : C → C) (cs rs : Array Float) (n : Nat)
    (unit : Float) : Nat → Array C → Array C
  | 0, z => z
  | fuel + 1, z =>
    let r := sweep rcp cs rs n unit z
    if r.2 < 1e-15 then r.1 else sweeps rcp cs rs n unit fuel r.1

/-- The estimates `z` with their error radii. -/
private def radii (cs rs : Array Float) (n : Nat) (z : Array C) : Array (C × Float) :=
  z.map fun wi =>
    let (v, d, slack) := newton cs rs wi
    (wi, Float.ofNat n * (abs v + slack) / abs d)

/-- Aberth–Ehrlich estimates for the roots of the polynomial with coefficients
`cs` (constant term first, reversed coefficients `rs`, degree `n`) from the
start points `z`, as scaled estimates and their error radii. The sum over the
other iterates uses the reciprocal `rcp`; the step test is relative to
`unit + |z|`. -/
@[specialize] private def aberth (rcp : C → C) (cs rs : Array Float) (n : Nat)
    (unit : Float) (z : Array C) : Array (C × Float) :=
  radii cs rs n (sweeps rcp cs rs n unit iterations z)

section
variable {m : Type → Type} [Monad m]

/-- `sweeps`, with `tick` before each sweep. -/
@[specialize] private def sweepsM (tick : m Unit) (rcp : C → C) (cs rs : Array Float) (n : Nat)
    (unit : Float) : (fuel : Nat) → (z : Array C) → m {r : Array C // r = sweeps rcp cs rs n unit fuel z}
  | 0, z => pure ⟨z, by rw [sweeps.eq_1]⟩
  | fuel + 1, z => do
    tick
    let r := sweep rcp cs rs n unit z
    if h : r.2 < 1e-15 then pure ⟨r.1, by rw [sweeps.eq_2]; simp only [r, h, ↓reduceIte]⟩
    else do
      let t ← sweepsM tick rcp cs rs n unit fuel r.1
      pure ⟨t.1, by rw [sweeps.eq_2, t.2]; simp only [r, h, ↓reduceIte]⟩

end

/-- The scaled Aberth iteration for `p`: the coefficients `cs` of
`q(w) = p(2^R w)/(lc p · 2^{nR})` with `R = bound = rootBoundExp p` (constant term
first) and reversed `rs`, the degree `n`, the step unit `2^{-R}` and the start points
`z`. `none` when `p` is constant or a converted coefficient is not finite. -/
private structure Scaled where
  cs : Array Float
  rs : Array Float
  n : Nat
  bound : Nat
  unit : Float
  z : Array C

/-- The scaled Aberth iteration for `p`, as in `Scaled`. -/
private def scaledProblem? (p : ZPoly) : Option Scaled :=
  let n := p.natDegree
  if n = 0 then none else
  let bound := rootBoundExp p
  let shift := p.leadingCoeff.natAbs.log2
  let lead := scaled p.leadingCoeff shift
  let cs : Array Float := (Array.range p.size).map fun i =>
    scaled (p.coeff i) (shift + (n - i) * bound) / lead
  if !(cs.all Float.isFinite) then none else
  some { cs, rs := cs.reverse, n, bound, unit := Float.scaleB 1 (-(bound : Int)),
         z := (Array.range n).map fun i =>
           let t := 6.283185307179586 * (Float.ofNat i + 0.25) / Float.ofNat n + 0.4
           (0.5 * Float.cos t, 0.5 * Float.sin t) }

/-- Scaled estimates `ws` back by `2^bound`, or `#[]` when an output field is not finite. -/
private def finish (bound : Nat) (ws : Array (C × Float)) : Array Approx :=
  let out := ws.map fun (wi, err) =>
    { re := Float.scaleB wi.1 bound, im := Float.scaleB wi.2 bound,
      err := Float.scaleB err bound }
  if out.all (fun a => a.re.isFinite && a.im.isFinite && a.err.isFinite) then out else #[]

/-- Whether the estimates `ws` from the textbook reciprocal, finished as `fast`, are rerun
with Smith's. -/
private def rerun (ws : Array (C × Float)) (fast : Array Approx) : Bool :=
  fast.isEmpty || ws.any (fun (wi, _) => abs wi < Float.scaleB 1 (-450))

/-- Aberth–Ehrlich estimates for the roots of `p`, or `#[]` when `p` is
constant, when a converted coefficient is not finite, or when an output field
is not finite. The iteration runs on `q(w) = p(2^R w) / (lc p · 2^{nR})` with
`R = rootBoundExp p`, whose roots lie in the unit disc and whose coefficients
have modulus at most one up to rounding, so the conversion does not overflow
for any coefficient size; a coefficient near or below the bottom of the
binary64 range is rounded, possibly to zero. Points outside the unit disc are
evaluated through the reversed polynomial. The estimates and radii are scaled
back by `2^R`. The heuristic error radius is `n·|q(w)|/|q′(w)|` for the
polynomial with the stored binary64 coefficients (a root of that polynomial
lies within it in exact arithmetic), with `|q(w)|` raised by `ε·Σ |qⱼ| |w|ʲ`,
the scale of the evaluation's rounding error. Nothing about the estimates or
radii is trusted. The iteration first uses the textbook reciprocal on
differences of iterates, and is rerun with Smith's reciprocal when an output
field is not finite or a scaled estimate has modulus below `2^-450`. The
modulus test is a heuristic for iterates whose differences have squares near
or below the bottom of the normal range; it looks only at the final
estimates. -/
def approx (p : ZPoly) : Array Approx :=
  match scaledProblem? p with
  | none => #[]
  | some q =>
    let ws := aberth recip q.cs q.rs q.n q.unit q.z
    let fast := finish q.bound ws
    if rerun ws fast then finish q.bound (aberth inv q.cs q.rs q.n q.unit q.z) else fast

/-- `approx`, with `tick` before each Aberth sweep. -/
def approxM {m : Type → Type} [Monad m] (tick : m Unit) (p : ZPoly) :
    m {r : Array Approx // r = approx p} :=
  match h : scaledProblem? p with
  | none => pure ⟨#[], by simp only [approx, h]⟩
  | some q => do
    let ⟨z, hz⟩ ← sweepsM tick recip q.cs q.rs q.n q.unit iterations q.z
    tick
    let ws := radii q.cs q.rs q.n z
    let fast := finish q.bound ws
    if hr : rerun ws fast = true then do
      let ⟨z', hz'⟩ ← sweepsM tick inv q.cs q.rs q.n q.unit iterations q.z
      tick
      pure ⟨finish q.bound (radii q.cs q.rs q.n z'), by
        subst hz hz'; simp only [fast, ws] at hr; simp only [approx, h, aberth, hr, ↓reduceIte]⟩
    else
      pure ⟨fast, by
        subst hz; simp only [fast, ws] at hr ⊢; simp only [approx, h, aberth, hr, Bool.false_eq_true,
          ↓reduceIte]⟩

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

section
variable {m : Type → Type} [Monad m]

/-- `descend`, with `tick` before each level and before each square's frozen test and
guided step. -/
private def descendM (tick : m Unit) (rs : Array Approx) (cap : Nat) :
    (fuel : Nat) → (sqs : Array DyadicSquare) →
      m {r : Array DyadicSquare // r = descend rs cap fuel sqs}
  | 0, sqs => pure ⟨sqs, by rw [descend.eq_1]⟩
  | fuel + 1, sqs => do
    tick
    let a ← Ticked.listAll (fun s => do tick; pure ⟨frozen rs s, rfl⟩) sqs.toList
    if ha : a.1 = true then
      pure ⟨sqs, by
        have hall : sqs.all (frozen rs) = true := by rw [a.2] at ha; simpa using ha
        rw [descend.eq_2]; simp only [hall, ↓reduceIte]⟩
    else do
      have hall : sqs.all (frozen rs) = false := by rw [a.2] at ha; simpa using ha
      let next ← Ticked.arrayFlatMap (fun s => do tick; pure ⟨step rs s, rfl⟩) sqs
      if hc : cap < next.1.size then
        pure ⟨sqs, by
          rw [next.2] at hc; rw [descend.eq_2]; simp only [hall, Bool.false_eq_true, ↓reduceIte, hc]⟩
      else do
        let r ← descendM tick rs cap fuel next.1
        pure ⟨r.1, by
          rw [next.2] at hc; rw [r.2, next.2, descend.eq_2]
          simp only [hall, Bool.false_eq_true, ↓reduceIte, hc]⟩

end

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

/-- `work?`, with the guided descent through a twin that ticks before each level and
each square. -/
def workM? {m : Type → Type} [Monad m] (tick : m Unit) (p : ZPoly) (hd : 0 < p.natDegree)
    (rs : Array Approx) (depth : Int) : m {r : Option (Array Component) // r = work? p hd rs depth} :=
  if h : rs.size = p.natDegree && rs.all usable && rootBoundExp p ≤ maxBoundExp then do
    let start := (Component.cauchy p hd).squares
    let fuel := (min depth (seedPrec - 1) + (rootBoundExp p : Int)).toNat
    let ⟨sqs, hsqs⟩ ← descendM tick rs (budget p.natDegree) fuel start
    tick
    if hs : sqs.isEmpty || sqs == start then
      pure ⟨none, by subst hsqs; simp only [start, fuel] at hs; simp only [work?, h, hs, ↓reduceIte]⟩
    else
      pure ⟨some ((glueCovered sqs).map fun ss => { squares := ss, candidateK := 1 }), by
        subst hsqs; simp only [start, fuel] at hs ⊢
        simp only [work?, h, hs, Bool.false_eq_true, ↓reduceIte]⟩
  else pure ⟨none, by simp only [work?, h]; simp⟩

end Seed

end Hex
