/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Basic
public import HexRealAlgebraic.Roots
public import HexRealAlgebraic.Ticked
public import HexCoverings.Projection
public import HexNumberField.Convert
public import HexRealAlgebraic.FieldSign
public import HexRealRoots.Var
public import HexBerlekampZassenhaus.Ticked

@[expose] public section

/-!
Lifting over canonical real algebraic samples.

A search sample is a prefix of canonical `RealAlgebraicNumber` coordinates.
Specializing a polynomial at a prefix of length `k` gives a univariate
polynomial in `x_k` with real algebraic coefficients; its real roots are the
stack boundaries of the next level. Rational prefixes and rational
specializations take exact rational and integer fast paths, and a prefix with
a single irrational coordinate `γ` is evaluated in `ℚ(γ)`.

Over a prefix with irrational coordinates, the roots are selected from the
real roots of an integer *eliminant*: the polynomial obtained from `p` by
taking resultants with the minimal polynomial of each prefix coordinate,
which vanishes at every root of the specialization. A candidate is discarded
when interval evaluation of the specialization excludes zero. Over a single
irrational coordinate the rest are decided by a gcd over its field; over two or
more, interval exclusion is refined until as many remain as the specialization
has distinct real roots, counted by signed subresultants. `realRoots`, which computes all complex roots of
the specialization, remains the fallback when an elimination degenerates.
-/

namespace Hex.Coverings

open Hex Hex.RealFormula

/-- Canonical real algebraic numbers. -/
abbrev RAN := RealAlgebraicNumber

variable {n : Nat}

namespace Sample

/-- Rational coordinates, when every coordinate is rational. -/
def toRats? (s : Array RAN) : Option (Array Rat) := s.mapM RealAlgebraicNumber.toRat?

/-- Monomial value at a sample, with absent coordinates read as zero
(only used for polynomials whose level does not exceed the sample length). -/
def monoRat (s : Array Rat) (m : Mono n) : Rat :=
  (List.range n).foldl (fun acc i =>
    let e := m.toArray.getD i 0
    if e = 0 then acc else acc * (s.getD i 0) ^ e) 1

/-- Exact rational evaluation of a polynomial at a rational sample. -/
def evalRat (s : Array Rat) (p : Poly n) : Rat :=
  p.termsList.foldl (fun acc (m, c) => acc + c * monoRat s m) 0

/-- Monomial value at a canonical sample. -/
def monoRAN (s : Array RAN) (m : Mono n) : RAN :=
  (List.range n).foldl (fun acc i =>
    let e := m.toArray.getD i 0
    if e = 0 then acc else acc * (s.getD i 0) ^ e) 1

/-- The coordinates of the sample that are not rational. -/
def irrational (s : Array RAN) : List Nat :=
  (List.range s.size).filter fun i => (s[i]!.toRat?).isNone

/-- The value of `p` in `ℚ(γ)` at a sample whose only irrational coordinate is
`s[i] = γ`, with absent coordinates read as zero. -/
def fieldValue (s : Array RAN) (i : Nat) (p : Poly n) : QAdjoin s[i]!.toAlgebraic :=
  let γ := s[i]!.toAlgebraic
  let gen : QAdjoin γ := γ.toQAdjoin
  let qs : Array Rat := s.map fun a => (a.toRat?).getD 0
  p.termsList.foldl (fun acc (m, z) =>
    let r : Rat := (List.range n).foldl (fun r j =>
      if j = i then r else r * qs.getD j 0 ^ m.toArray.getD j 0) (z : Rat)
    acc + (QAdjoin.ofCoeffs γ (DensePoly.ofCoeffs #[r])) * gen ^ m.toArray.getD i 0) 0

/-- The canonical number denoted by an element of the field of `γ`. -/
def ofField (γ : RAN) (v : QAdjoin γ.toAlgebraic) : RAN :=
  if v.coeffs.size ≤ 1 then RealAlgebraicNumber.ofRat (v.coeffs.coeff 0)
  else RealAlgebraicNumber.Internal.pack v.toAlgebraicNumber

/-- Exact evaluation of a polynomial of level at most `s.size`. With a single
irrational coordinate `γ` the value is computed in `ℚ(γ)` and converted once;
otherwise by canonical arithmetic. -/
def eval (s : Array RAN) (p : Poly n) : RAN :=
  match toRats? s with
  | some q => RealAlgebraicNumber.ofRat (evalRat q p)
  | none =>
    match irrational s with
    | [i] => ofField s[i]! (fieldValue s i p)
    | _ =>
      -- Group the rational part of each term before canonical arithmetic.
      p.termsList.foldl (fun acc (m, c) => acc + (c : RAN) * monoRAN s m) 0

/-- Ticked twin of `monoRAN`, skipping coordinates with exponent 0 and running `tick` before each
canonical power and product, which tick inside through `RealAlgebraicNumber.natPowM` (for
exponents at least 2; exponent 1 returns the base after its reality check) and
`RealAlgebraicNumber.mulM`. -/
def monoRANM {m : Type → Type} [Monad m] (tick : m PUnit) (s : Array RAN) (m' : Mono n) :
    m RAN :=
  (List.range n).foldlM (fun acc i => do
    let e := m'.toArray.getD i 0
    if e = 0 then return acc
    tick
    let v ← RealAlgebraicNumber.natPowM tick (s.getD i 0) e
    tick
    RealAlgebraicNumber.mulM tick acc v) 1

/-- At `tick = pure ()` in `Id`, `monoRANM` is `monoRAN`. -/
theorem monoRANM_id (s : Array RAN) (m' : Mono n) :
    Id.run (monoRANM (pure ()) s m') = monoRAN s m' := by
  simp only [monoRANM, monoRAN]
  generalize (1 : RAN) = init
  induction (List.range n) generalizing init with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldlM_cons, List.foldl_cons]
    split
    · exact ih _
    · have hp : RealAlgebraicNumber.natPowM (m := Id) (pure ()) (s.getD i 0)
          (m'.toArray.getD i 0) = pure ((s.getD i 0) ^ m'.toArray.getD i 0) :=
        RealAlgebraicNumber.natPowM_id _ _
      have hm : RealAlgebraicNumber.mulM (m := Id) (pure ()) init
          ((s.getD i 0) ^ m'.toArray.getD i 0) =
          pure (init * (s.getD i 0) ^ m'.toArray.getD i 0) := RealAlgebraicNumber.mulM_id _ _
      simp only [hp, hm, pure_bind]
      exact ih _

/-- Ticked twin of `eval`. Over several irrational coordinates it runs `tick` before each
top-level canonical power, product and sum, and each of these ticks inside through
`RealAlgebraicNumber.natPowM` (for exponents at least 2), `RealAlgebraicNumber.mulM` and
`RealAlgebraicNumber.addM`.
At a rational sample it builds the canonical number of the rational value, and with a single
irrational coordinate it evaluates in `ℚ(γ)` and converts once, after one `tick`. Its value is
`eval`'s. -/
def evalM {m : Type → Type} [Monad m] (tick : m PUnit) (s : Array RAN) (p : Poly n) : m RAN :=
  match toRats? s with
  | some q => pure (RealAlgebraicNumber.ofRat (evalRat q p))
  | none =>
    match irrational s with
    | [i] => do tick; return ofField s[i]! (fieldValue s i p)
    | _ => p.termsList.foldlM (fun acc (m', c) => do
        let v ← monoRANM tick s m'
        tick
        let t ← RealAlgebraicNumber.mulM tick (c : RAN) v
        tick
        RealAlgebraicNumber.addM tick acc t) 0

/-- At `tick = pure ()` in `Id`, `evalM` is `eval`. -/
theorem evalM_id (s : Array RAN) (p : Poly n) : Id.run (evalM (pure ()) s p) = eval s p := by
  unfold evalM eval
  split
  · rfl
  · split
    · rfl
    · generalize (0 : RAN) = init
      induction p.termsList generalizing init with
      | nil => rfl
      | cons t ts ih =>
        obtain ⟨m', c⟩ := t
        have hv : monoRANM (m := Id) (pure ()) s m' = pure (monoRAN s m') := monoRANM_id s m'
        have hm : RealAlgebraicNumber.mulM (m := Id) (pure ()) (c : RAN) (monoRAN s m') =
            pure ((c : RAN) * monoRAN s m') := RealAlgebraicNumber.mulM_id _ _
        have ha : RealAlgebraicNumber.addM (m := Id) (pure ()) init ((c : RAN) * monoRAN s m') =
            pure (init + (c : RAN) * monoRAN s m') := RealAlgebraicNumber.addM_id _ _
        simp only [List.foldlM_cons, List.foldl_cons]
        simp only [hv, hm, ha, pure_bind]
        exact ih _

/-- The sign of a rational, valued in minus one, zero and one. -/
def ratSign (q : Rat) : Int := if 0 < q then 1 else if q < 0 then -1 else 0

/-- Sign of a polynomial of level at most `s.size` at the sample. At a rational sample it is
the sign of the rational value, with no canonical number built. With a single irrational
coordinate `γ` it is the sign of the value in `ℚ(γ)`, which avoids canonical arithmetic on the
terms; otherwise it is the sign of `eval`. -/
def sign (s : Array RAN) (p : Poly n) : Int :=
  match toRats? s with
  | some q => ratSign (evalRat q p)
  | none =>
    match irrational s with
    | [i] => s[i]!.signField (fieldValue s i p)
    | _ => (eval s p).sign

/-- Ticked twin of `sign`, through `evalM` over several irrational coordinates. -/
def signM {m : Type → Type} [Monad m] (tick : m PUnit) (s : Array RAN) (p : Poly n) : m Int :=
  match toRats? s with
  | some q => pure (ratSign (evalRat q p))
  | none =>
    match irrational s with
    | [i] => do tick; return s[i]!.signField (fieldValue s i p)
    | _ => do
      let v ← evalM tick s p
      tick
      return v.sign

/-- At `tick = pure ()` in `Id`, `signM` is `sign`. -/
theorem signM_id (s : Array RAN) (p : Poly n) : Id.run (signM (pure ()) s p) = sign s p := by
  unfold signM sign
  generalize toRats? s = o
  rcases o with _ | q
  · have h : Id.run (do
          let v ← evalM (pure ()) s p
          pure ()
          return v.sign) = (eval s p).sign := by
      simp only [Id.run_bind, Id.run_pure, evalM_id]
    generalize irrational s = l
    rcases l with _ | ⟨i, _ | ⟨j, l⟩⟩
    · simp only; exact h
    · simp only [Id.run_bind, Id.run_pure]
    · simp only; exact h
  · simp only [Id.run_pure]

end Sample

/-- The specialization of a polynomial at a prefix, as coefficients in the
next coordinate `x_k` (`k = s.size`), lowest degree first. -/
def specialize (s : Array RAN) (p : Poly n) : Array RAN :=
  (Poly.coeffsIn s.size p).map (Sample.eval s)

/-- Ticked twin of `specialize`, evaluating each coefficient with `Sample.evalM`. -/
def specializeM {m : Type → Type} [Monad m] (tick : m PUnit) (s : Array RAN) (p : Poly n) :
    m (Array RAN) :=
  (Poly.coeffsIn s.size p).mapM (Sample.evalM tick s)

/-- At `tick = pure ()` in `Id`, `specializeM` is `specialize`. -/
theorem specializeM_id (s : Array RAN) (p : Poly n) :
    Id.run (specializeM (pure ()) s p) = specialize s p := by
  simp only [specializeM, specialize, Array.idRun_mapM, Sample.evalM_id]

/-- Whether every specialized coefficient is zero. -/
def nullified (s : Array RAN) (p : Poly n) : Bool :=
  (specialize s p).all (· == 0)

/-- Clear denominators of rational coefficients. -/
def ratToZPoly (cs : Array Rat) : ZPoly :=
  let l := cs.foldl (fun acc q => Nat.lcm acc q.den) 1
  DensePoly.ofCoeffs (cs.map fun q => (q * (l : Rat)).num)

/-- Distinct real roots, increasing, of an integer polynomial: those of
`ZPoly.realAlgebraicRoots`, isolating only the irreducible factors whose Sturm
count of real roots is positive. Canonical construction isolates every
complex root, so a factor without real roots is never isolated. -/
def realRootsZ (p : ZPoly) : Array RAN :=
  if p.natDegree = 0 then #[] else
  let roots := (ZPoly.factorize p).factors.foldl (fun acc (f, _) =>
    if f.natDegree = 0 || ZPoly.rootCount f = 0 then acc
    else acc ++ ZPoly.realAlgebraicRoots f) #[]
  (roots.toList.mergeSort fun a b => decide (a ≤ b)).toArray

/-- Ticked twin of `realRootsZ`, factoring through `ZPoly.factorizeM` and running `tick`
before each factor's root count, isolating through `ZPoly.realAlgebraicRootsM` and ticking
before the sort. Its roots are untrusted. -/
def realRootsZM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit) (p : ZPoly) :
    m (Array RAN) := do
  if p.natDegree = 0 then return #[]
  let factorization ← ZPoly.factorizeM tick p
  let roots ← factorization.factors.foldlM (fun acc (f, _) => do
    tick
    if f.natDegree = 0 || ZPoly.rootCount f = 0 then return acc
    tick
    return acc ++ (← ZPoly.realAlgebraicRootsM tick f).1) #[]
  tick
  pure (roots.toList.mergeSort fun a b => decide (a ≤ b)).toArray

/-- Distinct real roots, increasing, of a specialized polynomial. The
nullified polynomial has no boundary and returns no roots. The `finite? = none` branch is
unreachable (SPEC, "Fallbacks"): after the guard the root set is finite
(`RealAlgebraicPoly.ofArray_roots_finite`, `HexRealAlgebraicTheory`). -/
def realRoots (cs : Array RAN) : Array RAN :=
  if cs.all (· == 0) then #[] else
  match cs.mapM RealAlgebraicNumber.toRat? with
  | some qs => realRootsZ (ratToZPoly qs)
  | none =>
    match (RealAlgebraicPoly.roots (RealAlgebraicPoly.ofArray cs)).finite? with
    | none => #[]
    | some rs => rs.map (·.root)

/-! # Rational sample points -/

/-- The simplest rational in the open interval `(lo, hi)` of nonnegative
`lo`; `hi = none` means `+∞`. Continued-fraction descent with fuel; on
exhaustion it returns the midpoint (or `lo + 1`), still strictly inside. -/
def simplestNonneg : Nat → Rat → Option Rat → Rat
  | 0, lo, none => lo + 1
  | 0, lo, some h => (lo + h) / 2
  | fuel + 1, lo, hi =>
    let f : Int := lo.floor
    let c : Rat := f + 1
    match hi with
    | none => c
    | some h =>
      if c < h then c else
      -- `f ≤ lo < h ≤ f + 1`; write `x = f + 1 / y` with `y > 1`.
      let lo' := 1 / (h - f)
      let hi' : Option Rat := if lo = f then none else some (1 / (lo - f))
      f + 1 / simplestNonneg fuel lo' hi'

/-- The simplest rational strictly between two rationals, or an unbounded
side. When the continued-fraction descent exhausts its fuel of 64 steps (`simplestNonneg`),
the result is still strictly inside the interval but need not be the simplest. -/
def simplestBetween (lo hi : Option Rat) : Rat :=
  match lo, hi with
  | none, none => 0
  | none, some h => if 0 < h then 0 else -(simplestNonneg 64 (-h) none)
  | some l, none => if l < 0 then 0 else simplestNonneg 64 l none
  | some l, some h =>
    if l < 0 && 0 < h then 0
    else if 0 ≤ l then simplestNonneg 64 l (some h)
    else -(simplestNonneg 64 (-h) (some (-l)))

/-- Rational lower and upper bounds of a canonical number at a precision. -/
def ratBounds (a : RAN) (prec : Int) : Rat × Rat :=
  match a.toRat? with
  | some q => (q, q)
  | none =>
    let b := a.approxBall prec
    (b.re.toRat - b.radius.toRat, b.re.toRat + b.radius.toRat)

/-- An exact point strictly inside a gap with distinct finite ends. -/
def midpoint (lo hi : Option RAN) : RAN :=
  match lo, hi with
  | some l, some h => (l + h) * RealAlgebraicNumber.ofRat (1 / 2)
  | some l, none => l + 1
  | none, some h => h - 1
  | none, none => 0

/-- A simple rational strictly between two distinct canonical numbers, or an
unbounded side. Falls back to the exact midpoint if refinement to 8192 bits
does not separate the ends. -/
def ratBetween (lo hi : Option RAN) : RAN :=
  let rec
    /-- `go fuel prec` takes an upper rational bound of `lo` and a lower rational bound of `hi`
    at precision `prec`. When an end is unbounded or the bounds are strictly ordered, it
    returns `simplestBetween` of them as a real algebraic number; otherwise it doubles `prec`.
    With no fuel left it returns `midpoint lo hi`. -/
    go : Nat → Int → RAN
    | 0, _ => midpoint lo hi
    | fuel + 1, prec =>
      let l := lo.map fun a => (ratBounds a prec).2
      let h := hi.map fun a => (ratBounds a prec).1
      let ok := match l, h with
        | some l, some h => decide (l < h)
        | _, _ => true
      if ok then RealAlgebraicNumber.ofRat (simplestBetween l h)
      else go fuel (2 * prec)
  go 12 4

/-! # Lifting over algebraic prefixes -/

/-- The minimal polynomial of a canonical number, in coordinate `i`. -/
def minPolyIn (i : Nat) (a : RAN) : Poly n :=
  let cs := a.toAlgebraic.p.coeffs
  MvPoly.ofTerms ((List.range cs.size).map fun j =>
    (Poly.setExp i j (Vector.replicate n 0), cs[j]!))

/-- The integer value of a constant polynomial. -/
def constValue? (p : Poly n) : Option Int :=
  match p.termsList with
  | [] => some 0
  | [(m, c)] => if m.toArray.all (· == 0) then some c else none
  | _ => none

/-- Largest bound on the eliminant's degree (the degree of `p` in `x_k`
times the degrees of the prefix coordinates) for which `rootsOver` isolates
the eliminant's roots. Its real roots include those of every conjugate
specialization, so the candidate count grows with the product of the prefix
degrees; above the cap `rootsOver` isolates the specialization's roots
directly: it builds a common field of the specialized coefficients, isolates
the complex roots of the norms of the specialization's factors over it, and
selects the roots of the chosen embedding. Rational specializations take
neither route. -/
def eliminantCap : Nat := 1024

/-- An integer polynomial in `x_k`, `k = s.size`, vanishing at every root of
`p` over the prefix `s`: the iterated resultant of `p` with the minimal
polynomials of the prefix coordinates, at actual degrees. A common root of
two polynomials is a zero of their resultant at those degrees, so every root
of the specialization is a root of the eliminant. `none` when a resultant
vanishes identically or the degree bound exceeds `eliminantCap`. Each resultant
runs through `Poly.pscM tick`, which ticks before each step of its Brown run and
each coefficient product and exact division other than sign changes. -/
def eliminantM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit)
    (s : Array RAN) (p : Poly n) : m (Option ZPoly) := do
  let k := s.size
  let bound := s.foldl (fun b a => b * a.toAlgebraic.p.natDegree) (Poly.degIn k p)
  if bound > eliminantCap then return none
  let mut q := p
  for j in [0:k] do
    let i := k - 1 - j
    let d := Poly.degIn i q
    if d = 0 then continue
    let r ← Poly.pscM tick (Poly.toDense i (minPolyIn i s[i]!)) (Poly.toDense i q) 0
    if r = 0 then return none
    q := r
  return ((Poly.coeffsIn k q).mapM constValue?).map DensePoly.ofCoeffs

/-- `eliminantM` without interruption points. -/
def eliminant (s : Array RAN) (p : Poly n) : Option ZPoly := Id.run (eliminantM (pure ()) s p)

/-- Interval Horner evaluation of rational coefficient enclosures. -/
def evalBounds (cs : Array (Rat × Rat)) (x : Rat × Rat) : Rat × Rat :=
  cs.foldr (fun (cl, ch) (al, ah) =>
    let ps := [al * x.1, al * x.2, ah * x.1, ah * x.2]
    let lo := ps.foldl min (al * x.1)
    let hi := ps.foldl max (al * x.1)
    (lo + cl, hi + ch)) (0, 0)

/-- Whether interval evaluation at precision `prec` excludes a zero of the
specialized coefficients `cs` at `x`. -/
def excludesZero (cs : Array RAN) (x : RAN) (prec : Int) : Bool :=
  let (lo, hi) := evalBounds (cs.map (ratBounds · prec)) (ratBounds x prec)
  decide (0 < lo) || decide (hi < 0)

/-! # Counting the real roots of a specialization -/

/-- Product of rational intervals. -/
def boxMul (a b : Rat × Rat) : Rat × Rat :=
  let ps := [a.1 * b.1, a.1 * b.2, a.2 * b.1, a.2 * b.2]
  (ps.foldl min (a.1 * b.1), ps.foldl max (a.1 * b.1))

/-- Rational enclosure of a polynomial of level at most `s.size` at the sample `s`, from
enclosures of its coordinates at precision `prec`. -/
def boxBounds (s : Array RAN) (p : Poly n) (prec : Int) : Rat × Rat :=
  let bs := s.map (ratBounds · prec)
  p.termsList.foldl (fun acc (m, c) =>
    let mb := (List.range bs.size).foldl (fun b i =>
      (List.range (m.toArray.getD i 0)).foldl (fun b _ => boxMul b bs[i]!) b)
      ((c : Rat), (c : Rat))
    (acc.1 + mb.1, acc.2 + mb.2)) (0, 0)

/-- Sign of a polynomial of level at most `s.size` at the sample `s`: interval evaluation at
doubling precision from 32 bits, ten times, running `tick` before each, then exact evaluation
(`Sample.signM`), which also decides a zero and runs `tick` between its canonical operations. -/
def prefixSignM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (s : Array RAN) (q : Poly n) :
    m Int := do
  let mut prec : Int := 32
  for _ in [0:10] do
    tick
    let (lo, hi) := boxBounds s q prec
    if decide (0 < lo) then return 1
    if decide (hi < 0) then return -1
    prec := 2 * prec
  Sample.signM tick s q

/-- `prefixSignM` without interruption points. -/
def prefixSign (s : Array RAN) (q : Poly n) : Int := Id.run (prefixSignM (pure ()) s q)

/-- Generalized permanences minus variations of a sequence `a_p, …, a_0` with `a_p ≠ 0`, given
by its signs, first entry `a_p`: over each pair of consecutive nonzero entries `a_i, a_j`
(`i > j`, zeros between them), `ε_{i-j} · sign (a_i a_j)` when `i - j` is odd, and nothing
when it is even, with `ε_m = (-1)^(m (m - 1) / 2)` (Basu, Pollack and Roy, *Algorithms in Real
Algebraic Geometry*, Notation 4.30). -/
def permanencesMinusVariations (as : List Int) : Int := Id.run do
  let mut acc : Int := 0
  let mut last : Option (Nat × Int) := none
  for (a, idx) in as.zipIdx do
    if a == 0 then continue
    if let some (i, b) := last then
      let m := idx - i
      if m % 2 == 1 then
        acc := acc + (if (m * (m - 1) / 2) % 2 == 0 then 1 else -1) * a * b
    last := some (idx, a)
  return acc

/-- The number of distinct real roots of the specialization `cs` (not all zero) of `p` at `s`,
in the next coordinate `x_k`. With `d` the degree of `cs` and `f` the terms of `p` of degree at
most `d` in `x_k`, it is the generalized permanences minus variations of the signed principal
subresultant coefficients of `f` and `∂f/∂x_k` at `s` (Basu, Pollack and Roy, Theorem 4.32,
with the Cauchy index of `f'/f`). The `j`-th signed coefficient is `ε_{d-j}` times the
classical one; the classical signs alone give wrong counts. Since `lc(f)` is `cs[d] ≠ 0` at
`s`, the principal subresultant coefficients specialize to those of the specialization. The
two leading entries are the leading coefficients of `f` and `f'`, of the sign of `cs[d]`; the
others come from one Brown run (`pscsM`, running `tick` before each of its steps), with signs
decided at the prefix by `prefixSignM`, whose exact fallback ticks between canonical
operations. -/
def specializationRootCountM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (s : Array RAN)
    (p : Poly n) (cs : Array RAN) : m Nat := do
  let k := s.size
  let d := (List.range cs.size).foldl (fun d j => if cs[j]! == 0 then d else j) 0
  if d = 0 then return 0
  let f : Poly n := MvPoly.ofTerms (p.termsList.filter fun (m, _) => m.toArray.getD k 0 ≤ d)
  let pscs ← pscsM tick (Poly.toDense k f) (Poly.toDense k (Poly.derivIn k f))
  let lc := cs[d]!.sign
  let lower ← (List.range (d - 1)).reverse.mapM fun j => prefixSignM tick s (pscs.getD j 0)
  let classical := lc :: lc :: lower
  let signed := classical.zipIdx.map fun (a, i) => if (i * (i - 1) / 2) % 2 == 0 then a else -a
  return (permanencesMinusVariations signed).toNat

/-- `specializationRootCountM` without interruption points. -/
def specializationRootCount (s : Array RAN) (p : Poly n) (cs : Array RAN) : Nat :=
  Id.run (specializationRootCountM (pure ()) s p cs)

/-- Of the candidates `xs`, those that are roots of the specialization `cs`: interval exclusion
at doubling precision from 1024 bits, running `tick` before each round, until at most `count`
remain. The caller supplies distinct candidates that include every real root of `cs`, and the
exact number `count` of its distinct real roots. Then each round keeps every root, and a
candidate that is not a root is excluded once the precision separates its value from zero, so
the rounds end with exactly the roots. With a `count` that is too small, or repeated
candidates, the rounds need not end; with one that is too large, or a missing root, the result
need not be the root set. No exact evaluation at a candidate is made. -/
def refineRootsM {m : Type → Type} [Monad m] (tick : m PUnit) (cs : Array RAN) (count : Nat)
    (xs : Array RAN) : m (Array RAN) := do
  let mut left := xs
  let mut prec : Int := 1024
  while count < left.size do
    tick
    left := left.filter fun x => !excludesZero cs x prec
    prec := 2 * prec
  return left

/-! ## Exact selection over a single irrational coordinate -/

/-- Rational enclosure of an element of `ℚ(γ)` from an enclosure of `γ`. -/
def fieldBounds {γ : AlgebraicNumber} (g : Rat × Rat) (e : QAdjoin γ) : Rat × Rat :=
  evalBounds (e.coeffs.coeffs.map fun q => (q, q)) g

/-- Rational enclosure of `f(x)` for `f` over `ℚ(γ)`. -/
def polyBounds {γ : AlgebraicNumber} (g x : Rat × Rat) (f : DensePoly (QAdjoin γ)) :
    Rat × Rat :=
  evalBounds (f.coeffs.map (fieldBounds g)) x

/-- The specialization of `p`, of level at most `s.size + 1`, over a prefix
whose only irrational coordinate is `s[i] = γ`, as a polynomial in `x_k` over
`ℚ(γ)`. -/
def specializeField (s : Array RAN) (i : Nat) (p : Poly n) : DensePoly (QAdjoin s[i]!.toAlgebraic) :=
  DensePoly.ofCoeffs ((Poly.coeffsIn s.size p).map (Sample.fieldValue s i))

/-- Whether the real root `x` of an irreducible `g` is a root of `f` over
`ℚ(γ)`, decided exactly: `h = gcd(f, g)` is `1`, `g` or a proper factor, and
in the last case `x` is a root of exactly one of `h` and `g / h`, which
interval evaluation separates. `none` if refinement to 4096 bits does not. -/
def fieldRoot? (sγ x : RAN) (f : DensePoly (QAdjoin sγ.toAlgebraic)) : Option Bool :=
  let γ := sγ.toAlgebraic
  let g : DensePoly (QAdjoin γ) :=
    DensePoly.ofCoeffs (x.toAlgebraic.p.coeffs.map fun (c : Int) =>
      QAdjoin.ofCoeffs γ (DensePoly.ofCoeffs #[(c : Rat)]))
  let h := DensePoly.gcd f g
  if h.natDegree = 0 then some false
  else if h.natDegree = g.natDegree then some true
  else
    let cof := g / h
    let rec
      /-- `go fuel prec` encloses `h(x)` and `(g / h)(x)` at precision `prec`: `some false` when
      the enclosure of `h(x)` excludes zero, `some true` when that of `(g / h)(x)` does, and
      otherwise a retry at doubled precision; `none` when the fuel runs out. -/
      go : Nat → Int → Option Bool
      | 0, _ => none
      | fuel + 1, prec =>
        let gb := ratBounds sγ prec
        let xb := ratBounds x prec
        let (hl, hh) := polyBounds gb xb h
        let (cl, ch) := polyBounds gb xb cof
        if decide (0 < hl) || decide (hh < 0) then some false
        else if decide (0 < cl) || decide (ch < 0) then some true
        else go fuel (2 * prec)
    go 8 32

/-- Real roots of the specialization `cs` of `p` over `s`, selected from the
real roots of the eliminant, or `none` if the elimination degenerated. With a
single irrational prefix coordinate the zero test is a gcd over its field;
otherwise the candidates are refined until they match the number of distinct real roots of the
specialization (`refineRootsM`), with no exact evaluation at a candidate. -/
def eliminantRoots (s : Array RAN) (p : Poly n) (cs : Array RAN) : Option (Array RAN) := do
  let r ← eliminant s p
  if r.coeffs.all (· == 0) then none
  let candidates := (realRootsZ r).filter fun x =>
    !excludesZero cs x 64 && !excludesZero cs x 512
  match Sample.irrational s with
  | [i] =>
    let f := specializeField s i p
    candidates.filterM fun x => fieldRoot? s[i]! x f
  | _ => return Id.run (refineRootsM (pure ()) cs (specializationRootCount s p cs) candidates)

/-- Ticked twin of `eliminantRoots`, through `eliminantM` and `realRootsZM`. -/
def eliminantRootsM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (s : Array RAN) (p : Poly n) (cs : Array RAN) : m (Option (Array RAN)) := do
  tick
  let some r ← eliminantM tick s p | return none
  if r.coeffs.all (· == 0) then return none
  let candidates ← (← realRootsZM tick r).filterM fun x => do
    tick
    return !excludesZero cs x 64 && !excludesZero cs x 512
  tick
  match Sample.irrational s with
  | [i] =>
    let f := specializeField s i p
    let mut kept := #[]
    for x in candidates do
      tick
      match fieldRoot? s[i]! x f with
      | some true => kept := kept.push x
      | some false => pure ()
      | none => return none
    return some kept
  | _ => some <$> refineRootsM tick cs (← specializationRootCountM tick s p cs) candidates

/-- Stack boundaries of polynomial `p` over the prefix `s`. -/
def rootsOver (s : Array RAN) (p : Poly n) : Array RAN :=
  match Sample.toRats? s with
  | some q => rootsRat q p
  | none => rootsWith s p (specialize s p)
where
  /-- Stack boundaries over a rational prefix `q`: the real roots of the specialization's
  rational coefficients, cleared of denominators, with no canonical number built for them. -/
  rootsRat (q : Array Rat) (p : Poly n) : Array RAN :=
    let qs := (Poly.coeffsIn q.size p).map (Sample.evalRat q)
    if qs.all (· == 0) then #[] else realRootsZ (ratToZPoly qs)
  /-- Stack boundaries from the already computed specialization `cs`. -/
  rootsWith (s : Array RAN) (p : Poly n) (cs : Array RAN) : Array RAN :=
    if cs.all (· == 0) then #[] else
    match cs.mapM RealAlgebraicNumber.toRat? with
    | some qs => realRootsZ (ratToZPoly qs)
    | none => (eliminantRoots s p cs).getD (realRoots cs)

/-- Ticked twin of `rootsOver.rootsWith`, through `realRootsZM` and `eliminantRootsM`. -/
def rootsWithM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (s : Array RAN) (p : Poly n) (cs : Array RAN) : m (Array RAN) := do
  if cs.all (· == 0) then return #[]
  match cs.mapM RealAlgebraicNumber.toRat? with
  | some qs => realRootsZM tick (ratToZPoly qs)
  | none =>
    match ← eliminantRootsM tick s p cs with
    | some rs => return rs
    | none =>
      -- The fallback for a capped eliminant, an identically zero resultant and an undecided
      -- field root: one `realRoots` call (a common field of the coefficients, then the
      -- isolation of each norm's complex roots), with no interruption point inside.
      tick
      let rs := realRoots cs
      tick
      return rs

/-- Ticked twin of `rootsOver`. -/
def rootsOverM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (s : Array RAN) (p : Poly n) : m (Array RAN) :=
  match Sample.toRats? s with
  | some q =>
    let qs := (Poly.coeffsIn q.size p).map (Sample.evalRat q)
    if qs.all (· == 0) then pure #[] else realRootsZM tick (ratToZPoly qs)
  | none => do
    let cs ← specializeM tick s p
    tick
    rootsWithM tick s p cs

end Hex.Coverings
