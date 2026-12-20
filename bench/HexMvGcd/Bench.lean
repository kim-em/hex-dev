/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvGcd
public import HexMvGcd.Families
public import HexMvGcd.Matrix
public import HexMvGcd.Comparators
public import HexMvGcd.Profile
public import HexMvGcd.MonicCase
public import HexMvPolyCorpus
public import HexMvGcdFlint
public import HexMvGcdSingular
public import LeanBench

public section

/-!
Native benchmark registrations for `hex-mv-gcd`.

This first benchmark layer covers the public executable API and the seven
input families named by the SPEC. Input construction is outside the timed
region. Timed functions return structural checksums, so the benchmark runner
must traverse the result and can compare repeated runs for exact agreement.

The route benchmarks deliberately separate the public dispatcher from the
deterministic PRS fallback. This makes a regression in coprime detection,
Brown interpolation, or coefficient swell attributable to one registration.

Each parametric child batch autotunes warm in-process repetitions. The
executable's startup floor is larger than those batches on the scheduled host,
so `signalFloorMultiplier := 1.0` retains the child-side measurements without
changing their scientific ladders or wallclock caps.
-/

namespace Hex.MvGcdBench

open Hex
open Hex.MvPoly
open Hex.MvPolyBench.Corpus
open Hex.MvGcdBench.Families

abbrev P2 (R : Type) [Zero R] := MvPoly 2 R Mono.lex
abbrev P3 (R : Type) [Zero R] := MvPoly 3 R Mono.lex
abbrev P8 (R : Type) [Zero R] := MvPoly 8 R Mono.lex

/-- Dense bivariate coefficient box. -/
def denseBox2 [Lean.Grind.CommRing R] [DecidableEq R]
    [BEq R] [LawfulBEq R] [NatCast R]
    (degree : Nat) : P2 R :=
  ofTerms <| (List.range (degree + 1)).flatMap fun xExponent =>
    (List.range (degree + 1)).map fun yExponent =>
      (Hex.Vector.ofFn' fun i =>
        if i.val = 0 then xExponent else yExponent, 1)

/-- Dense trivariate box used by the Brown family. -/
def denseBox3 (degree : Nat) : P3 Int :=
  ofTerms <| (List.range (degree + 1)).flatMap fun xExponent =>
    (List.range (degree + 1)).flatMap fun yExponent =>
      (List.range (degree + 1)).map fun zExponent =>
        (Hex.Vector.ofFn' fun i =>
          if i.val = 0 then xExponent
          else if i.val = 1 then yExponent
          else zExponent, 1)

/-- High-degree, low-support polynomial in eight variables. -/
def sparse8 (degree salt : Nat) : P8 Int :=
  ofTerms <| (Mono.zero, 1) :: (List.finRange 8).map fun axis =>
    (Hex.Vector.ofFn' fun i => if i = axis then degree else 0,
      Int.ofNat (axis.val + salt + 1))

structure PublicInput where
  left : P2 Int
  right : P2 Int
  product : P2 Int
  deriving Hashable, Nonempty

structure SupportInput where
  polynomial : P2 Int
  deriving Hashable

/-- Exactly `count` supported terms with bounded coefficients. -/
def prepSupport (count : Nat) : SupportInput :=
  { polynomial := ofTerms <| intTerms count 79 fun exponent =>
      Hex.Vector.ofFn' fun i =>
        if i.val = 0 then exponent else count - exponent }

def prepPublic (degree : Nat) : PublicInput :=
  let x : P2 Int := X 0
  let y : P2 Int := X 1
  let common := x + y + 1
  let leftCofactor := denseBox2 degree + x + 2
  let rightCofactor := denseBox2 degree + y + 3
  { left := common * leftCofactor
    right := common * rightCofactor
    product := common ^ 3 * leftCofactor ^ 2 * rightCofactor }

def runMonoContent (input : SupportInput) : UInt64 :=
  hash (monoContent input.polynomial).toList

def runContent (input : SupportInput) : UInt64 :=
  hash (content input.polynomial)

def runPrimPart (input : SupportInput) : UInt64 :=
  checksum (primPart input.polynomial)

def runScalarContent (input : SupportInput) : UInt64 :=
  hash (scalarContent input.polynomial)

def runPolyNormalize (input : SupportInput) : UInt64 :=
  checksum (polyNormalize input.polynomial)

def runPolyIsUnit (input : SupportInput) : UInt64 :=
  hash (polyIsUnit input.polynomial)

def runToUnivariate (input : SupportInput) : UInt64 :=
  let view := toUnivariate (0 : Fin 2) Mono.lex input.polynomial
  view.toArray.foldl (fun acc coefficient =>
    mixHash acc (checksum coefficient)) 0

def runContentIn (input : PublicInput) : UInt64 :=
  checksum (contentIn (0 : Fin 2) Mono.lex input.product)

def runPrimPartIn (input : PublicInput) : UInt64 :=
  checksum (primPartIn (0 : Fin 2) Mono.lex input.product)

def runDivExact (input : PublicInput) : UInt64 :=
  match divExact? input.left (X 0 + X 1 + 1) with
  | none => 0
  | some quotient => checksum quotient

def runGcd (input : PublicInput) : UInt64 :=
  checksum (gcd input.left input.right)

def runCofactors (input : PublicInput) : UInt64 :=
  let result := cofactors input.left input.right
  mixHash (checksum result.1) (checksum result.2)

def runIsCoprime (input : PublicInput) : UInt64 :=
  hash (isCoprime input.left input.right)

def runGcdList (input : PublicInput) : UInt64 :=
  checksum (gcdList [input.left, input.right, input.product])

def runLcm (input : PublicInput) : UInt64 :=
  checksum (lcm input.left input.right)

def runSqfDecomp (input : PublicInput) : UInt64 :=
  let decomp := sqfDecomp input.product
  decomp.factors.foldl
    (fun acc factor =>
      mixHash (mixHash acc (checksum factor.factor))
        (hash factor.multiplicity))
    (hash decomp.content)

def runRadical (input : PublicInput) : UInt64 :=
  checksum (radical input.product)

def runIsSquarefree (input : PublicInput) : UInt64 :=
  hash (isSquarefree input.product)

initialize public2 : IO.Ref PublicInput ← IO.mkRef (prepPublic 2)

def runContentInFixed (_ : Unit) : IO UInt64 := do
  Matrix.budgeted 10_000_000 do return runContentIn (← public2.get)

def runPrimPartInFixed (_ : Unit) : IO UInt64 := do
  Matrix.budgeted 15_000_000 do return runPrimPartIn (← public2.get)

def runGcdFixed (_ : Unit) : IO UInt64 := do
  Matrix.budgeted 30_000_000 do return runGcd (← public2.get)

def runCofactorsFixed (_ : Unit) : IO UInt64 := do
  Matrix.budgeted 60_000_000 do return runCofactors (← public2.get)

def runIsCoprimeFixed (_ : Unit) : IO UInt64 := do
  Matrix.budgeted 35_000_000 do return runIsCoprime (← public2.get)

def runGcdListFixed (_ : Unit) : IO UInt64 := do
  Matrix.budgeted 60_000_000 do return runGcdList (← public2.get)

def runLcmFixed (_ : Unit) : IO UInt64 := do
  Matrix.budgeted 35_000_000 do return runLcm (← public2.get)

def runSqfDecompFixed (_ : Unit) : IO UInt64 := do
  Matrix.budgeted 1_000_000_000 do return runSqfDecomp (← public2.get)

def runRadicalFixed (_ : Unit) : IO UInt64 := do
  Matrix.budgeted 1_000_000_000 do return runRadical (← public2.get)

def runIsSquarefreeFixed (_ : Unit) : IO UInt64 := do
  Matrix.budgeted 1_000_000_000 do return runIsSquarefree (← public2.get)

def runDivExactFixed (_ : Unit) : IO UInt64 := do
  return runDivExact (← public2.get)

structure CoprimeInput where
  left : P2 Int
  right : P2 Int
  deriving Hashable, Nonempty

def prepCoprime (degree : Nat) : CoprimeInput :=
  let x : P2 Int := X 0
  let y : P2 Int := X 1
  { left := x ^ (degree + 1) + y + 1
    right := y ^ (degree + 1) + x + 2 }

def runCoprime (input : CoprimeInput) : UInt64 :=
  mixHash (checksum (gcd input.left input.right))
    (hash (isCoprime input.left input.right))

initialize coprime1 : IO.Ref CoprimeInput ← IO.mkRef (prepCoprime 1)

def runCoprimeFamilyFixed (_ : Unit) : IO UInt64 := do
  return runCoprime (← coprime1.get)

structure DenseInput where
  left : P3 Int
  right : P3 Int
  deriving Hashable, Nonempty

def prepDense (degree : Nat) : DenseInput :=
  let x : P3 Int := X 0
  let y : P3 Int := X 1
  let z : P3 Int := X 2
  let common := x + y + z + 1
  let box := denseBox3 degree
  { left := common * (box + x + 2)
    right := common * (box + y + 3) }

def runDense (input : DenseInput) : UInt64 :=
  checksum (gcd input.left input.right)

initialize dense0 : IO.Ref DenseInput ← IO.mkRef (prepDense 0)

def runDenseFixed (_ : Unit) : IO UInt64 := do
  return runDense (← dense0.get)

structure SparseInput where
  left : P8 Int
  right : P8 Int
  deriving Hashable, Nonempty

def prepSparse (degree : Nat) : SparseInput :=
  let common : P8 Int := X 0 + X 7 + 1
  { left := common * sparse8 degree 1
    right := common * sparse8 (degree + 1) 3 }

def runSparse (input : SparseInput) : UInt64 :=
  checksum (gcd input.left input.right)

initialize sparse1 : IO.Ref SparseInput ← IO.mkRef (prepSparse 1)

def runSparseFixed (_ : Unit) : IO UInt64 := do
  return runSparse (← sparse1.get)

structure MonicInput where
  left : MvPoly 13 Int Mono.lex
  right : MvPoly 13 Int Mono.lex
  deriving Nonempty

initialize monicCase : IO.Ref MonicInput ←
  IO.mkRef { left := MonicCase.left, right := MonicCase.right }

/-- The public gcd of `MonicCase`, found by Zippel's constant-leading-coefficient
attempt. -/
def runMonicFixed (_ : Unit) : IO UInt64 := do
  let input ← monicCase.get
  return checksum (gcd input.left input.right)

structure SwellInput where
  left : P2 Int
  right : P2 Int
  deriving Hashable, Nonempty

def prepSwell (degree : Nat) : SwellInput :=
  let x : P2 Int := X 0
  let y : P2 Int := X 1
  let common := C 2 * x + y + 1
  { left := common * (x ^ degree + C 37 * y + 1)
    right := common * (x ^ (degree + 1) - C 41 * y + 2) }

def runSwell (input : SwellInput) : UInt64 :=
  checksum (prsCert input.left input.right).gcd

initialize swell3 : IO.Ref SwellInput ← IO.mkRef (prepSwell 3)
initialize swell4 : IO.Ref SwellInput ← IO.mkRef (prepSwell 4)
initialize swell5 : IO.Ref SwellInput ← IO.mkRef (prepSwell 5)

def runSwell3 (_ : Unit) : IO UInt64 := do
  return runSwell (← swell3.get)

def runSwell4 (_ : Unit) : IO UInt64 := do
  return runSwell (← swell4.get)

def runSwell5 (_ : Unit) : IO UInt64 := Matrix.budgeted 10_000_000 do
  return runSwell (← swell5.get)

structure RationalInput where
  left : P2 Rat
  right : P2 Rat
  deriving Hashable, Nonempty

def prepRational (degree : Nat) : RationalInput :=
  let x : P2 Rat := X 0
  let y : P2 Rat := X 1
  let common := C ((1 : Rat) / 2) * x + C ((1 : Rat) / 3) * y + 1
  let box := denseBox2 degree
  { left := common * (box + C ((1 : Rat) / 5) * x + 1)
    right := common * (box + C ((1 : Rat) / 7) * y + 2) }

def runRational (input : RationalInput) : UInt64 :=
  checksum (gcd input.left input.right)

initialize rational0 : IO.Ref RationalInput ← IO.mkRef (prepRational 0)

def runRationalFixed (_ : Unit) : IO UInt64 := do
  return runRational (← rational0.get)

structure SquarefreeInput where
  polynomial : P2 Int
  deriving Hashable, Nonempty

def prepSquarefree (multiplicity : Nat) : SquarefreeInput :=
  let x : P2 Int := X 0
  let y : P2 Int := X 1
  { polynomial :=
      (x + y + 1) ^ multiplicity *
        (x + C 2 * y + 3) ^ (multiplicity + 1) }

def runSquarefree (input : SquarefreeInput) : UInt64 :=
  let decomp := sqfDecomp input.polynomial
  decomp.factors.foldl
    (fun acc factor =>
      mixHash (mixHash acc (checksum factor.factor))
        (hash factor.multiplicity))
    (hash decomp.content)

initialize squarefree1 : IO.Ref SquarefreeInput ←
  IO.mkRef (prepSquarefree 1)

def runSquarefreeFixed (_ : Unit) : IO UInt64 := do
  return runSquarefree (← squarefree1.get)

structure CofactorInput where
  dividend : P2 Int
  divisor : P2 Int
  deriving Hashable

def prepCofactor (degree : Nat) : CofactorInput :=
  let x : P2 Int := X 0
  let y : P2 Int := X 1
  let divisor := x + y + 1
  { dividend := divisor * (denseBox2 degree + x * y + 2)
    divisor := divisor }

def runCofactor (input : CofactorInput) : UInt64 :=
  match divExact? input.dividend input.divisor with
  | none => 0
  | some quotient => checksum quotient

/- The support fold visits each of the `n` terms once and compares fixed-arity
exponent vectors, so the term-count model is linear. -/
setup_benchmark runMonoContent n => n
  with prep := prepSupport
  where {
    paramSchedule := .custom #[1024, 2048, 4096, 8192, 16384, 32768]
    signalFloorMultiplier := 1.0
  }

/- Coefficient content is one bounded-coefficient gcd per supported term, so
the `n`-term ladder has linear cost. -/
setup_benchmark runContent n => n
  with prep := prepSupport
  where {
    paramSchedule := .custom #[1024, 2048, 4096, 8192, 16384, 32768]
    signalFloorMultiplier := 1.0
  }

/- Primitive part performs the linear content fold and one scalar traversal
over the same `n` terms. -/
setup_benchmark runPrimPart n => n
  with prep := prepSupport
  where {
    paramSchedule := .custom #[1024, 2048, 4096, 8192, 16384, 32768]
    signalFloorMultiplier := 1.0
  }

/- Scalar content is the same bounded-coefficient gcd fold, hence linear in
the exact support size `n`. -/
setup_benchmark runScalarContent n => n
  with prep := prepSupport
  where {
    paramSchedule := .custom #[1024, 2048, 4096, 8192, 16384, 32768]
    signalFloorMultiplier := 1.0
  }

/- Normalization reads the leading term and scales each of the `n` terms by a
unit, giving a linear support traversal. -/
setup_benchmark runPolyNormalize n => n
  with prep := prepSupport
  where {
    paramSchedule := .custom #[1024, 2048, 4096, 8192, 16384, 32768]
    signalFloorMultiplier := 1.0
  }

/- Unit recognition inspects the canonical support and its sole coefficient;
the nonunit ladder still returns a checksum after the linear support-size
query, so the declared bound is linear. -/
setup_benchmark runPolyIsUnit n => n
  with prep := prepSupport
  where {
    paramSchedule := .custom #[1024, 2048, 4096, 8192, 16384, 32768]
    signalFloorMultiplier := 1.0
  }

/- Recursive-view construction partitions `n` terms into a canonical map;
each insertion is logarithmic in the number of occupied coefficients. -/
setup_benchmark runToUnivariate n => n * Nat.log2 (n + 1)
  with prep := prepSupport
  where {
    paramSchedule := .custom #[1024, 2048, 4096, 8192, 16384, 32768]
    signalFloorMultiplier := 1.0
  }

def apiMode3Config (expectedHash : UInt64) : LeanBench.FixedBenchmarkConfig :=
  { repeats := 3, maxSecondsPerCall := 5.0, warmupFirstIter := true,
    expectedHash := some expectedHash, tags := #[scheduledHardwareTag] }

/- `contentIn` and `primPartIn` perform recursive dispatcher calls whose probe
costs are omitted by the SPEC. Degree, coefficient count, and recursive arity
schedules therefore provide no independently derived scalar model, and no
cited bound covers the profiled recursive gcd work. The fixed registration pins
`prepPublic 2`; the 10/15 ms body ceilings are calibration-plus-margin limits. -/
setup_fixed_benchmark runContentInFixed where
  apiMode3Config 0xd1f9ea943ea7ea73
setup_fixed_benchmark runPrimPartInFixed where
  apiMode3Config 0x358b5704b57e7de5

/- The public exact-division row is a hash anchor only. `runCofactor` below
carries its independently derived two-sided model. -/
setup_fixed_benchmark runDivExactFixed where {
  expectedHash := some 0xeeadb45fd4afbeef
}

/- `gcd`, `cofactors`, `isCoprime`, `gcdList`, and `lcm` all inherit the
dispatcher-dependent cost for which the SPEC supplies only route probe counts.
Varying degree or support also changes the selected route and probe operands;
there is no cited whole-dispatch upper bound. The fixed registration pins the shared canonical
public input. Body ceilings are 30 ms for `gcd`, 60 ms for `cofactors`, 35 ms
for `isCoprime`, 60 ms for `gcdList`, and 35 ms for `lcm`; the route-specific
hard cases remain in `Matrix`. -/
setup_fixed_benchmark runGcdFixed where
  apiMode3Config 0x01a55d7eea73bbb3
setup_fixed_benchmark runCofactorsFixed where
  apiMode3Config 0x0cc3e4fb6781af05
setup_fixed_benchmark runIsCoprimeFixed where
  apiMode3Config 0x000000000000000d
setup_fixed_benchmark runGcdListFixed where
  apiMode3Config 0x01a55d7eea73bbb3
setup_fixed_benchmark runLcmFixed where
  apiMode3Config 0x45d39921edcf59e0

/- `sqfDecomp` performs one dispatcher call per Yun level; `radical` and
`isSquarefree` dispatch over the input and every derivative. Multiplicity,
arity, and derivative support cannot be collapsed to a derived wall model, and
no cited upper bound covers those gcds. The fixed registrations use
`prepPublic 2` with 1 s body ceilings; the harder Yun pattern is independently
budgeted in `Matrix`. -/
setup_fixed_benchmark runSqfDecompFixed where
  apiMode3Config 0xc2c56dd345ace7ce
setup_fixed_benchmark runRadicalFixed where
  apiMode3Config 0x45d39921edcf59e0
setup_fixed_benchmark runIsSquarefreeFixed where
  apiMode3Config 0x000000000000000d

/- Family-level hash anchors.  The fixed-budget operation evidence is in
`Hex.MvGcdBench.Matrix`; these rows are intentionally not used as coverage. -/
setup_fixed_benchmark runCoprimeFamilyFixed where {
  expectedHash := some 0x42905229134041e6
}
setup_fixed_benchmark runDenseFixed where {
  expectedHash := some 0x78ec2b32b48ac34
}
setup_fixed_benchmark runSparseFixed where {
  expectedHash := some 0xb45fffc66bacdc5f
}

setup_fixed_benchmark runMonicFixed where {
  expectedHash := some 0x8edba620e922ad48
}

/- The extended PRS has no useful asymptotic bound.  Degree and coefficient
height jointly control swell, and the SPEC supplies neither a tight wall model
nor a published bound for this implementation.  The fixed registration therefore uses the
canonical degree-5 swell input and a 10 ms body-scoped budget, with the child
process cap serving only as a safety bound. -/
setup_fixed_benchmark runSwell5 where {
  repeats := 3
  maxSecondsPerCall := 2.0
  warmupFirstIter := true
  expectedHash := some 0x9fac850485b60c86
  tags := #[scheduledHardwareTag]
}

/- Denominator-clearing and Yun wrapper hash anchors. Their fixed-budget operation
evidence is registered on canonical hard inputs in `Matrix`. -/
setup_fixed_benchmark runRationalFixed where {
  expectedHash := some 0xf6040a6b74bc3ff1
}
setup_fixed_benchmark runSquarefreeFixed where {
  expectedHash := some 0x5262547c4fa35a9e
}

/-! # Second public size

The public operations on `prepPublic 6`, the second size of the shared public
input: the same common factor with dense degree-6 cofactor boxes. -/

initialize public6 : IO.Ref PublicInput ← IO.mkRef (prepPublic 6)

def runContentIn6 (_ : Unit) : IO UInt64 := do return runContentIn (← public6.get)
def runPrimPartIn6 (_ : Unit) : IO UInt64 := do return runPrimPartIn (← public6.get)
def runGcd6 (_ : Unit) : IO UInt64 := do return runGcd (← public6.get)
def runCofactors6 (_ : Unit) : IO UInt64 := do return runCofactors (← public6.get)
def runIsCoprime6 (_ : Unit) : IO UInt64 := do return runIsCoprime (← public6.get)
def runGcdList6 (_ : Unit) : IO UInt64 := do return runGcdList (← public6.get)
def runLcm6 (_ : Unit) : IO UInt64 := do return runLcm (← public6.get)
def runSqfDecomp6 (_ : Unit) : IO UInt64 := do return runSqfDecomp (← public6.get)
def runRadical6 (_ : Unit) : IO UInt64 := do return runRadical (← public6.get)
def runIsSquarefree6 (_ : Unit) : IO UInt64 := do return runIsSquarefree (← public6.get)

def secondPublicConfig : LeanBench.FixedBenchmarkConfig :=
  { repeats := 3, maxSecondsPerCall := 30.0, warmupFirstIter := true,
    tags := #[scheduledHardwareTag] }

setup_fixed_benchmark runContentIn6 where
  { secondPublicConfig with expectedHash := some 0xd1f9ea943ea7ea73 }
setup_fixed_benchmark runPrimPartIn6 where
  { secondPublicConfig with expectedHash := some 0x6233ac39d7f52f17 }
setup_fixed_benchmark runGcd6 where
  { secondPublicConfig with expectedHash := some 0x1a55d7eea73bbb3 }
setup_fixed_benchmark runCofactors6 where
  { secondPublicConfig with expectedHash := some 0xf33df2d2fbb951f9 }
setup_fixed_benchmark runIsCoprime6 where
  { secondPublicConfig with expectedHash := some 0xd }
setup_fixed_benchmark runGcdList6 where
  { secondPublicConfig with expectedHash := some 0x1a55d7eea73bbb3 }
setup_fixed_benchmark runLcm6 where
  { secondPublicConfig with expectedHash := some 0x8f8c253b96d4dbfc }
setup_fixed_benchmark runSqfDecomp6 where
  { secondPublicConfig with expectedHash := some 0x24b577553788f8ae }
setup_fixed_benchmark runRadical6 where
  { secondPublicConfig with expectedHash := some 0x8f8c253b96d4dbfc }
setup_fixed_benchmark runIsSquarefree6 where
  { secondPublicConfig with expectedHash := some 0xd }
/- The second size of the swell family, degree 3. -/
setup_fixed_benchmark runSwell3 where
  { secondPublicConfig with expectedHash := some 0x9fac850485b60c86 }
/-! # FLINT comparator registrations

The pair returns the same canonical sparse term list, so `compare` also checks
cross-system agreement. The FLINT registration runs only in manual scientific
runs; python-flint must be installed there. -/

setup_fixed_benchmark Flint.runFlintMpolyOverhead where
  Flint.flintCompareConfig 0x0000000000000007

setup_fixed_benchmark Flint.runLeanCoprime2 where
  Flint.leanCompareConfig 0x227808efbc4a0df6
setup_fixed_benchmark Flint.runFlintCoprime2 where
  Flint.flintCompareConfig 0x227808efbc4a0df6

/-! # Repeated factors against FLINT

`gcd(p, ∂₀p)` for `p = ∏ f_j ^ m_j` with dense factors `f_j`, the first gcd
of the squarefree decomposition and the one that is not coprime. Rungs are
written as variables, per-factor degree and multiplicities. The Hex arm is
`intGcd`, the integer gcd `intSqfDecomp` runs (equal to `gcd` by
`intGcd_eq`); the FLINT arm is `fmpz_mpoly_gcd`. Both return the canonical
term list. -/

initialize repeated2e2m21 : IO.Ref (P2 Int × P2 Int) ←
  IO.mkRef (let p := repeated 1 2 [2, 1]; (p, derivative 0 p))
initialize repeated3e2m21 : IO.Ref (P3 Int × P3 Int) ←
  IO.mkRef (let p := repeated 2 2 [2, 1]; (p, derivative 0 p))
initialize repeated3e2m3 : IO.Ref (P3 Int × P3 Int) ←
  IO.mkRef (let p := repeated 2 2 [3]; (p, derivative 0 p))
initialize repeated3e1m123 : IO.Ref (P3 Int × P3 Int) ←
  IO.mkRef (let p := repeated 2 1 [1, 2, 3]; (p, derivative 0 p))
initialize repeated4e1m21 : IO.Ref (P 4 Int × P 4 Int) ←
  IO.mkRef (let p := repeated 3 1 [2, 1]; (p, derivative 0 p))
initialize repeated4e2m21 : IO.Ref (P 4 Int × P 4 Int) ←
  IO.mkRef (let p := repeated 3 2 [2, 1]; (p, derivative 0 p))

def hexRepeatedGcd {n : Nat} (input : P n Int × P n Int) : Flint.IntTerms :=
  Flint.intTerms (MvPoly.intGcd input.1 input.2)

def runRepeatedGcd2e2m21 (_ : Unit) : IO Flint.IntTerms := do
  return hexRepeatedGcd (← repeated2e2m21.get)
def runRepeatedGcd3e2m21 (_ : Unit) : IO Flint.IntTerms := do
  return hexRepeatedGcd (← repeated3e2m21.get)
def runRepeatedGcd3e2m3 (_ : Unit) : IO Flint.IntTerms := do
  return hexRepeatedGcd (← repeated3e2m3.get)
def runRepeatedGcd3e1m123 (_ : Unit) : IO Flint.IntTerms := do
  return hexRepeatedGcd (← repeated3e1m123.get)
def runRepeatedGcd4e1m21 (_ : Unit) : IO Flint.IntTerms := do
  return hexRepeatedGcd (← repeated4e1m21.get)
def runRepeatedGcd4e2m21 (_ : Unit) : IO Flint.IntTerms := do
  return hexRepeatedGcd (← repeated4e2m21.get)

def runFlintRepeatedGcd2e2m21 (_ : Unit) : IO Flint.IntTerms := do
  Flint.intGcd (← repeated2e2m21.get)
def runFlintRepeatedGcd3e2m21 (_ : Unit) : IO Flint.IntTerms := do
  Flint.intGcd (← repeated3e2m21.get)
def runFlintRepeatedGcd3e2m3 (_ : Unit) : IO Flint.IntTerms := do
  Flint.intGcd (← repeated3e2m3.get)
def runFlintRepeatedGcd3e1m123 (_ : Unit) : IO Flint.IntTerms := do
  Flint.intGcd (← repeated3e1m123.get)
def runFlintRepeatedGcd4e1m21 (_ : Unit) : IO Flint.IntTerms := do
  Flint.intGcd (← repeated4e1m21.get)
def runFlintRepeatedGcd4e2m21 (_ : Unit) : IO Flint.IntTerms := do
  Flint.intGcd (← repeated4e2m21.get)

/-- Scientific comparator rungs: run manually, with python-flint installed.
Both arms warm the first iteration, as the hex-mv-factor comparator rungs do. -/
def repeatedConfig (expectedHash : UInt64) : LeanBench.FixedBenchmarkConfig :=
  { repeats := 5, maxSecondsPerCall := 60.0, minTotalSeconds := 0.2,
    warmupFirstIter := true, expectedHash := some expectedHash,
    tags := #[scheduledHardwareTag] }

def flintRepeatedConfig (expectedHash : UInt64) : LeanBench.FixedBenchmarkConfig :=
  { repeats := 5, maxSecondsPerCall := 12.0, minTotalSeconds := 0.2,
    warmupFirstIter := true, expectedHash := some expectedHash,
    tags := #[scheduledHardwareTag] }

setup_fixed_benchmark runRepeatedGcd2e2m21 where repeatedConfig 0xf4fbc17f7b647c37
setup_fixed_benchmark runRepeatedGcd3e2m21 where repeatedConfig 0x7f1bab94f043e452
setup_fixed_benchmark runRepeatedGcd3e2m3 where repeatedConfig 0x3546111ac6a41bc1
setup_fixed_benchmark runRepeatedGcd3e1m123 where repeatedConfig 0x48591e23a38bd0c8
setup_fixed_benchmark runRepeatedGcd4e1m21 where repeatedConfig 0x05dc91df0772f60b
setup_fixed_benchmark runRepeatedGcd4e2m21 where repeatedConfig 0x995b8cd911edfba5

setup_fixed_benchmark runFlintRepeatedGcd2e2m21 where flintRepeatedConfig 0xf4fbc17f7b647c37
setup_fixed_benchmark runFlintRepeatedGcd3e2m21 where flintRepeatedConfig 0x7f1bab94f043e452
setup_fixed_benchmark runFlintRepeatedGcd3e2m3 where flintRepeatedConfig 0x3546111ac6a41bc1
setup_fixed_benchmark runFlintRepeatedGcd3e1m123 where flintRepeatedConfig 0x48591e23a38bd0c8
setup_fixed_benchmark runFlintRepeatedGcd4e1m21 where flintRepeatedConfig 0x05dc91df0772f60b
setup_fixed_benchmark runFlintRepeatedGcd4e2m21 where flintRepeatedConfig 0x995b8cd911edfba5

/- Singular runs in a separate persistent process and certifies the same
coprime result over `Q[x,y]`.  Its empty overhead request calibrates the two
process-framing layers without polynomial work. -/
setup_fixed_benchmark Singular.runOverhead where
  Singular.config 0x0000000000000007
setup_fixed_benchmark Singular.runCoprime2 where
  Singular.config 0x227808efbc4a0df6

/- Heap division by the divisor's rows costs `O(t_q · t_g · log t_g)` monomial
comparisons plus one read per dividend term. Here the quotient is a dense
degree-`n` box of `(n + 1)²` terms and the divisor `x + y + 1` has three terms,
so the heap holds at most two entries and the cost is quadratic in `n`. -/
setup_benchmark runCofactor n => n * n
  with prep := prepCofactor
  where {
    paramSchedule := .custom #[16, 32, 64, 128]
    maxSecondsPerCall := 3.0
    targetInnerNanos := 200000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
  }

end Hex.MvGcdBench

namespace Hex.MvGcdBench

/-- Verify the ordinary API smoke targets while leaving the Phase 4
scientific matrix, comparator, and sampling registrations to scheduled
hardware. Explicitly named `verify` calls still use the standard CLI path. -/
def verifySmokeTargetsOnly : IO UInt32 := do
  let parametric ← LeanBench.allRuntimeEntries
  let fixed ← LeanBench.allFixedRuntimeEntries
  let names :=
    (parametric.filter (fun e => !e.spec.config.tags.contains scheduledHardwareTag)
      |>.map (·.spec.name) |>.toList) ++
    (fixed.filter (fun e => !e.spec.config.tags.contains scheduledHardwareTag)
      |>.map (·.spec.name) |>.toList)
  let reports ← LeanBench.verify names
  IO.println (LeanBench.Format.fmtCombinedVerify reports)
  return if reports.passed then 0 else 1

end Hex.MvGcdBench

def main (args : List String) : IO UInt32 :=
  match args with
  | ["verify"] => Hex.MvGcdBench.verifySmokeTargetsOnly
  | _ => LeanBench.Cli.dispatch args
