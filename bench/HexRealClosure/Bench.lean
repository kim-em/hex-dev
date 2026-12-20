/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealClosure.Element
public import HexRealClosure.AlgebraicContext
public import HexRealClosure.CompleteRoots
public import HexRealClosure.TowerRoots
public import HexRealClosure.LiveContext
public import HexRealClosure.Sample
public import LeanBench
public import Lean.Data.Json

public section

namespace Hex.RealClosure.Bench

private def x : DensePoly Rat := DensePoly.ofCoeffs #[0, 1]
private def head : DensePoly Rat :=
  (DensePoly.ofCoeffs #[-2, 0, 1]) * (x - DensePoly.C 3)

private def raw : SignDet.RawDescriptor Rat Nat :=
  { context := 7, head, lower := .finite 0, upper := .finite 4,
    indices := [1], signs := [-1] }

initialize rawRef : IO.Ref (Option (SignDet.RawDescriptor Rat Nat)) ← IO.mkRef (some raw)

/-- Functional timing anchor using the test polynomial `(X² - 2)(X - 3)`.
The interval `(0, 4)` contains two positive roots, and the derivative sign
selects `√2`. The call checks the selected value. The ten-second per-call cap
is an operational safeguard, not a performance claim. -/
def runCanonical : Unit → IO UInt64 := fun _ => do
  let some input ← rawRef.get
    | throw (IO.userError "canonical benchmark: missing input")
  let some d := Root.validate 7 input
    | throw (IO.userError "canonical benchmark: descriptor rejected")
  let a := d.toCanonical
  if a.sign == 1 && (a * a == Hex.RealAlgebraicNumber.ofRat 2) then
    return 1
  else
    throw (IO.userError "canonical benchmark: wrong selected root")

setup_fixed_benchmark runCanonical where {
  repeats := 10, maxSecondsPerCall := 10.0, expectedHash := some 0x1
}

/-- Functional timing anchor for packed arithmetic at the same selected root.
It includes nonliteral-zero packing, addition cancellation and gcd inversion.
The ten-second per-call cap is an operational safeguard. -/
def runPacked : Unit → IO UInt64 := fun _ => do
  let some input ← rawRef.get
    | throw (IO.userError "packed benchmark: missing input")
  let some d := Root.validate 7 input
    | throw (IO.userError "packed benchmark: descriptor rejected")
  let alpha : Element d := Element.ofPoly x
  let selectedZero : Element d := Element.ofPoly (x * x - DensePoly.C 2)
  let below : Element d := Element.ofPoly (x - DensePoly.C 3)
  if selectedZero == 0 && alpha + -alpha == 0 &&
      (below * below⁻¹).value == Hex.RealAlgebraicNumber.ofRat 1 then
    return 1
  else
    throw (IO.userError "packed benchmark: arithmetic mismatch")

setup_fixed_benchmark runPacked where {
  repeats := 10, maxSecondsPerCall := 10.0, expectedHash := some 0x1
}

/-- The same packed arithmetic with one canonical root cached per descriptor. -/
def runPackedCached : Unit → IO UInt64 := fun _ => do
  let some input ← rawRef.get
    | throw (IO.userError "cached packed benchmark: missing input")
  let some d := Root.validate 7 input
    | throw (IO.userError "cached packed benchmark: descriptor rejected")
  let h := d.handle
  let alpha := h.pack x
  let selectedZero := h.pack (x * x - DensePoly.C 2)
  let below := h.pack (x - DensePoly.C 3)
  if selectedZero == 0 && h.add alpha (h.neg alpha) == 0 &&
      h.value (h.mul below (h.inv below)) ==
        Hex.RealAlgebraicNumber.ofRat 1 then
    return 1
  else
    throw (IO.userError "cached packed benchmark: arithmetic mismatch")

setup_fixed_benchmark runPackedCached where {
  repeats := 10, maxSecondsPerCall := 10.0, expectedHash := some 0x1
}

/-- Functional timing anchor for polynomial division over packed coefficients.
The input is `Y² - 2` divided by `Y - √2`, with the selected root
from the test polynomial. The ten-second cap is an operational safeguard. -/
def runPoly : Unit → IO UInt64 := fun _ => do
  let some input ← rawRef.get
    | throw (IO.userError "polynomial benchmark: missing input")
  let some d := Root.validate 7 input
    | throw (IO.userError "polynomial benchmark: descriptor rejected")
  let alpha : Element d := Element.ofPoly x
  let y : DensePoly (Element d) := DensePoly.ofCoeffs #[0, 1]
  let divisor := y - DensePoly.C alpha
  let dividend := y * y - DensePoly.C 2
  let (quotient, remainder) := DensePoly.divMod dividend divisor
  if remainder.isZero && quotient.natDegree == 1 &&
      (quotient.eval (0 : Element d)).value == alpha.value then
    return 1
  else
    throw (IO.userError "polynomial benchmark: wrong quotient or remainder")

setup_fixed_benchmark runPoly where {
  repeats := 10, maxSecondsPerCall := 10.0, expectedHash := some 0x1
}

/-- The same polynomial division with coefficients sharing one root handle. -/
def runPolyCached : Unit → IO UInt64 := fun _ => do
  let some input ← rawRef.get
    | throw (IO.userError "cached polynomial benchmark: missing input")
  let some d := Root.validate 7 input
    | throw (IO.userError "cached polynomial benchmark: descriptor rejected")
  let h := d.handle
  let alpha : Root.Handle.Value h := Root.Handle.Value.ofPoly h x
  let y : DensePoly (Root.Handle.Value h) := DensePoly.ofCoeffs #[0, 1]
  let divisor := y - DensePoly.C alpha
  let dividend := y * y - DensePoly.C 2
  let (quotient, remainder) := DensePoly.divMod dividend divisor
  if remainder.isZero && quotient.natDegree == 1 &&
      (quotient.eval (0 : Root.Handle.Value h)).value == alpha.value then
    return 1
  else
    throw (IO.userError "cached polynomial benchmark: wrong quotient or remainder")

setup_fixed_benchmark runPolyCached where {
  repeats := 10, maxSecondsPerCall := 10.0, expectedHash := some 0x1
}

/-- Functional timing anchor for the full descriptor validation, cofactor
split, context rebind and polynomial transport path, including selected-root
enumeration inside coefficient packing. -/
def runTransport : Unit → IO UInt64 := fun _ => do
  let some input ← rawRef.get
    | throw (IO.userError "transport benchmark: missing input")
  let some d := Root.validate 7 input
    | throw (IO.userError "transport benchmark: descriptor rejected")
  let below : Expression d := ⟨x - DensePoly.C 3⟩
  let some (some r) := (below.split? 8 (.finite 1) (.finite 2)).toOption
    | throw (IO.userError "transport benchmark: split rejected")
  let alpha : Element d := Element.ofPoly x
  let zero : Element d := Element.ofPoly (x * x - DensePoly.C 2)
  let square : Element d := Element.ofPoly (x * x)
  let p : DensePoly (Element d) := DensePoly.ofCoeffs #[alpha, zero, square, alpha]
  let encoded := Element.transportPoly r.encoding p
  let rebound := Element.rebindPoly r.binding encoded
  let refined := Element.refinePoly r p
  if encoded.natDegree == 3 && rebound.natDegree == 3 &&
      refined.natDegree == 3 && (refined.coeff 1) == 0 &&
      (p.coeff 2).polynomial.natDegree == 2 &&
      (refined.coeff 2).polynomial.natDegree == 0 then
    return 1
  else
    throw (IO.userError "transport benchmark: unexpected polynomial shape")

setup_fixed_benchmark runTransport where {
  repeats := 10, maxSecondsPerCall := 10.0, expectedHash := some 0x1
}

/-- The same full split-and-transport path, with one cached root per context. -/
def runTransportCached : Unit → IO UInt64 := fun _ => do
  let some input ← rawRef.get
    | throw (IO.userError "cached transport benchmark: missing input")
  let some d := Root.validate 7 input
    | throw (IO.userError "cached transport benchmark: descriptor rejected")
  let below : Expression d := ⟨x - DensePoly.C 3⟩
  let some (some r) := (below.split? 8 (.finite 1) (.finite 2)).toOption
    | throw (IO.userError "cached transport benchmark: split rejected")
  let source := d.handle
  let encodedHandle := Root.handle r.encoding.target
  let target := Root.handle r.binding.target
  let alpha := source.pack x
  let zero := source.pack (x * x - DensePoly.C 2)
  let square := source.pack (x * x)
  let p : DensePoly (Element d) := DensePoly.ofCoeffs #[alpha, zero, square, alpha]
  let encoded := Element.transportPolyWith r.encoding encodedHandle p
  let rebound := Element.rebindPolyWith r.binding target encoded
  let refined := Element.refinePolyWith r target p
  if encoded.natDegree == 3 && rebound.natDegree == 3 &&
      refined.natDegree == 3 && (refined.coeff 1) == 0 &&
      (p.coeff 2).polynomial.natDegree == 2 &&
      (refined.coeff 2).polynomial.natDegree == 0 then
    return 1
  else
    throw (IO.userError "cached transport benchmark: unexpected polynomial shape")

setup_fixed_benchmark runTransportCached where {
  repeats := 10, maxSecondsPerCall := 10.0, expectedHash := some 0x1
}

/-- Functional timing anchor for general selected-root arithmetic. The input
and semantic checks match the rational packed anchor. This includes descriptor
validation, nonliteral-zero packing, cancellation and local gcd inversion;
it makes no complexity claim. -/
def runGeneral : Unit → IO UInt64 := fun _ => do
  let some input ← rawRef.get
    | throw (IO.userError "general arithmetic benchmark: missing input")
  let some d := SignDet.Descriptor.validate Sturm.orderSign 7 input
    | throw (IO.userError "general arithmetic benchmark: descriptor rejected")
  let context := Algebraic.Context.adjoin d (fun q => q.den == 1)
  let alpha := Algebraic.Element.ofPoly (context := context) x
  let selectedZero := Algebraic.Element.ofPoly (context := context) (x * x - DensePoly.C 2)
  let below := Algebraic.Element.ofPoly (context := context) (x - DensePoly.C 3)
  if selectedZero == 0 && alpha + -alpha == 0 &&
      (below * below⁻¹ - 1).sign == 0 then
    return 1
  else
    throw (IO.userError "general arithmetic benchmark: arithmetic mismatch")

setup_fixed_benchmark runGeneral where {
  repeats := 10, maxSecondsPerCall := 10.0, expectedHash := some 0x1
}

private def repeated : DensePoly Rat :=
  DensePoly.scale (-3) (x * x * (x * x - 2) * (x * x - 2) * (x * x - 2) *
    (x - 3) * (x - 3) * (x - 3) * (x - 3) * (x - 3))

initialize repeatedRef : IO.Ref (Option (DensePoly Rat)) ← IO.mkRef (some repeated)
initialize isolationRef : IO.Ref (Option (DensePoly Rat)) ← IO.mkRef (some head)

/-- Timed Yun recurrence on the nonzero quotient after exact zero extraction.
The matching assembly anchor below includes both stages and factor isolation. -/
def runYun : Unit → IO UInt64 := fun _ => do
  let some p ← repeatedRef.get
    | throw (IO.userError "Yun benchmark: missing input")
  let (quotient, multiplicity) := ZeroFactor.remove p
  match Yun.decomposeRaw quotient with
  | .zero => throw (IO.userError "Yun benchmark: nonzero quotient rejected")
  | .factors _ factors =>
    if multiplicity == 2 && factors.size == 2 &&
        factors.any (fun factor => factor.2 == 3) &&
        factors.any (fun factor => factor.2 == 5) then
      return 1
    else
      throw (IO.userError "Yun benchmark: incorrect multiplicity factors")

setup_fixed_benchmark runYun where {
  repeats := 10, maxSecondsPerCall := 10.0, expectedHash := some 0x1
}

/-- Timed capped isolation plus descriptor completion for three real roots.
This includes production of the shared root certificates. -/
def runIsolation : Unit → IO UInt64 := fun _ => do
  let some input ← isolationRef.get
    | throw (IO.userError "isolation benchmark: missing input")
  match Isolation.complete? Sturm.orderSign (10378 : Nat) input with
  | .ok (some completion) =>
    if completion.roots.roots.length == 3 then
      return 1
    else
      throw (IO.userError "isolation benchmark: incorrect root count")
  | _ => throw (IO.userError "isolation benchmark: producer failed")

setup_fixed_benchmark runIsolation where {
  repeats := 10, maxSecondsPerCall := 10.0, expectedHash := some 0x1
}

/-- A degree-20 head with `c` root pairs `(4/3)·2⁻ʲ ± 2⁻⁶⁰` for `j < c` and
`10 - c` real-rootless quadratics `X² + (j + 1)`. Pair `j` lies inside `(2⁻ʲ, 2¹⁻ʲ)`,
so each cut between these dyadic bands leaves one pair to its right, and the
node cap stops capped bisection before it separates any pair. Completion then
enumerates `c` unresolved cells of two roots each on the same head. -/
private def clustered (c : Nat) : DensePoly Rat :=
  let eps : Rat := 1 / 2 ^ 60
  let pairs := (List.range c).foldl (fun acc (j : Nat) =>
    let center : Rat := 4 / 3 / 2 ^ j
    acc * ((x - DensePoly.C center) * (x - DensePoly.C center) - DensePoly.C (eps * eps))) 1
  (List.range (10 - c)).foldl (fun acc (j : Nat) => acc * (x * x + DensePoly.C ((j : Rat) + 1))) pairs

initialize clusteredRef : IO.Ref (Option (Nat → DensePoly Rat)) ← IO.mkRef (some clustered)

/-- Times construction of `clustered c`, bound search, capped bisection and
completion. The call checks that `2c` roots are returned and that every
unresolved cell has exactly two roots; the hash is the number of unresolved
cells, which must be `c`. -/
private def runClustered (c : Nat) : IO UInt64 := do
  let some clustered ← clusteredRef.get
    | throw (IO.userError "clustered benchmark: missing input")
  let input := clustered c
  match Isolation.complete? Sturm.orderSign (10378 : Nat) input with
  | .ok (some completion) =>
    if completion.roots.roots.length == 2 * c then
      match completion.search.route with
      | .bounded _ frontier =>
        let unresolved := frontier.cells.filter (·.count ≥ 2)
        if unresolved.all (·.count == 2) then return unresolved.length.toUInt64
        else throw (IO.userError "clustered benchmark: unresolved cell without exactly two roots")
      | .whole _ => return 0
    else
      throw (IO.userError "clustered benchmark: incorrect root count")
  | _ => throw (IO.userError "clustered benchmark: producer failed")

/-- Timed completion of one unresolved cell on a degree-20 head. -/
def runClustered1 : Unit → IO UInt64 := fun _ => runClustered 1

setup_fixed_benchmark runClustered1 where {
  repeats := 5, maxSecondsPerCall := 120.0, expectedHash := some 1
}

/-- Timed completion of two unresolved cells on a degree-20 head. -/
def runClustered2 : Unit → IO UInt64 := fun _ => runClustered 2

setup_fixed_benchmark runClustered2 where {
  repeats := 5, maxSecondsPerCall := 120.0, expectedHash := some 2
}

/-- Timed completion of five unresolved cells on a degree-20 head. -/
def runClustered5 : Unit → IO UInt64 := fun _ => runClustered 5

setup_fixed_benchmark runClustered5 where {
  repeats := 5, maxSecondsPerCall := 120.0, expectedHash := some 5
}

/-- Timed completion of ten unresolved cells on a degree-20 head. -/
def runClustered10 : Unit → IO UInt64 := fun _ => runClustered 10

setup_fixed_benchmark runClustered10 where {
  repeats := 5, maxSecondsPerCall := 120.0, expectedHash := some 10
}

private def integerRoots : DensePoly Rat :=
  (List.range 15).foldl (fun acc (k : Nat) => acc * (x - DensePoly.C ((k : Rat) - 7))) 1

initialize integerRootsRef : IO.Ref (Option (DensePoly Rat)) ← IO.mkRef (some integerRoots)

/-- Timed capped bisection of `(X + 7)(X + 6)⋯(X - 7)` on `(-8, 8)`. Every
midpoint the policy cuts is a root, so each of the seven nodes is a root cut
that deflates the head, and the last six are made while other cells are
pending; the eight odd roots are left in count-one cells. -/
def runRootCuts : Unit → IO UInt64 := fun _ => do
  let some p ← integerRootsRef.get
    | throw (IO.userError "root cut benchmark: missing input")
  let some initial := Bisection.Frontier.prepare? Sturm.orderSign p (-8) 8
    | throw (IO.userError "root cut benchmark: domain rejected")
  match initial.refine? with
  | some result =>
    if result.removed == [-6, -4, -2, 0, 2, 4, 6] && result.head.natDegree == 8 &&
        result.cells.all (·.count == 1) then
      return 1
    else
      throw (IO.userError "root cut benchmark: incorrect emitted roots")
  | none => throw (IO.userError "root cut benchmark: traversal failed")

setup_fixed_benchmark runRootCuts where {
  repeats := 10, maxSecondsPerCall := 10.0, expectedHash := some 0x1
}

/-- Timed zero extraction, Yun recurrence and isolation of every actual
factor. The repeated rational input has four distinct real roots with labels
2, 3, 3 and 5. -/
def runAssembly : Unit → IO UInt64 := fun _ => do
  let some p ← repeatedRef.get
    | throw (IO.userError "assembly benchmark: missing input")
  match Roots.assemble Sturm.orderSign (10378 : Nat) p with
  | .ok (.finite entries) =>
    if entries.length == 4 &&
        (entries.filter (fun e => e.multiplicity == 2)).length == 1 &&
        (entries.filter (fun e => e.multiplicity == 3)).length == 2 &&
        (entries.filter (fun e => e.multiplicity == 5)).length == 1 then
      return 1
    else
      throw (IO.userError "assembly benchmark: incorrect root labels")
  | _ => throw (IO.userError "assembly benchmark: producer failed")

setup_fixed_benchmark runAssembly where {
  repeats := 10, maxSecondsPerCall := 10.0, expectedHash := some 0x1
}

/-- Functional timing anchor for the complete root operation, including its
global comparisons and sorting. This anchor makes no asymptotic claim; Phase-4
scaling evidence is supplied separately. Labels are checked in root order. -/
def runRoots : Unit → IO UInt64 := fun _ => do
  let some p ← repeatedRef.get
    | throw (IO.userError "complete roots benchmark: missing input")
  match Roots.roots Sturm.orderSign (10378 : Nat) p with
  | .finite entries =>
    if entries.map (·.multiplicity) == [3, 2, 3, 5] then
      return 1
    else
      throw (IO.userError "complete roots benchmark: incorrect ordered labels")
  | .all => throw (IO.userError "complete roots benchmark: unexpected all-roots result")
  | .error _ => throw (IO.userError "complete roots benchmark: producer error")

setup_fixed_benchmark runRoots where {
  repeats := 10, maxSecondsPerCall := 10.0, expectedHash := some 0x1
}

private def quadratics : DensePoly Rat :=
  (x * x - 2) * (x * x - 3) * (x * x - 3) * (x * x - 5) * (x * x - 5) * (x * x - 5)

initialize quadraticsRef : IO.Ref (Option (DensePoly Rat)) ← IO.mkRef (some quadratics)

/-- Functional timing anchor for the complete root operation on
`(X² - 2)(X² - 3)²(X² - 5)³`, whose three Yun factors have no linear factor,
so every comparison across factors is between two quadratic descriptors.
Labels are checked in root order. This anchor makes no asymptotic claim. -/
def runRootsQuadratic : Unit → IO UInt64 := fun _ => do
  let some p ← quadraticsRef.get
    | throw (IO.userError "quadratic roots benchmark: missing input")
  match Roots.roots Sturm.orderSign (10378 : Nat) p with
  | .finite entries =>
    if entries.map (·.multiplicity) == [3, 2, 1, 1, 2, 3] then
      return 1
    else
      throw (IO.userError "quadratic roots benchmark: incorrect ordered labels")
  | .all => throw (IO.userError "quadratic roots benchmark: unexpected all-roots result")
  | .error _ => throw (IO.userError "quadratic roots benchmark: producer error")

setup_fixed_benchmark runRootsQuadratic where {
  repeats := 10, maxSecondsPerCall := 10.0, expectedHash := some 0x1
}

def nativeRegistry : BaseContext.Registry := fun _ => none
@[expose] def nativeBase := Tower.Context.base (BaseContext.rational nativeRegistry)

private def nativeRepeated : DensePoly nativeBase.Value :=
  let two : nativeBase.Value := 1 + 1
  let three : nativeBase.Value := two + 1
  let x : DensePoly nativeBase.Value := DensePoly.ofCoeffs #[0, 1]
  let quadratic := x * x - DensePoly.C two
  let linear := x - DensePoly.C three
  DensePoly.scale (-three) (x * x * quadratic * quadratic * quadratic *
    linear * linear * linear * linear * linear)

initialize nativeRepeatedRef : IO.Ref (Option (DensePoly nativeBase.Value)) ←
  IO.mkRef (some nativeRepeated)

/-- The same repeated-factor input as `runRoots`, including eager construction
of every selected native child, its descriptor encoding and prepared domain.
Input construction is outside the timed region. This is a functional anchor. -/
def runNativeRoots : Unit → IO UInt64 := fun _ => do
  let some p ← nativeRepeatedRef.get
    | throw (IO.userError "native roots benchmark: missing input")
  match nativeBase.roots? p with
  | .ok (.finite entries) =>
    if entries.map (·.multiplicity) == [3, 2, 3, 5] &&
        entries.all (fun entry =>
          entry.root.context.signature.base = nativeBase.signature.base &&
            entry.root.context.signature.roots.length ≤ 1) then
      return 1
    else
      throw (IO.userError "native roots benchmark: incorrect labels or child context")
  | _ => throw (IO.userError "native roots benchmark: producer failed")

setup_fixed_benchmark runNativeRoots where {
  repeats := 10, maxSecondsPerCall := 10.0, expectedHash := some 0x1
}

/-- Functional timing anchor for a second selected root over the first root's
stored algebraic values. Both descriptor validations and the nested sign and
zero queries occur inside the timed call. -/
def runNested : Unit → IO UInt64 := fun _ => do
  let some input ← rawRef.get
    | throw (IO.userError "nested benchmark: missing first descriptor")
  let some firstRoot := SignDet.Descriptor.validate Sturm.orderSign 7 input
    | throw (IO.userError "nested benchmark: first descriptor rejected")
  let first := Algebraic.Context.adjoin firstRoot (fun q : Rat => q.den == 1)
  let alpha := Algebraic.Element.ofPoly (context := first) x
  let y : DensePoly (Algebraic.Element first) := DensePoly.ofCoeffs #[0, 1]
  let raw : SignDet.RawDescriptor (Algebraic.Element first) Nat :=
    { context := 8, head := y * y - DensePoly.C alpha,
      lower := .finite 1, upper := .finite 2, indices := [], signs := [] }
  let some secondRoot := SignDet.Descriptor.validate Algebraic.Element.sign 8 raw
    | throw (IO.userError "nested benchmark: second descriptor rejected")
  let second := first.extend secondRoot
  let beta := Algebraic.Element.ofPoly (context := second) y
  let target := Algebraic.Element.ofCoeff (context := second) alpha
  if beta.sign == 1 && (beta * beta - target).sign == 0 &&
      (beta * beta⁻¹ - 1).sign == 0 then
    return 1
  else
    throw (IO.userError "nested benchmark: selected-value checks failed")

setup_fixed_benchmark runNested where {
  repeats := 10, maxSecondsPerCall := 10.0, expectedHash := some 0x1
}

/-- The exact ascending MetiTarski degree-15 input from CADE 2013, section 4.
The independent Phase4 oracle checks its least-root interval and root count. -/
private def metiCoefficients : Array Rat := #[592704, 402192, 90972, 3266731,
  -931392, -193914, -5792221, 756756, 140742, 3046158, -259308,
  -42336, -520884, 31752, 4536, 216]

private def metiHead : nativeBase.Poly :=
  DensePoly.ofCoeffs (metiCoefficients.map fun q => ⟨q⟩)

initialize metiRef : IO.Ref (Option nativeBase.Poly) ← IO.mkRef (some metiHead)

/-- Profile the actual first complete-root operation on the MetiTarski input.
The call checks the returned root count before returning its harness result. -/
def runMetiFirst : Unit → IO UInt64 := fun _ => do
  let some head ← metiRef.get | throw (IO.userError "missing MetiTarski first input")
  let .ok (.finite roots) := nativeBase.roots? head
    | throw (IO.userError "MetiTarski first root operation failed")
  unless roots.length == 3 do throw (IO.userError "MetiTarski first root count changed")
  return 1

setup_fixed_benchmark runMetiFirst where {
  repeats := 10, maxSecondsPerCall := 120.0, expectedHash := some 0x1
}

private instance : Hashable (Σ owner : Tower.Context nativeRegistry, owner.Poly) where
  hash input := hash (input.1.writePoly input.2).value

/-- Prepare the actual least-root coefficient context outside the measured
second-stage operation. Odd degrees extend `Y³ + α³ + 1` for a degree ladder;
rung three is the exact second MetiTarski input. -/
private def metiFirst? (head : nativeBase.Poly) : Option (Tower.Root nativeBase) :=
  match nativeBase.roots? head with
  | .ok (.finite (first :: rest)) =>
    if rest.length != 2 || first.multiplicity != 1 || first.root.signAt head != 0 ||
        first.root.signAt (DensePoly.ofCoeffs #[⟨1875 / 2048⟩, 1]) != 1 ||
        first.root.signAt (DensePoly.ofCoeffs #[⟨1875 / 4096⟩, 1]) != -1 then none
    else some first.root
  | _ => none

private def metiSecondOver (first : Tower.Root nativeBase) (degree : Nat) :
    Σ owner : Tower.Context nativeRegistry, owner.Poly :=
  let owner := first.context
  let alpha := first.value
  let y : owner.Poly := DensePoly.ofCoeffs #[0, 1]
  let power := (List.range degree).foldl (fun p _ => p * y) (DensePoly.C 1)
  ⟨owner, power + DensePoly.C (alpha * alpha * alpha + 1)⟩

/-- Build the polynomial from the same retained checked predecessor. -/
def metiSecondInput (degree : Nat) : Option (Σ owner : Tower.Context nativeRegistry, owner.Poly) := do
  let first ← metiFirst? metiHead
  return metiSecondOver first degree

/-- Complete native root production over the retained least-root context.
Preparation, hashing and process exit are outside the profile's timed regions. -/
def runMetiSecond (input : Option (Σ owner : Tower.Context nativeRegistry, owner.Poly)) : UInt64 :=
  match input with
  | none => 0
  | some ⟨owner, head⟩ =>
    match owner.roots? head with
    | .ok (.finite roots) => if roots.length == 1 then 1 else 0
    | _ => 0

private def metiConfig : LeanBench.BenchmarkConfig := {
    paramFloor := 3, paramCeiling := 9
    paramSchedule := .custom #[3, 5, 7, 9]
    maxSecondsPerCall := 120.0
    targetInnerNanos := 2000000000
  }

/- Representative observations, not a timing model. For `p = Yⁿ + c` with
`c = α³ + 1` in the fixed degree-15 field `ℚ(α)`, `p - (Y/n)p′ = c`: the
initial gcd and signed chain have nonzero degrees `n, n-1, 0`, Yun stops after
one step, the first root bound 2 passes and the count-one cell needs no split.
At these sizes the cost is dominated by a fixed number of full sign
determinations (prepared Sturm queries) over the degree-15 head. Every other
coefficient is rational, so the per-degree work is `O(n)` rational operations
and zero tests on operands of `O(n)` bits, a small additive term. The formula
is the degree-linear part of the `ℚ(α)` sign-call count. Its fitted verdict
is descriptive and makes no timing-scaling claim. The bound and observations
are in reports/bench-results/real-closure-metitarski-dispatch. -/
setup_benchmark runMetiSecond n => n
  with prep := metiSecondInput where metiConfig

/-- The runtime function selects a coefficient prefix before root production.
At the declared full size this is literally the original polynomial. -/
private def metiCall (input : Option (Σ owner : Tower.Context nativeRegistry, owner.Poly))
    (size : Nat) : UInt64 :=
  match input with
  | none => 0
  | some ⟨owner,head⟩ =>
    runMetiSecond (some ⟨owner,DensePoly.ofCoeffs (head.toArray.extract 0 size)⟩)

private theorem metiCall_full (owner : Tower.Context nativeRegistry) (head : owner.Poly) :
    metiCall (some ⟨owner,head⟩) head.toArray.size = runMetiSecond (some ⟨owner,head⟩) := by
  simp only [metiCall, Array.extract_size, DensePoly.ofCoeffs_toArray]

/-- Read the runtime function inside every iteration. Its argument controls
actual polynomial data, so pure root production cannot be hoisted into prep. -/
def measureMetiSecond (input : IO.Ref (Nat → UInt64)) (size : Nat) : IO UInt64 := do
  return (← input.get) size

/-- Emit the exact polynomial built by the measured input constructor. -/
def metiCheck (args : List String) : IO UInt32 := do
  let [degree] := args | throw (IO.userError "usage: meti-input DEGREE")
  let some degree := degree.toNat? | throw (IO.userError "invalid degree")
  unless degree ∈ [3,5,7,9] do throw (IO.userError "unsupported measured degree")
  let some original ← metiRef.get | throw (IO.userError "missing checked predecessor input")
  let some first := metiFirst? original
    | throw (IO.userError "missing checked MetiTarski predecessor")
  let ⟨owner,head⟩ := metiSecondOver first degree
  let some text := String.fromUTF8? (owner.writePoly head).value.writeBytes
    | throw (IO.userError "invalid measured polynomial UTF-8")
  let .ok encoded := Lean.Json.parse text
    | throw (IO.userError "invalid measured polynomial serialization")
  let .selected descriptor _ _ := first
    | throw (IO.userError "missing measured predecessor descriptor")
  let some firstText := String.fromUTF8? (Tower.rootData nativeBase.codec descriptor).writeBytes
    | throw (IO.userError "invalid measured predecessor UTF-8")
  let .ok first := Lean.Json.parse firstText
    | throw (IO.userError "invalid measured predecessor serialization")
  IO.println <| (Lean.Json.mkObj [
    ("degree", Lean.toJson degree), ("head", encoded), ("first", first),
    ("first_coefficients", Lean.toJson (metiCoefficients.map
      fun q => [q.num,(q.den : Int)]))]).compress
  return 0

private def metiRunner (degree : Nat) : IO (Nat → IO (Nat × Option UInt64)) := do
  let some original ← metiRef.get | throw (IO.userError "missing measured predecessor input")
  let some first := metiFirst? original
    | throw (IO.userError "missing measured MetiTarski predecessor")
  let input := some (metiSecondOver first degree)
  let some ⟨_,head⟩ := input | throw (IO.userError "missing measured MetiTarski input")
  unless head.size == degree+1 do throw (IO.userError "wrong measured degree")
  LeanBench.blackBox (hash input)
  let ref ← IO.mkRef (metiCall input)
  let warm ← measureMetiSecond ref (degree+1)
  unless warm == (if degree % 2 == 1 then 1 else 0) do throw (IO.userError "measured MetiTarski warm-up failed")
  LeanBench.blackBox warm
  return fun count => do
    if count == 0 then return (0,none)
    let mut last : UInt64 := 0
    let start ← IO.monoNanosNow
    for _ in [0:count] do
      last := hash (← measureMetiSecond ref (degree+1))
      LeanBench.blackBox last
    return ((← IO.monoNanosNow)-start,some last)

-- The same degree ladder and descriptive sign-dispatch count. Preparation is
-- forced before timing; the loop includes the IO read, full coefficient prefix
-- and consumer.
initialize do
  LeanBench.register
    { name := ``measureMetiSecond, complexityFormula := "n", hashable := true,
      config := metiConfig } metiRunner (fun n => n)

private def partitionInput : List nativeBase.Poly :=
  let y : nativeBase.Poly := DensePoly.ofCoeffs #[0, 1]
  let two : nativeBase.Value := 1 + 1
  let q := y * y - DensePoly.C two
  let r := y * y - DensePoly.C (two + 1)
  [q, q * r]

initialize partitionRef : IO.Ref (Option (List nativeBase.Poly)) ← IO.mkRef (some partitionInput)

/-- Timed shared partition of `X² - 2` and `(X² - 2)(X² - 3)`. The roots
`±√2` occur in both members and `±√3` in the second, so the family has four
distinct roots among six root handles. The call then requests the sector
`(-√2, √2)` by index and the left ray by its boundary, and checks the
boundary count and both sign vectors. Fixed input; it makes no complexity
claim. -/
def runPartitionSector : Unit → IO UInt64 := fun _ => do
  let some qs ← partitionRef.get
    | throw (IO.userError "partition benchmark: missing input")
  let family := Tower.Sample.partition nativeBase qs
  let some first := family.values[0]?
    | throw (IO.userError "partition benchmark: no boundaries")
  let some middle := family.sector? 2
    | throw (IO.userError "partition benchmark: indexed sector rejected")
  let some ray := family.sectorBetween? .negInf (.finite first)
    | throw (IO.userError "partition benchmark: left ray rejected")
  if family.values.length == 4 && middle.signs qs == [-1, 1] &&
      ray.signs qs == [1, 1] then
    return 1
  else
    throw (IO.userError "partition benchmark: incorrect boundaries or signs")

setup_fixed_benchmark runPartitionSector where {
  repeats := 10, maxSecondsPerCall := 10.0, expectedHash := some 0x1
}

end Hex.RealClosure.Bench

namespace Hex.RealClosure.Bench.ReuseOrder

open Tower

private def registry : BaseContext.Registry := fun _ => none
private abbrev base := Context.base (BaseContext.rational registry)

private structure Input where
  target : Context registry
  descriptor : SignDet.Descriptor target.Value Signature target.sign target.signature
  cache : InclusionCache target
  candidates : List target.Value

private def generator? (context : Context registry) : Option context.Value := by
  cases context with
  | pack chain =>
    cases chain with
    | base original => exact none
    | root parent descriptor frame encoded =>
      exact some (Algebraic.Element.ofPoly (DensePoly.ofCoeffs #[0, 1]))

private def descriptor (degree constant : Nat) (lower upper : Rat) (derivatives : Bool := false) :
    Option (SignDet.Descriptor base.Value Signature base.sign base.signature) :=
  SignDet.Descriptor.validate base.sign base.signature
    { context := base.signature,
      head := DensePoly.natPow (DensePoly.ofCoeffs #[0, 1] : base.Poly) degree -
        DensePoly.C (Nat.cast constant),
      lower := .finite (⟨lower⟩), upper := .finite (⟨upper⟩),
      indices := if derivatives then [1] else [], signs := if derivatives then [1] else [] }

private def checkSigns (context : Context registry) (candidate : context.Value) :
    List context.Poly → List Int → Bool
  | [], [] => true
  | p :: ps, sign :: signs =>
      context.sign (p.eval candidate) == sign && checkSigns context candidate ps signs
  | _, _ => false

/-- Experimental constraint schedules on identical actual cached generators.
Both arms check the same complete sign list. The bounds arm visits lower
then upper before the head and derivatives. Production search order is unchanged. -/
private def search (input : Input) (boundsFirst : Bool) : Bool :=
  let queries := input.descriptor.raw.constraints
  let signs := input.descriptor.raw.constraintSigns
  let frontCount := 1 + input.descriptor.raw.queries.length
  let queries := if boundsFirst then queries.drop frontCount ++ queries.take frontCount else queries
  let signs := if boundsFirst then signs.drop frontCount ++ signs.take frontCount else signs
  input.candidates.any fun candidate =>
    checkSigns input.target candidate queries signs ||
      checkSigns input.target (-candidate) queries signs

private def prepare (degree count : Nat) (scenario : String) : IO ((Bool → Bool) × Nat) := do
  unless (degree == 2 || degree == 4) && count > 0 && count ≤ 3 do
    throw (IO.userError "root reuse order: degree must be 2 or 4; owner count 1..3")
  let selected := ([2, 3, 5].take count).map (fun constant =>
    (descriptor degree constant 1 3).map (fun d => (base.adjoin d).context))
  if selected.any Option.isNone then
    throw (IO.userError "root reuse order: owner descriptor rejected")
  let owners := selected.filterMap id
  let some shared := Shared.gather? (.pack (BaseContext.rational registry)) owners
    | throw (IO.userError "root reuse order: gathering failed")
  unless shared.input.context.signature.roots.length == count do
    throw (IO.userError "root reuse order: distinct owners did not retain their levels")
  let (constant, lower, upper) : Nat × Rat × Rat :=
    if scenario == "below" then
      (if degree == 2 then 11 else 17, if degree == 2 then 3 else 2, if degree == 2 then 4 else 3)
    else if scenario == "inside" then (6, 1, 3)
    else (1, 0, 9 / 8)
  let some wanted := descriptor degree constant lower upper true
    | throw (IO.userError "root reuse order: query descriptor rejected")
  let raw := base.mapDescriptor shared.input.context shared.input.value wanted
  let some converted := SignDet.Descriptor.validate shared.input.context.sign
      shared.input.context.signature raw
    | throw (IO.userError "root reuse order: converted query rejected")
  let candidates := (shared.cache.entries.filterMap fun ⟨owner, inclusion⟩ =>
    (generator? owner).map inclusion.value).eraseDups
  let input : Input := ⟨shared.input.context, converted, shared.cache, candidates⟩
  return ⟨fun boundsFirst => search input boundsFirst, input.candidates.length⟩

/-- One compiled sample; setup is outside timing and the mutable reference
prevents the input from being a closed compile-time expression. -/
def run (args : List String) : IO UInt32 := do
  let [degree, count, scenario, arm, repeats] := args
    | throw (IO.userError "usage: reuse-order DEGREE OWNERS below|inside|above head|bounds REPEATS")
  let some degree := degree.toNat? | throw (IO.userError "invalid degree")
  let some count := count.toNat? | throw (IO.userError "invalid owner count")
  let some repeats := repeats.toNat? | throw (IO.userError "invalid repeat count")
  unless repeats > 0 && (arm == "head" || arm == "bounds") &&
      (scenario == "below" || scenario == "inside" || scenario == "above") do
    throw (IO.userError "root reuse order: invalid arm or repeat count")
  let (check, candidates) ← prepare degree count scenario
  let ref ← IO.mkRef check
  let started ← IO.monoNanosNow
  for _ in [:repeats] do
    let current ← ref.get
    if current (arm == "bounds") then
      throw (IO.userError "root reuse order: unexpected cached root")
  let elapsed := (← IO.monoNanosNow) - started
  IO.println s!"degree={degree} owners={count} candidates={candidates} scenario={scenario} derivatives=1 arm={arm} repeats={repeats} nanoseconds={elapsed} hash=0"
  return 0

end Hex.RealClosure.Bench.ReuseOrder


namespace Hex.RealClosure.Bench.GatherTiming

open Tower

private def registry : BaseContext.Registry := fun _ => none
private abbrev base := Context.base (BaseContext.rational registry)

private def primes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private def generator? (context : Context registry) : Option context.Value := by
  cases context with
  | pack chain =>
    cases chain with
    | base original => exact none
    | root parent descriptor frame encoded =>
      exact some (Algebraic.Element.ofPoly (DensePoly.ofCoeffs #[0, 1]))

private def verifyOwner (degree constant : Nat) {owners : List (Context registry)}
    (shared : Shared (.pack (BaseContext.rational registry)) owners)
    (index : Fin owners.length) : Bool :=
  (generator? owners[index]).elim false fun generator =>
    let image := shared.value index generator
    let target := shared.input.context
    let head : target.Poly := DensePoly.natPow (DensePoly.ofCoeffs #[0, 1] : target.Poly) degree -
      DensePoly.C (Nat.cast constant)
    target.sign image == 1 && target.sign (head.eval image) == 0

private def verifyOwners (degree count : Nat) (constants : List Nat)
    (owners : List (Context registry)) (reuse : Bool := false) : Bool × Nat :=
  match Shared.gather? (.pack (BaseContext.rational registry)) owners with
  | none => (false, 0)
  | some shared =>
    ((if reuse then 0 < shared.input.context.signature.roots.length &&
      shared.input.context.signature.roots.length ≤ count
    else shared.input.context.signature.roots.length == count) &&
      (List.finRange owners.length).all fun index =>
        verifyOwner degree (constants[index.val]?.getD 0) shared index,
      shared.input.context.signature.roots.length)

/-- Identical distinct-root input construction for the baseline and cached
implementations. Validation is outside the gathering timing. -/
private def prepare (degree count : Nat) (reuse : Bool) : IO ((Unit → Nat) × (Unit → Bool × Nat)) := do
  unless (degree == 2 || degree == 4) && count > 0 && count ≤ (if reuse then 64 else primes.length) do
    throw (IO.userError "gather timing: degree 2 or 4; distinct owners 1..16 or repeated-root owners 1..64")
  let constants := if reuse then List.replicate count 2 else primes.take count
  let descriptors := constants.zipIdx |>.map fun (constant, index) =>
    SignDet.Descriptor.validate base.sign base.signature
      { context := base.signature,
        head := DensePoly.natPow (DensePoly.ofCoeffs #[0, 1] : base.Poly) degree -
          DensePoly.C (Nat.cast constant),
        lower := .finite 0, upper := .finite (Nat.cast (constant + 1 + if reuse then index else 0)),
        indices := [], signs := [] }
  if descriptors.any Option.isNone then
    throw (IO.userError "gather timing: owner descriptor rejected")
  let owners : List (Context registry) := descriptors.filterMap fun descriptor => descriptor.map fun d => (base.adjoin d).context
  let gather : Unit → Nat := fun (_ : Unit) =>
    match Shared.gather? (.pack (BaseContext.rational registry)) owners with
    | none => 0
    | some shared => shared.input.context.signature.roots.length
  let verify : Unit → Bool × Nat := fun _ => verifyOwners degree count constants owners reuse
  return (gather, verify)

/-- Time full native gathering, then independently check every returned owner
against its actual defining polynomial and positive selected embedding. -/
def run (args : List String) (reuse : Bool := false) : IO UInt32 := do
  let [degree, count, repeats] := args
    | throw (IO.userError "usage: gather-timing DEGREE OWNERS REPEATS")
  let some degree := degree.toNat? | throw (IO.userError "invalid degree")
  let some count := count.toNat? | throw (IO.userError "invalid owner count")
  let some repeats := repeats.toNat? | throw (IO.userError "invalid repeat count")
  unless repeats > 0 do throw (IO.userError "repeat count must be positive")
  let (gather, verify) ← prepare degree count reuse
  let ref ← IO.mkRef gather
  let started ← IO.monoNanosNow
  for _ in [:repeats] do
    let current ← ref.get
    let depth := current ()
    unless (if reuse then 0 < depth && depth ≤ count else depth == count) do
      throw (IO.userError "gather timing: unexpected target root count")
  let elapsed := (← IO.monoNanosNow) - started
  let (valid, depth) := verify ()
  unless valid do throw (IO.userError "gather timing: owner semantics failed")
  IO.println s!"degree={degree} owners={count} reuse={reuse} repeats={repeats} nanoseconds={elapsed} checked_owners={count} target_depth={depth}"
  return 0

/-- Verify presentation depth and every owner's selected value without timing. -/
def check (args : List String) : IO UInt32 := do
  let [degree, count] := args
    | throw (IO.userError "usage: gather-reuse-check DEGREE OWNERS")
  let some degree := degree.toNat? | throw (IO.userError "invalid degree")
  let some count := count.toNat? | throw (IO.userError "invalid owner count")
  let (_, verify) ← prepare degree count true
  let (valid, depth) := verify ()
  unless valid do throw (IO.userError "gather check: owner semantics failed")
  IO.println s!"degree={degree} owners={count} checked_owners={count} target_depth={depth}"
  return 0

end Hex.RealClosure.Bench.GatherTiming

def main (args : List String) : IO UInt32 :=
  if args.head? == some "meti-input" then Hex.RealClosure.Bench.metiCheck (args.drop 1)
  else if args.head? == some "reuse-order" then Hex.RealClosure.Bench.ReuseOrder.run (args.drop 1)
  else if args.head? == some "gather-timing" then Hex.RealClosure.Bench.GatherTiming.run (args.drop 1)
  else if args.head? == some "gather-reuse-timing" then Hex.RealClosure.Bench.GatherTiming.run (args.drop 1) true
  else if args.head? == some "gather-reuse-check" then Hex.RealClosure.Bench.GatherTiming.check (args.drop 1)
  else LeanBench.Cli.dispatch args
