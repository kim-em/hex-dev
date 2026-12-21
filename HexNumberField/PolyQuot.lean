/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexNumberField.Approx
public import HexNumberField.EvalLimit
public meta import HexNumberField.Approx
public meta import HexNumberField.EvalLimit

public section

/-!
Reduced arithmetic in a fixed rational polynomial presentation.

Every public operation returns the canonical remainder modulo the integer
defining polynomial cast to `Rat`. Inversion uses the left Bézout coefficient
from polynomial extended gcd and normalizes by its constant gcd.
-/
namespace Hex.PolyQuot

variable {p : ZPoly} {x : SimpleRoot p}

/-- Canonical rational-polynomial remainder modulo `p`. -/
@[expose]
def reduceCoeffs (p : ZPoly) (f : DensePoly Rat) : DensePoly Rat :=
  f % ZPoly.toRatPoly p

/-- Package a rational polynomial after canonical modular reduction. -/
@[expose]
def reduce (p : ZPoly) (x : SimpleRoot p) (f : DensePoly Rat) : PolyQuot p x where
  coeffs := reduceCoeffs p f
  degree_lt := ZPoly.rat_mod_zpoly_degree_lt _ _ x.posDegree

/-- Fixed-presentation elements are equal when their canonical coordinates are
equal. -/
@[ext]
theorem ext {a b : PolyQuot p x} (h : a.coeffs = b.coeffs) : a = b := by
  cases a with
  | mk ac ah =>
      cases b with
      | mk bc bh =>
          change ac = bc at h
          subst bc
          rfl

/-- Equality is exactly equality of canonical coordinate polynomials; the
generated iff form of {name}`Hex.PolyQuot.ext`. -/
add_decl_doc Hex.PolyQuot.ext_iff

/-- Equality is exactly equality of canonical coordinate polynomials. -/
theorem eq_iff_coeffs {a b : PolyQuot p x} : a = b ↔ a.coeffs = b.coeffs :=
  ⟨fun h => congrArg PolyQuot.coeffs h, ext⟩

instance : DecidableEq (PolyQuot p x) := by
  intro a b
  if h : a.coeffs = b.coeffs then
    exact isTrue (ext h)
  else
    exact isFalse fun hab => h (congrArg PolyQuot.coeffs hab)

/-- Boolean zero test on canonical coordinates. -/
@[expose]
def isZero (a : PolyQuot p x) : Bool :=
  a.coeffs.isZero

instance : Zero (PolyQuot p x) where
  zero := ⟨0, by simpa using x.posDegree⟩

instance : One (PolyQuot p x) where
  one := ⟨1, by
    change (DensePoly.C (1 : Rat)).natDegree < p.natDegree
    rw [DensePoly.natDegree_C]
    exact x.posDegree⟩

/-- Reduced coordinate addition. -/
@[expose]
def add (a b : PolyQuot p x) : PolyQuot p x :=
  reduce p x (a.coeffs + b.coeffs)

instance : Add (PolyQuot p x) := ⟨add⟩

/-- Reduced coordinate subtraction. -/
@[expose]
def sub (a b : PolyQuot p x) : PolyQuot p x :=
  reduce p x (a.coeffs - b.coeffs)

instance : Sub (PolyQuot p x) := ⟨sub⟩

/-- Reduced coordinate negation. -/
@[expose]
def neg (a : PolyQuot p x) : PolyQuot p x :=
  reduce p x (-a.coeffs)

instance : Neg (PolyQuot p x) := ⟨neg⟩

/-! # Operation sizes

Worst-case bounds on the numbers one product or inverse builds. Compiled arithmetic
checks them against an installed `EvalLimit` before it runs. -/

/-- The bits of coordinates `cs`: the numerator and denominator bits of every
coordinate. Native field arithmetic costs grow with this size. -/
def coefficientBits (cs : Array Rat) : Nat :=
  cs.foldl (fun bits q => bits + Nat.log2 q.num.natAbs + 1 + Nat.log2 q.den + 1) 0

/-- The bits of a coordinate vector, `coefficientBits` of its coordinates. -/
def coordinateBits (a : PolyQuot p x) : Nat :=
  coefficientBits a.coeffs.coeffs

/-- A bound on the bits of every coefficient of a coordinate vector once its
denominators are cleared: the largest numerator plus all the denominators. -/
def clearedHeight (a : PolyQuot p x) : Nat :=
  a.coeffs.coeffs.foldl (fun h q => Nat.max h (Nat.log2 q.num.natAbs + 1)) 0 +
  a.coeffs.coeffs.foldl (fun bits q => bits + if q.den = 1 then 0 else Nat.log2 q.den + 1) 0

/-- The degree and coefficient height of the defining polynomial. -/
private def presentation (p : ZPoly) : Nat × Nat :=
  (p.coeffs.size - 1, p.coeffs.foldl (fun h c => Nat.max h (Nat.log2 c.natAbs + 1)) 0)

/-- A worst-case bound on the coordinate bits of `a * b` in a presentation of
degree `d` and height `h`. Every coefficient of the unreduced product is bounded by
the operands' cleared heights, and each reduction step, one per product degree at
least `d`, divides by the leading coefficient and adds a multiple of the defining
polynomial. The schoolbook product's multiply-adds are counted too, so a presentation of
very high degree is bounded by its operation count. -/
def productBits (a b : PolyQuot p x) : Nat :=
  let (d, h) := presentation p
  let steps := a.coeffs.coeffs.size + b.coeffs.coeffs.size - 1 - d
  2 * d * (clearedHeight a + clearedHeight b + Nat.log2 d + 1 + 2 * steps * (h + 1)) +
    a.coeffs.coeffs.size * b.coeffs.coeffs.size

/-- A worst-case bound on the bits the inverse of the rational constant `c` builds in a
presentation `p` of degree `d` and height `h`. The extended gcd makes `p` monic and
divides it by `c`, so each of its `d + 1` quotient coefficients carries the bits of `c`,
of a coefficient of `p` and of its leading coefficient. -/
def constantInverseBits (p : ZPoly) (c : Rat) : Nat :=
  let (d, h) := presentation p
  (d + 1) * (coefficientBits #[c] + 2 * (h + 1))

/-- An estimate of the coordinate bits the extended gcd builds when it inverts `b` in a
presentation of degree `d` and height `h`: twice the Hadamard bound on the Sylvester
matrix of `p` and `b`, with denominators cleared, over its `d` coordinates. The Hadamard
bound bounds the resultant and the cofactors that make up the inverse; the factor of two
allows for the gcd's products of a quotient and a Bezout coefficient. It is not a proven
bound on every intermediate of the monic extended gcd, whose rescaled remainders are not
minors over the resultant. A rational constant is bounded by `constantInverseBits`. -/
def inverseBits (b : PolyQuot p x) : Nat :=
  let (d, h) := presentation p
  if b.coeffs.coeffs.size ≤ 1 then constantInverseBits p (b.coeffs.coeffs.getD 0 0) else
  4 * d * (d * (clearedHeight b + h + Nat.log2 (2 * d) + 1))

/-- The all-ones coordinate vector `1 + x + ⋯ + x^(d - 1)` of a presentation of degree
`d`: the value a refused compiled power or inverse of a nonzero element returns. It has
`d` coordinates, like a generic element, and is nonzero in a field, as it has degree
below `d`. -/
def substitute : PolyQuot p x :=
  reduce p x (DensePoly.ofCoeffs (Array.replicate (p.coeffs.size - 1) 1))

/-- Reduced coordinate multiplication. -/
@[expose]
def mul (a b : PolyQuot p x) : PolyQuot p x :=
  reduce p x (a.coeffs * b.coeffs)

instance : Mul (PolyQuot p x) := ⟨mul⟩

/-- Rational scalar action followed by canonical reduction. -/
@[expose]
def smul (c : Rat) (a : PolyQuot p x) : PolyQuot p x :=
  reduce p x (DensePoly.scale c a.coeffs)

instance : SMul Rat (PolyQuot p x) := ⟨smul⟩

/-- The rational constant `q` in reduced coordinates. -/
@[expose]
def ofRat (q : Rat) : PolyQuot p x :=
  q • (1 : PolyQuot p x)

/-- The element of `ℚ(root of `p` isolated by `s`)` with coordinates `f`.
This is the self-contained form `Repr` emits: every argument is printable
data, and the two root side conditions are `decide`-discharged auto-params
of `SimpleRoot.ofSquare`. -/
@[expose]
def ofSquare (p : ZPoly) (s : DyadicSquare) (f : DensePoly Rat)
    (hw : atomWitness p s := by decide)
    (hp : (mahlerPrec p : Int) ≤ s.prec := by decide) :
    PolyQuot p (SimpleRoot.ofSquare p s hw hp) :=
  reduce p (SimpleRoot.ofSquare p s hw hp) f

/-- Reduced coordinates at a certified isolation, including transported certificates. -/
@[expose]
def ofIsolation {p : ZPoly} (r : RefinedIsolation p) (f : DensePoly Rat) :
    PolyQuot p (SimpleRoot.mk r) :=
  reduce p (SimpleRoot.mk r) f

/-- A rational polynomial denotes its reduction, so `#p[0, 0, 2]` names the
element `2x²` when the expected type is `PolyQuot p x`. -/
instance : Coe (DensePoly Rat) (PolyQuot p x) := ⟨reduce p x⟩

instance : NatCast (PolyQuot p x) := ⟨fun n => ofRat (n : Rat)⟩
instance : IntCast (PolyQuot p x) := ⟨fun n => ofRat (n : Rat)⟩
-- Mathlib's generic `OfNat` from `NatCast` has priority 100. Keep this
-- Mathlib-free fallback below it so importing the companion yields one normal
-- form for numerals while the executable library still supports literals.
instance (priority := 90) (n : Nat) : OfNat (PolyQuot p x) (n + 2) :=
  ⟨ofRat (n + 2 : Nat)⟩

/-- Inversion in a checked irreducible presentation, with `0⁻¹ = 0`. Compiled code runs
`invLimited`. The one-sided extended gcd tracks only the Bezout coefficient used for
the inverse;
the constant-gcd check is a defensive executable guard whose failure is
unreachable under checked irreducibility. -/
@[expose]
def inv [ZPoly.CheckedIrreducible p] (a : PolyQuot p x) : PolyQuot p x :=
  if a.isZero then
    0
  else
    let r := DensePoly.xgcdLeftMonic a.coeffs (ZPoly.toRatPoly p)
    if r.gcd.size = 1 then
      let c := r.gcd.leadingCoeff
      if c = 0 then
        Hex.panicWith 0 "PolyQuot.inv: zero constant gcd"
      else
        reduce p x (DensePoly.scale c⁻¹ r.left)
    else
      Hex.panicWith 0 "PolyQuot.inv: nonconstant gcd"

/-- `inv`, which returns `substitute` without inverting when the current thread's
`EvalLimit` declines an inverse of `inverseBits a`. The substitute is nonzero, as the
inverse of the nonzero `a` is, and has `d` coordinates. -/
@[expose]
def invLimited [ZPoly.CheckedIrreducible p] (a : PolyQuot p x) : PolyQuot p x :=
  if a.isZero then
    0
  else if EvalLimit.allow fun _ => inverseBits a then
    let r := DensePoly.xgcdLeftMonic a.coeffs (ZPoly.toRatPoly p)
    if r.gcd.size = 1 then
      let c := r.gcd.leadingCoeff
      if c = 0 then
        Hex.panicWith 0 "PolyQuot.inv: zero constant gcd"
      else
        reduce p x (DensePoly.scale c⁻¹ r.left)
    else
      Hex.panicWith 0 "PolyQuot.inv: nonconstant gcd"
  else substitute

theorem invLimited_eq [ZPoly.CheckedIrreducible p] (a : PolyQuot p x) :
    invLimited a = inv a := by
  simp [invLimited, inv, EvalLimit.allow]

attribute [implemented_by invLimited] inv

instance [ZPoly.CheckedIrreducible p] : Inv (PolyQuot p x) := ⟨inv⟩

/-- Division in a checked irreducible presentation. -/
@[expose]
def div [ZPoly.CheckedIrreducible p] (a b : PolyQuot p x) : PolyQuot p x :=
  a * b⁻¹

instance [ZPoly.CheckedIrreducible p] : Div (PolyQuot p x) := ⟨div⟩

/-- Natural powers by repeated squaring using executable fixed-presentation
multiplication. -/
@[expose]
def natPow (a : PolyQuot p x) : Nat → PolyQuot p x
  | 0 => 1
  | n + 1 =>
      let q := natPow a ((n + 1) / 2)
      let q2 := q * q
      if (n + 1) % 2 = 0 then q2 else q2 * a
termination_by n => n
decreasing_by omega

/-- An estimate of the bit operations of the exponent halvings of a power `a ^ n`: `b² / 2`
for an exponent of `b` bits, as each halving copies the exponent. A huge exponent costs
this much before the first squaring, and heartbeats, which count allocations rather than
bignum work, barely see it. -/
def exponentBits (n : Nat) : Nat :=
  let b := Nat.log2 n + 1
  b * b / 2

/-- `natPow`, which returns a substitute without multiplying once the current thread's
`EvalLimit` declines a square or product of `productBits`: `0` for a zero base, as the
power is, and otherwise `substitute`, which is nonzero as a power of a nonzero element of a
field is. Compiled code runs it for `natPow`, so a limit polls at each halving of the
exponent, checking `exponentBits`, and checks the size of each squaring, the step at which
coordinates double. -/
@[expose]
def natPowLimited (a : PolyQuot p x) : Nat → PolyQuot p x
  | 0 => 1
  | n + 1 =>
      if EvalLimit.allow fun _ => exponentBits (n + 1) then
        let q := natPowLimited a ((n + 1) / 2)
        if EvalLimit.allow fun _ => productBits q q then
          let q2 := q * q
          if (n + 1) % 2 = 0 then q2
          else if EvalLimit.allow fun _ => productBits q2 a then q2 * a
          else if a.isZero then 0 else substitute
        else if a.isZero then 0 else substitute
      else if a.isZero then 0 else substitute
termination_by n => n
decreasing_by omega

theorem natPowLimited_eq (a : PolyQuot p x) (n : Nat) : natPowLimited a n = natPow a n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => rw [natPowLimited.eq_1, natPow.eq_1]
    | succ n =>
      rw [natPowLimited.eq_2, natPow.eq_2, ih _ (by omega)]
      simp [EvalLimit.allow]

attribute [implemented_by natPowLimited] natPow

instance : Pow (PolyQuot p x) Nat := ⟨natPow⟩

/-- Integer powers assembled from executable multiplication and inversion. -/
@[expose]
def intPow [ZPoly.CheckedIrreducible p]
    (a : PolyQuot p x) : Int → PolyQuot p x
  | .ofNat n => natPow a n
  | .negSucc n => (natPow a (n + 1))⁻¹

instance [ZPoly.CheckedIrreducible p] : Pow (PolyQuot p x) Int := ⟨intPow⟩

/-- Refine a fixed-field generator representative once and evaluate canonical
coordinates on its disc. The checked driver's `none` fallback retains the
original representative and therefore still returns a sound ball; the
companion proves that branch unreachable and proves the requested radius. -/
@[expose]
def approx (a : PolyQuot p x) (rep : RefinedIsolation p)
    (h : SimpleRoot.mk rep = x) (prec : Int) :
    RefinedIsolation p × DyadicComplexBall :=
  let target := prec + (approxGuardBits rep.1.square a.coeffs : Int)
  let threaded : {r' : RefinedIsolation p // SimpleRoot.mk r' = x} :=
    match rep.refineTo? target with
    | some r' => ⟨r'.1, r'.2.trans h⟩
    | none => ⟨rep, h⟩
  (threaded.1, evalRatBall a.coeffs threaded.1.1.square target)

/-- The representative returned by {name}`Hex.PolyQuot.approx` denotes the input root, so callers
can pass it directly to their next approximation request. -/
theorem approx_root (a : PolyQuot p x) (rep : RefinedIsolation p)
    (h : SimpleRoot.mk rep = x) (prec : Int) :
    SimpleRoot.mk (a.approx rep h prec).1 = x := by
  unfold approx
  dsimp only
  split
  · exact ‹{r' : RefinedIsolation p // SimpleRoot.mk r' = SimpleRoot.mk rep}›.2.trans h
  · exact h

/-! Compiled arithmetic regressions in `ℚ[X]/(X²-2)`. -/

private def sqrtTwoPoly : ZPoly := DensePoly.ofList [-2, 0, 1]

private def sqrtTwoSquare : DyadicSquare :=
  ⟨Dyadic.ofIntWithPrec 181 7, 0, 8⟩

private def sqrtTwoRep : RefinedIsolation sqrtTwoPoly :=
  ⟨⟨sqrtTwoSquare, .ofWitness (by decide)⟩, by decide⟩

private def sqrtTwoRoot : SimpleRoot sqrtTwoPoly :=
  SimpleRoot.mk sqrtTwoRep

example : LawfulBEq (PolyQuot sqrtTwoPoly sqrtTwoRoot) := inferInstance

#guard
    reduceCoeffs sqrtTwoPoly (DensePoly.ofList ([0, 0, 1] : List Rat)) =
      DensePoly.C 2

#guard
    let xPoly := DensePoly.ofList ([0, 1] : List Rat)
    reduceCoeffs sqrtTwoPoly (xPoly * xPoly) = DensePoly.C 2

#guard
    let xPoly := DensePoly.ofList ([0, 1] : List Rat)
    let x : PolyQuot sqrtTwoPoly sqrtTwoRoot := reduce sqrtTwoPoly sqrtTwoRoot xPoly
    let two : PolyQuot sqrtTwoPoly sqrtTwoRoot :=
      reduce sqrtTwoPoly sqrtTwoRoot (DensePoly.C 2)
    (x * x).coeffs = two.coeffs && x != 0 &&
      (x + x).coeffs = ((2 : Rat) • x).coeffs

-- Construct the checked instance through the executable decision so this
-- regression reaches the shipped inverse and division implementations without
-- adding anything to the trust surface.
#guard
    if hirred : ZPoly.isIrreducible sqrtTwoPoly = true then
      letI : ZPoly.CheckedIrreducible sqrtTwoPoly :=
        (.ofIsIrreducible hirred (by decide))
      let xPoly := DensePoly.ofList ([0, 1] : List Rat)
      let x : PolyQuot sqrtTwoPoly sqrtTwoRoot :=
        reduce sqrtTwoPoly sqrtTwoRoot xPoly
      x * x⁻¹ = 1 && x / x = 1 &&
        (0 : PolyQuot sqrtTwoPoly sqrtTwoRoot)⁻¹ = 0 &&
        x ^ (5 : Nat) = (4 : Rat) • x &&
        x ^ (6 : Nat) = (8 : Rat) • 1
    else
      false

#guard
    let xPoly := DensePoly.ofList ([0, 1] : List Rat)
    let x : PolyQuot sqrtTwoPoly sqrtTwoRoot := reduce sqrtTwoPoly sqrtTwoRoot xPoly
    let out := x.approx sqrtTwoRep rfl 64
    out.2.radius ≤ Dyadic.ofIntWithPrec 1 64

-- A genuinely inexact coordinate evaluation, threaded into a second request.
#guard
    let coeffs := DensePoly.ofList ([1 / 3, 2 / 5] : List Rat)
    let a : PolyQuot sqrtTwoPoly sqrtTwoRoot :=
      reduce sqrtTwoPoly sqrtTwoRoot coeffs
    let first := a.approx sqrtTwoRep rfl 32
    let second := a.approx first.1 (approx_root a sqrtTwoRep rfl 32) 64
    first.2.radius ≤ Dyadic.ofIntWithPrec 1 32 &&
      second.2.radius ≤ Dyadic.ofIntWithPrec 1 64

private def nonmonicQuadratic : ZPoly := DensePoly.ofList [-1, 0, 2]

#guard
    let xPoly := DensePoly.ofList ([0, 1] : List Rat)
    reduceCoeffs nonmonicQuadratic (xPoly * xPoly) = DensePoly.C (1 / 2)

#guard
    let xPoly := DensePoly.ofList ([0, 1] : List Rat)
    let r := DensePoly.xgcdLeftMonic xPoly (ZPoly.toRatPoly nonmonicQuadratic)
    let candidate :=
      reduceCoeffs nonmonicQuadratic
        (DensePoly.scale r.gcd.leadingCoeff⁻¹ r.left)
    let raw := DensePoly.xgcdLeft xPoly (ZPoly.toRatPoly nonmonicQuadratic)
    let rawCandidate :=
      reduceCoeffs nonmonicQuadratic
        (DensePoly.scale raw.gcd.leadingCoeff⁻¹ raw.left)
    candidate = rawCandidate &&
      candidate = DensePoly.ofList ([0, 2] : List Rat) &&
      reduceCoeffs nonmonicQuadratic (xPoly * candidate) = 1

end Hex.PolyQuot
