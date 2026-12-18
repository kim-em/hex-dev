/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexNumberField.Convert
public import HexResultant
public meta import HexNumberField.Convert
public meta import HexResultant
public import HexPolyZGcd.SquareFree
public meta import HexPolyZGcd.SquareFree

public section

/-!
Factorization-lazy arithmetic for algebraic roots.

Binary operations form their integer eliminants with bivariate resultants,
discard multiplicities by primitive square-free normalization, and select the
desired root using a certified operation ball at the eliminant's separation
depth. Direct atom certification avoids constructing unwanted conjugate roots;
complete global isolation remains the fallback. Negation reflects both the
polynomial and its root certificate directly.
-/
namespace Hex

namespace ZPoly

/-- Regard an integer polynomial in `y` as a polynomial in `y` whose
coefficients are constant polynomials in a second variable `t`. -/
@[expose]
def liftOuter (p : ZPoly) : DensePoly ZPoly :=
  DensePoly.ofCoeffs (p.toArray.map DensePoly.C)

/-- Coefficients of the outer lift are the corresponding constant
polynomials. -/
@[simp] theorem coeff_liftOuter (p : ZPoly) (n : Nat) :
    p.liftOuter.coeff n = DensePoly.C (p.coeff n) := by
  unfold liftOuter
  rw [DensePoly.coeff_ofCoeffs, Array.getD_eq_getD_getElem?,
    Array.getElem?_map]
  by_cases hn : n < p.size
  · have hnArray : n < p.toArray.size := by simpa using hn
    rw [Array.getElem?_eq_getElem hnArray]
    simp only [Option.map_some, Option.getD_some]
    congr 1
    rw [Array.getElem_eq_getD (Zero.zero : Int), DensePoly.toArray_getD]
  · have hnArray : p.toArray.size ≤ n := by simpa using Nat.le_of_not_gt hn
    rw [Array.getElem?_eq_none hnArray]
    simp only [Option.map_none, Option.getD_none]
    have hpcoeff : p.coeff n = 0 :=
      DensePoly.coeff_eq_zero_of_size_le p (Nat.le_of_not_gt hn)
    rw [hpcoeff]
    rfl

/-- The eliminant whose roots are pairwise sums of roots of `p` and `q`. -/
@[expose]
def addEliminant (p q : ZPoly) : ZPoly :=
  let y : DensePoly ZPoly := DensePoly.monomial 1 1
  let t : DensePoly ZPoly := DensePoly.C ZPoly.X
  DensePoly.resultant p.liftOuter (DensePoly.compose q.liftOuter (t - y))

/-- The polynomial `y^degree(q) q(t/y)`, viewed as a polynomial in `y`
with coefficients in `Int[t]`. -/
@[expose]
def mulSubstitute (q : ZPoly) : DensePoly ZPoly :=
  let n := q.natDegree
  DensePoly.ofCoeffs <| ((List.range (n + 1)).map fun j =>
    DensePoly.monomial (n - j) (q.coeff (n - j))).toArray

/-- The eliminant whose roots are pairwise products of roots of `p` and `q`. -/
@[expose]
def mulEliminant (p q : ZPoly) : ZPoly :=
  DensePoly.resultant p.liftOuter q.mulSubstitute

/-- `addEliminant`, running `tick` through the Brown run, coefficient products and coefficient
divisions of `DensePoly.resultantM`. -/
@[expose]
def addEliminantM {m : Type → Type} [Monad m] (tick : m Unit) (p q : ZPoly) : m ZPoly :=
  let y : DensePoly ZPoly := DensePoly.monomial 1 1
  let t : DensePoly ZPoly := DensePoly.C ZPoly.X
  DensePoly.resultantM tick p.liftOuter (DensePoly.compose q.liftOuter (t - y))

theorem addEliminantM_id (p q : ZPoly) :
    Id.run (addEliminantM (pure ()) p q) = addEliminant p q := by
  simp only [addEliminantM, addEliminant, DensePoly.resultantM_id]

/-- `mulEliminant`, running `tick` as `addEliminantM` does. -/
@[expose]
def mulEliminantM {m : Type → Type} [Monad m] (tick : m Unit) (p q : ZPoly) : m ZPoly :=
  DensePoly.resultantM tick p.liftOuter q.mulSubstitute

theorem mulEliminantM_id (p q : ZPoly) :
    Id.run (mulEliminantM (pure ()) p q) = mulEliminant p q := by
  simp only [mulEliminantM, mulEliminant, DensePoly.resultantM_id]

/-- Remove the largest power of `X` dividing an integer polynomial. -/
@[expose]
def removeX (p : ZPoly) : ZPoly :=
  DensePoly.ofCoeffs (p.toArray.reverse.popWhile (· == 0)).reverse

/-- Reverse coefficients, automatically trimming the degree drop caused by
an original zero constant coefficient. -/
@[expose]
def reciprocal (p : ZPoly) : ZPoly :=
  DensePoly.ofCoeffs p.toArray.reverse

/-- Negating roots preserves primitive normalization. -/
theorem negRoots_primitive (p : ZPoly) (h : Primitive p) :
    Primitive (negRoots p) := by
  rw [negRoots_eq_reflect h]
  exact primitive_normalizePrimitiveSign (primitive_dilate_neg_one h)

/-- Negating roots preserves positive leading normalization. -/
theorem negRoots_lc_pos (p : ZPoly) (hprim : Primitive p)
    (h : 0 < p.leadingCoeff) :
    0 < (negRoots p).leadingCoeff := by
  rw [negRoots_eq_reflect hprim]
  apply leadingCoeff_normalizePrimitiveSign_pos_of_ne_zero
  apply dilate_neg_one_ne_zero
  intro hp
  rw [hp] at h
  simp at h

/-- Negating roots preserves positive degree. -/
theorem negRoots_degree_pos (p : ZPoly) (hprim : Primitive p)
    (h : 0 < p.natDegree) :
    0 < (negRoots p).natDegree := by
  unfold Hex.DensePoly.natDegree
  rw [negRoots_eq_reflect hprim, degree?_normalizePrimitiveSign,
    degree?_dilate_neg_one]
  exact h

/-- Negating roots preserves squarefreeness. -/
theorem negRoots_simple (p : ZPoly) (hprim : Primitive p)
    (h : HasOnlySimpleRoots p) :
    HasOnlySimpleRoots (negRoots p) := by
  rw [negRoots_eq_reflect hprim]
  exact ZPoly.squareFreeRat_normalizePrimitiveSign _
    (ZPoly.squareFreeRat_dilate_neg_one p h)

/-- The Mahler precision is invariant under reflection and unit
normalization. -/
theorem mahlerPrec_negRoots (p : ZPoly) (h : Primitive p) :
    mahlerPrec (negRoots p) = mahlerPrec p := by
  unfold mahlerPrec
  unfold Hex.DensePoly.natDegree
  rw [negRoots_eq_reflect h, degree?_normalizePrimitiveSign,
    degree?_dilate_neg_one, coeffAbsMax_normalizePrimitiveSign,
    coeffAbsMax_dilate_neg_one]

end ZPoly

namespace DyadicComplexBall

/-- Reflection of a complex ball. -/
@[expose]
def neg (b : DyadicComplexBall) : DyadicComplexBall :=
  ⟨-b.re, -b.im, b.radius⟩

/-- Minkowski difference of complex balls. -/
@[expose]
def sub (a b : DyadicComplexBall) : DyadicComplexBall :=
  a.add b.neg

/-- Checked reciprocal enclosure. The centre reciprocal is rounded downward
coordinatewise; three ulps cover both coordinate errors and the downward
rounding of the radial distortion bound. -/
@[expose]
def inv? (b : DyadicComplexBall) (prec : Int) : Option DyadicComplexBall :=
  let c : GaussDyadic := (b.re, b.im)
  let lower := GaussDyadic.lo c
  if b.radius < lower then
    let norm := GaussDyadic.normSq c
    let denom := (lower - b.radius) * lower
    let ulp := Dyadic.ofIntWithPrec 1 prec
    let re := (b.re.toRat / norm.toRat).toDyadic prec
    let im := ((-b.im.toRat) / norm.toRat).toDyadic prec
    let distortion := (b.radius.toRat / denom.toRat).toDyadic prec
    some ⟨re, im, distortion + ulp + ulp + ulp⟩
  else
    none

end DyadicComplexBall

/-- Reflect a refined isolation while preserving its root certificate and
separation precision. -/
@[expose]
def RefinedIsolation.neg {p : ZPoly} (r : RefinedIsolation p)
    (hprim : ZPoly.Primitive p) : RefinedIsolation p.negRoots :=
  ⟨⟨r.1.square.neg, .neg hprim r.1.witness⟩, by
    rw [ZPoly.mahlerPrec_negRoots p hprim]
    exact r.2⟩

namespace AlgebraicRoot

/-- Certify the enclosed root using a rounded centre and checked containment.
Linear polynomials retain global isolation and canonical parent reuse.
Failure leaves the global isolation route available. -/
@[expose]
def isolateAt? (p : ZPoly) (ball : DyadicComplexBall) (prec : Int) :
    Option (RefinedIsolation p) :=
  if p.natDegree = 1 then none else do
    let re := ball.re.roundDown (prec + 2)
    let im := ball.im.roundDown (prec + 2)
    let s : DyadicSquare := ⟨re, im, prec⟩
    let error := GaussDyadic.hi (ball.re - re, ball.im - im)
    if ball.radius + error ≤ s.halfWidth then do
      let iso ← certifyAtom? p s
      iso.toRefined?
    else none

/-- A square-free core of positive degree has only simple roots: the decomposition's
square-free part is square-free over `Rat[x]`. -/
theorem _root_.Hex.ZPoly.squareFreeCore_simple (raw : ZPoly)
    (h : 0 < (ZPoly.squareFreeCore raw).natDegree) :
    HasOnlySimpleRoots (ZPoly.squareFreeCore raw) :=
  ZPoly.primitiveSquareFreeDecomposition_squareFreeCore raw fun h0 => by
    simp [ZPoly.squareFreeCore, h0] at h

/-- Select the enclosed root directly when possible. Otherwise run the
consumer while the global producer's certified isolations are available.
Callers prove the consumers agree using `withEliminant?_eq`. -/
@[expose]
def withEliminant? {α : Type} (raw : ZPoly)
    (ballAt : Int → Option DyadicComplexBall)
    (finish : (a : AlgebraicRoot) →
      (isolations : Array (DyadicRootIsolation a.p)) →
      (refined : Array (RefinedIsolation a.p)) →
      ZPoly.isolateComplexRoots? a.p a.squarefree (separationDepth a.p : Int) =
        some isolations →
      isolations.mapM DyadicRootIsolation.toRefined? = some refined → Option α)
    (localFinish : AlgebraicRoot → Option α) :
    Option α := do
  let p := ZPoly.squareFreeCore raw
  if hprim : ZPoly.content p = 1 then
    if hpos : 0 < p.leadingCoeff then
      if hdegree : 0 < p.natDegree then
        have hsimple : HasOnlySimpleRoots p := ZPoly.squareFreeCore_simple raw hdegree
        do
          let ball ← ballAt (separationDepth p : Int)
          match isolateAt? p ball (separationDepth p : Int) with
          | some matching =>
              localFinish
                { p, prim := hprim, pos_lc := hpos, pos_degree := hdegree,
                  squarefree := hsimple, x := SimpleRoot.mk matching,
                  rep := matching, rep_mk := rfl }
          | none =>
              match hisolate : ZPoly.isolateComplexRoots? p hsimple (separationDepth p : Int) with
              | none => none
              | some isolations =>
                match hrefine : isolations.mapM DyadicRootIsolation.toRefined? with
                | none => none
                | some refined =>
                  match refined.toList.filter fun r => r.1.square.meetsBall ball with
                  | [matching] =>
                      let a : AlgebraicRoot :=
                        { p, prim := hprim, pos_lc := hpos, pos_degree := hdegree,
                          squarefree := hsimple, x := SimpleRoot.mk matching,
                          rep := matching, rep_mk := rfl }
                      finish a isolations refined hisolate hrefine
                  | _ => none
      else none
    else none
  else none

/-- Normalize an eliminant and certify the root enclosed by the supplied
operation ball. If direct certification fails, isolate all distinct roots
and retain the unique root meeting that ball. -/
@[expose]
def ofEliminant? (raw : ZPoly)
    (ballAt : Int → Option DyadicComplexBall) : Option AlgebraicRoot :=
  withEliminant? raw ballAt (fun a _ _ _ _ => some a) some

-- The equality exposes the shared producer contract to companions.
set_option backward.isDefEq.respectTransparency false in
/-- Expose direct selection and its global fallback without consumer callbacks. -/
theorem ofEliminant?_eq (raw : ZPoly)
    (ballAt : Int → Option DyadicComplexBall) :
    ofEliminant? raw ballAt = (do
  let p := ZPoly.squareFreeCore raw
  if hprim : ZPoly.content p = 1 then
    if hpos : 0 < p.leadingCoeff then
      if hdegree : 0 < p.natDegree then
        if hsimple : HasOnlySimpleRoots p then do
          let prec : Int := separationDepth p
          let ball ← ballAt prec
          match isolateAt? p ball prec with
          | some matching =>
              some
                { p
                  prim := hprim
                  pos_lc := hpos
                  pos_degree := hdegree
                  squarefree := hsimple
                  x := SimpleRoot.mk matching
                  rep := matching
                  rep_mk := rfl }
          | none => do
              let isolations ← ZPoly.isolateComplexRoots? p hsimple prec
              let refined ← isolations.mapM DyadicRootIsolation.toRefined?
              match refined.toList.filter fun r => r.1.square.meetsBall ball with
              | [matching] =>
                  some
                    { p
                      prim := hprim
                      pos_lc := hpos
                      pos_degree := hdegree
                      squarefree := hsimple
                      x := SimpleRoot.mk matching
                      rep := matching
                      rep_mk := rfl }
              | _ => none
        else
          none
      else
        none
    else
      none
  else
    none
    ) := by
  unfold ofEliminant? withEliminant?
  simp only [Option.bind_eq_bind]
  cases hball : ballAt (separationDepth (ZPoly.squareFreeCore raw) : Int)
    <;> simp only [Option.bind_none, Option.bind_some]
  repeat' first | split | rfl
  all_goals simp_all only [Option.bind_none, Option.bind_some, ZPoly.squareFreeCore_simple,
    not_true_eq_false]

-- Reducing the checked bind exposes the RefinedIsolation subtype projections.
set_option backward.isDefEq.respectTransparency false in
/-- A consumer using the certified producer run returns exactly the result of
selecting the lazy root first and then applying its ordinary consumer. -/
theorem withEliminant?_eq {α : Type} (raw : ZPoly)
    (ballAt : Int → Option DyadicComplexBall)
    (finish : (a : AlgebraicRoot) →
      (isolations : Array (DyadicRootIsolation a.p)) →
      (refined : Array (RefinedIsolation a.p)) →
      ZPoly.isolateComplexRoots? a.p a.squarefree (separationDepth a.p : Int) =
        some isolations →
      isolations.mapM DyadicRootIsolation.toRefined? = some refined → Option α)
    (f : AlgebraicRoot → Option α)
    (hfinish : ∀ a isolations refined hisolate hrefine,
      finish a isolations refined hisolate hrefine = f a) :
    withEliminant? raw ballAt finish f = (ofEliminant? raw ballAt).bind f := by
  rw [ofEliminant?_eq]
  unfold withEliminant?
  simp only [hfinish, Option.bind_eq_bind]
  cases hball : ballAt (separationDepth (ZPoly.squareFreeCore raw) : Int)
    <;> simp only [Option.bind_none, Option.bind_some]
  repeat' first | split | rfl
  all_goals simp_all only [Option.bind_none, Option.bind_some, ZPoly.squareFreeCore_simple,
    not_true_eq_false]

/-- Canonicalize a selected eliminant root, reusing its producer run for a
factor equal to the whole enclosing polynomial. -/
@[expose]
def exactEliminant? (raw : ZPoly)
    (ballAt : Int → Option DyadicComplexBall) : Option AlgebraicNumber :=
  withEliminant? raw ballAt (fun a isolations refined hisolate hrefine =>
    a.exactIn? isolations refined hisolate hrefine) AlgebraicRoot.exact?

/-- Fusing selection and exactification preserves the complete checked result. -/
theorem exactEliminant?_eq (raw : ZPoly)
    (ballAt : Int → Option DyadicComplexBall) :
    exactEliminant? raw ballAt = (ofEliminant? raw ballAt).bind AlgebraicRoot.exact? := by
  apply withEliminant?_eq
  intro a isolations refined hisolate hrefine
  exact exactIn?_eq a isolations refined hisolate hrefine

/-- Total canonical consumption of an eliminant, retaining the original
lazy-operation fallback and exactification fallback separately. The producer
fallback is thunked so successful selection never evaluates its panic branch. -/
@[expose]
def exactEliminant (raw : ZPoly) (ballAt : Int → Option DyadicComplexBall)
    (fallback : Unit → AlgebraicRoot) : AlgebraicNumber :=
  match withEliminant? raw ballAt (fun a isolations refined hisolate hrefine =>
    some ((a.exactIn? isolations refined hisolate hrefine).getD
      (Hex.panicWith 0 "AlgebraicRoot.exact: certification failed")))
      (fun a => some a.exact) with
  | some result => result
  | none => (fallback ()).exact

/-- Reuse preserves the total pipeline and both original fallback branches. -/
theorem exactEliminant_eq (raw : ZPoly) (ballAt : Int → Option DyadicComplexBall)
    (fallback : Unit → AlgebraicRoot) :
    exactEliminant raw ballAt fallback =
      ((ofEliminant? raw ballAt).getD (fallback ())).exact := by
  unfold exactEliminant
  have h := withEliminant?_eq raw ballAt
    (fun a isolations refined hisolate hrefine =>
      some ((a.exactIn? isolations refined hisolate hrefine).getD
        (Hex.panicWith 0 "AlgebraicRoot.exact: certification failed")))
    (fun a => some a.exact)
    (by
      intro a isolations refined hisolate hrefine
      rw [exactIn?_eq]
      rfl)
  rw [h]
  generalize ofEliminant? raw ballAt = selected
  cases selected <;> simp only [Option.bind_none, Option.bind_some,
    Option.getD_none, Option.getD_some]

/-- Certified operation ball shared by lazy and canonical addition. -/
@[expose]
def addBall? (a b : AlgebraicRoot) (prec : Int) : Option DyadicComplexBall := do
  let target := prec + 4
  let ar ← a.rep.refineTo? target
  let br ← b.rep.refineTo? target
  some (ar.1.1.square.toBall.add br.1.1.square.toBall)

/-- Checked canonical sum, consuming the producer's isolation before its
transient certificates go out of scope. -/
@[expose]
def exactAdd? (a b : AlgebraicRoot) : Option AlgebraicNumber :=
  exactEliminant? (ZPoly.addEliminant a.p b.p) (addBall? a b)

/-- Certificate-free negation by reflection. -/
@[expose]
def neg (a : AlgebraicRoot) : AlgebraicRoot :=
  let rep := a.rep.neg a.prim
  { p := a.p.negRoots
    prim := ZPoly.negRoots_primitive a.p a.prim
    pos_lc := ZPoly.negRoots_lc_pos a.p a.prim a.pos_lc
    pos_degree := ZPoly.negRoots_degree_pos a.p a.prim a.pos_degree
    squarefree := ZPoly.negRoots_simple a.p a.prim a.squarefree
    x := SimpleRoot.mk rep
    rep
    rep_mk := rfl }

/-- Checked lazy sum through the addition eliminant. -/
@[expose]
def add? (a b : AlgebraicRoot) : Option AlgebraicRoot :=
  ofEliminant? (ZPoly.addEliminant a.p b.p) (addBall? a b)

/-- Fused canonical addition preserves the original lazy-then-exact pipeline. -/
theorem exactAdd?_eq (a b : AlgebraicRoot) :
    exactAdd? a b = (a.add? b).bind AlgebraicRoot.exact? :=
  exactEliminant?_eq _ _

/-- Total lazy sum. -/
@[expose]
def add (a b : AlgebraicRoot) : AlgebraicRoot :=
  (a.add? b).getD
    (Hex.panicWith AlgebraicNumber.zero.toRoot
      "AlgebraicRoot.add: certification failed")

/-- Checked lazy difference. -/
@[expose]
def sub? (a b : AlgebraicRoot) : Option AlgebraicRoot :=
  a.add? b.neg

/-- Total lazy difference. -/
@[expose]
def sub (a b : AlgebraicRoot) : AlgebraicRoot :=
  (a.sub? b).getD
    (Hex.panicWith AlgebraicNumber.zero.toRoot
      "AlgebraicRoot.sub: certification failed")

/-- Guard bits for multiplication-ball amplification. -/
@[expose]
def mulGuardBits (a b : AlgebraicRoot) : Nat :=
  8 + PolyQuot.rootBits a.rep.1.square + PolyQuot.rootBits b.rep.1.square

/-- Guard bits for reciprocal-ball amplification. For a nonzero root of the
primitive integer polynomial `p`, reciprocal Cauchy gives
`|a| ≥ 1 / (1 + coeffAbsMax p)`. Doubling the bit bound pays for the
`|a|⁻²` distortion in inversion; sixteen further bits cover the strict
nonzero guard and dyadic rounding. -/
@[expose]
def invGuardBits (a : AlgebraicRoot) : Nat :=
  2 * Hex.ceilLog2 (ZPoly.coeffAbsMax a.p + 1) + 16

/-- Certified operation ball shared by lazy and canonical multiplication. -/
@[expose]
def mulBall? (a b : AlgebraicRoot) (prec : Int) : Option DyadicComplexBall := do
  let target := prec + (mulGuardBits a b : Int)
  let ar ← a.rep.refineTo? target
  let br ← b.rep.refineTo? target
  some (ar.1.1.square.toBall.mul br.1.1.square.toBall)

/-- Checked lazy product through the product eliminant. -/
@[expose]
def mul? (a b : AlgebraicRoot) : Option AlgebraicRoot :=
  if a.isZero || b.isZero then
    some AlgebraicNumber.zero.toRoot
  else
    let raw := (ZPoly.mulEliminant a.p b.p).removeX
    ofEliminant? raw (mulBall? a b)

/-- Checked canonical product reusing its eliminant producer's isolation. -/
@[expose]
def exactMul? (a b : AlgebraicRoot) : Option AlgebraicNumber :=
  if a.isZero || b.isZero then
    AlgebraicNumber.zero.toRoot.exact?
  else
    let raw := (ZPoly.mulEliminant a.p b.p).removeX
    exactEliminant? raw (mulBall? a b)

/-- Fused canonical multiplication preserves zeros, representatives and failures. -/
theorem exactMul?_eq (a b : AlgebraicRoot) :
    exactMul? a b = (a.mul? b).bind AlgebraicRoot.exact? := by
  unfold exactMul? mul?
  split
  · rfl
  · exact exactEliminant?_eq _ _

/-- Total lazy product. -/
@[expose]
def mul (a b : AlgebraicRoot) : AlgebraicRoot :=
  (a.mul? b).getD
    (Hex.panicWith AlgebraicNumber.zero.toRoot
      "AlgebraicRoot.mul: certification failed")

/-- Checked lazy inverse through coefficient reversal. -/
@[expose]
def inv? (a : AlgebraicRoot) : Option AlgebraicRoot :=
  if a.isZero then
    some AlgebraicNumber.zero.toRoot
  else
    ofEliminant? a.p.reciprocal fun prec => do
      let target := prec + (invGuardBits a : Int)
      let ar ← a.rep.refineTo? target
      ar.1.1.square.toBall.inv? target

/-- Total lazy inverse, with `inv 0 = 0`. -/
@[expose]
def inv (a : AlgebraicRoot) : AlgebraicRoot :=
  a.inv?.getD
    (Hex.panicWith AlgebraicNumber.zero.toRoot
      "AlgebraicRoot.inv: certification failed")

/-- Checked lazy quotient. -/
@[expose]
def div? (a b : AlgebraicRoot) : Option AlgebraicRoot := do
  let bInv ← b.inv?
  a.mul? bInv

/-- Total lazy quotient. -/
@[expose]
def div (a b : AlgebraicRoot) : AlgebraicRoot :=
  (a.div? b).getD
    (Hex.panicWith AlgebraicNumber.zero.toRoot
      "AlgebraicRoot.div: certification failed")

end AlgebraicRoot

namespace AlgebraicNumber

/-- Canonical sum, reusing the producer's isolation when the chosen factor
is the whole eliminant. -/
@[expose] def add (a b : AlgebraicNumber) : AlgebraicNumber :=
  AlgebraicRoot.exactEliminant (ZPoly.addEliminant a.p b.p)
    (AlgebraicRoot.addBall? a.toRoot b.toRoot)
    (fun _ => Hex.panicWith AlgebraicNumber.zero.toRoot "AlgebraicRoot.add: certification failed")

/-- Canonical addition keeps the exact result of lazy addition followed by exactification. -/
theorem add_eq (a b : AlgebraicNumber) :
    add a b = (a.toRoot.add b.toRoot).exact := by
  unfold add AlgebraicRoot.add AlgebraicRoot.add?
  rw [AlgebraicRoot.exactEliminant_eq]
  rfl

/-- Canonical difference: perform the lazy operation, then exactify. -/
@[expose] def sub (a b : AlgebraicNumber) : AlgebraicNumber :=
  (a.toRoot.sub b.toRoot).exact

/-- Canonical product, reusing the producer's isolation when the chosen factor
is the whole eliminant. -/
@[expose] def mul (a b : AlgebraicNumber) : AlgebraicNumber :=
  if a.toRoot.isZero || b.toRoot.isZero then
    AlgebraicNumber.zero.toRoot.exact
  else
    AlgebraicRoot.exactEliminant ((ZPoly.mulEliminant a.p b.p).removeX)
      (AlgebraicRoot.mulBall? a.toRoot b.toRoot)
      (fun _ => Hex.panicWith AlgebraicNumber.zero.toRoot "AlgebraicRoot.mul: certification failed")

/-- Canonical multiplication keeps the exact old result, including its zero case. -/
theorem mul_eq (a b : AlgebraicNumber) :
    mul a b = (a.toRoot.mul b.toRoot).exact := by
  unfold mul AlgebraicRoot.mul AlgebraicRoot.mul?
  split
  · rfl
  · rw [AlgebraicRoot.exactEliminant_eq]
    rfl

/-- Canonical negation: reflect the lazy root, then exactify. -/
@[expose] def neg (a : AlgebraicNumber) : AlgebraicNumber :=
  a.toRoot.neg.exact

/-- Canonical inverse, with `inv 0 = 0`: perform the lazy operation, then
exactify. -/
@[expose] def inv (a : AlgebraicNumber) : AlgebraicNumber :=
  a.toRoot.inv.exact

/-- Canonical quotient: perform the lazy operation, then exactify. -/
@[expose] def div (a b : AlgebraicNumber) : AlgebraicNumber :=
  (a.toRoot.div b.toRoot).exact

instance : Add AlgebraicNumber := ⟨add⟩
instance : Sub AlgebraicNumber := ⟨sub⟩
instance : Mul AlgebraicNumber := ⟨mul⟩
instance : Neg AlgebraicNumber := ⟨neg⟩
instance : Inv AlgebraicNumber := ⟨inv⟩
instance : Div AlgebraicNumber := ⟨div⟩

end AlgebraicNumber

/-! Compiled eliminant-shape checks. -/

#guard
    let p : ZPoly := DensePoly.ofList [-2, 0, 1]
    ZPoly.addEliminant p p = DensePoly.ofList [0, 0, -8, 0, 1] &&
      ZPoly.mulEliminant p p = DensePoly.ofList [16, 0, -8, 0, 1] &&
      ZPoly.reciprocal p = DensePoly.ofList [1, 0, -2]

private def sqrtTwoPoly : ZPoly := DensePoly.ofList [-2, 0, 1]

private def sqrtTwoSquare : DyadicSquare :=
  ⟨Dyadic.ofIntWithPrec 181 7, 0, 8⟩

private def sqrtTwoRep : RefinedIsolation sqrtTwoPoly :=
  ⟨⟨sqrtTwoSquare, .ofWitness (by decide)⟩, by decide⟩

private def sqrtTwoRoot (hsimple : HasOnlySimpleRoots sqrtTwoPoly) :
    AlgebraicRoot where
  p := sqrtTwoPoly
  prim := by rfl
  pos_lc := by decide
  pos_degree := by decide
  squarefree := hsimple
  x := SimpleRoot.mk sqrtTwoRep
  rep := sqrtTwoRep
  rep_mk := rfl

-- Cover parent reuse, proper-factor exactification, cancellation, zero product,
-- and both producer rejection paths without changing the stored representation.
#guard
    if hsimple : HasOnlySimpleRoots sqrtTwoPoly then
      let a := sqrtTwoRoot hsimple
      match AlgebraicRoot.exactEliminant? sqrtTwoPoly
          (fun _ => some sqrtTwoSquare.toBall),
          a.exactAdd? a.neg, a.exactMul? a,
          a.exactMul? AlgebraicNumber.zero.toRoot with
      | some parent, some cancellation, some product, some zeroProduct =>
          parent.p = sqrtTwoPoly && decide (0 < parent.rep.1.square.re) &&
            cancellation.isZero && product.p = DensePoly.ofList [-2, 1] &&
            zeroProduct.isZero &&
            (AlgebraicRoot.exactEliminant? sqrtTwoPoly (fun _ => none)).isNone &&
            (AlgebraicRoot.exactEliminant? 0 (fun _ => some sqrtTwoSquare.toBall)).isNone
      | _, _, _, _ => false
    else false

#guard
    if hsimple : HasOnlySimpleRoots sqrtTwoPoly then
      let a := sqrtTwoRoot hsimple
      match a.add? a, a.sub? a, a.mul? a, a.inv?, a.div? a with
      | some sum, some difference, some product, some inverse, some quotient =>
          sum.p = DensePoly.ofList [0, -8, 0, 1] && !sum.isZero &&
            difference.p = DensePoly.ofList [0, -8, 0, 1] && difference.isZero &&
            product.p = DensePoly.ofList [-4, 0, 1] &&
              decide (0 < product.rep.1.square.re) &&
            inverse.p = DensePoly.ofList [-1, 0, 2] &&
              decide (0 < inverse.rep.1.square.re) &&
            quotient.p = DensePoly.ofList [-1, 0, 1] &&
              decide (0 < quotient.rep.1.square.re)
      | _, _, _, _, _ => false
    else
      false

private def tinyRootDen : Int := (2 : Int) ^ 60

private def tinyRootPoly : ZPoly := DensePoly.ofList [-1, tinyRootDen]

private def tinyRootSquare : DyadicSquare :=
  ⟨Dyadic.ofIntWithPrec 1 60, 0, 70⟩

private def tinyRootRep : RefinedIsolation tinyRootPoly :=
  ⟨⟨tinyRootSquare, .ofWitness (by decide)⟩, by decide⟩

private def tinyRoot (hsimple : HasOnlySimpleRoots tinyRootPoly) :
    AlgebraicRoot where
  p := tinyRootPoly
  prim := by rfl
  pos_lc := by decide
  pos_degree := by decide
  squarefree := hsimple
  x := SimpleRoot.mk tinyRootRep
  rep := tinyRootRep
  rep_mk := rfl

-- Regression for reciprocal precision depending on root magnitude rather than
-- only degree: the old fixed degree-one budget returned `none` here.
#guard
    if hsimple : HasOnlySimpleRoots tinyRootPoly then
      match (tinyRoot hsimple).inv? with
      | some inverse =>
          inverse.p = DensePoly.ofList [-tinyRootDen, 1] &&
            decide (0 < inverse.rep.1.square.re)
      | none => false
    else
      false

end Hex

/--
info: 'Hex.AlgebraicRoot.withEliminant?_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hex.AlgebraicRoot.withEliminant?_eq
/--
info: 'Hex.AlgebraicRoot.exactEliminant?_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hex.AlgebraicRoot.exactEliminant?_eq
/--
info: 'Hex.AlgebraicRoot.exactEliminant_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hex.AlgebraicRoot.exactEliminant_eq
/--
info: 'Hex.AlgebraicNumber.add_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hex.AlgebraicNumber.add_eq
/--
info: 'Hex.AlgebraicNumber.mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hex.AlgebraicNumber.mul_eq
