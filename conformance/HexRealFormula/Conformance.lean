/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealFormula
public meta import HexMvPoly.Basic
public meta import HexMvPoly.Ring
public meta import HexRealFormula.Kernel
public meta import HexRealFormula.Prenex
public meta import HexRealFormula.Syntax

public section

/-!
**Oracle:** none for core. For the emitted CI fixtures, an independent Python
oracle normalizes terms, evaluates with `Fraction`, decodes DAGs, and checks
prenex decoding and adjacent swaps.

**Mode:** core and the emitted oracle are always enabled (`always`).

**Covered operations:**
- structural equality, node counts and term counts;
- polynomial map and collection, support, degree and absence;
- `rename`, `lift`, `drop` and `drop?`;
- selected-coordinate permutation (`moveLast`, `moveLast?`);
- comparison evaluation and complement, NNF, implication/biconditional
  expansion, and exact rational evaluation;
- kernel encoding, list-form validation, validated equality and evaluation,
  kernel-form decidable equality, and checked kernel and DAG decoding;
- prenex views, encoding, decoding and adjacent quantifier swaps.

**Covered properties:**
- canonical polynomial normalization;
- the wire record's strictly descending exponent lists;
- preservation under renaming and NNF;
- complement as negation at every sign;
- the written-out results of `rename`, `moveLast` and single adjacent swaps;
- implication and biconditional truth tables;
- evaluation under the exchanged valuation for `moveLast`;
- absence iff zero degree;
- validated evaluation agreeing with decoded evaluation;
- serialization round trips;
- safe unused-coordinate removal;
- restriction of prefix swaps to adjacent equal quantifiers.

**Covered edge cases:**
- zero arity and zero polynomials, negated Boolean constants;
- unused variables, colliding coordinates, cancellation, nonadjacent renaming;
- negative denominators, strict/non-strict boundaries;
- malformed zero terms and unused branches;
- DAG leaves written inline, self-referencing DAGs, invalid input identifiers;
- alternating prefixes;
- raw lists with unsorted, duplicate and zero terms;
- kernel records differing only in arity or version;
- a coordinate already last, and an eight-coordinate degree-ten formula.
-/

namespace Hex.RealFormula.Conformance

private def x : Poly 3 := MvPoly.X 0
private def y : Poly 3 := MvPoly.X 1
private def z : Poly 3 := MvPoly.X 2
private def a : QF 3 := .atom ⟨x * x + y - MvPoly.C 2, .le⟩
private def b : QF 3 := .atom ⟨z - x, .gt⟩
private def f : QF 3 := .and a (.not b)
private def zero : QF 0 := .atom ⟨0, .eq⟩
private def cancel : QF 3 := .atom ⟨x - y, .eq⟩
private def sample (i : Fin 3) : Rat := (#[1 / 2, 1, -1] : Array Rat)[i.val]!

#guard a.evalRat sample
#guard f.evalRat sample
#guard zero.evalRat Fin.elim0
#guard !(QF.atom ⟨MvPoly.C (-1), .ge⟩ : QF 0).evalRat Fin.elim0
#guard (QF.atom ⟨x, .lt⟩).evalRat (fun _ => 1 / (-2))
#guard !a.evalRat (fun _ => 2)
#guard ([Cmp.eq, .ne, .lt, .le, .gt, .ge].map (·.evalRat 0)) ==
  [true, false, false, true, false, true]

/-- info: 1 -/
#guard_msgs in #eval a.nodeCount
/-- info: 4 -/
#guard_msgs in #eval f.nodeCount
/-- info: 7 -/
#guard_msgs in #eval (QF.not (.not (.not f))).nodeCount
/-- info: 1 -/
#guard_msgs in #eval zero.polys.length
#guard f.polys == [x * x + y - MvPoly.C 2, z - x]
/-- info: 4 -/
#guard_msgs in #eval (QF.or f f).polys.length
/-- info: ([], [0, 1], [0, 1, 2]) -/
#guard_msgs in #eval (zero.support, a.support, f.support)
/-- info: 2 -/
#guard_msgs in #eval a.degree 0
/-- info: 0 -/
#guard_msgs in #eval a.degree 2
/-- info: 0 -/
#guard_msgs in #eval (QF.atom ⟨x^12 - x^12 + z^9, .ne⟩).degree 0
/-- info: 9 -/
#guard_msgs in #eval (QF.atom ⟨x^12 - x^12 + z^9, .ne⟩).degree 2

#guard f.nnf.evalRat sample == f.evalRat sample
#guard (QF.not zero).nnf == .atom ⟨0, .ne⟩
#guard (QF.not .tt : QF 3).nnf == .ff && (QF.not .ff : QF 3).nnf == .tt
#guard (QF.not (.and .tt (.not .ff)) : QF 3).nnf == .or .ff .ff
#guard (QF.not (.and a (.not b))).nnf == .or (.atom ⟨x*x+y-MvPoly.C 2, .gt⟩) b
/-- info: false -/
#guard_msgs in #eval (a.imp b).evalRat sample
#guard (a.iff a).evalRat sample
#guard (a.iff b).evalRat sample == ((a.imp b).evalRat sample && (b.imp a).evalRat sample)
#guard (a.iff b).nodeCount == 3
-- A negated biconditional complements only its right operand.
#guard (QF.not (a.iff b)).nnf == .iff a (.atom ⟨z - x, .le⟩)
#guard (QF.not (a.iff b)).nnf.evalRat sample == !(a.iff b).evalRat sample
#guard QF.ofKernel? (QF.iff f a).toKernel == some (.iff f a)
#guard (Kernel.Dag.decode ⟨1, 0, #[.input 0, .not 0, .iff 0 1], 2⟩ #[zero]) ==
  some (.iff zero (.not zero))

#guard (f.rename id) == f
#guard (f.rename (fun i => (#[2, 0, 1] : Array (Fin 3))[i.val]!)).evalRat
  (fun i => (#[1, -1, 1/2] : Array Rat)[i.val]!) == f.evalRat sample
-- The written-out renaming under `0 ↦ 2, 1 ↦ 0, 2 ↦ 1`.
#guard (f.rename (fun i => (#[2, 0, 1] : Array (Fin 3))[i.val]!)) ==
  .and (.atom ⟨z * z + x - MvPoly.C 2, .le⟩) (.not (.atom ⟨y - z, .gt⟩))
#guard (cancel.rename (fun _ => (0 : Fin 1))) == .atom ⟨0, .eq⟩
#guard (f.moveLast 0).moveLast 0 == f
#guard f.moveLast? 2 == some f
#guard f.moveLast? 3 == none
#guard zero.lift.evalRat (fun _ => 99)
/-- info: 0 -/
#guard_msgs in #eval f.lift.degree 3
#guard (f.lift.drop? 3) == some f
#guard f.drop? 0 == none
/-- `a` with its unused last coordinate removed. -/
private def aDrop2 : QF 2 := .atom ⟨MvPoly.X 0 * MvPoly.X 0 + MvPoly.X 1 - MvPoly.C 2, .le⟩
-- `drop` with the zero-degree hypothesis supplied by a match on the degree.
#guard (match h : a.degree 2 with | 0 => some (a.drop 2 h) | _ + 1 => none) == some aDrop2
#guard (match h : f.lift.degree 3 with | 0 => some (f.lift.drop 3 h) | _ + 1 => none) == some f
#guard a.drop? 2 == some aDrop2
-- `drop` of a middle coordinate and of coordinate 0, each absent from a
-- multi-term formula; the expected values rename `a` and `f` directly.
#guard (match h : (a.rename (fun i => (#[0, 2, 3] : Array (Fin 4))[i.val]!)).degree 1 with
    | 0 => some ((a.rename (fun i => (#[0, 2, 3] : Array (Fin 4))[i.val]!)).drop 1 h)
    | _ + 1 => none) ==
  some (a.rename (fun i => (#[0, 1, 2] : Array (Fin 3))[i.val]!))
#guard (match h : (f.rename Fin.succ).degree 0 with
    | 0 => some ((f.rename Fin.succ).drop 0 h) | _ + 1 => none) == some f
-- The compiled in-order `lift` and `drop` agree with renaming and with
-- re-sorting on multi-term atoms, including a removed middle coordinate.
#guard f.lift == f.rename Fin.castSucc
#guard (a.rename (fun i => (#[0, 2, 3] : Array (Fin 4))[i.val]!)).drop? 1 ==
  some (a.rename (fun i => (#[0, 1, 2] : Array (Fin 3))[i.val]!))
#guard (a.rename (fun i => (#[0, 2, 3] : Array (Fin 4))[i.val]!)).drop? 2 == none

/-! The wire record, written out: strictly descending lexicographic exponent
lists with nonzero coefficients at the declared arity. -/
private def fKernel : Kernel.QF :=
  ⟨1, 3, .and (.atom [([2, 0, 0], 1), ([0, 1, 0], 1), ([0, 0, 0], -2)] .le)
    (.not (.atom [([1, 0, 0], -1), ([0, 0, 1], 1)] .gt))⟩
#guard f.toKernel == fKernel
#guard zero.toKernel == ⟨1, 0, .atom [] .eq⟩
#guard (QF.or .tt (.not .ff) : QF 2).toKernel == ⟨1, 2, .or .tt (.not .ff)⟩
#guard QF.ofKernel? zero.toKernel == some zero
#guard QF.ofKernel? f.toKernel == some f
#guard QF.ofKernel? (QF.or f f).toKernel == some (.or f f)
#guard (QF.ofKernel? ⟨1, 1, .atom [([1], 2), ([1], -2), ([0], 0)] .eq⟩ : Option (QF 1)) ==
  some (.atom ⟨0, .eq⟩)
#guard (QF.ofKernel? ⟨1, 1, .atom [([0, 0], 0)] .eq⟩ : Option (QF 1)) == none
#guard (QF.ofKernel? ⟨1, 1, .or .tt (.atom [([], 0)] .eq)⟩ : Option (QF 1)) == none
#guard (QF.ofKernel? ⟨2, 0, .tt⟩ : Option (QF 0)) == none
#guard (QF.ofKernel? ⟨1, 2, .ff⟩ : Option (QF 0)) == none
#guard (f.toKernel.validate.map (fun p => p.evalRat sample)) == some true
#guard (({ arity := 3, body := .tt } : Kernel.QF).validate.map (fun p => p.evalRat sample)) ==
  some true
-- Compiled validation rejects an exponent list longer than the arity after at
-- most arity + 1 cells. Deciding it by reduction therefore touches three cells
-- of this 10⁷-entry list; the whole-length check of the reference instance
-- `instDecidableValid` exceeds the maximum recursion depth on the same input.
private def longBody : Kernel.Body := .atom [(List.replicate 10000000 0, 1)] .gt
set_option maxHeartbeats 1000 in
example : (Kernel.decideValidFast 2 longBody).decide = false := by decide
-- List evaluation powers by repeated squaring, so 2^40-sized exponents are cheap:
-- `x^(2^40) - 1 = 0` at `x = 1`, and `x^(2^40 + 1) + 1 = 0` at `x = -1`.
#guard (Kernel.Body.atom [([2 ^ 40], 1), ([0], -1)] .eq).evalRat [1]
#guard (Kernel.Body.atom [([2 ^ 40 + 1], 1), ([0], 1)] .eq).evalRat [-1]
#guard (Kernel.Body.and .tt (.not (.atom [([1], 2), ([0], -1)] .gt))).evalRat [1/2]
-- The kernel also reduces these powers; `Nat.pow` would refuse exponents above `2^32`.
example : (Kernel.Body.atom [([2 ^ 40], 1), ([0], -1)] .eq).evalRat [1] = true := by
  decide +kernel
#guard (Kernel.Dag.decode ⟨1, 0, #[.input 0, .not 0, .or 0 1], 2⟩ #[zero]) ==
  some (.or zero (.not zero))
-- Inline atoms and constants decode in place, normalized.
#guard (Kernel.Dag.decode ⟨1, 1, #[.atom [([0], -1), ([1], 2)] .lt, .ff, .or 0 1, .not 2], 3⟩ #[]) ==
  some (.not (.or (.atom ⟨MvPoly.C 2 * MvPoly.X 0 - MvPoly.C 1, .lt⟩) .ff) : QF 1)
#guard (Kernel.Dag.decode ⟨1, 0, #[.not 0], 0⟩ #[]) == none
#guard (Kernel.Dag.decode ⟨1, 0, #[.tt, .input 1], 0⟩ #[zero]) == none
#guard (Kernel.Dag.decode ⟨1, 0, #[.tt], 1⟩ #[]) == none

/-! Implication and biconditional follow their Boolean truth tables at every
sample, including constant operands and nested negations. -/
private def samples : List (Fin 3 → Rat) :=
  [sample, fun _ => 0, fun _ => 2, fun i => (#[-1, 1/3, 5] : Array Rat)[i.val]!]
#guard samples.all fun ρ => (a.imp b).evalRat ρ == (!a.evalRat ρ || b.evalRat ρ)
#guard samples.all fun ρ => ((QF.ff : QF 3).imp a).evalRat ρ && (a.imp .tt).evalRat ρ
#guard samples.all fun ρ => ((QF.not f).imp (.not (.not b))).evalRat ρ ==
  (f.evalRat ρ || b.evalRat ρ)
#guard samples.all fun ρ => (a.iff b).evalRat ρ == (a.evalRat ρ == b.evalRat ρ)
#guard samples.all fun ρ => ((QF.tt : QF 3).iff a).evalRat ρ == a.evalRat ρ
#guard samples.all fun ρ => !(f.iff (.not f)).evalRat ρ
#guard a.imp b == .or (.not a) b
-- `(0, 3, 1)` makes `a` false and `b` true, the case where only the reverse implication fails.
#guard ((fun i => (#[0, 3, 1] : Array Rat)[i.val]!) :: samples).all fun ρ =>
  (a.iff b).evalRat ρ == ((a.imp b).and (b.imp a)).evalRat ρ
#guard let ρ := fun i : Fin 3 => (#[0, 3, 1] : Array Rat)[i.val]!; !a.evalRat ρ && b.evalRat ρ

/-! Comparisons: every sign against every comparison, and complements are the
logical negation at every sign, the boundary included. -/
private def cmps : List Cmp := [.eq, .ne, .lt, .le, .gt, .ge]
#guard cmps.map (·.evalRat (-3/2)) == [false, true, true, true, false, false]
#guard cmps.map (·.evalRat (1/7)) == [false, true, false, false, true, true]
#guard cmps.map (·.complement) == [.ne, .eq, .ge, .gt, .le, .lt]
#guard cmps.all fun c => [-1, 0, 1/3].all fun q : Rat => c.complement.evalRat q == !c.evalRat q
#guard (QF.not (.atom ⟨x, .lt⟩ : QF 3)).nnf == .atom ⟨x, .ge⟩
#guard (QF.not (.or (.atom ⟨x, .ge⟩) (.not (.atom ⟨y, .ne⟩))) : QF 3).nnf ==
  .and (.atom ⟨x, .lt⟩) (.atom ⟨y, .ne⟩)

/-! `map` transforms every polynomial in place, keeping comparisons and Boolean
structure, and `polys` lists atoms left to right, keeping repeats. -/
#guard f.map (· * MvPoly.C 2) ==
  .and (.atom ⟨MvPoly.C 2 * (x * x + y - MvPoly.C 2), .le⟩) (.not (.atom ⟨MvPoly.C 2 * (z - x), .gt⟩))
#guard (QF.or .tt (.not .ff) : QF 3).map (fun _ => x) == .or .tt (.not .ff)
#guard (f.map (MvPoly.rename Mono.lex Fin.castSucc)) == f.lift
#guard (QF.or f (.and b f)).polys ==
  [x * x + y - MvPoly.C 2, z - x, z - x, x * x + y - MvPoly.C 2, z - x]

/-! `moveLast` exchanges the selected coordinate with the last one: evaluation
at the exchanged valuation is unchanged, the last coordinate is a fixed point,
and the move is an involution. -/
private def swap02 (ρ : Fin 3 → Rat) : Fin 3 → Rat :=
  fun k => (#[ρ 2, ρ 1, ρ 0] : Array Rat)[k.val]!
private def swap12 (ρ : Fin 3 → Rat) : Fin 3 → Rat :=
  fun k => (#[ρ 0, ρ 2, ρ 1] : Array Rat)[k.val]!
#guard samples.all fun ρ => (f.moveLast 0).evalRat ρ == f.evalRat (swap02 ρ)
#guard samples.all fun ρ => (f.moveLast 1).evalRat ρ == f.evalRat (swap12 ρ)
-- The moved formulas, written out: `x ↔ z` and `y ↔ z`.
#guard f.moveLast 0 == .and (.atom ⟨z * z + y - MvPoly.C 2, .le⟩) (.not (.atom ⟨x - z, .gt⟩))
#guard f.moveLast? 1 ==
  some (.and (.atom ⟨x * x + z - MvPoly.C 2, .le⟩) (.not (.atom ⟨y - x, .gt⟩)))
#guard f.moveLast 2 == f
#guard (f.moveLast 1).moveLast 1 == f
#guard (f.moveLast 1).degree 2 == f.degree 1
#guard (zero.lift.moveLast 0) == zero.lift

/-! Structural equality compares normalized syntax. -/
#guard (QF.atom ⟨x + y, .lt⟩ : QF 3) == .atom ⟨y + x, .lt⟩
#guard !((QF.atom ⟨x + y, .lt⟩ : QF 3) == .atom ⟨x + y, .le⟩)
#guard !(QF.and a b == QF.and b a)
#guard !((QF.atom ⟨x + y, .lt⟩ : QF 3) == .atom ⟨x - y, .lt⟩)
#guard (QF.atom ⟨x * y - y * x, .eq⟩ : QF 3) == .atom ⟨0, .eq⟩
#guard zero == zero && !(zero == .atom ⟨0, .ne⟩)

/-! Absence checks agree with zero degree at every coordinate, and the term
count sums the stored terms of every atom occurrence. -/
#guard (List.finRange 3).all fun i => f.absent i == (f.degree i == 0)
#guard (List.finRange 4).all fun i => f.lift.absent i == (f.lift.degree i == 0)
#guard (QF.tt : QF 3).absent 0 && (QF.atom ⟨x^12 - x^12 + z^9, .ne⟩).absent 0
/-- info: (5, 0, 10, 8, 8) -/
#guard_msgs in #eval (f.termCount, zero.termCount, (QF.or f f).termCount, (QF.or f a).termCount,
  (QF.and a f).termCount)
/-- info: 2 -/
#guard_msgs in #eval cancel.termCount
#guard (QF.not (.not a)).termCount == a.termCount

/-! Validation checks every exponent length, including zero terms and unused
branches, and validated evaluation agrees with decoded evaluation on raw lists
that are unsorted and carry duplicate and zero terms. -/
private def raw : Kernel.QF :=
  ⟨1, 2, .and (.atom [([0, 1], 2), ([2, 0], 1), ([0, 1], -2), ([0, 0], 0), ([0, 0], -1)] .ge)
    (.not (.atom [([1, 1], 3)] .eq))⟩
#guard raw.validate.isSome
#guard ([fun i => (#[1, 5] : Array Rat)[i.val]!, fun _ => 0, fun i => (#[-3, 1/2] : Array Rat)[i.val]!] :
    List (Fin 2 → Rat)).all fun ρ =>
  raw.validate.map (·.evalRat ρ) == (QF.ofKernel? raw : Option (QF 2)).map (·.evalRat ρ)
#guard (({ arity := 2, body := .or .tt (.atom [([1], 1)] .eq) } : Kernel.QF).validate).isNone
-- Validated equality compares the lists, so reordered terms are distinct.
-- Different source syntax with the same normalized lists validates to equal values.
#guard (QF.atom ⟨x + y, .lt⟩ : QF 3).toKernel.validate == (QF.atom ⟨y + x, .lt⟩ : QF 3).toKernel.validate
#guard raw.validate.isSome && decide ((raw.validate).map (·.body) = some raw.body)
#guard !(raw.validate == (⟨1, 2, .tt⟩ : Kernel.QF).validate)
#guard !((⟨1, 1, .atom [([1], 1), ([0], 1)] .eq⟩ : Kernel.QF).validate ==
  (⟨1, 1, .atom [([0], 1), ([1], 1)] .eq⟩ : Kernel.QF).validate)

/-! A larger instance with eight coordinates and degree ten: support, degree,
absence, checked removal, NNF, `moveLast` and the kernel round trip. -/
private def big : QF 8 :=
  let v (i : Fin 8) : Poly 8 := MvPoly.X i
  .or (.and (.atom ⟨v 0 ^ 10 - v 3 * v 5 + MvPoly.C 7, .gt⟩) (.atom ⟨v 7 ^ 3 - v 0, .le⟩))
    (.not (.atom ⟨v 1 * v 3 * v 5 - v 5 * v 3 * v 1 + v 6 ^ 2, .ne⟩))
private def bigPoint (i : Fin 8) : Rat := (#[1/2, 3, -1, 2, 7, -1/3, 0, 1] : Array Rat)[i.val]!
/-- info: [0, 3, 5, 6, 7] -/
#guard_msgs in #eval big.support
/-- info: (10, 0, 2) -/
#guard_msgs in #eval (big.degree 0, big.degree 1, big.degree 6)
#guard (List.finRange 8).all fun i => big.absent i == (big.degree i == 0)
#guard big.drop? 1 != none && big.drop? 0 == none
#guard (big.lift.drop? 8) == some big
#guard big.nnf.evalRat bigPoint == big.evalRat bigPoint
#guard big.moveLast 0 ==
  let v (i : Fin 8) : Poly 8 := MvPoly.X i
  .or (.and (.atom ⟨v 7 ^ 10 - v 3 * v 5 + MvPoly.C 7, .gt⟩) (.atom ⟨v 0 ^ 3 - v 7, .le⟩))
    (.not (.atom ⟨v 6 ^ 2, .ne⟩))
#guard QF.ofKernel? big.toKernel == some big

private def quantified : Prenex 1 := .quant .existsReal (.quant .forallReal (.matrix f))
private def same : Prenex 1 := .quant .existsReal (.quant .existsReal (.matrix f))
/-- The wire record of `quantified`: free arity 1, the two binders, and `fKernel`. -/
private def quantifiedKernel : Kernel.Prenex := ⟨1, 1, [.existsReal, .forallReal], fKernel⟩
#guard quantified.toView.prefix == [.existsReal, .forallReal]
#guard quantified.toView.matrix == f
#guard Prenex.ofView quantified.toView == quantified
#guard !(quantified == same) && !(same == .quant .existsReal (.quant .existsReal (.matrix a)))
#guard Prenex.ofView (n := 1) ⟨[.existsReal, .forallReal], f⟩ == quantified
#guard Prenex.ofView (n := 3) ⟨[], f⟩ == .matrix f
#guard quantified.toKernel == quantifiedKernel
#guard Prenex.ofKernel? quantified.toKernel == some quantified
-- Kernel-form decidable equality and `BEq`, on equal and on distinct records:
-- the prefixes differ in the second binder, or the matrices differ.
#guard decide (quantified.toKernel = quantifiedKernel)
#guard !decide (quantified.toKernel = same.toKernel) && !(quantified.toKernel == same.toKernel)
#guard !decide (same.toKernel = (Prenex.quant .existsReal (.quant .existsReal (.matrix a))).toKernel) &&
  !(same.toKernel == (Prenex.quant .existsReal (.quant .existsReal (.matrix a))).toKernel)
-- Prenex records with the same prefix and matrix differ when the free arity or
-- the version differs.
#guard !decide (quantified.toKernel = { quantified.toKernel with freeArity := 2 }) &&
  !(quantified.toKernel == { quantified.toKernel with freeArity := 2 })
#guard !decide (quantified.toKernel = { quantified.toKernel with version := 2 }) &&
  !(quantified.toKernel == { quantified.toKernel with version := 2 })
#guard decide (f.toKernel = fKernel) && !decide (f.toKernel = a.toKernel) && !(f.toKernel == a.toKernel)
-- Records with the same body differ when the arity or the version differs.
#guard !decide (fKernel = { fKernel with arity := 4 }) && !(fKernel == { fKernel with arity := 4 })
#guard !decide (fKernel = { fKernel with version := 2 }) && !(fKernel == { fKernel with version := 2 })
/-- info: 6 -/
#guard_msgs in #eval quantified.nodeCount
#guard quantified.swap? 0 == none
#guard same.swap? 2 == none
#guard ((same.swap? 0).bind (·.swap? 0)) == some same
#guard (Prenex.matrix zero).toView.prefix == []

/-- info: 1 -/
#guard_msgs in #eval (Prenex.matrix zero).nodeCount
/-- info: 2 -/
#guard_msgs in #eval (Prenex.quant .existsReal (.matrix .tt) : Prenex 0).nodeCount
#guard (Prenex.matrix zero).rename (id : Fin 0 → Fin 0) == .matrix zero
-- Prefix renaming past binders keeps each binder at its offset.
#guard ((Prenex.quant .existsReal (.quant .forallReal (.matrix (QF.tt : QF 5)))) : Prenex 3).rename
    (fun i => (#[2, 0, 1] : Array (Fin 3))[i.val]!) ==
  .quant .existsReal (.quant .forallReal (.matrix .tt))
#guard ((Prenex.quant .existsReal (.matrix f.lift) : Prenex 3).rename
    (fun i => (#[2, 0, 1] : Array (Fin 3))[i.val]!)).toView.matrix ==
  f.lift.rename (fun i => (#[2, 0, 1, 3] : Array (Fin 4))[i.val]!)
#guard (quantified.rename (fun _ => (1 : Fin 2))).toView.matrix ==
  f.rename (fun i => (#[1, 2, 3] : Array (Fin 4))[i.val]!)
#guard ((Prenex.quant .existsReal (.matrix cancel) : Prenex 2).rename
  (fun _ => (0 : Fin 1))) == .quant .existsReal (.matrix (.atom ⟨0, .eq⟩))
#guard Prenex.ofView (Prenex.matrix zero).toView == .matrix zero
#guard Prenex.ofView same.toView == same
#guard Prenex.ofKernel? (Prenex.matrix zero).toKernel == some (.matrix zero)
#guard Prenex.ofKernel? same.toKernel == some same
#guard (Prenex.ofKernel? ⟨1, 0, [.existsReal], ⟨1, 0, .tt⟩⟩ : Option (Prenex 0)) == none
#guard (Prenex.ofKernel? ⟨2, 0, [], ⟨1, 0, .tt⟩⟩ : Option (Prenex 0)) == none
#guard (Prenex.ofKernel? ⟨1, 1, [], ⟨1, 1, .tt⟩⟩ : Option (Prenex 0)) == none
#guard (Prenex.quant .forallReal (.quant .forallReal (.matrix zero.lift.lift))).swap? 0 ==
  some (.quant .forallReal (.quant .forallReal (.matrix zero.lift.lift)))
-- A single swap exchanges the two binders' coordinates in an asymmetric matrix,
-- at the outermost pair and one level down.
#guard (Prenex.quant .existsReal (.quant .existsReal
    (.matrix (.atom ⟨MvPoly.X 0 - MvPoly.X 1 * MvPoly.X 1, .lt⟩))) : Prenex 0).swap? 0 ==
  some (.quant .existsReal (.quant .existsReal
    (.matrix (.atom ⟨MvPoly.X 1 - MvPoly.X 0 * MvPoly.X 0, .lt⟩))))
#guard (Prenex.quant .existsReal (.quant .forallReal (.quant .forallReal
    (.matrix (.atom ⟨MvPoly.X 0 + MvPoly.X 1 - MvPoly.X 2 ^ 3, .ne⟩)))) : Prenex 0).swap? 1 ==
  some (.quant .existsReal (.quant .forallReal (.quant .forallReal
    (.matrix (.atom ⟨MvPoly.X 0 + MvPoly.X 2 - MvPoly.X 1 ^ 3, .ne⟩)))))

end Hex.RealFormula.Conformance
