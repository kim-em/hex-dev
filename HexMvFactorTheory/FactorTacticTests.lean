/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvFactorTheory.FactorTactic
public import HexBerlekampZassenhausTheory.FactorTactic
public meta import HexMvFactorTheory.FactorTactic

public section

/-!
Regression tests for the multivariate `factor_poly` and `irreducibility`
extension: the direct `MvPoly` and `MvPolynomial (Fin n) ℤ` arms, the
expression arm over a commutative ring, the soundness boundary of formal
irreducibility, dispatch order, and an audit of the emitted terms.
-/

namespace HexMvFactorTheory.FactorTacticTests

open Hex MvPolynomial

/-! # Direct `MvPoly` inputs -/

abbrev P2 := MvPoly 2 Int Mono.grevlex

def f : P2 := (MvPoly.X 0 + 1) * (MvPoly.X 1 + 1)

def facF := factor_poly f

example : facF.scalar = 1 := rfl
example : facF.factors.length = 2 := rfl

def g : MvPoly 2 Int Mono.lex := MvPoly.X 0 * MvPoly.X 1 + 1

theorem g_irred : MvHensel.Irred g := irreducibility g

example : MvHensel.Irred g := by irreducibility

def sq : MvPoly 3 Int Mono.grlex :=
  MvPoly.C 6 * (MvPoly.X 0 - MvPoly.X 2) ^ 2 * (MvPoly.X 1 * MvPoly.X 2 + 2)

def facSq := factor_poly sq

example : facSq.scalar = 6 := rfl
example : facSq.factors.map (·.2) = [1, 2] ∨ facSq.factors.map (·.2) = [2, 1] := by decide

def zero : P2 := 0

example : (factor_poly zero).factors = [] := rfl

/-! # `MvPolynomial (Fin n) ℤ` inputs -/

noncomputable def facDiff :=
  factor_poly (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℤ)

example : facDiff.factors.length = 2 := rfl
example : facDiff.scalar = 1 := rfl

theorem quad_irred : Irreducible (X 0 * X 1 + X 2 ^ 3 + 1 : MvPolynomial (Fin 3) ℤ) :=
  irreducibility (X 0 * X 1 + X 2 ^ 3 + 1 : MvPolynomial (Fin 3) ℤ)

example : Irreducible (X 0 ^ 2 + X 1 ^ 2 + C 1 : MvPolynomial (Fin 2) ℤ) := by
  irreducibility

/-! # Ring expressions -/

/-- The SPEC example: two deduplicated atoms in first-occurrence order. -/
def facExpr (x y : Int) := factor_poly 1 + x + y + x * y

example (x y : Int) : (facExpr x y).n = 2 := rfl
example (x y : Int) : (facExpr x y).atoms ⟨0, Nat.zero_lt_two⟩ = x := rfl
example (x y : Int) : (facExpr x y).atoms ⟨1, Nat.one_lt_two⟩ = y := rfl
example (x y : Int) : (facExpr x y).decomp.factors.length = 2 := rfl

/-- The denoted product identity in the ambient ring. -/
example (x y : Int) :
    MvPoly.eval₂ (fun z : ℤ => (z : ℤ)) (facExpr x y).atoms
      (facExpr x y).decomp.product = 1 + x + y + x * y :=
  (facExpr x y).factors_mul

/-- The tactic form introduces the structure fields. -/
example {R : Type} [CommRing R] (x y : R) : True := by
  factor_poly 1 + x + y + x * y
  have : n = 2 := rfl
  have _ : MvPoly.eval₂ (fun z : ℤ => (z : R)) atoms decomp.product = 1 + x + y + x * y :=
    factors_mul
  trivial

/-- A local `let` is an abstraction boundary: `p` is a single atom. -/
example (x y : Int) : True := by
  let p := 1 + x + y + x * y
  factor_poly p
  have : n = 1 := rfl
  have : atoms ⟨0, Nat.zero_lt_one⟩ = p := rfl
  have : decomp.factors.length = 1 := rfl
  trivial

/-- Repeated atoms, subtraction, and literal powers. -/
def facPow (x y : Int) := factor_poly x ^ 2 - y ^ 2

example (x y : Int) : (facPow x y).n = 2 := rfl
example (x y : Int) : (facPow x y).decomp.factors.length = 2 := rfl

/-- A perfect square keeps its multiplicity. -/
def facSquare (x : Int) := factor_poly x * x + 2 * x + 1

example (x : Int) : (facSquare x).decomp.factors.map (·.multiplicity) = [2] := rfl

/-- Negation goes into the scalar. -/
def facNeg (x y : Int) := factor_poly -x - y

example (x y : Int) : (facNeg x y).decomp.content = -1 := rfl

/-- Compound atoms: `h x` and `h y` are distinct atoms; `h x` repeats. -/
def facCompound (h : Int → Int) (x y : Int) :=
  factor_poly h x * h y + h x

example (h : Int → Int) (x y : Int) : (facCompound h x y).n = 2 := rfl
example (h : Int → Int) (x y : Int) : (facCompound h x y).atoms ⟨0, Nat.zero_lt_two⟩ = h x := rfl
example (h : Int → Int) (x y : Int) :
    (facCompound h x y).decomp.factors.length = 2 := rfl

/-! # Soundness boundary and dispatch -/

/--
irreducibility: an expression in the commutative ring
  ℤ
is reified over an atom table, and irreducibility of the reified integer polynomial does not transport through the evaluation of the atoms
-/
#guard_msgs (substring := true) in
example (x : Int) : Irreducible (1 + x) := by
  irreducibility

/--
error: irreducibility: no extension certifies the open input
  1 + x
-/
#guard_msgs (substring := true) in
example (x : Int) : True := by
  irreducibility (1 + x)
  trivial

/-- A univariate `Polynomial ℤ` input keeps its univariate result type. -/
noncomputable def facUni :=
  factor_poly ((Polynomial.X : Polynomial ℤ) ^ 2 - 1)

example : facUni.factors.length = 2 := rfl

/-! # Emitted terms

The emitted proofs contain literal certificate data, the checkers and the
transport lemmas; none of the search, lifting or certificate producers. -/

open Lean Elab Command in
/-- Fail if the proof of `decl`, followed through the auxiliary declarations
the tactic emitted, mentions a producer of `HexMvFactor`, or does not replay
a checker. -/
elab "#assert_no_search " decl:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  -- Theorem bodies are only visible in the private view of the module.
  let env := (← getEnv).setExporting false
  let used (c : Name) : Array Name := match env.find? c with
    | some ci => ci.type.getUsedConstants ++
        ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    | none => #[]
  let producers := [``Hex.MvFactor.factor?, ``Hex.MvFactor.completeWith,
    ``Hex.MvFactor.irredCert?, ``Hex.ZPoly.factorize]
  let checkers := [``Hex.MvFactor.checkComplete, ``Hex.MvFactor.checkIrred]
  let mut seen : NameSet := {}
  let mut todo := (used name).toList
  let mut replays := false
  while !todo.isEmpty do
    let c :: rest := todo | break
    todo := rest
    if seen.contains c then continue
    seen := seen.insert c
    if producers.contains c then
      throwError "{decl} mentions the producer {c}"
    if checkers.contains c then replays := true
    if c.isInternal then todo := (used c).toList ++ todo
  unless replays do throwError "{decl} replays no checker"

#assert_no_search facF
#assert_no_search g_irred
#assert_no_search facDiff
#assert_no_search quad_irred
#assert_no_search facExpr

/--
info: 'HexMvFactorTheory.FactorTacticTests.facF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms facF
/--
info: 'HexMvFactorTheory.FactorTacticTests.g_irred' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms g_irred
/--
info: 'HexMvFactorTheory.FactorTacticTests.facDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms facDiff
/--
info: 'HexMvFactorTheory.FactorTacticTests.quad_irred' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms quad_irred
/--
info: 'HexMvFactorTheory.FactorTacticTests.facExpr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms facExpr

end HexMvFactorTheory.FactorTacticTests
