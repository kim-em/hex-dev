/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealRoots.Basic

public section

/-!
# Reflected syntax for univariate real-closed-field sentences

This module contains the Mathlib-free data consumed by the compiled `rcf`
decision pipeline. A formula is a Boolean combination of comparisons between
an integer polynomial and zero. A sentence places exactly one universal or
existential quantifier around a formula, either over the whole domain or over
a half-open interval with dyadic endpoints.

Real-valued semantics live separately in `HexRCF.Language`. Keeping the
syntax and its structural polynomial traversals here allows compiled consumers
to depend on the reflected input without importing those semantics.
-/

namespace Hex.RCF

/-- The six comparisons supported by reflected polynomial atoms. -/
inductive Cmp where
  /-- The relation `<`. -/
  | lt
  /-- The relation `≤`. -/
  | le
  /-- The relation `=`. -/
  | eq
  /-- The relation `≥`. -/
  | ge
  /-- The relation `>`. -/
  | gt
  /-- The relation `≠`. -/
  | ne
  deriving @[expose] DecidableEq

/-- An atomic comparison between an integer polynomial and zero. -/
structure Atom where
  /-- The integer polynomial on the left of the comparison. -/
  p : ZPoly
  /-- The comparison with zero. -/
  cmp : Cmp
  deriving @[expose] DecidableEq

/-- Boolean combinations of univariate polynomial atoms. -/
inductive Formula where
  /-- A polynomial comparison. -/
  | atom (a : Atom)
  /-- Truth. -/
  | tt
  /-- Falsity. -/
  | ff
  /-- Boolean negation. -/
  | not (φ : Formula)
  /-- Boolean conjunction. -/
  | and (φ ψ : Formula)
  /-- Boolean disjunction. -/
  | or (φ ψ : Formula)
  /-- Boolean implication. -/
  | imp (φ ψ : Formula)
  /-- Boolean biconditional. -/
  | iff (φ ψ : Formula)
  deriving @[expose] DecidableEq

/-- A quantifier-free formula under exactly one real or bounded-real
quantifier. Bounded quantifiers use the half-open convention `(a, b]` inherited
from real-root isolations. -/
inductive Sentence where
  /-- Universal quantification over the whole domain. -/
  | forallReal (φ : Formula)
  /-- Existential quantification over the whole domain. -/
  | existsReal (φ : Formula)
  /-- Universal quantification over the half-open dyadic interval `(a, b]`. -/
  | forallIoc (a b : Dyadic) (φ : Formula)
  /-- Existential quantification over the half-open dyadic interval `(a, b]`. -/
  | existsIoc (a b : Dyadic) (φ : Formula)
  deriving @[expose] DecidableEq

/-- All atom polynomials in a formula, in deterministic left-to-right order. -/
@[expose]
def Formula.polys : Formula → List ZPoly
  | .atom a => [a.p]
  | .tt | .ff => []
  | .not φ => φ.polys
  | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => φ.polys ++ ψ.polys

/-- `φ.polys ++ acc`, walking the right subformula first so that no list is
copied: linear in the size of `φ` however it nests, where `Formula.polys`
copies the accumulated left list at each binary connective. Compiled code runs
`Formula.polys` through it (`polys_eq_polysTR`); the kernel still reduces
`Formula.polys` (issue #11770). -/
def Formula.polysAux : Formula → List ZPoly → List ZPoly
  | .atom a, acc => a.p :: acc
  | .tt, acc | .ff, acc => acc
  | .not φ, acc => φ.polysAux acc
  | .and φ ψ, acc | .or φ ψ, acc | .imp φ ψ, acc | .iff φ ψ, acc =>
    φ.polysAux (ψ.polysAux acc)

/-- The accumulator walk appends `Formula.polys` to its accumulator. -/
theorem Formula.polysAux_eq (φ : Formula) (acc : List ZPoly) :
    φ.polysAux acc = φ.polys ++ acc := by
  induction φ generalizing acc <;> simp [polysAux, polys, *]

/-- `Formula.polys` by `Formula.polysAux`, which compiled code runs. -/
def Formula.polysTR (φ : Formula) : List ZPoly := φ.polysAux []

/-- Compiled code computes `Formula.polys` by `Formula.polysTR`. -/
@[csimp] theorem Formula.polys_eq_polysTR : @Formula.polys = @Formula.polysTR := by
  funext φ
  simp [polysTR, polysAux_eq]

/-- The body of a one-quantifier sentence. -/
@[expose]
def Sentence.formula : Sentence → Formula
  | .forallReal φ | .existsReal φ | .forallIoc _ _ φ | .existsIoc _ _ φ => φ

/-- The positive-degree atom polynomials used by the carrier decomposition.
Constant atoms remain in the reflected formula but, after their truth values
are evaluated, do not contribute carrier boundaries. -/
@[expose]
def Sentence.polys (s : Sentence) : List ZPoly :=
  s.formula.polys.filter fun p => decide (0 < p.natDegree)


end Hex.RCF
