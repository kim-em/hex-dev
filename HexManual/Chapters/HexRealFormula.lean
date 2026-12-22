/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual
import HexRealFormulaTheory
import HexRealCoefficients.RealFormula
import Mathlib.Tactic.NormNum

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "HexRealFormula: a shared language for real arithmetic" =>
%%%
tag := "hex-real-formula"
%%%

`HexRealFormula` is the common input language for the real-arithmetic
deciders in Hex. A formula compares integer multivariate polynomials with
zero, combines the comparisons with Boolean connectives, and quantifies real
coordinates in a prenex prefix. Virtual substitution, the RCF certificate
checker, and the planned CAD and covering tactics all read this syntax, so a
goal is translated once and each algorithm states its result against the same
semantics.

The library has two layers. `HexRealFormula` is Mathlib-free and executable:
it defines the syntax, coordinate operations, negation normal form, exact
rational evaluation and versioned kernel encodings. Its Mathlib companion
`HexRealFormulaTheory` interprets the syntax over `ℝ`, proves each executable
transformation correct, and provides the reifier that turns a Lean
proposition into a formula together with a kernel-checked equivalence. Nothing
in the executable layer depends on the companion; see
{ref "hex-real-formula-theory"}[the Mathlib correspondence].

# Core types
%%%
tag := "hex-real-formula-types"
%%%

{docstring Hex.RealFormula.Poly}

{docstring Hex.RealFormula.Cmp}

{docstring Hex.RealFormula.Atom}

{docstring Hex.RealFormula.QF}

A formula over `n` coordinates has type `QF n`. The arity is part of the type,
so an operation that removes or adds a coordinate changes the type, and a
formula cannot silently mention a coordinate that does not exist.

{docstring Hex.RealFormula.Quantifier}

{docstring Hex.RealFormula.Prenex}

{docstring Hex.RealFormula.Prenex.View}

# Parameters, binders, and positive denominators
%%%
tag := "hex-real-formula-example"
%%%

Consider the proposition `∃ x : ℝ, x² / 2 + a*x ≤ 3/2`. The real number `a`
is a free parameter. The existential quantifier chooses `x`; it does not
quantify `a`. Multiplying the atom difference by the positive denominator
`2` gives the integer polynomial `x² + 2*a*x - 3` without reversing its
comparison. A negative divisor must first be handled with its proved sign.

The shared syntax uses lexicographic integer polynomials from
{ref "hex-mv-poly"}[HexMvPoly]. Coordinate `0` denotes `a`; coordinate `1`
denotes `x`, appended after the parameter. The arity of a prenex formula
counts only its free parameters:

```lean
open Hex Hex.RealFormula

def inequality : QF 2 := .atom ⟨MvPoly.X 1 ^ 2 +
  MvPoly.C 2 * MvPoly.X 0 * MvPoly.X 1 - MvPoly.C 3, .le⟩
def problem : Prenex 1 :=
  .quant .existsReal (.matrix inequality)

#guard inequality.degree 1 == 2
#guard problem.toView.prefix == [.existsReal]
#guard inequality.evalRat
  (fun i => if i == 0 then 7/3 else 0)
```

The real interpretation `Prenex.toProp` reads a prefix from the front,
appending each chosen value. It supplies no implicit universal closure. The
same convention gives an innermost elimination theorem the form
`∀ ρ, result.toProp ρ ↔ ∃ x, matrix.toProp (append ρ x)`.

# Coordinate operations and normal forms
%%%
tag := "hex-real-formula-operations"
%%%

Elimination algorithms need to read which coordinates occur, move the
coordinate they eliminate to the last position, and discard a coordinate that
no longer occurs. These operations work on the normalized polynomials, so an
occurrence is a nonzero exponent of a nonzero term.

{docstring Hex.RealFormula.QF.support}

{docstring Hex.RealFormula.QF.mem_support}

{docstring Hex.RealFormula.QF.rename}

{docstring Hex.RealFormula.QF.moveLast?}

{docstring Hex.RealFormula.QF.drop?}

In the example both coordinates occur, so coordinate `0` cannot be dropped.
After `a` is specialized to `1` it is absent, and dropping it leaves a formula
in the single coordinate `x`:

```lean
open Hex Hex.RealFormula

def atOne : QF 2 :=
  inequality.map (MvPoly.subst fun i =>
    if i == 0 then MvPoly.C 1 else MvPoly.X 1)

#guard inequality.support == [0, 1]
#guard (inequality.drop? 0).isNone
#guard atOne.support == [1]
#guard (atOne.drop? 0).isSome
```

A prefix can be reordered only where the reordering preserves meaning:

{docstring Hex.RealFormula.Prenex.swap?}

{docstring Hex.RealFormula.QF.nnf}

Negation normal form complements each atom comparison instead of keeping a
negation node. Negating the example turns `≤` into `>`:

```lean
open Hex Hex.RealFormula

#guard (QF.not inequality).nnf ==
  .atom ⟨MvPoly.X 1 ^ 2 + MvPoly.C 2 *
    MvPoly.X 0 * MvPoly.X 1 - MvPoly.C 3, .gt⟩
```

{docstring Hex.RealFormula.QF.evalRat}

Rational evaluation is only quantifier-free. In particular, searching rational
samples cannot test `∃ x : ℝ, x² = 2`.

# Kernel encodings and checked data
%%%
tag := "hex-real-formula-kernel"
%%%

Certificates and proof terms carry formulas as plain lists, so that a kernel
check does not need to reduce `MvPoly` values. The encoding records a schema
version and an explicit arity, and decoding checks both.

{docstring Hex.RealFormula.Kernel.QF}

{docstring Hex.RealFormula.QF.toKernel}

{docstring Hex.RealFormula.QF.ofKernel?}

{docstring Hex.RealFormula.QF.ofKernel_toKernel}

Decode checks every exponent-vector length, including zero terms and unused
Boolean branches, before normalization. A request for the wrong arity
declines:

```lean
open Hex Hex.RealFormula

#guard QF.ofKernel? (n := 2) inequality.toKernel ==
  some inequality
#guard (QF.ofKernel? (n := 3)
  inequality.toKernel).isNone
```

{docstring Hex.RealFormula.Prenex.ofKernel_toKernel}

{docstring Hex.RealFormula.Kernel.Dag}

DAG decode checks all references and input identifiers, including unreachable
nodes. Validated list formulas evaluate by exact list arithmetic. Expanded tree
size and shared DAG size are distinct measurements.

# Reification and its proof contract
%%%
tag := "hex-real-formula-reify"
%%%

{docstring Hex.RealFormula.Reify.reify}

The reifier accepts declared real parameters, literal rational coefficients,
literal natural powers, all six comparisons, Boolean connectives,
implication, biconditional, real quantifiers and polynomial bounds. It opens
binders as distinct locals, submits all atom differences to one
{ref "hex-reflect"}[HexReflect] batch, seals once, and proves the map from
ring coordinates to formula coordinates. A shadowed name never identifies
two binders.

For the example, the returned equivalence is a Lean expression of type
`∀ ρ : Fin 1 → ℝ, formula.toProp ρ ↔ ∃ x : ℝ, x²/2 + ρ 0*x ≤ 3/2`.
The implementation may use a larger positive common denominator than `2`;
the proof establishes the interpretation regardless of that scaling.

```lean
open Lean Meta Qq in
run_meta do
  withLocalDeclD `a q(ℝ) fun a => do
    let a : Q(ℝ) := a
    let source := q(∃ x : ℝ,
      x ^ 2 / 2 + $a * x ≤ 3 / 2)
    let result ← Reify.reify! source #[a]
    checkWithKernel result.proof
    unless result.parameters == #[a] do
      throwError "unexpected parameter order"
    unless result.prefixMap == #[(0, .existsReal)] do
      throwError "unexpected prefix"
```

The result contains the closed formula expression, source predicate on free
valuations, complete parameter and binder metadata, normalized prefix map,
sealed ring-coordinate map, and checked equivalence. Quantifier-free sources
also receive a `QF` expression and its equivalence. The scoped frontend tree
is retained so a future tactic can eliminate an inner subformula before
biconditional expansion duplicates its quantifiers.

Selected local hypotheses become explicit antecedents. Other hypotheses do
not become hidden assumptions. `Config.reference` supplies the source syntax
for declines. The ring configuration bounds coefficient sizes and terms;
`formulaNodes` is an uninterruptible-evaluation guard on the formula's size
after biconditional expansion, which the compiled passes of its consumers
traverse without polling. Walks of the source poll `Core.checkSystem` at every
node, so `maxHeartbeats` bounds them. Provider conditions and decline reasons remain structured.

An expression such as `sin x`, `1/x` or `x^k` for symbolic `k` is rejected.
It cannot become an independent quantified variable. Opaque real values may
be introduced as explicitly declared parameters by the caller. Zero divisors,
non-real or dependent binders, higher-order predicates and undeclared
parameters also decline.

# Using the matrix with elimination algorithms
%%%
tag := "hex-real-formula-consumers"
%%%

The planned virtual-substitution library consumes `inequality`, retaining
`a` and eliminating the last coordinate `x`. For this example its result
must be true at every parameter value: zero is already a witness.

```lean
example (a : ℝ) : ∃ x : ℝ, x ^ 2 / 2 + a * x ≤ 3 / 2 := by
  refine ⟨0, ?_⟩
  norm_num
```

Virtual substitution is a separate implementation. This library supplies its
input language and proof contract, not an elimination tactic. CAD and covering
tactics can consume the same interfaces without depending on that algorithm.

To use {ref "hex-rcf"}[RCF], specialize `a` to `1`, as `atOne` did above. The
polynomial becomes `x² + 2*x - 3`, and coordinate `0` is now unused. The
checked reverse adapter removes absent parameters before converting to RCF's
existing sentence type:

```lean
open Hex Hex.RealFormula
open Hex.VirtualSubst.RCF in
#guard residue? .existsReal inequality == none
open Hex.VirtualSubst.RCF in
#guard residue? .existsReal atOne ==
  some (.existsReal (.atom
    ⟨DensePoly.ofCoeffs #[(-3 : Int), 2, 1], .le⟩))
```

{name}`Hex.VirtualSubst.RCF.residue_correct` proves the correspondence at
every original parameter valuation. RCF's certificate API then applies to
the returned sentence. A cubic or higher-degree univariate residue is
eligible; a symbolic coefficient such as `a*x` is not.
For a closed shared sentence with one quantifier,
{name}`Hex.RCF.RealFormula.decide?` invokes RCF's existing certificate
construction, and {name}`Hex.RCF.RealFormula.check_sound` transports an
accepted certificate to shared semantics.

The forward adapter {name}`Hex.RCF.RealFormula.ofSentence` preserves RCF's
half-open bounds `(a,b]` by strict lower and non-strict upper guards, clearing
dyadic denominators positively. Polynomial, formula and sentence translations
have evaluation and interpretation equivalence theorems.

# The Mathlib correspondence
%%%
tag := "hex-real-formula-theory"
%%%

Everything before the reifier is executable and Mathlib-free.
`HexRealFormulaTheory` gives the syntax its meaning over `ℝ` and proves that
each executable operation preserves that meaning. A polynomial is evaluated
through {ref "hex-mv-poly-theory"}[HexMvPoly's evaluation] along the cast
`ℤ → ℝ`:

{docstring Hex.RealFormula.Poly.eval_def}

{docstring Hex.RealFormula.QF.toProp}

{docstring Hex.RealFormula.Prenex.toProp}

{docstring Hex.RealFormula.append_eq_snoc}

The interpretation unfolds one constructor at a time through the lemmas
{name}`Hex.RealFormula.QF.toProp_atom`, {name}`Hex.RealFormula.QF.toProp_not`,
{name}`Hex.RealFormula.QF.toProp_and`, {name}`Hex.RealFormula.QF.toProp_or`
and {name}`Hex.RealFormula.QF.toProp_iff`, so a proof about a concrete formula
can rewrite with them instead of unfolding the definition:

```lean
open Hex.RealFormula in
example (p q : QF 1) (ρ : Fin 1 → ℝ) :
    (QF.and p (.not q)).toProp ρ ↔
      p.toProp ρ ∧ ¬q.toProp ρ := by
  rw [QF.toProp_and, QF.toProp_not]
```

{docstring Hex.RealFormula.Cmp.toProp_sub}

{docstring Hex.RealFormula.Quantifier.toProp_dual}

## Correctness of the executable operations
%%%
tag := "hex-real-formula-theory-operations"
%%%

Each coordinate operation is a substitution of valuations, and each normal
form preserves the interpretation at every valuation:

{docstring Hex.RealFormula.QF.rename_correct}

{docstring Hex.RealFormula.QF.moveLast_correct}

{docstring Hex.RealFormula.QF.drop_correct}

{docstring Hex.RealFormula.QF.nnf_correct}

{docstring Hex.RealFormula.Prenex.quant_correct}

{docstring Hex.RealFormula.Prenex.swap_correct}

The reifier first builds a {name}`Hex.RealFormula.Scoped` formula, which keeps
quantifiers where the source wrote them. Prenex normalization dualizes real
quantifiers under negation and proves the required index shifts and
freshness; its theorem holds for every free valuation:

{docstring Hex.RealFormula.Scoped.toPrenex_correct}

## Rational evaluation and kernel data
%%%
tag := "hex-real-formula-theory-evaluation"
%%%

{docstring Hex.RealFormula.QF.evalRat_correct}

For arity zero this decides the closed quantifier-free proposition:

{docstring Hex.RealFormula.QF.evalRat_closed}

The list encoding used by certificates has the same meaning as the formula it
encodes, so a consumer may state results against either form:

{docstring Hex.RealFormula.QF.kernel_correct}

{docstring Hex.RealFormula.Kernel.Body.decode_correct}

The reifier's equivalence is assembled from the ring normalization proofs of
{ref "hex-reflect-theory"}[HexReflect's Mathlib correspondence] and the
lemmas above.

# Cross-references
%%%
tag := "hex-real-formula-cross-references"
%%%

* {ref "hex-mv-poly"}[HexMvPoly] supplies the sparse polynomials in each
  atom, and {ref "hex-mv-poly-theory"}[its Mathlib correspondence] supplies
  their evaluation.
* {ref "hex-reflect"}[HexReflect] normalizes the reifier's atom differences
  in one ring batch.
* {ref "hex-rcf"}[RCF] decides the univariate sentences produced by the
  reverse adapter, and its forward adapter embeds RCF sentences in this
  language.
* {ref "hex-real-tactic"}[HexRealTactic] uses the reifier on goals.
* Virtual substitution, CAD and covering libraries consume `QF` and `Prenex`
  directly; their chapters are not yet written.
