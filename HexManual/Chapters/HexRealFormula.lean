/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual
import HexRealFormulaTheory
import HexRealCoefficients.RealFormula

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "HexRealFormula: a shared language for real arithmetic" =>
%%%
tag := "hex-real-formula"
%%%

`HexRealFormula` supplies shared syntax for real arithmetic in Hex.
Atoms compare integer multivariate polynomials with zero. Boolean
connectives combine the atoms, and a prenex prefix quantifies real
coordinates. Virtual substitution, CAD, and coverings use this syntax.
An adapter translates eligible univariate formulas into RCF sentences.

The Mathlib-free `HexRealFormula` library defines the syntax, coordinate
operations, negation normal form, exact rational evaluation, and
versioned kernel encodings.
{ref "hex-real-formula-theory"}[The Mathlib companion]
interprets formulas over `ℝ` and proves correctness theorems for those
operations. Its reifier turns a supported Lean proposition into formula
syntax and returns an equivalence proof for the consumer to check.

# Core types
%%%
tag := "hex-real-formula-types"
%%%

{docstring Hex.RealFormula.Poly}

{docstring Hex.RealFormula.Cmp}

{docstring Hex.RealFormula.Atom}

{docstring Hex.RealFormula.QF}

A quantifier-free formula over `n` coordinates has type `QF n`.
Its coordinate indices belong to `Fin n`. Adding or removing a
coordinate changes the arity in the result type. A numeral used as
a `Fin n` index is reduced modulo `n` when `n > 0`; `Fin 0` has no
indices.

{docstring Hex.RealFormula.Quantifier}

{docstring Hex.RealFormula.Prenex}

{docstring Hex.RealFormula.Prenex.View}

# Parameters, binders, and positive denominators
%%%
tag := "hex-real-formula-example"
%%%

Consider the proposition `∃ x : ℝ, x² / 2 + a*x ≤ 3/2`. The real number
`a` is a free parameter, and the existential quantifier binds `x`.
Subtract the right-hand side from the left-hand side and multiply by
the positive common denominator `2`. This gives the integer polynomial
`x² + 2*a*x - 3`, still compared with zero by `≤`. For division by a
negative rational constant, the reifier puts the minus sign in the
numerator and keeps the clearing denominator positive.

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
```

`Prenex.toView` exposes the prefix as a list, outermost first, and
the matrix at the combined arity of the free and bound coordinates.
`Prenex.toProp` takes a valuation for the free parameters and appends
each bound value in prefix order. For existential virtual substitution,
a successful elimination gives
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
#guard atOne.drop? 0 ==
  some (.atom ⟨MvPoly.X 0 ^ 2 + MvPoly.C 2 *
    MvPoly.X 0 - MvPoly.C 3, .le⟩)
```

`Prenex.swap?` exchanges two adjacent quantifiers of the same kind and
renames their coordinates in the remaining formula:

{docstring Hex.RealFormula.Prenex.swap?}

{docstring Hex.RealFormula.QF.nnf}

`QF.nnf` propagates polarity through the connectives and complements
atom comparisons at negative polarity. It keeps biconditionals,
treating `¬(p ↔ q)` as `p ↔ ¬q` and continuing normalization in both
operands. In the example, negation changes `≤` to `>`.

```lean
open Hex Hex.RealFormula

#guard (QF.not inequality).nnf ==
  .atom ⟨MvPoly.X 1 ^ 2 + MvPoly.C 2 *
    MvPoly.X 0 * MvPoly.X 1 - MvPoly.C 3, .gt⟩
```

{docstring Hex.RealFormula.QF.evalRat}

Evaluate the matrix at `a = 7/3` and `x = -1`. At that point
the polynomial is `-20/3`, so the comparison succeeds.

```lean
#guard inequality.evalRat
  (fun i => if i == 0 then 7 / 3 else -1)
```

`evalRat` checks a quantifier-free formula at the supplied rational
valuation. Real quantifiers range over all reals. For example,
`∃ x : ℝ, x² = 2` is true even though no rational sample is a witness.

# Kernel encodings and checked data
%%%
tag := "hex-real-formula-kernel"
%%%

The kernel encoding stores each atom's polynomial as a list of pairs
`(exponents, coefficient)`. `Kernel.QF.validate` checks the schema
version and exponent-list lengths. On success, `Kernel.Validated.evalRat`
evaluates directly on the lists. `QF.ofKernel?` checks the schema version
and requested arity before decoding into `QF`.

{docstring Hex.RealFormula.Kernel.QF}

{docstring Hex.RealFormula.QF.toKernel}

{docstring Hex.RealFormula.QF.ofKernel?}

{docstring Hex.RealFormula.QF.ofKernel_toKernel}

Decoding checks exponent-vector lengths before normalizing each atom,
including zero-coefficient terms and atoms in unused Boolean branches.
For a prenex formula, the decoder checks that the matrix arity equals
the free arity plus the prefix length.

{docstring Hex.RealFormula.Prenex.ofKernel_toKernel}

{docstring Hex.RealFormula.Kernel.Dag}

DAG decode checks all references and input identifiers, including unreachable
nodes. A DAG can reference a subformula from more than one parent.

```lean
open Hex Hex.RealFormula
-- Duplicate terms combine; zero terms vanish.
#guard (QF.ofKernel? ⟨1, 1, .atom
    [([1], 2), ([1], -2), ([0], 0)] .eq⟩ :
    Option (QF 1)) == some (.atom ⟨0, .eq⟩)
-- Too long an exponent list is rejected,
-- even in a zero term.
#guard (QF.ofKernel? ⟨1, 1, .atom
    [([0, 0], 0)] .eq⟩ : Option (QF 1)) == none
-- Nodes 2 and 3 refer to earlier nodes.
#guard Kernel.Dag.decode ⟨1, 1, #[.atom
    [([0], -1), ([1], 2)] .lt, .ff, .or 0 1,
    .not 2], 3⟩ #[] == some (.not (.or (.atom
    ⟨MvPoly.C 2 * MvPoly.X 0 - MvPoly.C 1,
      .lt⟩) .ff) : QF 1)
-- A self-reference is rejected.
#guard Kernel.Dag.decode
    ⟨1, 0, #[.not 0], 0⟩ #[] == none
```

# Reification and its proof contract
%%%
tag := "hex-real-formula-reify"
%%%

{docstring Hex.RealFormula.Reify.reify}

The reifier accepts declared real parameters, rational literals,
division by supported nonzero rational constants, literal natural
powers, the six real comparisons, Boolean connectives, implication,
and real quantifiers. It rewrites supported interval membership into
comparisons. It opens each real quantifier with a fresh local constant,
even when binder names coincide. It clears denominators in each atom
difference, deduplicates the resulting numerator expressions, and sends
them to one {ref "hex-reflect"}[HexReflect] ring batch. The batch fixes
a single order for its ring atoms. The proof relates that order to the
coordinates in each comparison's scope.

For the example, `result.proof` has the type
`∀ ρ : Fin 1 → ℝ, formula.toProp ρ ↔ ∃ x : ℝ, x²/2 + ρ 0*x ≤ 3/2`.
Here `formula` is the returned prenex expression. The proof uses
{name}`Hex.RealFormula.Cmp.clear_correct` to justify multiplication by
the positive common denominator:

{docstring Hex.RealFormula.Cmp.clear_correct}

This example asks Lean's kernel to check the returned proof term.

```lean
open Lean Meta Qq in
run_meta do
  withLocalDeclD `a q(ℝ) fun a => do
    let a : Q(ℝ) := a
    let source := q(∃ x : ℝ,
      x ^ 2 / 2 + $a * x ≤ 3 / 2)
    let result ← Reify.reify! source #[a]
    checkWithKernel result.proof
```

The result also includes the source predicate on free valuations,
parameter and binder metadata, a map from the normalized prefix to
source binders, and a map from ring atoms to parameters and source
binders. When the collected proposition has no binders, the result
also provides a `QF` expression and its equivalence. The nested route
of `virtual_subst` eliminates quantified subformulas directly in the
scoped formula, avoiding the duplication of quantified operands that
can occur during prenex conversion of a biconditional.

Selected local hypotheses become explicit antecedents. `Config.reference`
sets the source location for diagnostics. The ring configuration limits
coefficient size, and `formulaNodes` limits syntax size by counting
each biconditional with a quantified operand as its expansion.
Formula collection and arithmetic normalization poll Lean's heartbeat
and cancellation checks. The diagnostic carries a structured decline
reason, including any pending ring-provider conditions when applicable.

The reifier declines unsupported expressions such as `sin x`, division
by zero or by a variable expression, and powers with symbolic
exponents. A caller can abstract an opaque real expression into a
declared real local constant before reification. Quantifier domains
must be definitionally equal to `ℝ`. The reifier also declines
implications whose conclusions depend on the antecedent proof,
higher-order predicates, and undeclared real parameters.

# Using the matrix with elimination algorithms
%%%
tag := "hex-real-formula-consumers"
%%%

{ref "hex-virtual-subst"}[Virtual substitution] eliminates `x` from
`inequality`. The input is a `QF 2` with `x` in the last coordinate.
On success the result is a `QF 1` in the remaining parameter `a`.
Evaluate that result at `a = 7/3`.

```lean
#guard match Hex.VirtualSubst.elim inequality with
  | .success result => result.evalRat (fun _ => 7 / 3)
  | .declined _ => false
```

{name}`Hex.VirtualSubst.elim_sound` gives the equivalence for every
real value of `a`. For this inequality the eliminated formula is
true at every valuation because `x = 0` is always a witness.

To use {ref "hex-rcf"}[RCF], specialize `a` to `1` as in `atOne`.
The polynomial becomes `x² + 2*x - 3`. The reverse adapter checks
that every parameter has degree zero in every atom, then projects
onto the last coordinate and builds an RCF sentence. The original
matrix depends on `a` through `a*x`, so it needs specialization
before this conversion.

```lean
open Hex Hex.RealFormula
open Hex.VirtualSubst.RCF in
#guard residue? .existsReal atOne ==
  some (.existsReal (.atom
    ⟨DensePoly.ofCoeffs #[(-3 : Int), 2, 1], .le⟩))
```

{name}`Hex.VirtualSubst.RCF.residue_correct` relates the returned RCF
sentence to the existentially quantified `atOne` at every valuation
of its unused parameter coordinate. The conversion has no degree
cutoff. RCF can then attempt to construct a certificate for the
resulting sentence.

For a closed shared sentence with one real quantifier,
{name}`Hex.RCF.RealFormula.decide?` converts it and runs RCF certificate
construction and replay. It returns `some true` only when the RCF
checker accepts the certificate. A `some false` result is diagnostic
only. {name}`Hex.RCF.RealFormula.check_sound` proves the shared
sentence from a successful translation and an accepted certificate.

The forward adapter {name}`Hex.RCF.RealFormula.ofSentence` preserves RCF's
half-open bounds `(a,b]` by strict lower and non-strict upper guards, clearing
dyadic denominators positively. Polynomial, formula and sentence translations
have evaluation and interpretation equivalence theorems.

# The Mathlib correspondence
%%%
tag := "hex-real-formula-theory"
%%%

`HexRealFormulaTheory` defines the real interpretation of the
Mathlib-free syntax and proves the correctness results below.
The reifier uses that interpretation in its proof contract.
Real polynomial evaluation uses `MvPoly.eval₂` along the cast
`ℤ → ℝ`, as described in
{ref "hex-mv-poly-theory"}[the HexMvPoly correspondence].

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

Renaming and moving a coordinate relate interpretation by changing
the valuation. Dropping an absent coordinate uses the restricted
valuation. The normalization and quantifier-swap theorems give
equivalence at each free valuation.

{docstring Hex.RealFormula.QF.rename_correct}

{docstring Hex.RealFormula.QF.moveLast_correct}

{docstring Hex.RealFormula.QF.drop_correct}

{docstring Hex.RealFormula.QF.nnf_correct}

{docstring Hex.RealFormula.Prenex.quant_correct}

{docstring Hex.RealFormula.Prenex.swap_correct}

The reifier first builds a {name}`Hex.RealFormula.Scoped` formula,
which retains the scope of each source quantifier. Prenex conversion
moves quantifiers into a prefix, dualizes them at negative polarity,
and renames bound coordinates to match their positions in the prefix.
The correctness theorem gives equivalence at every free valuation.

{docstring Hex.RealFormula.Scoped.toPrenex_correct}

## Rational evaluation and kernel data
%%%
tag := "hex-real-formula-theory-evaluation"
%%%

{docstring Hex.RealFormula.QF.evalRat_correct}

For arity zero this decides the closed quantifier-free proposition:

{docstring Hex.RealFormula.QF.evalRat_closed}

The quantifier-free list encoding and the corresponding `QF` have
equivalent real interpretations. The same holds for raw list data
when decoding succeeds.

{docstring Hex.RealFormula.QF.kernel_correct}

{docstring Hex.RealFormula.Kernel.Body.decode_correct}

The reifier uses the ring normalization proofs from
{ref "hex-reflect-theory"}[HexReflect's Mathlib correspondence]
to prove each atom equivalent to its source comparison. It assembles
these equivalences through the connectives and quantifiers, then uses
{name}`Hex.RealFormula.Scoped.toPrenex_correct` to obtain the prenex
equivalence.

# Cross-references
%%%
tag := "hex-real-formula-cross-references"
%%%

* {ref "hex-mv-poly"}[HexMvPoly] supplies the sparse polynomials in each
  atom, and {ref "hex-mv-poly-theory"}[its Mathlib correspondence] supplies
  their evaluation.
* {ref "hex-reflect"}[HexReflect] normalizes the reifier's atom differences
  in one ring batch.
* {ref "hex-rcf"}[RCF] accepts univariate sentences from the reverse
  adapter. The forward adapter embeds RCF sentences in the shared
  syntax.
* {ref "hex-virtual-subst"}[Virtual substitution],
  {ref "hex-cad"}[CAD], and {ref "hex-coverings"}[coverings]
  use the shared syntax and reifier.
* {ref "hex-real-tactic"}[HexRealTactic] dispatches `rcf` goals
  among methods that include virtual substitution, CAD, coverings,
  and the univariate RCF solver.
  {ref "hex-real-tactic-language"}[Which real expressions can `rcf` handle?]
  describes which source expressions reach this language.
