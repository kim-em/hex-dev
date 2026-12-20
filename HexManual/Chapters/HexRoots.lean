/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual

import HexRootsTheory
import HexRootsTheory.Examples

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "HexRoots: certified complex-root isolation" =>
%%%
tag := "hex-roots"
%%%

# Introduction
%%%
tag := "hex-roots-intro"
%%%

`HexRoots` isolates the complex roots of a polynomial with integer
coefficients. Each root is enclosed in a square in the complex plane with
Gaussian-dyadic centre and power-of-two half-width, carrying a witness,
checked by `decide`, that a certified region around the square holds exactly
one root. As with real-root isolation the certificates are exact: the Taylor
coefficients at the centre are exact Gaussian dyadics, and every witness is a
strict comparison between two dyadic rationals, with no floats and no error
budget. The search may use approximate dyadic reciprocals to place candidate
squares, but those are only hints.

The computational core is Mathlib-free. It expands a polynomial about a
Gaussian-dyadic centre, tests candidate squares, subdivides, and glues the
survivors into connected components until each root sits alone in a certified
region. The correspondence library `HexRootsTheory` is the theory companion:
it proves that a certificate really does pin down a root of the polynomial
viewed as an element of `Polynomial ℂ`, and that a successful whole-polynomial
run enumerates every distinct root exactly once.

A single root is an {deftech}_atom_. Atoms admit two interchangeable
certificate forms: a Newton-Kantorovich contraction witness, whose certified
region is the square itself, and a Pellet root-count witness, whose certified
region is the square's circumscribed disc. A component that a Pellet witness
certifies to hold `k ≥ 2` roots with multiplicity, most naturally a repeated
root, is reported instead as a {deftech}_cluster_. A nonzero polynomial with
only simple roots isolates entirely into atoms; that is the case the
user-facing {name}`Hex.ZPoly.isolateComplexRoots?` entry point below handles.

# The `ZPoly.isolateComplexRoots?` entry point
%%%
tag := "hex-roots-isolate"
%%%

For a nonzero polynomial with only simple roots, {name}`Hex.ZPoly.isolateComplexRoots?` runs the
whole isolator and returns `some` array of atoms, one per distinct complex
root. It is `Option`-valued for the degenerate inputs the precondition still
admits: the zero polynomial, which has every point as a root, gives `none`,
and a nonzero constant gives `some #[]`. It takes the polynomial as a
{name}`Hex.ZPoly` (the Mathlib-free dense integer polynomial), a proof that the
roots are simple, a target precision in bits, and a choice of which atom
certificate to attempt:

{docstring Hex.ZPoly.isolateComplexRoots?}

The isolator first tries a run guided by floating-point root estimates, which
discard far-away squares at coarse precision; a linear polynomial is seeded
instead by the square around its exact rational root. The Newton-Kantorovich-only
strategy is not seeded. The seeds are not trusted:
the guided atoms are kept only when {name}`Hex.Seed.accepts` confirms that
there is one per degree, at the target precision, with pairwise disjoint
discs, and otherwise the exact subdivision runs from the root-bound square.
{name}`Hex.ZPoly.isolateWith?` takes the estimator as a parameter, and the
correctness theorems hold for every estimator.

The simple-root precondition is decidable, so discharging it is a matter of
`by decide` in the common case, or a companion lemma for a named polynomial.
It casts the polynomial and its derivative to rationals and checks that their
gcd is constant:

{docstring Hex.HasOnlySimpleRoots}

Proof-facing clients can avoid `Option` entirely. The companion's total
wrapper requires the missing nonzero hypothesis and uses the driver
completeness theorem to return the array directly:

{docstring HexRootsTheory.isolateComplexRoots}

Completeness selects the wrapper's value from a successful executable run, and
its principal theorems expose that run equation, the exact root count, the
complete root set, and the requested precision:

{docstring HexRootsTheory.isolateComplexRoots_eq}

{docstring HexRootsTheory.isolateComplexRoots_count}

{docstring HexRootsTheory.isolateComplexRoots_roots}

{docstring HexRootsTheory.isolateComplexRoots_prec}

The strategy argument, a {name}`Hex.AtomStrategy`, selects which certificate
form the driver attempts, and in which order: `.nk` for the
Newton-Kantorovich witness alone, `.pellet` for the Pellet witness alone, and
`.nkThenPellet` (the general default) for the former with the latter as
fallback. The two tests differ in what they need: the Newton-Kantorovich
witness certifies on the doubled square and gives the sharper enclosure, but
it needs the derivative to dominate there, which fails near a cluster of
roots; the Pellet witness certifies on the quadrupled square by a coefficient
inequality, so it still succeeds in that case. Trying Newton first and
falling back to Pellet therefore certifies more squares than either alone,
and avoids subdividing further just to satisfy Newton. The explicit
single-form strategies let either certificate be selected or benchmarked on
its own; callers with no such need pick the default.

The precision is an integer lower bound on each returned square's `prec`, so
its half-width is at most `2⁻ᵖʳᵉᶜ`. The driver also floors this target at the
polynomial's separation precision; asking for a coarser or even negative
precision never makes distinct roots overlap, and the returned squares may be
finer than requested. For a nonzero simple-root polynomial every strategy
succeeds by the companion completeness theorem. Multiple roots do not satisfy
the precondition: callers that need them use {name}`Hex.isolateAll?`, whose
successful output may contain Pellet clusters and whose `none` records failure
to reach the certified emission condition within its structural fuel.

Each returned atom is one square with its certificate. The certified region
depends on which disjunct fired, so consumers rely only on the shared
consequence: exactly one root lies in the certified region, and that region
sits inside the stored square's circumscribed disc.

{docstring Hex.DyadicRootIsolation}

# Worked example: the smallest Pisot number
%%%
tag := "hex-roots-pisot"
%%%

Take `p(x) = x³ − x − 1`. It has one real root, the plastic constant
`β ≈ 1.3247`, and a complex-conjugate pair. Classically `β` is the smallest
Pisot number: a real algebraic integer greater than one all of whose *other*
conjugates lie strictly inside the unit disc. The companion does not formalize
that global minimality, or `β`'s algebraic integrality; it certifies, for this
one polynomial, that the real root is pinned to eight decimal places and that
both other roots have norm below one, which is the Pisot condition for `β`.

{docstring HexRootsTheory.Examples.pisot}

The polynomial has only simple roots, so it meets
{name}`Hex.ZPoly.isolateComplexRoots?`'s precondition. The
companion proves this once, from a Bézout identity for `p` and `p'`, and
reusing that lemma discharges the precondition:

```lean
open Hex HexRootsTheory.Examples

example : HasOnlySimpleRoots pisot := pisot_simple
```

Running the driver, here with the Newton-Kantorovich strategy, to 32 bits
returns three atoms, and the companion identifies their semantic roots with the
three complex roots of `x³ − x − 1`:

{docstring HexRootsTheory.Examples.isolate_pisot}

The certificates pin the real root to eight decimal places and place both
nonreal roots strictly inside the unit disc, which is the Pisot property
stated for this polynomial:

{docstring HexRootsTheory.Examples.pisot_property}

The same polynomial drives a runnable demo. From the repository root,
`lake exe hexroots_demo`
decides that all roots are simple, isolates all three in pairwise-disjoint
dyadic squares, and refines the positive-real isolation to at least 80 bits of
square precision, printing the certified centres and radii. The demo does the
search with the compiled isolator; the theorems above are the kernel-checked
statement of what it found.

# What the certificate proves
%%%
tag := "hex-roots-soundness"
%%%

A successful {name}`Hex.ZPoly.isolateComplexRoots?` run is not just a list of
squares; the companion reads a
complete root enumeration out of it. Each atom names a genuine complex root,
distinct atoms name distinct roots, and together they exhaust the root set:

{docstring HexRootsTheory.isolateComplexRoots?_sound}

The root an atom names is a semantic value, not part of the executable data.
The companion selects it from the atom's certificate:

{docstring HexRootsTheory.DyadicRootIsolation.root}

Because the semantic roots of the returned atoms are exactly
`(toPolyℂ p).roots.toFinset`, listing the atoms is a complete case analysis of
the complex roots, the same way real-root isolation gives a complete analysis
of the real roots. The Pisot example above is one instance: its three atoms
account for every root, so bounding each atom bounds every root.

# Refining a root
%%%
tag := "hex-roots-refine"
%%%

The precision the driver reaches is only as fine as separating the roots
required, with the target as a lower bound. To sharpen a single root without
re-running the whole isolator, refine its atom directly:

{docstring Hex.DyadicRootIsolation.refineTo?}

Refinement first tries a Newton step, which roughly doubles the number of
correct bits each time it certifies. When the step does not certify, the
square is bisected and the search continues on the halves, which is slower
but always makes progress. Either way the root is preserved, so
the refined atom can stand in for the original wherever a caller needs a
tighter enclosure. This is the operation the demo uses to drive the real root
of `x³ − x − 1` down to 80 bits.

For consumers that need to compare roots for identity rather than approximate
them, an atom refined to at least separation precision can be wrapped as a
{name}`Hex.RefinedIsolation` through {name}`Hex.DyadicRootIsolation.toRefined?`,
and {name}`Hex.RefinedIsolation.sameRoot` then decides whether two such
isolations name the same root by a single dyadic disc-intersection test.
`hex-number-field` builds on that comparison.

# How the certificate is checked
%%%
tag := "hex-roots-certificate"
%%%

The driver does the search at run time with the compiled isolator. The witness
it emits is what the kernel re-checks, and that witness is a fixed conjunction
of strict comparisons between exact dyadics, not a replay of the search. The
Newton-Kantorovich atom witness is three such comparisons on the square itself:

{docstring Hex.nkWitness}

The Pellet form is the analogous root-count inequality on the circumscribed
disc, at three radii. Either way the kernel cost is a bounded number of exact
dyadic evaluations at the atom's centre, independent of how many subdivision
rounds the search performed to find it. Absolute values, which are irrational
in general, never enter the kernel: each is replaced by an exact dyadic bound
on the correct side, so soundness is preserved at the cost of a factor-2 margin
in how well-separated a root must be before its witness fires.

# The Mathlib correspondence
%%%
tag := "hex-roots-theory"
%%%

Everything the driver computes is executable and Mathlib-free.
`HexRootsTheory` is the companion that interprets it: a {name}`Hex.ZPoly`
input becomes a complex polynomial through {name}`HexRootsTheory.toPolyℂ`,
and the executable certificates become statements about its root set in
`Polynomial ℂ`. The correspondence has two halves. Soundness is
{name}`HexRootsTheory.isolateComplexRoots?_sound` from
{ref "hex-roots-soundness"}[the certificate section]: a successful run
enumerates exactly the distinct complex roots, at the requested precision.
Completeness is the converse guarantee, that on a nonzero polynomial with
only simple roots the search cannot fail, for every strategy and every
requested precision:

{docstring HexRootsTheory.isolateComplexRoots?_isSome}

Completeness is what lets the total wrapper {name}`HexRootsTheory.isolateComplexRoots`
from {ref "hex-roots-isolate"}[the entry-point section] drop the `Option`
and return the atom array directly, with its run equation, root count,
root set, and precision exposed by the `isolate_*` theorems shown there.
One further guarantee is stated on the wrapper: distinct atoms have
disjoint closed circumscribed discs, so the certified enclosures never
overlap and each root is separated from every other by exact dyadic data.

{docstring HexRootsTheory.isolateComplexRoots_disjoint}

Behind these statements the companion develops the analysis the
certificates rely on: a ported Newton-Kantorovich contraction theorem, the
argument principle and Rouché's theorem for counting roots in discs, and
the Mahler separation bound that keeps subdivision terminating. None of
that analysis runs; it justifies, once and for all, the fixed dyadic
comparisons the kernel re-checks.

# Cross-references
%%%
tag := "hex-roots-cross-references"
%%%

`HexRoots` sits at the top of the polynomial stack, alongside the real-root
isolator, and is consumed through its theory companion:

* {ref "hex-poly-z"}[HexPolyZ] provides the dense integer polynomial
  {name}`Hex.ZPoly` the isolator operates on, together with the rational
  polynomial gcd the simple-root test casts to and reduces.
* {ref "hex-real-roots"}[HexRealRoots] is the real-line analogue. It isolates
  the real roots with a Sturm sign-variation certificate and returns rational
  intervals; `HexRoots` isolates every complex root with dyadic squares.
  A polynomial's real roots appear in both, as intervals there and, here, among
  the complex atoms, each lying in its atom's certified region.
* `HexRootsTheory` is the correspondence library. It ports the
  Newton-Kantorovich theorem and develops the argument principle, Rouché's
  theorem, and the Mahler separation bound for polynomials on circles, then
  proves soundness and completeness of the isolator: every certificate names
  the roots it claims, and {name}`Hex.ZPoly.isolateComplexRoots?` never fails
  on a nonzero squarefree input.
  The Mathlib dependency lives entirely in this companion; a {name}`Hex.ZPoly` input
  keeps the executable core Mathlib-free.
