/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual

-- Library reference chapters; the released split and inclusion order are below.
import HexManual.Chapters.HexBasic
import HexManual.Chapters.HexArith
import HexManual.Chapters.HexPrimality
import HexManual.Chapters.HexECPP
import HexManual.Chapters.HexPoly
import HexManual.Chapters.HexMvPoly
import HexManual.Chapters.HexGroebner
import HexManual.Chapters.HexModArith
import HexManual.Chapters.HexPolyFp
import HexManual.Chapters.HexPolyZ
import HexManual.Chapters.HexGFqRing
import HexManual.Chapters.HexHensel
import HexManual.Chapters.HexRoots
import HexManual.Chapters.HexRealRoots
import HexManual.Chapters.HexMatrix
import HexManual.Chapters.HexRowReduce
import HexManual.Chapters.HexPosDef
import HexManual.Chapters.HexBerlekamp
import HexManual.Chapters.HexGF2
import HexManual.Chapters.HexGFqField
import HexManual.Chapters.HexConway
import HexManual.Chapters.HexGFq
import HexManual.Chapters.HexDeterminant
import HexManual.Chapters.HexBareiss
import HexManual.Chapters.HexCharPoly
import HexManual.Chapters.HexGramSchmidt
import HexManual.Chapters.HexLLL
import HexManual.Chapters.HexBerlekampZassenhaus
import HexManual.Chapters.FactorTactics
import HexManual.Chapters.HexRCF
import HexManual.Chapters.HexResultant
import HexManual.Chapters.HexNumberField
import HexManual.Chapters.HexNumberFieldTower
import HexManual.Chapters.HexRealAlgebraic
import HexManual.Chapters.HexRank
import HexManual.Chapters.HexTruncatedSeries
import HexManual.Chapters.HexReflect
import HexManual.Chapters.HexRealFormula
import HexManual.Chapters.HexPolyFast
import HexManual.Chapters.HexRationalFn
import HexManual.Chapters.HexOrderedFn
import HexManual.Chapters.HexSturm
import HexManual.Chapters.HexSignDet
import HexManual.Chapters.HexRealClosure
import HexManual.Chapters.HexRealCoefficients
import HexManual.Chapters.HexRealCoefficientsSamples
import HexManual.Chapters.HexLatticeEnum
import HexManual.Chapters.HexIntFactor
import HexManual.Chapters.HexModular
import HexManual.Chapters.HexPolyZGcd
import HexManual.Chapters.HexMvGcd
import HexManual.Chapters.HexMvHensel
import HexManual.Chapters.HexMvFactor
import HexManual.Chapters.HexPolySmith
import HexManual.Chapters.HexSmith
import HexManual.Chapters.HexSparsePoly
import HexManual.Chapters.HexMinPoly
import HexManual.Chapters.HexPermGroup
import HexManual.Chapters.HexGraphIso
import HexManual.Chapters.NautyAlgorithm
import HexManual.Chapters.HexVirtualSubst
import HexManual.Chapters.HexCoverings
import HexManual.Chapters.HexCAD
import HexManual.Chapters.HexRealTactic
import HexManual.Chapters.RealTacticLanguage
-- Tutorials (application-first capstone pages, see SPEC/tutorials.md).
import HexManual.Tutorials.AESField
import HexManual.Tutorials.AESModulus
import HexManual.Tutorials.PrimeSplitting
import HexManual.Tutorials.Coppersmith
import HexManual.Tutorials.FieldPrimes
import HexManual.Tutorials.RubiksCube

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

/-!
The `HexManual` Verso aggregator. Each per-library reference chapter
lives at `HexManual/Chapters/<LibraryName>.lean` and is included
below. Chapters are ordered as a topological sort of the library
dependency DAG, released libraries first.

Which chapters count as released is not a judgement call: it follows
`scripts/release/released.yml`, and `scripts/release/check_manual_split.py`
fails CI when a chapter sits on the wrong side of the split.
-/

#doc (Manual) "Hex" =>
%%%
authors := ["The hex project"]
shortTitle := "hex"
%%%

`hex` is executable computer algebra for Lean 4: finite and number fields,
polynomial factorization, root isolation, and lattice reduction. The
computational core is Mathlib-free; theory companions state correspondence
contracts and, for mature libraries, supply their proofs.

{include 0 HexManual.Chapters.HexBasic}

{include 0 HexManual.Chapters.HexTruncatedSeries}

{include 0 HexManual.Chapters.HexArith}

{include 0 HexManual.Chapters.HexModular}

{include 0 HexManual.Chapters.HexPrimality}
{include 0 HexManual.Chapters.HexECPP}

{include 0 HexManual.Chapters.HexPoly}

{include 0 HexManual.Chapters.HexPolyFast}

{include 0 HexManual.Chapters.HexMvPoly}

{include 0 HexManual.Chapters.HexSparsePoly}

{include 0 HexManual.Chapters.HexModArith}

{include 0 HexManual.Chapters.HexPolyFp}

{include 0 HexManual.Chapters.HexPolyZ}

{include 0 HexManual.Chapters.HexGFqRing}

{include 0 HexManual.Chapters.HexHensel}

{include 0 HexManual.Chapters.HexRoots}

{include 0 HexManual.Chapters.HexRealRoots}

{include 0 HexManual.Chapters.HexRCF}

{include 0 HexManual.Chapters.HexMatrix}

{include 0 HexManual.Chapters.HexRowReduce}

{include 0 HexManual.Chapters.HexBerlekamp}

{include 0 HexManual.Chapters.HexGF2}

{include 0 HexManual.Chapters.HexGFqField}

{include 0 HexManual.Chapters.HexConway}

{include 0 HexManual.Chapters.HexGFq}

{include 0 HexManual.Chapters.HexDeterminant}

{include 0 HexManual.Chapters.HexBareiss}

{include 0 HexManual.Chapters.HexResultant}

{include 0 HexManual.Chapters.HexPolyZGcd}

{include 0 HexManual.Chapters.HexGramSchmidt}

{include 0 HexManual.Chapters.HexLLL}

{include 0 HexManual.Chapters.HexBerlekampZassenhaus}

{include 0 HexManual.Chapters.FactorTactics}

{include 0 HexManual.Chapters.HexNumberField}

{include 0 HexManual.Chapters.HexNumberFieldTower}

{include 0 HexManual.Chapters.HexPermGroup}

{include 0 HexManual.Chapters.HexGraphIso}

{include 0 HexManual.Chapters.NautyAlgorithm}

# Tutorials
%%%
tag := "tutorials"
%%%

The reference chapters above document each library on its own terms. The
tutorials here are application-first: each leads with a problem a reader
already cares about and shows the libraries carrying a recognizable
end-to-end workflow. Lean examples are checked by the manual build or their
linked conformance targets.

{include 2 HexManual.Tutorials.AESField}

{include 2 HexManual.Tutorials.AESModulus}

{include 2 HexManual.Tutorials.PrimeSplitting}

{include 2 HexManual.Tutorials.Coppersmith}

{include 2 HexManual.Tutorials.FieldPrimes}

{include 2 HexManual.Tutorials.RubiksCube}

# Draft sections for unreleased libraries
%%%
tag := "unreleased"
%%%

These libraries are still incubating in the
[`hex-dev`](https://github.com/kim-em/hex-dev) monorepo and have not been
split out for release yet, so their APIs may still change. They are grouped
here to keep the reference chapters above focused on the released libraries.

{include 2 HexManual.Chapters.HexPosDef}

{include 2 HexManual.Chapters.HexRealAlgebraic}

{include 2 HexManual.Chapters.HexRank}

{include 2 HexManual.Chapters.HexReflect}

{include 2 HexManual.Chapters.HexRealFormula}

{include 2 HexManual.Chapters.HexRationalFn}

{include 2 HexManual.Chapters.HexOrderedFn}

{include 2 HexManual.Chapters.HexSturm}

{include 2 HexManual.Chapters.HexSignDet}

{include 2 HexManual.Chapters.HexRealClosure}

{include 2 HexManual.Chapters.HexRealCoefficients}

{include 2 HexManual.Chapters.HexRealCoefficientsSamples}

{include 2 HexManual.Chapters.HexLatticeEnum}

{include 2 HexManual.Chapters.HexIntFactor}

{include 2 HexManual.Chapters.HexCharPoly}

{include 2 HexManual.Chapters.HexMvGcd}

{include 2 HexManual.Chapters.HexMvHensel}

{include 2 HexManual.Chapters.HexMvFactor}

{include 2 HexManual.Chapters.HexPolySmith}

{include 2 HexManual.Chapters.HexSmith}

{include 2 HexManual.Chapters.HexMinPoly}

{include 2 HexManual.Chapters.HexGroebner}

{include 2 HexManual.Chapters.HexVirtualSubst}

{include 2 HexManual.Chapters.HexCoverings}

{include 2 HexManual.Chapters.HexCAD}

{include 2 HexManual.Chapters.HexRealTactic}

{include 2 HexManual.Chapters.RealTacticLanguage}
