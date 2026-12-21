/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual
-- CallerBounds supplies global example registrations used by these examples.
import HexManual.Chapters.HexRCF.CallerBounds
import HexManual.Chapters.HexRCF.NativeSamples
import HexManual.Chapters.HexRCF.NativeSources
import HexManual.Chapters.HexRCF.CellReplay
import HexManual.Chapters.HexRCF.AlgebraicCells
import HexManual.Chapters.HexRCF.RootQuote
import HexManual.Chapters.HexRCF.RootTableQuote

import HexRCF
import HexRealCoefficientsSamples
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import HexRealClosure
import HexSignDet
import HexSignDetTheory.SelectedProducer
import HexSignDetTheory.CompletionProducer
import HexSignDetTheory.TableProducer
import HexSignDetTheory.ReencodingProducer
import HexSignDetTheory.ReencodingRefinement
import HexSignDetTheory.ThomReencoding
import HexSignDetTheory.ThomRoots
import HexRationalFn
import HexOrderedFn.Infinitesimal
import HexSignDetTheory.ComparisonProducer
import HexSignDetTheory.Convert
import HexRealAlgebraicTheory.FieldSign
import HexRealClosureTheory.LocalSample
import HexRealClosureTheory.NativeRealization

import HexSignDetTheory.QueryHandle

import HexSignDetTheory.RootList

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "HexRealCoefficientsSamples: tower samples for closed real coefficients" =>
%%%
tag := "hex-real-coefficients-samples"
%%%

The unreleased library `HexRealCoefficientsSamples` (source under `adapters/`, built in
CI) holds the development for using the samples of real-closure towers inside `rcf`:
tower cell decompositions, native sample, source and selection searches, packet replays
and their kernel quotations, and the one-infinitesimal realization. No `rcf` handler
reaches it; the coefficient handlers of {ref "hex-rcf"}[HexRCF] use number fields and
registered enclosures instead. Import `HexRealCoefficientsSamples` to use these
interfaces.

# Ordinary samples over a selected field
%%%
tag := "hex-rcf-native-samples"
%%%

The native tower API can find roots and choose ordinary real samples over an
already selected algebraic coefficient field. Start with a checked
{name}`Hex.SignDet.Descriptor`; its polynomial, interval and derivative signs
fix the selected root. {name}`Hex.RealClosure.Tower.Model.base` interprets the
rational base, and {name}`Hex.RealClosure.Tower.Model.adjoin` preserves that selection in the child field.
This real interpretation is used in correctness proofs; compiled arithmetic
uses the owner's native stored values.

{name}`Hex.RCF.RealCoefficients.RepresentationSpecialize.prepare` substitutes
those values into the shared formula syntax using their actual arithmetic.
It groups terms by the bound-variable exponent after evaluating coefficient
coordinates directly. Its
{name}`Hex.RCF.RealCoefficients.RepresentationSpecialize.prepare_eval` law
needs arithmetic preservation and zero reflection;
{name}`Hex.RCF.RealCoefficients.RepresentationSpecialize.prepare_degrees`
needs zero reflection alone. These permit unequal stored nonzero expressions
with the same real value. They retain repeated atoms, cancelled zero polynomials and
the two atoms describing a half-open domain. No field instance on native
stored expressions is required.

For example, the following API input describes `X² = α` in `(1, 2]`, with
`α` the fixed selected generator. The repeated square has the same roots.

```lean
open Hex Hex.RealClosure Hex.RealClosure.Tower
open Hex.RCF.RealCoefficients

def sampleRegistry : BaseContext.Registry := fun _ => none
abbrev sampleBase :=
  Context.base (BaseContext.rational sampleRegistry)

noncomputable def sampleReal : Model sampleBase ℝ :=
  Model.base (BaseContext.rational sampleRegistry)
    (Rat.castHom ℝ) ratSign

def sampleFormula : Hex.RealFormula.QF 2 :=
  let x : Hex.RealFormula.Poly 2 := MvPoly.X 1
  let q := x ^ 2 - MvPoly.X 0
  .and (.atom ⟨q, .eq⟩) (.and (.atom ⟨q ^ 2, .ge⟩)
    (.and (.atom ⟨1 - x, .lt⟩) (.atom ⟨x - 2, .le⟩)))

abbrev SampleSelection :=
  Hex.SignDet.Descriptor sampleBase.Value
    Tower.Signature sampleBase.sign sampleBase.signature

example (d : SampleSelection) (x : ℝ) :
    let field := sampleBase.adjoin d
    let realModel := sampleReal.adjoin d
    let values := fun _ : Fin 1 => field.generator
    let prepared := RepresentationSpecialize.prepare
      values sampleFormula
    prepared.map (RepresentationSpecialize.evaluate
      realModel.value realModel.zero_iff x) =
      sampleFormula.polys.map (fun q => q.eval
        (Hex.RealFormula.append
          (fun i => realModel.value (values i)) x)) := by
  dsimp only
  exact RepresentationSpecialize.prepare_eval _ _
    (sampleReal.adjoin d).one (sampleReal.adjoin d).add
    (sampleReal.adjoin d).mul (sampleReal.adjoin d).nat
    (sampleReal.adjoin d).neg _ sampleFormula x
```

{name}`Hex.RealClosure.Tower.Sample.family` takes the specialized polynomial
list. {name}`Hex.RealClosure.Tower.Sample.Family.cells_unique` places every
real point in exactly one section or sector, and
{name}`Hex.RealClosure.Tower.Sample.Family.cell_signs` gives every polynomial's sign at that
same point. Each sector has an ordinary sample in its own compatible context;
{name}`Hex.RealClosure.Tower.Sample.Family.sector_signs` proves the entire sign vector throughout that sector. Here is
the direct same-point conclusion for any family interpreted in `ℝ`:

```lean
example {registry : BaseContext.Registry}
    {parent : Context registry}
    {polynomials : List parent.Poly}
    (family : Tower.Sample.Family parent polynomials)
    (original : Model parent ℝ)
    (sample : Tower.Sample parent)
    (present : sample ∈ family.sectors) :
    ∃ realization : Conversion.Model sample.input original,
      sample.cell.Mem realization.target
        (realization.target.value sample.value) ∧
      sample.signs polynomials = polynomials.map (fun p =>
        (SignType.sign
          ((HexPolyTheory.Interpret.interpret
            original.value original.zero_iff p).eval
              (realization.target.value sample.value))
          : Int)) := by
  obtain ⟨realization, checked, signs⟩ :=
    family.sector_signs original sample present
  have inside := (Cell.contains_correct realization.target
    sample.cell sample.value).mp checked
  exact ⟨realization, inside, signs _ inside⟩
```

Root sections use their selected boundary as the real witness.
{name}`Hex.RealClosure.Tower.Sample.Family.sections_correct` checks all signs
at that boundary, with the original coefficient interpretation fixed:

```lean
example {registry : BaseContext.Registry}
    {parent : Context registry}
    {polynomials : List parent.Poly}
    (family : Tower.Sample.Family parent polynomials)
    (original : Model parent ℝ)
    (sample : Tower.Sample parent)
    (present : sample ∈ family.sections) :
    ∃ root ∈ family.boundaries,
      sample = Tower.Sample.ofRoot root ∧
      sample.cell.contains sample.value = true ∧
      sample.signs polynomials = polynomials.map (fun p =>
        (SignType.sign
          ((HexPolyTheory.Interpret.interpret
            original.value original.zero_iff p).eval
              (root.denote original)) : Int)) := by
  exact family.sections_correct original sample present
```

The native root producer already provides complete coverage, multiplicities
and order through {name}`Hex.RealClosure.Tower.Context.roots_spec` and
{name}`Hex.RealClosure.Tower.Context.roots_sorted`. For the
positive selected √2 fixture, the four source atoms above have four distinct
boundaries, four sections and five sectors; the repeated polynomial adds no
extra boundary. The negative selected √2 control has only the two guard
boundaries and rejects the root equation everywhere. A separate mixed-input
control sends a literally duplicated atom, a zero atom and a leading-cancelled
polynomial through the native root/sample producer. The cancelled polynomial
adds a section at zero. Every cell sign and the strict/non-strict domain
relations are checked through the shared Boolean fold.
Another control uses the selected root of `(X² − 2)(X − 3)` in `(1, 2)`.
Its distinct stored expressions `α` and `α³/2` have zero difference; their
leading-term cancellation still produces the correct degree and every cell sign.

{name}`Hex.RCF.RealCoefficients.Samples.run` connects this native family to
the shared Boolean formula and its one real quantifier. It prepares the atom
list once, evaluates a complete sign row for each section or sector, and uses
the existing strict quantifier fold. The result is `some true` or `some false`
under an actual ordinary-real predecessor model. False is a diagnostic result.
{name}`Hex.RCF.RealCoefficients.Samples.run_spec` proves exactly the shared
{name}`Hex.RealFormula.Prenex.toProp` meaning at the fixed coefficient values:

```lean
example (d : SampleSelection) :
    let field := sampleBase.adjoin d
    let realModel := sampleReal.adjoin d
    let values := fun _ : Fin 1 => field.generator
    ∃ result,
      Samples.run values sampleFormula .existsReal =
        some result ∧
      (result = true ↔ ∃ x : ℝ,
        sampleFormula.toProp (Hex.RealFormula.append
          (fun i => realModel.value (values i)) x)) := by
  dsimp only
  exact Samples.run_spec (sampleReal.adjoin d)
    (fun _ : Fin 1 => (sampleBase.adjoin d).generator)
    sampleFormula .existsReal
```

All coefficient coordinates belong to one native parent context, and they
may be different values there. Independently constructed fields require
proved conversion into that common context first. The
{name}`Hex.RCF.RealCoefficients.Samples.section_formula` and
{name}`Hex.RCF.RealCoefficients.Samples.sector_formula` laws interpret the
whole Boolean formula at the same selected boundary or ordinary sector
point; {name}`Hex.RCF.RealCoefficients.Samples.cell_formula` applies throughout
the cell. These compose actual root coverage, cell membership and sign laws,
without adding them as unproved assumptions.

The compiled regressions distinguish positive and negative selected √2 in
`∀ x, x² + α > 0`, and swap two distinct coefficient coordinates to check
that their order changes the answer. They retain repeated/common roots,
zero and cancelled atoms, all six comparisons and Boolean operations, and
equal, reversed and half-open domains. Fresh modules check the public
semantics and its standard axiom inventory. These are correctness regressions;
no timing improvement is claimed for this composition.

For an existing {name}`Hex.RealAlgebraicNumber`,
{name}`Hex.RCF.RealCoefficients.NumberField.run` constructs the native parent context
with the owner's checked number-field factory. Its inputs are the original
{name}`Hex.QAdjoin` coordinates. The factory retains the generator's minimal
polynomial and selected real embedding; packing preserves that embedding.
{name}`Hex.RCF.RealCoefficients.NumberField.value_eq_ofField` identifies the
native interpretation with the frontend's existing
{name}`Hex.RCF.RealCoefficients.Coefficients.ofField` conversion. The following
public law covers every shared one-quantifier formula at those converted
original real values:

```lean
example (generator : Hex.RealAlgebraicNumber)
    (registry : Hex.RealClosure.BaseContext.Registry)
    (values : Fin n → Hex.QAdjoin generator.toAlgebraic)
    (formula : Hex.RealFormula.QF (n + 1))
    (quantifier : Hex.RealFormula.Quantifier) :
    ∃ result,
      NumberField.run generator registry values
          formula quantifier = some result ∧
      (result = true ↔
        (Hex.RealFormula.Prenex.quant quantifier
          (.matrix formula)).toProp
          (fun i => (Coefficients.ofField generator
            (values i)).toReal)) := by
  exact NumberField.run_coefficients generator registry
    values formula quantifier
```

The compiled API regressions select both roots of `X² − 2` and the positive
root of `X³ − 2`, then find further roots of `x² − α` over each original
number field. They test the complete conjunction with the squared atom
`(x² − α)² ≥ 0`, whose repeated roots are shared with `x² − α`, and the
half-open guards `1 < x` and `x ≤ 2`.
Positive √2 and the cube root return true; negative √2 returns false.
Further controls select all three roots of the totally real
cubic `X³ − 3X + 1`, a non-monic quadratic and a rational generator. They
compute the irrational coordinate `α² − α` in both conjugates of `X² − 2`,
swap the coordinate order, and compare a degree-two coordinate with its
negative in the cubic field. They cancel a leading term and retain zero atoms
and exact endpoint, equal and reversed domains. All six comparisons and both
quantifiers are exercised. The public correctness, totality and truth laws
have only the standard three axioms. These compiled controls are diagnostic
examples; they do not supply frozen certificates or quoted source proofs.
This API performs root production and does not complete generic replay or
frontend authentication for that backend. No timing improvement is claimed.

All coordinates supplied to this entry point belong to the same original
number field. Each `run` call constructs its presentation anew.
{name}`Hex.RCF.RealCoefficients.NumberField.runWith` reuses one checked
presentation across formulas; its
{name}`Hex.RCF.RealCoefficients.NumberField.runWith_spec` law preserves the
original selected coordinate values directly. A compiled control evaluates
both quantifiers over the same retained presentation.

Independently constructed contexts use checked maps that retain each original owner in input order;
repeated owners can reuse the same cached predecessor.
{name}`Hex.RCF.RealCoefficients.Gather.values` applies those maps to the ordered coefficient
coordinates. The explicit {name}`Hex.RealClosure.Tower.Shared.gather?` operation accepts a
caller-selected target. The following automatic entrypoint selects an installed target from the
catalog before applying the same maps. No new quotient-field representation or field instance on
stored expressions is introduced.

The following computation constructs √2 and √3 independently, gathers them,
and checks `∃ x, x² = √2 ∧ 1 < x ∧ x < √3`. Its variable roots are therefore
computed over the already gathered algebraic coefficient field. The catalog
contains its validated rational prefix; the automatic entrypoint selects the
shared base and gathers every original owner without a caller-selected target.

```lean
private def gatheredRoots : Bool := Id.run do
  let x : sampleBase.Poly := DensePoly.ofCoeffs #[0, 1]
  let raw := fun n =>
    ({context := sampleBase.signature,
      head := x * x - DensePoly.C n,
      lower := .finite 1, upper := .finite (1 + 1),
      indices := [], signs := []} :
        SignDet.RawDescriptor sampleBase.Value
          Tower.Signature)
  let some first := SignDet.Descriptor.validate
      sampleBase.sign sampleBase.signature
      (raw (1 + 1)) | return false
  let some second := SignDet.Descriptor.validate
      sampleBase.sign sampleBase.signature
      (raw (1 + 1 + 1)) | return false
  let a := sampleBase.adjoin first
  let b := sampleBase.adjoin second
  let owners := [a.context, b.context]
  let coefficients : (i : Fin owners.length) →
      (owners[i]).Value := by
    change (i : Fin 2) →
      ([a.context, b.context][i]).Value
    exact Fin.cases a.generator
      (Fin.cases b.generator (fun i => Fin.elim0 i))
  let v : Hex.RealFormula.Poly 3 := Hex.MvPoly.X 2
  let formula := Hex.RealFormula.QF.and
    (.atom ⟨v ^ 2 - Hex.MvPoly.X 0, .eq⟩)
    (.and (.atom ⟨v - 1, .gt⟩)
      (.atom ⟨v - Hex.MvPoly.X 1, .lt⟩))
  return Gather.runFrom?
    (BaseContext.Catalog.empty sampleRegistry)
    coefficients formula .existsReal == some true

#guard gatheredRoots
```

{name}`Hex.RCF.RealCoefficients.Gather.prepare_eval` proves the meaning of
every original atom after transport. {name}`Hex.RCF.RealCoefficients.Gather.run_spec`
relates native production to the shared quantified formula in the original
owner order. {name}`Hex.RCF.RealCoefficients.Gather.gather_subsequence` proves
actual gathering and decision production when each owner's registered keys form
an ordered subsequence of the supplied target's keys and its infinitesimal depth
does not exceed the target's. Thus an owner over `[β]` can enter a target over
`[α, β]`, retaining the same provider identity and version. Reordered or stale
keys do not satisfy this condition. The operation needs a provider realization
of the target and a real model of its base; it does not construct
a new registered base for incompatible owners or infer independence of named
constants. {name}`Hex.RCF.RealCoefficients.Gather.gather_spec` retains the
prefix-compatible API. For supplied source models,
{name}`Hex.RCF.RealCoefficients.Gather.run_original` requires their actual factory equations
at the target realization. These equations bind their values to the common model;
key compatibility alone does not identify an independently registered interpretation.
Their complete theorem axiom inventories use only the standard three
axioms. These laws do not treat the computed Boolean above as a proof of a
source goal. The compiled controls also distinguish the two selected roots of
`X² − 2`, reverse coefficient order, retain a repeated owner, and check zero
and leading-term cancellation. Empty collections retain the rational case.

{name Hex.RCF.RealCoefficients.Gather.runFrom?}`Gather.runFrom?` tries the rational prefix first,
then installed prefixes from newest to oldest, and retains coefficient order.
{name Hex.RCF.RealCoefficients.Gather.gather_catalog}`Gather.gather_catalog` proves gathering and
native decision production from authenticated models of admissible prefixes and compatible
original bases of depth zero. It infers no relative transcendence or global real model of
symbolic infinitesimals. {name Hex.RCF.RealCoefficients.Gather.runFrom?_original}`Gather.runFrom?_original`
preserves supplied owner-model values when each model is exactly the result of its factory
at the selected target realization. These equations are explicit premises; the theorem does
not identify an independently registered model from compatible keys alone.
An absent joint prefix yields no verdict. Controls cover conjugates, repeated owners,
cancellation, empty coefficients, actual one-provider version refusal and rational-first
selection. Parameterized `[β]` to `[α, β]` instances use the provider-induced owner interpretation;
they do not identify it with the independent source model. Correctness/refusal laws have exact
complete standard-axiom audits.

{name Hex.RCF.RealCoefficients.Gather.runReconciled?}`Gather.runReconciled?` also accepts checked
provider-key permutations through the owner's reconciled catalog. It retains the original
coordinate order and returns no verdict when a joint prefix is absent or a version is stale.
{name Hex.RCF.RealCoefficients.Gather.gather_reconciled}`Gather.gather_reconciled` derives gathering
and an ordinary-real native decision from actual models of the installed prefixes. All original
bases have depth zero; the reconstructed owner models come from the selected joint history.
Separate registrations do not supply a joint-transcendence premise.
{name Hex.RCF.RealCoefficients.Gather.gather_history}`Gather.gather_history` also retains the
selected provider, catalog membership and exact realization/reference-model identities.

The catalog regression `reversed` contrasts the two routes on an arbitrary algebraic suffix:
`[α, β]` entering `[β, α]` is rejected by the ordered route and admitted by the reconciled route.
It is conditional on a supplied joint provider model; this tranche constructs no two-key model.
Actual one-provider controls take the ordered fast path and execute true and false paired-root
sentences, stale-version refusal and rational-first empty selection. Literal two-key controls
check the reconciled metadata predicate and literal ordered sublist rejection, including duplicates.

{name Hex.RCF.RealCoefficients.Gather.runReconciled?_original}`Gather.runReconciled?_original`
preserves separately authenticated original values when their models equal the reconciled
factory results. Those equations remain explicit; keys alone do not authenticate a source
expression. Neither route quotes frozen evidence or collects every original divisor guard.
A positive infinitesimal depth does not supply a faithful global model into ordinary reals.

{name Hex.RCF.RealCoefficients.InverseReplay.check}`InverseReplay.check` reads a supplied
closed-coefficient inverse equation from a checked memo. It preflights every supplied original
divisor and the requested operand before reading that equation. A zero divisor returns the
structured divisor error; missing or mismatched equation evidence returns the evidence error.
Neither case starts another solver. The caller still authenticates the source expressions and
retains the complete original guard list, including guards removed by cancellation.

The reader checks the operand and product-minus-one signs at the same selected root. Its
output need not be the native gcd algorithm's literal representative. Under an authenticated
ordinary-real predecessor model, {name Hex.RCF.RealCoefficients.InverseReplay.check_source}`check_source`
identifies the output with the inverse of the exact source coefficient and proves that source
nonzero. {name Hex.RCF.RealCoefficients.InverseReplay.check_domains}`check_domains` proves every supplied
guard nonzero at that same selected root. These are coefficient-source laws, not a complete
tactic certificate or a replacement for the native arithmetic dictionary's stronger equality.

The [frozen inverse regression](https://github.com/kim-em/hex-dev/blob/main/conformance/HexRCF/SelectedRoot/InverseReplay.lean)
checks a supplied packing whose original polynomial contains an additional copy of the defining
polynomial, reads its inverse equation and identifies its value with `(Real.sqrt 2)⁻¹`.
A Mathlib-free producer generates the literal scalar, packing and inverse graphs; the ordinary
kernel checks the stored data independently. The source and domain proofs use only the standard
three axioms. Zero guards take precedence over absent evidence; empty and out-of-range memos
return the evidence error. A changed operand is refused even with an otherwise valid memo;
a zero original guard is refused alongside valid evidence. Acceptance is checked with kernel
diagnostics rejecting native root/sign production. This finite example supplies no recursive
reached-data exporter.

For an ordered nonempty list of coefficients from one authenticated real prefix,
{name Hex.RCF.RealCoefficients.Gather.run_registered_many}`Gather.run_registered_many`
derives the selected target and the identity-factory equations and preserves each source index.
Every coordinate belongs to that prefix's base-field context.
{name Hex.RCF.RealCoefficients.Gather.run_registered}`Gather.run_registered`
is the singleton case. Empty owners retain the existing rational-first selection. The prefix must
be the only inserted nonrational entry; successful insertion already excludes
the empty rational key path. The
returned decision retains each coefficient's value in the caller's own
{name Hex.RealClosure.BaseContext.RealPrefix.Model}`RealPrefix.Model`. That model already carries
the actual provider interpretations and relative-transcendence/progress laws;
a bounded `rcf_constant` registration alone does not supply it.

The [registered conformance module](https://github.com/kim-em/hex-dev/blob/main/conformance/HexRCF/RegisteredGatherConformance.lean)
provides `guarded_root`, which
is a producer law using the sentence adapter's `RealFormula.guard` atoms for `(0, 2]`; one ordinary real square
root satisfies the equation and both guards. The `(2, 3]` producer law returns
false because both roots are excluded. Separate guard checks exclude the lower
endpoint and include the upper endpoint, with executable rational checks
covering a fractional lower bound. These do not exercise the real-coefficient
source reifier's `Set.Ioc` lowering.

The same module proves production laws for
the ordered pair `(L, L⁻¹)`, where `L = liouvilleNumber 2`: the shared equations
`x² = L` and `x² L⁻¹ = 1` have a root above `1`, whereas exchanging the coordinates
makes the sentence false. A standalone repeated-root polynomial retains the same
guarded roots; its square cannot be negative. Catalog controls also execute these
paired and repeated-root searches. These are native producer laws and compiled
controls, not quoted frozen evidence.

`Samples.run` performs production, including root finding. Its Boolean output
is not frozen certificate evidence. Turning it into a source-goal tactic
proof still requires checked literal context/root/sign data, exact source
coefficient identities and every original divisor guard. Its real-model
hypothesis does not supply a global real interpretation of symbolic
infinitesimals or discharge their required finite joint realization.

The owner already provides a native finite-sign realization law in
`HexRealClosureTheory.NativeRealization`.
{name Hex.RealClosure.Tower.Context.realize_values}`Context.realize_values` takes the actual provider
history at the context's stored origin and one finite list of values. It supplies
one ordinary reader preserving all requested signs together, arithmetic on its
closed domain, and inherited fixed real coefficients. This applies through the
stored nested root suffix and successive native infinitesimals. Its partial
domain does not assert a field embedding of symbolic infinitesimals into ℝ.

This direct API example realizes both operands, their sum and their product
with the same reader:

```lean
open Hex.RealClosure in
example {registry : BaseContext.Registry}
    (context : Tower.Context registry)
    (following :
      context.origin.base.Realization)
    (a b : context.Value) :
    ∃ x y : ℝ,
      (SignType.sign x : Int) =
        context.sign a ∧
      (SignType.sign y : Int) =
        context.sign b ∧
      (SignType.sign (x + y) : Int) =
        context.sign (a + b) ∧
      (SignType.sign (x * y) : Int) =
        context.sign (a * b) := by
  obtain ⟨read, domain, closed, finite, _⟩ :=
    context.realize_values following
      [a, b, a + b, a * b]
  have left := finite a (by simp)
  have right := finite b (by simp)
  refine ⟨read a, read b,
    left.2, right.2, ?_, ?_⟩
  · rw [← closed.read_add a b
      left.1 right.1]
    exact (finite (a + b) (by simp)).2
  · rw [← closed.read_mul a b
      left.1 right.1]
    exact (finite (a * b) (by simp)).2
```

A standalone point evaluator connects this law to the shared formula in
{name Hex.RCF.RealCoefficients.NativeFormula.row_real}`NativeFormula.row_real`.
It requests every coordinate and atom value together, retaining repeated atoms
and domain guards. Integer coefficients use the native casts and subtraction;
the reader preserves each reached term on its closed domain.
{name Hex.RCF.RealCoefficients.NativeFormula.exists_real}`NativeFormula.exists_real`
turns a true point row into one ordinary witness. Each fixed coefficient needs
its explicit inherited-base real-value proof. This does not automatically fix
an arbitrary algebraic suffix value to a requested real conjugate.
{name Hex.RCF.RealCoefficients.NativeFormula.not_forall}`NativeFormula.not_forall`
uses a false point row for a real counterexample to a universal statement;
a false point alone does not refute an existential sentence.

The [native formula regressions](../../conformance/HexRCF/NativeFormulaConformance.lean)
check a positive infinitesimal sample jointly in `0 < x < 1`, with the fixed
coefficient `2` in `2 < 2 + x < 3`, and a false universal `∀ x, x = 0`.
The same fixture also constructs two successive native infinitesimals and
realizes `0 < b`, `b < a²`, `0 < a`, `a < 1` with one ordinary reader. The
nonlinear relation uses both levels together. These are internal finite values;
the source-goal frontend retains its one-variable contract.
The proofs consume this API and the ordinary kernel audits their complete axiom
dependencies. These are direct native API examples; the source-goal `rcf`
handler still needs frozen certificate assembly to consume this surface.
`Samples.run` and `Tower.Sample.signs` use specialization and do not emit this
standalone evaluator's rows; their equivalence is not established here.

The specialization used by native samples has a corresponding partial-reader
law in {name Hex.RCF.RealCoefficients.NativeSpecialize.eval_read}`NativeSpecialize.eval_read`.
It follows coefficient grouping, dense polynomial addition and Horner evaluation
without requiring zero reflection on the reader or field laws on raw values.
{name Hex.RCF.RealCoefficients.NativeSpecialize.row_real}`NativeSpecialize.row_real`
requests every specialized atom result, the coefficient coordinates, the sample
and all supplied original divisor operands together. Leading-coefficient signs
also establish normalized sizes (hence degrees) at the reader coefficient
coordinates. The
domain-relative negation law is available for further source evaluation. Each sign belongs to that
same reader; repeated and domain-guard atoms retain their source order.

{name Hex.RCF.RealCoefficients.NativeSpecialize.true_real}`NativeSpecialize.true_real`
uses a computed true row and strict nonzero signs for the original divisors.
It returns the source matrix at the ordinary sample, the real nonvanishing of
those divisors, and the inherited coefficient identities. For example, its
[native specialization regressions](../../conformance/HexRCF/NativeSpecializeConformance.lean)
realize the four affine inequalities above together with `2 - x ≠ 0`. They also
check false universal rows with and without a fixed coefficient and the nonlinear relation between successive
infinitesimals. The degree regression checks zero and constant polynomials and
a quadratic term cancelled by specializing the fixed coefficient to 2; the
remaining polynomial has degree 1 at the same real reader. Normalized sizes
`[1, 0, 2]` distinguish the constant from zero. Another case retains a quadratic
leading coefficient that is a native infinitesimal, using its realized nonzero
sign. The true-row API retains source sizes at the original coefficient
coordinates. The infinitesimal test retains a positive reader coordinate,
its domain membership and its actual negation. Point proofs consume
the computed specialized row and the realization API, and the degree proof
consumes the computed native degrees. All have complete ordinary-kernel axiom
audits.

The provider history is an actual mathematical realization package; a bounded
`rcf_constant` registration alone does not construct it. Frozen tactic replay
still needs checked literal context/root/sign records, the complete reached
arithmetic dependencies, exact source identities and all original guards.
Executable all-live enlargement assembly and its frozen acceptance interfaces
remain owner obligations. Native gathering, cache/model transport and the
native finite-sign realization theorem are available; constructing the checked
inputs that connect them to general frozen source-goal replay remains incomplete.

{include 1 HexManual.Chapters.HexRCF.NativeSamples}

{include 1 HexManual.Chapters.HexRCF.NativeSources}

{include 1 HexManual.Chapters.HexRCF.CellReplay}

{include 1 HexManual.Chapters.HexRCF.AlgebraicCells}

# Ordinary witnesses from one infinitesimal replay
%%%
tag := "hex-rcf-infinitesimal-replay"
%%%

Internal sample data can contain one infinitesimal without treating it as a
real number. {name}`Hex.RCF.RealCoefficients.Realization.queries` specializes
every shared source atom in the fixed coefficient field and lifts its
coefficients as constant rational functions. It retains atom order, repeated
atoms and domain guards. {name}`Hex.RCF.RealCoefficients.Realization.signs`
proves that specialization at one ordinary parameter gives exactly the source
sign vector at one ordinary real point.

{name}`Hex.RCF.RealCoefficients.Realization.exists_real` combines an accepted
literal BKR replay, a complete sign row of positive count and a true shared
Boolean formula. The fixed coefficient field must already have its supplied ordered
embedding into ℝ. The owner's finite realization law supplies one positive
ordinary parameter and one root satisfying all recorded signs together:

```lean
open Hex Hex.RCF.RealCoefficients in
example {F : Type} [Field F] [DecidableEq F]
    [LinearOrder F] [IsStrictOrderedRing F]
    (embedding : F →+* ℝ) (ordered : StrictMono embedding)
    (values : Fin n → F)
    (formula : Hex.RealFormula.QF (n + 1))
    (p : DensePoly (RationalFn F))
    (a b : Endpoint (RationalFn F))
    (r : SignDet.Replay (RationalFn F) Nat)
    (accepted : r.check
      (OrderedFn.Infinitesimal.sign OrderedFn.orderSign)
      7 p a b (Realization.queries values formula) = true)
    (condition : List Int)
    (positive : 0 < (r.table accepted).count condition)
    (truth :
      Samples.Row.eval formula condition = some true) :
    ∃ x : ℝ, formula.toProp (Hex.RealFormula.append
      (fun i => embedding (values i)) x) :=
  Realization.exists_real embedding ordered 7 values formula
    p a b r accepted condition positive truth
```

The conformance example freezes the root of `X − (1 + ε)` and the complete
source guard conjunction `1 < x ∧ x ≤ 2`. Its two BKR children certify the
ordered row `[1, −1]`; the ordinary-kernel proof concludes that an ordinary real
witness satisfies the whole conjunction. A changed context or coefficient,
omitted BKR children, a false row and a truncated row are rejected. The
Tarski root interval has its own open endpoints, while the source's half-open
upper bound remains an atom. No root producer or approximation callback
supplies the frozen certificates.

This is a direct semantic API. Frontend quotation still needs the authenticated
coefficient identities, every original divisor proof and the original-goal
reification equivalence. It does not reconstruct arbitrary tower contexts,
provide a global real embedding of an infinitesimal field, or realize nested
selected roots with successive infinitesimals. Those require the complete
joint owner realization interface.

# A frozen row at an ordinary selected root
%%%
tag := "hex-rcf-selected-row"
%%%

{name}`Hex.RCF.RealCoefficients.SelectedFormula.checkRow` checks one complete
ordered source-atom row at one selected ordinary real root. Supply the fixed
parent's faithful real model, the authenticated coefficients, every original
divisor, the shared formula, the selected-root context and a literal sign
packet. Divisors are checked before the packet. A packet must match the exact
root and ordered specialized polynomial keys; its graph checks the claimed
signs together at that root.

A true row supplies one ordinary witness:

```lean
open Hex Hex.RealClosure Hex.RCF.RealCoefficients in
example {registry : BaseContext.Registry}
    {parent : Tower.Context registry}
    (original : Tower.Model parent ℝ)
    (values : Fin n → parent.Value)
    (guards : List parent.Value)
    (formula : RealFormula.QF (n + 1))
    (context : Algebraic.Context parent.Value Tower.Signature
      parent.sign parent.signature)
    (packet : Algebraic.SignEvidence parent.Value Tower.Signature)
    (accepted : SelectedFormula.checkRow original values guards
      formula context packet = .ok true) :
    ∃ x : ℝ, formula.toProp (Samples.valuation original values x) :=
  SelectedFormula.row_sound original values guards formula context packet accepted
```

{name}`Hex.RCF.RealCoefficients.SelectedFormula.row_domains` proves nonzero
values for the supplied divisors. The frontend must still authenticate their
source identities and retain divisors erased by cancellation. A false row
supplies a counterexample at that point through
{name}`Hex.RCF.RealCoefficients.SelectedFormula.row_false`; it does not decide
that an existential sentence is false. Malformed evidence and incomplete
rows retain separate diagnostics.

The frozen regression constructs the positive root α of `X² − 2`, proves
that its original value is `Real.sqrt 2`, and constructs a further selected
root of `X² − α` on `(1, 2)`. Its shared formula retains the equation and both
strict bounds, with the checked joint row `[0, 1, −1]`. The fresh source proof
concludes `∃ x : ℝ, x² = Real.sqrt 2 ∧ 1 < x ∧ x < 2`. The existing `rcf`
example proves the same sentence through the independent polynomial-quotient
path; the frozen regression exercises the native selected-field representation.

The regression restores the upper descriptor from parsed literal data and
structural graph expansion with `Descriptor.ofChecked`. It supplies checked
predecessor operations for both specialization and replay. Kernel diagnostics
reject listed native sign/root producer unfolds during generated scalar,
upper-data parser, root, row and collected refusal checks. Parent construction
and separately elaborated source/codec controls receive ordinary kernel checks
outside that diagnostic guard; zero requests alone would not establish it. Wrong coefficients,
reversed keys, a forged sign with unchanged keys and graph, a crossed context,
a stale version and an original zero divisor are rejected. Missing arithmetic
intermediates stay unresolved rather than yielding a Boolean verdict.

Rebuilding the complete frozen conformance fixture with owner dependencies warm
took about 140 seconds on the recorded shared host; its largest child used
about 8.8 GiB RSS. These are ordinary build observations, not a scaling or
speedup claim. They include parsing, root and row quotation, refusals and audits.

This is an ordinary selected-root row API, conditional on the supplied faithful
parent model. It provides neither complete root coverage nor a generic frontend
certificate producer, universal sentence decision or nested infinitesimal
realization. Source reification and original-goal transport remain obligations
of a caller integrating the API.

A second frozen regression uses the owner's original-packing records for row
arithmetic. Each record binds its original polynomial, retained representative
and scalar sign to joint evidence for the representative and their difference
at the same selected root. A value-preserving reduction alone does not identify
the original request: a record for −2 cannot replace the requested record for
−α². The regression removes that record while retaining −2, and separately
removes an original zero and a nonzero constant. Each missing request stops
kernel replay before a Boolean verdict.

The fixture has 42 records captured from historical row collection and one
additional nonzero original
`X² − 2` that packs to canonical zero. All 43 records have named kernel-checked
laws tying them to the supplied scalar and joint packets. The complete literal
closure and actual acceptance proof bodies are audited. Replay uses zero
producer fuel; active kernel diagnostics separately exclude the listed native
producers. Source coefficients use authenticated `Element.restore`; the upper
descriptor and row packet still use checked scalar-fact inventories. This does not reconstruct
a general context catalog, prove full algebraic progress or make arbitrary
compiled dictionaries refuse on a missing record.

The byte entrypoints {name Hex.RCF.RealCoefficients.SelectedFormula.checkBytes}`checkBytes`
and {name Hex.RCF.RealCoefficients.SelectedFormula.checkBytesWith}`checkBytesWith` apply the
owner's byte/depth/integer-token limits, JSON parser and checked packet codec
before the same selected-root row check. All supplied original divisors are
checked before parsing, including malformed or zero-budget input.
The eight supplied arithmetic operations have the same checked equalities
as literal row replay.
The limits bound lexical decoding only. Compiled canonical arithmetic can run
native production, as can cached arithmetic on a fact miss; that cost is not
bounded by these limits. Decoding also depends on the supplied value codec.
The fixture uses the strict sign-fact codec. Its kernel proofs use the writer
and parser laws, without evaluating native production branches.

The result is `Except String (Except Replay.Error Bool)`. An outer error
retains the owner's decoding or authentication diagnostic unchanged, including
version, root-binding and stored-sign failures. Evidence rejection can occur
in either result layer. An inner replay error,
accepted true and accepted false stay distinct. Diagnostic strings never
choose another solver. {name Hex.RCF.RealCoefficients.SelectedFormula.bytes_sound}`bytes_sound`
gives one ordinary real witness;
{name Hex.RCF.RealCoefficients.SelectedFormula.bytes_false}`bytes_false` gives a
counterexample at the selected point, without deciding an existential
sentence false.

The byte regression uses the actual 38,990-byte encoding of the same frozen
row. A kernel proof binds its constructor bytes to the owner writer; an
independent lexical-limit proof and the owner's parser law recover the
checked packet. The fresh source proof concludes the same complete original
sentence. The byte data's entire definition closure is checked separately
from proof axioms and compiled refusal controls. This checks bytes for a
supplied immutable context; it does not reconstruct an arbitrary context
catalog or remove the row API's source and model obligations.

A further conformance example supplies a complete selected-root packet to an
empty catalog with its validated rational base. The 2,911-byte packet retains
the full predecessor α=√2 and selected upper root of `X² − α`. Kernel proofs
bind both constructor JSON and bytes to that root, reconstruct the original
parent through writer identities and owner round-trip laws, and prove the
same original existential statement at the returned
root's ordinary real interpretation. Compiled catalog controls check the valid
packet and reject a stale binding, the wrong root kind and a changed endpoint
with its old graph binding.
Separate kernel proofs check context-reader refusals, byte limits and truncation.
The 75 JSON and 21 byte definitions have complete constructor audits; actual
proof bodies separately exclude the listed root/sign producer definitions.

This checks one supplied root and its source statement. It does not establish root-set coverage, a
generic certificate producer or strict compiled catalog replay. The round-trip proofs do not
evaluate frame validation; compiled controls use the default codecs and adjunction, which retain
native paths. The proof uses the owner's leaf-encoding law rather than evaluating a native hash
function, and composes the byte parser before catalog reconstruction.

A retained Mathlib-free experiment at source
[d84cecf](https://github.com/kim-em/hex-dev/commit/d84cecfde40a2c2b09e55e8279793bcc98a3ae9f)
uses this one 2,911-byte packet.
Six alternating trial blocks retain eighteen samples, with host-specific median cumulative
costs of 44.080 μs for lexical bounds, 153.576 μs for parsing and 407.027 μs for default
catalog reconstruction. Native coefficient/adjunction paths remain. Preparation and proof
construction are excluded; no scaling, strict-replay or tactic-speedup claim follows.
Child memory includes startup and the harness.

{include 1 HexManual.Chapters.HexRCF.RootQuote}

{include 1 HexManual.Chapters.HexRCF.RootTableQuote}
