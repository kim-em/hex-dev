/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual
import HexRealClosure
import HexRealClosure.BaseHistoryTests
import HexRealClosureTheory.TowerRoots
import HexRealClosureTheory.RootCollection
import HexRealClosureTheory.ReconciledCatalog
import HexRealClosureTheory.ConstructedCatalog
import HexRealClosureTheory.SuppliedInverse

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "HexRealClosure: selected roots and algebraic towers" =>
%%%
tag := "hex-real-closure"
%%%

# Extending an ordered coefficient context

`HexRealClosure` computes roots and builds finite algebraic towers over
an ordered coefficient context. A root carries its selected embedding;
a value carries the immutable context in which its arithmetic is valid.
The library combines the polynomial kernels, {ref "hex-sturm"}[Sturm queries],
{ref "hex-sign-det"}[sign determination] and
{ref "hex-ordered-fn"}[ordered rational-function extensions].

Import `HexRealClosure` for the Mathlib-free computational API. The
`HexRealClosureTheory` umbrella supplies the base-model proofs and the tower
root and collection theorems below, from `HexRealClosureTheory.TowerRoots` and
`HexRealClosureTheory.RootCollection`.
The installed-catalog laws use `HexRealClosureTheory.ReconciledCatalog`;
constructed-history gathering uses `HexRealClosureTheory.ConstructedCatalog`.
The finite inverse laws use `HexRealClosureTheory.SuppliedInverse`.
Those semantic modules belong to the `HexQuerySemantics` Lake target under
`adapters/` in the development tree. They build in `hex-dev`, but are not
therefore available from a published companion. Both libraries are unreleased;
Tau Ceti belongs only to their Mathlib proof layer.

The API describes finite constructed extensions. It does not identify
raw polynomial quotients with fields, compute multivariate quantifier
elimination, or install an ordinary-real interpretation of a positive
infinitesimal. General finite ordinary-real realization and the full
end-to-end family contract have separate proof requirements.

# Real prefixes, infinitesimals and selected roots

A base starts with rational coefficients, may extend them with registered
real constants, and may then adjoin successive positive infinitesimals.
A real constant has a caller-supplied rational bound provider. Its progress
witnesses refer to the exact source formed from that provider and the
predecessor's bounds. Semantic validity requires containment, narrowing
widths and relative transcendence over the entire predecessor field.
No bundled provider for π or e is supplied.

{docstring Hex.RealClosure.BaseContext.RealContext.constant}

The real prefix ends before the first infinitesimal. The base chain has
no constructor adding a real constant after an infinitesimal. Algebraic
extensions then use validated selected-root descriptors over their actual
predecessor contexts.

```lean
open Hex Hex.RealClosure
namespace TowerBase

def registry : BaseContext.Registry :=
  fun _ => none

def rationals :=
  BaseContext.Context.real
    (BaseContext.RealContext.rational registry)

def infinitesimal := rationals.infinitesimal

def parent := Tower.Context.base infinitesimal

end TowerBase
```

A `Tower.Context` hides its concrete native coefficient carrier behind
{name}`Hex.RealClosure.Tower.Context.Value`. Use its total `sign`,
`compare` and `equal` operations. Representation equality is not the
criterion for mathematical equality of arbitrary selected-root values.
The semantic companion interprets the supplied operations in an ordered
field and reflects zero; it does not require injectivity of every stored
representative.

# Complete roots and original multiplicities

The generic root API takes a coefficient sign function and a literal
context. Under the companion's coefficient-model laws, it returns the
all-roots case exactly for zero, and a finite list otherwise. A nonzero
constant and a root-free polynomial give an empty finite list.

{docstring Hex.RealClosure.Roots.roots}

Zero extraction and Yun decomposition recover multiplicities from the
original polynomial, before sorting roots across factors. Entries retain
positive multiplicity labels. Squarefree decomposition is an internal
step: a repeated-root input is valid here, unlike a raw Sturm query head.

The following small example reuses the cases checked by the owner's
root-factor suite. The polynomial `X²(X-1)³` has two distinct roots with
multiplicities two and three:

```lean
namespace CompleteRoots

def x : DensePoly Rat :=
  DensePoly.ofCoeffs #[0, 1]

def labels : Option (List Nat) :=
  match Hex.RealClosure.Roots.roots
      (Sturm.orderSign : Rat → Int) (7 : Nat)
      (x * x * (x - 1) * (x - 1) * (x - 1)) with
  | .finite entries => some (entries.map (·.multiplicity))
  | .all | .error _ => none

#guard labels = some [2, 3]
#guard (match Hex.RealClosure.Roots.roots
    (Sturm.orderSign : Rat → Int)
    (7 : Nat) (0 : DensePoly Rat) with
  | .all => true
  | _ => false)

end CompleteRoots
```

The diagnostic operation {name}`Hex.RealClosure.Roots.roots?` exposes
internal producer errors for arbitrary coefficient operations. The ordinary
operation returns them as `.error`, so a failure outside the coefficient-model
laws is never mistaken for an all-roots or root-free answer. The tower and
rational conversions of the result print a diagnostic and return `.all` on
`.error`; the companion excludes that case under their interpretation laws.
The companion proves that the actual construction
succeeds under its interpretation laws; an example's successful output
cannot discharge that general obligation.

# Native root contexts and coefficient embeddings

{docstring Hex.RealClosure.Tower.Context.roots}

A native root is either a predecessor coefficient point or a selected
root in the child actually returned by adjoining its descriptor. Each
entry keeps the original multiplicity. A point stays in the parent;
a selected root stores the descriptor, child context and selected generator.

Use {name}`Hex.RealClosure.Tower.Root.context` and
{name}`Hex.RealClosure.Tower.Root.value` together. To enter that context,
map predecessor coefficients with {name}`Hex.RealClosure.Tower.Root.embed`.
{name}`Hex.RealClosure.Tower.Root.embedPoly` maps a polynomial's coefficients,
and {name}`Hex.RealClosure.Tower.Root.signAt` evaluates it at the stored root.
`Root.compare` compares roots of the shared input context while keeping
their different child ownership explicit. Its diagnostic panic fallback is
`.eq`; use {name}`Hex.RealClosure.Tower.Root.compare?` to retain errors.
The companion's model laws exclude this fallback.

{docstring Hex.RealClosure.Tower.Context.adjoin}

The low-level selected algebraic carrier represents a polynomial's value
at one root. Its defining polynomial may be reducible. The carrier stores zero canonically,
and every other element carries a checked nonzero sign. The companion derives
zero reflection from the predecessor laws with
{name}`Hex.RealClosure.Algebraic.Element.denote_eq_zero`, so `a ≠ 0` implies
a nonzero value. Nonzero values can still have several stored representatives. The quotient
by the whole defining polynomial need not be a field, so xgcd inversion
modulo that polynomial is insufficient. Inversion uses selected-root tests
and the appropriate cofactor. The semantic proofs justify the actual
operation rather than granting a field instance to raw representatives.

Clean monic definitions allow stored remainder reduction. Non-monic or
unclean definitions retain their raw policy; scaled pseudo-remainders
must not be substituted for value-preserving remainders. This policy changes
representation and costs, while the companion proves value preservation
for the transformations that actually apply.

# Checking a supplied inverse

A retained inverse can certify two different things. An
{name Hex.RealClosure.Algebraic.Packing.Inverse}`Inverse` record binds the
output's original polynomial to the native algorithm's actual candidate.
Its {name Hex.RealClosure.Algebraic.Packing.Inverse.native}`Inverse.native` theorem identifies
the packed output with the native inverse. A
{name Hex.RealClosure.Algebraic.Packing.Inverse.Equation}`Inverse.Equation` record instead
checks that a supplied output is an inverse at the selected root. It retains
the operand and checked signs of the operand and the residual
`operand · output - 1`. Those signs must be the operand's nonzero cached sign and zero.
This permits an inverse with a different polynomial representation.

{docstring Hex.RealClosure.Algebraic.Packing.Inverse.Equation.make?}

Use {name Hex.RealClosure.Algebraic.Packing.Inverse.Equation.readMemo?}`Inverse.Equation.readMemo?`
to obtain that record from an already checked sign graph. The reader binds
the operand, supplied output and selected root through the exact query slice;
it does not produce new sign evidence or compute an inverse candidate.
{name Hex.RealClosure.Algebraic.Packing.Inverse.Equation.make?_self}`Inverse.Equation.make?_self`
proves rechecking a retained record succeeds. An existing native inverse
record can be converted with
{name Hex.RealClosure.Algebraic.Packing.Inverse.toEquation}`Inverse.toEquation`, retaining
its operand and literal replay evidence.

The existing {name Hex.RealClosure.Algebraic.InverseFact}`InverseFact`
dictionaries and
{name Hex.RealClosure.Algebraic.Element.replayInverse}`Element.replayInverse`
and {name Hex.RealClosure.Algebraic.Element.replayQuotient}`Element.replayQuotient`
operations require the native record. A supplied equation proves a value
equation at the selected root, not equality of stored `Element` representatives,
and cannot replace that record in these operations.

The supplied-equation semantics have two useful interfaces.
{name Hex.RealClosure.Algebraic.Packing.Inverse.Equation.denote_inv}`Inverse.Equation.denote_inv`
proves the inverse law under a lawful predecessor interpretation into an
ordered real-closed field. For a reader justified only on reached coefficients,
{name Hex.RealClosure.Algebraic.Packing.Inverse.Equation.eval_inv}`Inverse.Equation.eval_inv`
instead uses zero and unit preservation, the reached product and subtraction
relations, and the two observed signs at a chosen point.

{name Hex.RealClosure.Algebraic.Packing.Inverse.Equation.atPoint}`Inverse.Equation.atPoint`
places the output and operand at the descriptor's shared finite selected
point in an ordered real-closed field. Its premises are zero and unit preservation, reached
descriptor data and
{name Hex.RealClosure.Algebraic.Packing.Inverse.Equation.Data}`Inverse.Equation.Data`.
The latter supplies the original packing's replay and subtraction relation,
the inverse equation's replay, and the reached product and subtraction
relations. The conclusion gives the original packing equation, the inverse
law and both cached signs at that same point. The stronger native record's
finite data converts with
{name Hex.RealClosure.Algebraic.Packing.Inverse.Data.toEquation}`Inverse.Data.toEquation`.
These interfaces require the caller to supply their semantic premises;
assembling them recursively through a whole tower remains a separate task.
Canonical zero uses {name Hex.RealClosure.Algebraic.Element.inv_zero}`Element.inv_zero`
and does not need a nonzero inverse record. Source-expression divisor guards
remain an obligation of the expression consumer.

The existing `InversePackingTests` runs both readers on monic and
non-monic reducible defining polynomials. It checks acceptance of a supplied alternate
inverse and rejection of a bad inverse, changed operand, wrong root domain,
out-of-range memo index and zero operand. These finite controls complement
the general conditional laws; they do not construct their semantic premises
for an arbitrary tower.

# Enlargement and live transport

Adding an infinitesimal below an existing algebraic suffix requires
rebuilding that suffix over the extended base. A descriptor, polynomial
or value from the old context does not automatically acquire the new binding.

{docstring Hex.RealClosure.Tower.Context.enlargeWithParameter?}

The result contains the actual conversion and its new parameter. Use
the returned conversion for old values; compose conversions explicitly
for later extensions. Its cached parameter uses the same reconstructed
suffix and does not trigger another reconstruction.

Consumers gathering several live values must include every required
owner, coefficient and root dependency. Preserving one selected value
is weaker than all-live preservation. The merged enlargement and
transport theorems have explicit source/target models and dependency
premises; they do not by themselves construct all arithmetic facts needed
for an arbitrary accepted serialized tower.

# Gathering owners into one context

A {name}`Hex.RealClosure.Tower.Live.Request` records the live operands
and root descriptors that must move together. Gathering retains each
requested owner's ancestry. Use {name}`Hex.RealClosure.Tower.Live.Request.gatherReconciled?`
with an explicit packed base: it gathers those owners, transports the
requested operands and revalidates the descriptors in one returned context.
The result retains both the original request and the checked conversions.
Its {name}`Hex.RealClosure.Tower.Live.Request.gatherReconciled?_shared` law
identifies the actual successful owner gather used by the live collection.

For a returned {name}`Hex.RealClosure.Tower.Live.Collection`, the original
request position determines the retained owner map.
{name}`Hex.RealClosure.Tower.Live.Collection.frame_transport` identifies the
transported frame at that same position;
{name}`Hex.RealClosure.Tower.Live.Collection.frame_values` and
{name}`Hex.RealClosure.Tower.Live.Collection.frame_polynomials` identify its
mapped values and polynomials.
{name}`Hex.RealClosure.Tower.Live.Collection.frame_descriptors` retains the
complete raw descriptors through that map, including heads, bounds,
derivative positions and signs. These equations concern the actual returned
collection. They do not construct an ordinary-real interpretation of its data.

This route permits different orders of registered provider keys. It preserves
the existing ordered conversion when one is available; otherwise it uses the
checked provider reconciliation. Key coverage and infinitesimal depth are
checked on both paths. The reordering fallback and catalog selection also
check key distinctness; on the ordered path, distinctness follows from the
target's realization. A matching key list alone does not supply the providers'
semantic laws.

For automatic base selection, use
{name}`Hex.RealClosure.Tower.Live.Request.gatherReconciledFrom?` with a
{name}`Hex.RealClosure.BaseContext.Catalog` of installed real prefixes.
This is the base-provider catalog, distinct from the tower-handle catalog
used to read stored values. The operation selects the first key-compatible
prefix in catalog order: the rational prefix comes first, then installed
prefixes from newest to oldest. It extends that prefix to the maximum
infinitesimal depth of the owners' bases and performs the checked live gather.
Later prefixes are not retried after gathering fails. It searches the supplied
catalog rather than creating a new joint real-provider field. `none` reports
failure of this gathering attempt.

The semantic laws require {name}`Hex.RealClosure.BaseContext.Catalog.Models`:
every installed prefix has some {name}`Hex.RealClosure.BaseContext.RealPrefix.Model`
of that exact prefix. This is a mathematical premise, not a runtime model check.
{name}`Hex.RealClosure.BaseContext.Catalog.Models.empty` supplies this law
for {name}`Hex.RealClosure.BaseContext.Catalog.empty`, whose only prefix is rational.
{name}`Hex.RealClosure.BaseContext.Catalog.Models.insert`
preserves it when the context of a supplied provider model is successfully installed.
Under this premise, {name}`Hex.RealClosure.Tower.Live.Request.gatherReconciledFrom?_success`
proves actual gathering success whenever an installed prefix contains every
owner's duplicate-free key list. The selected prefix need not be the particular
prefix used to establish that coverage. Thus a modeled catalog does not fail
to gather after selecting a compatible prefix.
{name}`Hex.RealClosure.Tower.Live.Request.gatherReconciledFrom?_history`
records an installed prefix, a provider model of it and a staged realization,
together with the common target, owner and cache model.
{name}`Hex.RealClosure.Tower.Live.Request.gatherReconciledFrom?_models`
gives the model-existence conclusion alone. The
{name}`Hex.RealClosure.Tower.Live.Request.gatherReconciledFrom?_realize` law
states a prefix/provider history together with an ordinary-real reader and
domain for the original and refreshed finite live inventories. Use its returned
history and reader together with their accompanying evidence. This is a scoped
reader conclusion, not an ordinary-real embedding of the whole infinitesimal
field. It also does not supply a recursive exporter for arbitrary serialized
tower evidence.

The existing examples are in the library's `BaseTests`, `ReconciledGatherTests`
and `ReconciledBaseTests`, and the semantic `ReconciledCatalogTests` and
`ReconciledEnlargementTests`. Their executable selection, gathering and
conditional provider-model theorems exercise different parts of this interface;
the success theorem above supplies the general producer guarantee.

# Constructing a provider history

When no installed prefix contains the needed provider keys, use
{name}`Hex.RealClosure.BaseContext.RealPrefix.extend?` with a starting prefix,
a requested key list and a reader supplying progress at each new predecessor.
The constructor skips keys already present. For a new key it calls the reader
at the prefix constructed so far, appends that provider and continues there.
A missing step returns `none`; it does not select an unrelated installed history.

{name}`Hex.RealClosure.BaseContext.RealPrefix.Ready` states that the reader
supplies progress along precisely this path, including skips of existing keys.
{name}`Hex.RealClosure.BaseContext.RealPrefix.extend?_isSome` characterizes
success by that condition. It does not require progress at every possible
registry history.

The two-stage fixture supplies the second packet at the newly constructed
first predecessor. The example uses the existing
{name}`Hex.RealClosure.BaseContext.HistoryTests.construct_two` proof:

```lean
namespace ConstructedHistory
open Hex.RealClosure.BaseContext
variable {registry : Registry}
variable (parent : RealPrefix registry)
variable (first second : ConstantKey)
variable (one : parent.Step first)
variable (two :
  (parent.append first one).Step second)

example
    (freshFirst : first ∉ parent.keys)
    (freshSecond :
      second ∉
        (parent.append first one).keys) :
    RealPrefix.extend?
      (HistoryTests.reader parent first
        second one two)
      parent [first, second] =
      some
        ((parent.append first one).append
          second two) :=
  HistoryTests.construct_two parent first
    second one two freshFirst freshSecond
end ConstructedHistory
```

These packets contain the registered provider's presence and erased sign and
approximation progress proofs. They do not by themselves interpret the provider
in the reals. The companion's
{name}`Hex.RealClosure.BaseContext.RealPrefix.Model.Valid` requires the caller
to prove containment and relative transcendence for each returned step over the
interpretation constructed so far. It requires no width bounds: the packet
already contains the search progress proofs.
{name}`Hex.RealClosure.BaseContext.RealPrefix.Model.progress` derives a packet
from containment, interval widths at most `δ` for every positive `δ`, and that
relative transcendence. A proof about the new constant over the rationals alone
cannot replace its premise over the whole predecessor field.

Starting with a provider model of the seed prefix and those step premises,
{name}`Hex.RealClosure.BaseContext.RealPrefix.Model.extend?_model` proves that
the actual returned prefix has a provider model, and
{name}`Hex.RealClosure.BaseContext.RealPrefix.Model.extend?_embedding` preserves
its predecessor interpretation. No model of a completed joint target is an input.
The existing `BaseHistoryTests` also cover duplicate-key reuse and rejection of
a missing second step. The semantic `HexRealClosureTheory.BaseHistoryTests`
contains `install_providers`, which derives readiness, validity and a staged
realization for its two-stage reader from containment, width and transcendence
at the two actual predecessors.

{name}`Hex.RealClosure.BaseContext.Catalog.construct?` retains the constructed
prefix and the returned catalog, which is unchanged if the path is already
installed. For live values,
{name}`Hex.RealClosure.Tower.Live.Request.gatherConstructed?` requests their
owners' provider keys, constructs that history, extends to their maximum
infinitesimal depth and runs the checked reconciliation. Use its returned
catalog for subsequent requests. If gathering fails, no construction packet is
returned; call `Catalog.construct?` separately to retain the history regardless
of that outcome. `HexRealClosureTheory.ConstructedCatalog`
provides {name}`Hex.RealClosure.Tower.Live.Request.gatherConstructed?_success`:
starting with a provider model of the seed prefix, path progress, path validity
and distinct keys in every owner's signature imply success. Coverage and the
depth bound follow from construction; those other conditions are hypotheses.

To reuse the installed-prefix selection laws, retain the catalog model invariant.
{name}`Hex.RealClosure.BaseContext.Catalog.Construction.models` proves it for
the returned catalog from the input catalog's `Catalog.Models` and the caller's
path validity.

This route constructs the real-provider prefix before the infinitesimal and
algebraic suffixes. Its staged interpretation and all-live gathering do not
establish general ordinary-real realization of arbitrary serialized tower
evidence or an ordinary-real embedding of the infinitesimal field.

# Exact stored data and exploration

Context-bound serialization records the ordered base signature, selected
descriptors and recursively encoded coefficients. This is reconstructible
data, not a decimal approximation of the selected root.

For a full signature,
{name}`Hex.RealClosure.Tower.Signature.codec_encode` identifies the encoded
structured literal and
{name}`Hex.RealClosure.Tower.Signature.codec_literal` restores the original
signature from that literal. This proves identity decoding, separately from
validation of the context and its selected roots.

{name}`Hex.RealClosure.Tower.Context.write` and
{name}`Hex.RealClosure.Tower.Context.read` use the exact whole-context binding.
{name}`Hex.RealClosure.Tower.Context.read_write` proves the value roundtrip;
{name}`Hex.RealClosure.Tower.Context.read_stale` proves rejection of a
different binding. Polynomial read/write has its own roundtrip theorem,
{name}`Hex.RealClosure.Tower.Context.readPoly_write`.

A {name}`Hex.RealClosure.Tower.Catalog` resolves previously installed
context handles before reading values. Unknown algebraic signatures reject;
the reader does not manufacture missing progress proofs or roots.
Hash lookup still checks the full literal binding. A successful payload
roundtrip is separate from mathematical certificate acceptance.

For a checked algebraic root,
{name}`Hex.RealClosure.Algebraic.RootReplay.readDescriptor_covered` restores the
same descriptor from its complete subject and encoded evidence. Its hypotheses
require the supplied readers to cover only the finite lists
{name}`Hex.RealClosure.Algebraic.RootReplay.coefficients` and
{name}`Hex.RealClosure.Algebraic.RootReplay.contexts`. These include every retained
graph entry and moment; their contexts equal the checked subject's context.
Partial predecessor readers are allowed, and hashing uses the caller's instances.
{name}`Hex.RealClosure.Algebraic.RootReplay.readDescriptor_tree` takes coverage
of {name}`Hex.RealClosure.Algebraic.RootReplay.treeCoefficients` and
{name}`Hex.RealClosure.Algebraic.RootReplay.treeContexts` instead, so coverage
can be proved from the original tree without evaluating hash-table lookups.
The byte theorem
{name}`Hex.RealClosure.Algebraic.RootReplay.decodeDescriptor_covered` takes the
graph-form inventories and lexical resource checks on the encoded subject and
evidence bytes.

For univariate exploration, {name}`Hex.RealClosure.Tower.Sample.family`
orders and deduplicates root handles before constructing sections and open
sectors. Sections and rays reuse their root's cached context; a bounded sector
collects only its two endpoint roots, and the root-free line stays in the input
context. This does not build a shared arithmetic context for the whole family.
{name}`Hex.RealClosure.Tower.Sample.partition` instead collects the ordered,
deduplicated boundaries in one native arithmetic context.
{name}`Hex.RealClosure.Tower.Sample.sector` is the checked sector request: it
accepts only adjacent boundaries of the complete family. Samples retain the coefficient inclusion
and requested sign order. Zero polynomials contribute no boundary, since
their sign is identically zero. The converse, that only zero produces `.all`,
requires the model laws. A diagnostic `.all` or `.eq` fallback would lose
boundaries or merge distinct ones. `Context.collect` also has a diagnostic
panic fallback to an empty collection, which would lose collected boundaries
and invalidate bounded sectors. Use {name}`Hex.RealClosure.Tower.Context.collect?`
to retain failure; {name}`Hex.RealClosure.Tower.Context.collect?_success`
excludes it under the common model laws. The family semantics require the
laws excluding each of these fallbacks. Cell membership,
coverage and sign constancy belong to the companion's family theorems;
a sample data structure alone does not prove these claims. This interface
does not provide full CAD or multivariate coverings.

# Original infinitesimal comparisons

The existing native `BasicConformance` examples cover all seven comparisons
from the recovered paper's `ex2.py`. For the first positive infinitesimal `ε`
they check `1 / ε > 10^28` and `(1 + ε) / (1 - ε) > 1`. For the selected
cube root `a` of `ε`, both `a > ε` and `a² > ε` hold, whereas `a⁴ > ε` is
false. A second positive infinitesimal `δ` satisfies `δ < ε` and `δ < ε^10`.

Adding `δ` enlarges the actual context containing the cube root. The example
retains the earlier square-root descriptor in the enlarged context. It
transports all seven computed cubic values, including the cube root, then
checks the transported equation and signs. The
[comparison record](https://github.com/kim-em/hex-dev/blob/main/reports/real-closure-original-ex2/README.md)
links the existing emitter, exact Z3 oracle and mutation controls. The original
`10^28` comparison is separate from the retained `10^27` regression.
These are conformance examples for native infinitesimal computation. They
neither assert the inequalities for every positive real choice of `ε` and `δ`
nor supply computational scaling evidence. The paper's introductory cases
using π still require their caller-supplied provider.

The library's `ExplorationTests` cover the remaining exploration examples over
`ℚ(ε)`. They check `1 / ε > n` for fixed integers of both signs and
`0 < ε < sqrt(ε) < 1` for the selected positive root of `X² - ε`. A second
infinitesimal `δ`, adjoined after that root, lies below the fixed powers
`ε^k` and `sqrt(ε)^k` for `k = 1, 2, 10, 50`. For the corrected paper
Example 3, `(εX² - 1)(εX³ - 1)` has the three simple roots `-v < u < v`,
where `u = ε^(-1/3)` and `v = ε^(-1/2)`. The signs of `P''' = 60ε²X² - 6ε` at
these roots are `1, -1, 1`, which separates the two positive roots.
`BasicConformance` emits the same Example 3 root descriptors for the exact Z3
oracle. The descriptors' normalized head is `P / ε²`, with coefficients `1/ε`,
and Z3 4.15.4 `MkRoots` misreads it. The oracle therefore checks that `ε²`
times the head is `P` and selects the roots of `P`.

# The Mathlib correspondence

{name}`Hex.RealClosure.Tower.Model` interprets one native context in a
field with a linear order, binding zero reflection, arithmetic and sign.
The root theorems additionally require ordered-ring laws and real closedness.
The `TowerRoots` development import supplies `Model` and its constructors.
Models are built from lawful base interpretations with
{name}`Hex.RealClosure.Tower.Model.base` and extended at selected roots with
{name}`Hex.RealClosure.Tower.Model.adjoin`. Their hypotheses bind the actual
operations and selected embeddings. A model is a mathematical consumer
hypothesis, not a runtime root-constructor argument.

{docstring Hex.RealClosure.Tower.Context.roots_spec}

{name}`Hex.RealClosure.Tower.Context.roots_all` characterizes the zero
polynomial; {name}`Hex.RealClosure.Tower.Context.roots?_success` proves
actual diagnostic success; {name}`Hex.RealClosure.Tower.Context.roots_sorted`
proves strict order of the returned native values. Their common model is
essential. It does not give an ordinary-real embedding of an infinitesimal.

This example reuses the downstream tower consumer's composition. Given
a nonzero interpreted polynomial, the actual native producer returns a
finite strictly sorted list; no successful-output premise is supplied.

```lean
open Hex.RealClosure.Tower
open HexPolyTheory.Interpret
namespace TowerCoverage

variable {registry : BaseContext.Registry}
variable {parent : Context registry}
variable {K : Type u}
variable [Field K] [LinearOrder K]
variable [DecidableEq K]
variable [IsStrictOrderedRing K]
variable [IsRealClosed K]

example (model : Model parent K)
    (p : DensePoly parent.Value)
    (nonzero : interpret model.value
      model.zero_iff p ≠ 0) :
    ∃ out, parent.roots p = .finite out ∧
      List.Pairwise (· < ·)
        (out.map (·.denote model)) := by
  cases returned : parent.roots p with
  | all =>
    exact False.elim (nonzero
      ((Context.roots_all model p).mp returned))
  | finite out =>
    exact ⟨out, rfl,
      Context.roots_sorted model p returned⟩

end TowerCoverage
```

For rational input, {name}`Hex.RealClosure.Trivial.Rational.roots`
converts generic roots to the independent real-algebraic carrier, retaining
the all-roots case, order and multiplicities. This is an agreement and
differential-testing route, not the fastest entry point: generic isolation
and canonical conversion have separate costs. Use the real-algebraic
backend directly when that conversion is unnecessary.

Ordinary-real tactic proofs belong to the existing real-coefficient `rcf`
adapter and its {ref "hex-rcf"}[manual]. Its source-expression guards,
selected embeddings and accepted-certificate realization remain separate
from the root-model hypotheses here. Existing owner Lean tests and conformance
cover non-monic definitions,
reducible inversion, nested roots, stale evidence and transport. Transport
controls include small executable build-time guards. The deep four-level
fixture is type-checked; its execution is outside routine CI. Exact
Z3/python-flint oracles separately check the emitted arithmetic and root
fixtures. Retained tower and clean/eager
measurements supply computational evidence; these examples and theorem
applications do not replace it.

# Joint ordinary-real witnesses for a finite tower

A finite set of guards can hold at chosen real coordinates even though a
positive infinitesimal field has no order-preserving embedding into the reals.
The interpretation and coordinates must work together for the original
coefficient data, selected roots and arithmetic records.

The existing nested fixture starts over two successive infinitesimals `ε`
and `δ`. It selects a root `α` of `X - (ε + δ)`, then the positive selected
root of `Y² - α`. Its exported theorem `GuardJointPublic.exists_points` gives
one interpretation of the requested coefficient data and two real coordinates.
The coefficient interpretation is a ring homomorphism on a subring containing
the required finite inventory.
At those same witnesses it retains the ordered coefficient agreement,
inherited provider values, both packing/sign/inverse inventories, every
original guard and the computed native product.

The ordinary-import consumer
[`GuardJointUse.coordinates`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/GuardJointUse.lean)
extracts those witnesses and proves both original defining-polynomial equations
and the native square equation at them. See that checked consumer and its
[joint realization record](https://github.com/kim-em/hex-dev/blob/main/reports/real-closure-joint-replay.md)
links the full proposition and the independent body/dependency audit. The audit
checks the permitted standard-three axiom closure and excludes the older
cached operand and whole-field reference construction.

This experiment-tree fixture is checked locally. Routine CI builds its shared
auditor and small controls, and the fixture is not part of a published library.

This is a fixed two-level example. The general recursive exporter for
arbitrary interleaved live collections, direct `Sample.realizeReplay`, strict
compiled rejection of missing inventories and the specified tower performance
evidence remain separate requirements. The ordinary-real tactic interface and
its examples remain in the {ref "hex-rcf"}[real-coefficient `rcf` manual].
