/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.CoefficientSignsConformance
public import HexRealClosureTheory.ConstantConformance
public import HexRealClosureTheory.ContextOperationsConformance
public import HexRealClosureTheory.ContextOperationsPublic
public import HexRealClosureTheory.KernelCheckerConformance
public import HexRealClosureTheory.KernelInfinitesimalConformance
public import HexRealClosureTheory.KernelIsolationConformance
public import HexRealClosureTheory.KernelTowerConformance
public import HexRealClosureTheory.KernelYunConformance
public import HexRealClosureTheory.NestedSignsConformance
public import HexRealClosureTheory.PackingConformance
public import HexRealClosureTheory.SignCodecConformance
public import HexRealClosureTheory.SignEvidenceConformance
public import HexRealClosureTheory.SignFactsConformance
public import HexRealClosureTheory.SignRequestsConformance

/-!
Companion conformance for `HexRealClosureTheory`: the `core` profile, collecting the
kernel-checked instances and negative checker regressions of its SPEC (§Conformance and
Phase-4 evidence) over the executable constructors, readers and checkers of `HexRealClosure`,
together with the library's own runtime, the `KernelReplay` metaprograms and the nested
`Sample` checker.

Two further fixture sets for that runtime are built by their own CI libraries and are not
imported here:

- `KernelReplay` entry points: `conformance/KernelReplay/` (library
  `HexRealClosureConformanceSupport`, lakefile.lean:2872, `ci: none`) reached through
  `conformance/KernelReplayTests/` (library `HexRealClosureReplayTests`, `ci: lib`,
  lakefile.lean:2878). `KernelReplay.ProofProbe` runs `assemble` with true, false and unproved
  outcomes, `collect` at fuel `0`, `1` and `2` with irrelevant, reordered, corrupt and
  incomplete suppliers, and `auditProof` and `kernelCheck` on rejected proofs;
  `KernelReplay.FiniteTowerProbe` and `KernelReplayTests.KindRouting` run `collectMany`, the
  latter with a wrongly routed answer; `KernelReplayTests.Helpers` checks `kernelWhnf`,
  `isConstructorForm`, `levelParamsOf`, `acceptKernel`, `kernelMissing?` and
  `missingBoundary` directly.
- The nested `Sample` checker: `adapters/HexRealClosureTheory/SampleExportTests.lean`
  (library `HexRealCoefficientsSamples`, `ci: lib`, lakefile.lean:1533), which runs
  `Sample.check?`, `Sample.Packing.build?`, `Nested.check?`, `Nested.export?` and
  `Nested.exportReconciled?` natively, with rejections of false claims and matched true-claim
  controls, and proves
  `export_holds` and `packed_holds`.

- **Oracle:** none. Expected values are hand-derived and every instance here is checked by
  the kernel (`decide +kernel` or a term from companion theorems) or by `#guard`. The Z3 and
  python-flint differential fixtures named in the SPEC belong to `HexRealClosure` and run
  under that library in `scripts/ci/run_oracles.sh` (the `real_closure_*` tuples, among them
  `real_closure_basic.py`, `real_closure_bounds.py`, `real_closure_deflation.py` and
  `real_closure_isolation.py`); they are not an oracle of this library.
- **Mode:** always for core.
- **Covered operations:**
  - `Yun.decompose`, `Yun.check` (`KernelYunConformance`)
  - `RawDescriptor.check`, `Descriptor.validate`, `Descriptor.build`
    (`KernelCheckerConformance`, `KernelInfinitesimalConformance`, `KernelTowerConformance`,
    `NestedSignsConformance`)
  - `checkSigns` and the `Dag` graph checks `check`, `validate?`, `validateCached?`,
    `select?` (`CoefficientSignsConformance`, `NestedSignsConformance`,
    `KernelCheckerConformance`)
  - `SignedRemainderChain.check`, `TarskiCertificate.checkEndpoints`
    (`KernelCheckerConformance`)
  - `Context.reduce`, `Context.canReduce`, `Context.signPoly`
    (`KernelCheckerConformance`, `CoefficientSignsConformance`, `PackingConformance`)
  - `Element.restore?`, `Element.ofPoly`, `Element.pack` and the cached arithmetic
    `Element.cachedAdd`, `cachedSub`, `cachedNatCast`, `cachedInv`
    (`CoefficientSignsConformance`, `PackingConformance`, `KernelCheckerConformance`,
    `NestedSignsConformance`)
  - `Element.inverseCandidate`, `Packing.Inverse.make?`, `Packing.Inverse.build?`,
    `Packing.Inverse.Equation.make?`, `Split.build?` (`PackingConformance`,
    `KernelTowerConformance`, `KernelCheckerConformance`)
  - `Context.roots` and `Element.sign` over infinitesimal bases
    (`KernelInfinitesimalConformance`)
  - `deflate?`, `Bisection.Mode.read?`, `Bounds.check`, `Bounds.height`, `Bounds.find?`,
    `Sample.family` cells, `OrderedFn.Oracle.sign?`, `RealPrefix.extend?`,
    `Context.readRootText!` with `Root.writeText` (`KernelIsolationConformance`,
    `ConstantConformance`)
  - `RealContext.constant` and its `approx`, `Catalog.readElement`
    (`ConstantConformance`)
  - `Element.signCodec`, `SignEvidence.codec`, `RootReplay.readDescriptor`,
    `SelectedSigns.readMemo?`, `SignFact.read`, `Context.readRequest?`
    (`SignCodecConformance`, `SignEvidenceConformance`, `SignFactsConformance`,
    `PackingConformance`, `SignRequestsConformance`)
  - `Context.rootCount` (`ContextOperationsConformance`, `ContextOperationsPublic`,
    `KernelTowerConformance`)
- **Covered properties:** each is asserted by a kernel-checked theorem (`decide +kernel`, a
  stronger elaboration-time check than `#guard`) or by `#guard`, in the modules cited above.
  - Yun results reconstruct their input with squarefree, pairwise coprime, sorted factors;
    swapped multiplicities, exchanged or unsorted factors, a non-squarefree factor, non-coprime
    factors, a zero unit and a false decomposition are rejected
  - a descriptor is accepted only when its interval endpoints are nonroots in strict order and
    its count certificate and remainder chains are true identities with positive scales
  - a selected-root replay is rejected when a realizable BKR row is omitted, the root choice
    is incompatible or the graph is cyclic
  - packing reduces a representative modulo a monic head and binds the cached sign to a
    checked replay; a nonmonic clean head disables reduction (`canReduce = false`, `reduce` is
    the identity); a stale sign is rejected
  - an inverse record binds the operand's native cofactor: the native `X/2` of `2X` at `1` is
    accepted, and the value-correct `1/2` is rejected although its replayed signs `[1, 0]`
    pass, by `Inverse.make?` and by `Inverse.build?`; a false inverse equation is rejected for
    every supplied sign evidence
  - a split is built only for an operand sharing a proper factor with the head and nonzero at
    the selected root, and re-encodes the target's Thom indices and signs
  - deflation divides exactly at a root and is refused at a nonroot and for zero; `Bounds.find?`
    returns the first dyadic candidate passing the strict Cauchy test, else the coefficient
    height when it passes the same test, and no bound for zero
  - written codecs read back to the same value; readers reject missing, mismatched or foreign
    evidence; `Codec.checkBytes` accepts the written kernel packet
  - `RealPrefix.extend?` returns the prefix for no new keys, reuses a key already present,
    appends a new key whose progress is supplied at its predecessor, and rejects a new key
    without supplied progress or without a registered provider
  - root text read back in its original predecessor denotes the same root
    (`Root.repr_denote`), and reads back as a point with the same value or, for the distinct
    texts of `±√2`, as a selected root with the same text
- **Covered edge cases:**
  - the zero polynomial and constants, zero roots and exact multiplicities, Yun with no degree
    drop, structural and semantic leading cancellation
  - `√ε > ε`, the integer inverse bound `1/ε > 10⁴⁰`, the infinite root `1/ε`, two
    infinitesimals, the close roots `ε` and `2ε`, and the third derivative and cube factor of
    Example 3
  - the reducible head `(X-1)(X+1)` at `1` and the split of `(X²-2)(X²-3)` at `√2`
  - constant, zero, repeated, mixed and double-root families for the cell kinds
  - the unregistered key `pi`, a provider whose sign attempt is inconclusive at fuel `6`
- **Not covered here:** the items the SPEC lists as having no kernel instance, with their
  native checks or the reason no runtime check exists (SPEC §Conformance and Phase-4
  evidence); `KernelReplay.registerFact`.
-/
