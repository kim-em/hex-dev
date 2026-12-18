# Phase-2 review: HexCoverings

- Source: kim-em/hex-dev `origin/main` @ `9486e4a75`
- Reviewer: independent reviewer agent (Opus; not the scaffolding author)
- Scope: `HexCoverings.lean`, `HexCoverings/*.lean` (17 files, ~4.8k lines), against
  `HexCoverings/SPEC/hex-coverings.md`, `HexCoveringsTheory/SPEC/hex-coverings-theory.md`,
  `SPEC/design-principles.md` §7, §8 and §11, and the `PLAN/Phase2.md` review questions.
  Read-only: nothing was built or run. Every claim below comes from reading the source and
  from grep.

Severity: **blocker** means it must be fixed or deleted before the Phase-2 token. **minor**
means a follow-up is acceptable.

## Summary of blockers

| # | Location | Issue |
|---|---|---|
| B1 | `HexCoverings/RootCount.lean:237-239` (`BPoly.evalAt`); same pattern at `HexCoverings/Sample.lean:212-216` (`termValue`) | Each term recomputes its powers from scratch with the linear `powZ`. That is Θ(d²) polynomial multiplications where homogenized Horner (or a shared power table) needs O(d). The code is on both the kernel replay path and the compiled `checkRefutationWithM` path. |

Everything else is minor.

---

## Q1. SPEC-declaration coverage

I checked every backticked identifier in the executable SPEC that names a HexCoverings
declaration by grepping for its definition.

**Present, with the stated shape:** `solve`, `solveM`, `solveEIO`, `search`, `Budget` (fields
`samplesPerLevel`, `degree`, `exportDegree`, `exportFuel`, `characterization`), `.full` and
`.covering`, `Sample.eval`, `specialize`, `realRootsZ`, `Poly.factors`, `Poly.psc`,
`ModelCert`, `checkModel` (with the `Kernel.Body` argument the theory SPEC uses),
`Cert.Cover`, `Cert.checkRefutation`, `Cert.RefutationCert`, `Covering.Cover`,
`Covering.Operator` (`.collins` and `.mcCallum`), `Covering.checkRefutation` (equal to
`checkRefutationWith .collins`, `Covering.lean:390`), `Covering.checkRefutationWith`,
`Covering.checkRefutationWithM`, `Covering.childOK`, `Covering.required`,
`Covering.requiredProjection`, `Covering.requiredMcProjection`, `Covering.mcCerts`,
`Covering.refutation φ cover budget op`, `Covering.refutationAuto`, `checkSector`,
`Hex.CAD.Cert.{mcProjection, lzProjection, primIn, ResCerts, replayDetSize, split, splitIn,
deriv}` (in `McCallum.lean`, under the SPEC-sanctioned `Hex.CAD.Cert` namespace),
`Chain.{check, Cert, Fp, certify, linearRes, resultant, checkFor, Witness.run, premWith,
subst}`, `Chain.Kron.{check, Point, maxBits}`, `Enclose.sign`. The theory names the SPEC
cites (`Chain.check_sound`, `Kron.check_start`, `start_psc`, `subst_start`, `P_substR`,
`Covering.projOK_certs`, `checkRefutationMc_sound`, `checkRefutationWith_sound(_not)`,
`PathGood`, `child_*`, `exists_assigned`, `McSpec`, `McGood`, `chain_bound`, `chain_lt`,
`PairOK`) all exist in `HexCoveringsTheory`. `Hex.Coverings.Tactic.nra` is at
`HexCoveringsTheory/Tactic.lean:357`.

**Mismatched or missing (all minor; they need SPEC or doc edits):**

- `hex-coverings.md:55-56` gives `solve` the outcomes `sat ModelCert`,
  `unsat RefutationCert` and `unknown Reason`. In the code (`Solve.lean:317-320`) the
  outcome is `unsat (op : Covering.Operator) (cert : Covering.RefutationCert)` and
  `unknown (reason : String)`. No `Reason` type exists. The operator argument is described
  later in the SPEC (l. 393), but the signature line was never updated.
- `Cover.certs` (`hex-coverings.md:381`, `Covering.lean:56`) is not a declaration.
  `Covering.Cover` is a mutual `inductive`, so `certs` is only a constructor argument of
  `Cover.mk` (`Covering.lean:103`) and has no accessor. Either add the accessor or stop
  writing it as a name.
- `hex-coverings.md:195` and `Sample.lean:128,162` say the sample polynomial `m` is
  "nonzero squarefree". `LiteralSample.check` (`Sample.lean:225-229`) does not check
  squarefreeness. The checker does not need it: Sturm–Tarski counts distinct roots, and an
  even-multiplicity root makes `Enclose.sign` return 0, which falls back to Tarski. The
  prose overstates the contract; drop "squarefree" or say it is not required.
- `HexSturm` is a declared dependency (`libraries.yml:692`, `hex-coverings.md:25`), but no
  HexCoverings file imports it. `README.md` also omits it. SPEC l. 241-244 claims replay
  uses hex-sturm's selected-root representation, but `RootCount.lean` uses its own
  signed-remainder `Chain`. That passage belongs to the deferred `CellCert` design, so it
  should say so, or the dependency should be dropped.
- `Projection.lean:264-266`: the `project` docstring says "normalized irreducible
  factors". `Basic.lean:103-104` says the factors "need not be irreducible", because only
  their products are checked. The docstring misrepresents the body.

**Deferred items (#11383).** The theory SPEC (`hex-coverings-theory.md:67-76`) lists
`checkCell_sound`/`CellCert` and `export_sound` as deferred to #11383. In the executable
SPEC only `checkCell_sound` carries the marker (`hex-coverings.md:281`). Three passages
still read as present-tense obligations of HexCoverings, with no deferral marker:

- the LRAT checker (l. 40-46);
- `export : SearchSample n → Budget → ExportOutcome n` / `export_sound` (l. 212-215);
- the whole "One cell explanation" `CellCert` section (l. 217-252).

None of them has a placeholder in Lean. A grep of `HexCoverings`, `HexCoveringsTheory`,
`HexCAD`, `HexCADTheory` and `HexRealTactic` finds no `CellCert`, `checkCell`, `clauseSem`,
`ExportOutcome`, `export_sound`, `SearchSample` or LRAT declaration. That is correct.
Severity minor: add "(deferred, #11383)" to those three passages.

## Q2. Placeholder audit

I grepped `HexCoverings/*.lean` and `HexCoverings.lean` for `scaffold`, `for now`,
`eventual`, `placeholder`, `Phase 1`, `bridge for`, `TODO`, `FIXME`, `sorry`, `axiom`,
`native_decide`, `@[extern]`, `implemented_by`, `unsafe` and `ofReduceBool`.

- `RefuteExport.lean:113`, `filler`: "A placeholder for unused witness fields." This is the
  only hit. It is not a data scaffold. `Chain.headLead` and `Step.nextLead` are documented
  as unused when the polynomial is `[]`, and `Fact.loSide` etc. are unused for a zero
  member. The checker never reads these fields on those branches (`RootCount.lean:319,333`).
  **minor**: reword the docstring, or make those fields `Option SignWitness` so no dummy
  witness has to be built.
- No `sorry`, `axiom`, `native_decide`, `@[extern]`, `implemented_by` or `ffi/` directory.
  The examples use `decide` / `decide +kernel` (`Chain.lean:427`, `Enclose.lean:104-108`).
- `partial def` at `Search.lean:88` (`Tree.size`) and `Search.lean:94` (`maxBoundary`).
  Both are statistics helpers, not on the kernel path. `maxBoundary` is dead code (see Q4).
  **minor.**
- Trivial returns:
  - `refutationM` with `n = 0` returns `.mk [] [] [] [] [0]` (`RefuteExport.lean:382`,
    `CoveringExport.lean:265`). This is fine: `checkRefutation(With)` ignores the
    certificate when `n == 0` and evaluates the constant atoms (`Refute.lean:356-358`,
    `Covering.lean:384-386`), and the docstrings say so.
  - `searchWithStatsM` with `n = 0` returns `.unsat []`. Also fine: at `n = 0` every atom
    has level 0, so `evalKM` never returns `.unknown`.
- Principle 8 fallbacks:
  - `Enclose.sign` (`Enclose.lean:86-98`) returns `0` both for "unsettled" and as a real
    sign value. It is safe because its only checker caller requires `sign != 0` first
    (`Sample.lean:240`), but the conflation is undocumented in the SPEC. `Option Int` would
    be cleaner. **minor.**
  - `cellSlots` uses `findIdx? … getD 0` (`Search.lean:270`).
  - `realRoots` maps `finite? = none` to `#[]` (`Lifting.lean:143-144`).
  - `Chain.mergeImpl`/`merge` with fuel 0 returns `p ++ q` (`Chain.lean:64,78`). The fuel
    `|p| + |q|` in `add` makes this branch unreachable.

  All of these are producer-side or invariant-unreachable, but none is classified in the
  SPEC as principle 8 requires. **minor.**

## Q3. Wrong shape and wrong complexity

**B1 (blocker): `BPoly.evalAt` and `termValue` recompute powers per term.**

- `RootCount.lean:237-239` computes `Σ_k p_k · powZ a k · powZ d (n-1-k)`, with `powZ`
  linear (`Sample.lean:195-198`). That is Θ(n²) `ZPoly` multiplications. Homogenized Horner
  (`v ← v·a + p_k·D`, `D ← D·d`) needs O(n). The SPEC prescribes homogenized integer Horner
  for this kind of endpoint sign (`hex-coverings.md:747-749`), and `Enclose.hom`
  (`Enclose.lean:32-34`) already does it.
- This is the checker path: `Fact.check` calls `signsAt` for every chain polynomial at
  `lo` and at `hi`, plus `atPoint` (`RootCount.lean:371-382`). It runs both in the kernel
  and compiled, inside `Covering.checkRefutationWithM` (through `Point.counts`).
- `Sample.lean:212-216` (`termValue`, used by `clearedSubst`, `specialize` and
  `checkSign`) has the same pattern: it recomputes `powZ aᵢ eᵢ` and `dᵢ^(Eᵢ-eᵢ)` for every
  term. A dense univariate member of degree E costs Θ(E²) multiplications, where a shared
  power table costs O(E).
- Caveat: the kernel's cache of reductions of identical closed terms (SPEC l. 572-574) may
  make the kernel path closer to linear. The compiled path is quadratic regardless. Fix by
  rewriting with Horner or a power table, and adjust the RootCount/Model theory lemmas, or
  record a paired measurement showing the kernel path is unaffected. Per project practice:
  benchmark, don't predict.

**Minor:**

- `RefuteExport.lean:188` (`factOf`) calls `rootsOver` afresh for every `(point, req)`
  pair. `exportCoverM` (`RefuteExport.lean:328-347` and `CoveringExport.lean:195-211`)
  builds a point for every chain endpoint and every child, each with all `reqs`. So the
  roots of the same polynomial over the same prefix are re-isolated O(#chain + #children)
  times per cover, and again at every depth for path members, even though `exportCoverM`
  has just computed `roots` for the family (`CoveringExport.lean:186-188`,
  `RefuteExport.lean:321`). Root isolation over an algebraic prefix is the dominant cost
  the SPEC measures (l. 470-479). Pass in the roots already computed, or cache them by
  (prefix, polynomial). The SPEC prescribes no caching, so this is perf only.
- `Search.lean:243-254` (`cellAroundM`, through `explainM`) and `Search.lean:415`
  (`atomConflictsM`) re-isolate the roots of the same justification polynomials over the
  same prefix `s` for every sample in the loop. The `.covering` branch then isolates the
  family once more (`Search.lean:496-498`). This is the same recompute pattern.
- Linear `pow` on non-scalar or small-exponent arguments: `Chain.pow` (`Chain.lean:211-213`,
  packed polynomials), `Kron.powI` (`Kron.lean:84-86`) and `LiteralSample.powZ`. Not
  flagged as wrong-complexity:
  - For polynomials under schoolbook multiplication, square-and-multiply is not
    asymptotically cheaper.
  - `powI`'s exponent is a degree drop δ, usually 1, and core `Int.pow` is linear too.
  - `Refute.powK` (`Refute.lean:177-186`) already uses squaring where exponents are
    factor multiplicities.
- Quadratic deduplication (`List.eraseDups`, `insertNew` with `xs ++ [p]`) in `collinsRaw`,
  `crossRaw` (`Projection.lean:183-200`), `Cert.projection` (`Refute.lean:215`),
  `Covering.cross`/`requiredProjection` (`Covering.lean:190-204`) and `mcProjection`
  (`McCallum.lean:167`). In the pure forms this is acceptable: they are the kernel-facing
  specifications, and the compiled search uses the hash-set `*M` twins, proved equal
  (`collinsRawM_id`, `crossRawM_id`, `eraseDupsOn_eq`). Not flagged.

**Checked and found to follow the SPEC:**

- **Laplace determinant** (`Poly.detSquare`, `Projection.lean:47`): SPEC-sanctioned
  (l. 590-608).
- **Collins projection:** reducta, `psc(r, r')`, all pairs (`DensePoly.collinsProjectionWith`).
- **Covering characterization (`required`, `Covering.lean:161-178`):** singletons of child
  members and defining polynomials; child–bound pairs, omitted by the count rule (a section
  omits the pair only when `q` has no root at all); consecutive distinct defining
  polynomials. All as SPEC l. 296-310.
- **Chain checker (`Chain.check`, `Chain.lean:354-364`):** bounds `2^16` on exponents and
  `2^15` on drops, rejection when `deg g = 0`, Brown's divisor and scale identities, as
  SPEC l. 611-623.
- **Kron checker (`Kron.lean:155-201`):** mixed radix, ℓ¹ norm bound, `maxBits` refusal,
  as SPEC l. 634-647.
- **`linearRes` / `subst`:** as SPEC l. 665-677.
- **`Enclose.sign`:** bisection by the sign of `m`, then the Taylor bound, as SPEC
  l. 202-210.
- **`rootsOver` / `realRootsZ` / `eliminantRoots`:** rational fast path; real roots
  isolated by irreducible factor with Sturm skip; ℚ(γ) sign route at a single irrational
  coordinate, as SPEC l. 449-468.
- **`mcCertsM` (`Covering.lean:268-283`):** the `replayDetSize` refusal matches SPEC
  l. 386-391. `refutationAutoM` falls back to Collins for the whole certificate, as
  specified.
- **`Prod.check`:** factors drawn from ancestor subfamilies only.
- **`checkCover`:** the projection is skipped at `k = 0` under Collins and McCallum's
  projection is still accepted there (`projOK`), as SPEC l. 370-373.
- **Not flagged (small spec gap, minor):** `primIn` (`McCallum.lean:124-128`) refuses any
  coefficient of degree above `replayDetSize / 2` in `x_j` *even when chain certificates
  are present*. SPEC l. 386-391 describes only the export-side `mcCerts` bound and says the
  checker does not bound the fallback. Either state this refusal in the SPEC or confine it
  to missing or rejected witnesses.

**No native numeric types.** No declaration mentions `UInt*`, `Float` or `Fin n` as a
data type, so the Nat round-trip question does not apply. `Chain`/`Kron` use `Nat.blt`,
`Nat.add`, `Nat.shiftLeft` and `Int.mul` directly, with `@[csimp]` twins of the
`Nat.rec`/`List.rec` kernel forms, per principle 11.

## Q4. Aliases, core duplicates, misleading names, long names

**Dead code** (no use anywhere in HexCoverings, HexCoveringsTheory, HexCAD, HexCADTheory,
HexRealTactic, conformance or bench; checked by grep). **minor**, but delete:

- `Search.lean:327`, `characterize`: also a stale duplicate of the `.full` branch inlined
  in `cover` (`Search.lean:486-513`).
- `Search.lean:257`, `cellAround`; `Search.lean:402`, `explain`; `Search.lean:434`,
  `atomConflicts`; `Search.lean:317`, `pruneCover`: tick-free wrappers that nothing calls.
- `Search.lean:94`, `maxBoundary`.
- `Basic.lean:116`, `factorsEIO`: its docstring says it exists for outside callers, but
  there are none. `nra` goes through `solveEIO`.
- `Basic.lean:263`, `FactorCache.valid_empty`: unused theorem.
- `Lifting.lean:117`, `nullified`: unused. The conformance identifier `nullified` is a
  local fixture name.

**One-line aliases of adjacent or nearby declarations (minor):**

- `RefuteExport.lean:208`: `abbrev toK := factOf.toK`, an alias of a `where`-helper in the
  same file. Hoist `toK` to a top-level def and drop the alias.
- `Projection.lean:47`, `Poly.detSquare := SubresultantMinor.det M`: an alias of an
  upstream declaration, kept as "the determinant parameter". Used in about ten places; it
  is tolerable as a named instantiation.
- `Sample.lean:191`, `LiteralSample.constZ := DensePoly.C c`.
- `RefuteExport.lean:41`, `red mQ a := a % mQ`.
- `McCallum.lean:26`, `abbrev Hex.CAD.Cert.KPoly := Hex.Coverings.KPoly`.

**Duplicate bodies (minor):**

- Three identical copies of the dense view with the main variable moved to front:
  `McCallum.lean:50-53` (`viewK`), `Covering.lean:182-184` (`view`), and inline in
  `Refute.lean:211-213` and `RefuteExport.lean:230-232`.
- `Model.lean:145-160` (`signWitness`) is `RefuteExport.lean:97-111` (`valueWitness`)
  applied to `clearedSubst s.coords f`.
- `Sample.lean:245-249` (`checkSign`) is `RootCount.lean:249-252` (`checkValue`) applied
  to `clearedSubst`.
- `Covering.checkSector` and `Cert.checkSector` differ only in how they look up a bound.
- `Covering.witness?` (`Covering.lean:242-260`) repeats the decision logic of
  `Chain.certifyM` (`Resultant.lean:177-201`).
- `RefuteExport.exportCoverM` and `CoveringExport.exportCoverM` share most of their bodies.

**Lemmas duplicating core.** `idRun_flatMapM` (`Basic.lean:128`) has no core counterpart
on this toolchain (v4.37.0-rc2 has `idRun_mapM` and `idRun_foldlM`, but no `flatMapM`
analogue). Not a duplicate.

**Names or signatures that misrepresent the body:**

- `RefuteExport.lean:265-284`, `prodOfM … (v : Nat)`: `v` is unused and silenced with
  `let _ := v` (l. 283). Drop the parameter. **minor.**
- `Projection.lean:264`, `project`: "irreducible" in the docstring (see Q1). **minor.**
- `Refute.lean:43`: "The soundness theorem, to be proved in the theory companion". It is
  already proved (`HexCoveringsTheory/Cover.lean:587`). Stale doc. **minor.**
- `Search.lean:142`: `_root_.Hex.RealFormula.Cmp.holds` is a declaration in an upstream
  library's namespace, defined downstream. It belongs in HexRealFormula, next to
  `Cmp.evalRat` (`HexRealFormula/Syntax.lean:34`). **minor.**

**Long names.** No HexCoverings declaration has five or more qualifiers. The longest are
`eraseDupsOnM.go_eq` and `requiredMcProjectionM`. Fine.

## Q5. DAG and imports

The imports used, outside HexCoverings itself, are: `HexRealFormula.{Syntax, Kernel}`,
`HexMvFactor.Factor`, `HexMvGcd.Divide`, `HexMvPoly.Structural`,
`HexResultant.{Collins, Subresultant}`, `HexRealRoots.{Basic, Tarski, Var}`,
`HexRealAlgebraic.{Roots, FieldSign}`, `HexNumberField.{Convert, CommonField}`,
`HexPoly.PseudoDiv` and `Std.Data.Hash{Set,Map}.Lemmas`.

- All are inside the dependency closure of `libraries.yml:692`. `HexPoly` is reached
  transitively through `HexMvPoly` and `HexResultant`, and `Std` is core.
- No Mathlib import.
- The internal module DAG is acyclic: `Basic → Projection → {Lifting, Search} → … →
  Covering → CoveringExport → Solve`.
- `HexSturm` is declared but never imported (Q1, minor).
- `McCallum.lean` defines declarations in `Hex.CAD.Cert`, the namespace of the downstream
  library HexCAD. The SPEC sanctions this (l. 738-741), so it is not a DAG violation.

## Q6. Downstream needs

HexCoveringsTheory proves `checkModel_sound`, `Cert.checkRefutation_sound`,
`Covering.checkRefutation_sound`, the McCallum variant and `Chain.check_sound`. I found no
`sorry` or `axiom` in `HexCoveringsTheory/*.lean`. Every HexCoverings name the theory and
HexCAD reference exists.

Awkward spots (all minor):

- `HexCAD/Cert.lean:500-514` (`pointWithM`) is a copy of `Cert.pointOfM`
  (`RefuteExport.lean:212-219`) that only changes how each fact's kernel-list key is
  supplied. `pointOfM` hard-codes `toK j p`. Generalize `pointOfM` to take
  `(Nat × Poly n × KPoly)` requests, or a key function, and delete the CAD copy.
- `Hex.CAD.Cert.replayDetSize`'s docstring (`McCallum.lean:39-42`) points to the
  downstream `Hex.CAD.Cert.certify` as the fallback. That is a doc reference upward in the
  DAG; mention `Covering.refutationAuto` as well.
- The native pre-checks `mcProjectionM`, `lzProjectionM`, `basisOKM`, `primInM`,
  `nonzeroResM` (`McCallum.lean:191-242`) and `checkRefutationWithM`, `checkCoverM`,
  `checkNodeM`, `projOKM`, `requiredMcProjectionM` (`CoveringExport.lean:73-172`) are
  hand-maintained copies with no equality proof. The SPEC accepts this (l. 431-435): they
  only decide early rejection. But every change to a checker must be mirrored by hand, and
  nothing catches a drift that makes the pre-check accept what the kernel rejects (the
  tactic then pays a full kernel failure) or reject what it would accept (a lost proof).
  A conformance test pinning `checkRefutationWithM (pure ()) = checkRefutationWith` on the
  corpus would catch drift. **minor.**
- No missing surface was found for HexCAD (`evalK`, `holdsAt`, `prepare`, `ratBetween`,
  `project`, `Cert.Cell`, `Cert.Known`, `Cert.Prod`, `needM`, `Chain.resultant`,
  `Cert.projectionM`, `LiteralSample`, `SignWitness` and `Kernel.atomPolys` all exist and
  are used), nor for HexRealTactic, which reaches HexCoverings only through
  HexCoveringsTheory.
