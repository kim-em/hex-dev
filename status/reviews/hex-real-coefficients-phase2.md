# Phase-2 review: HexRealCoefficients

Two non-author reviewer agents read the library against `HexRealCoefficients/SPEC/hex-real-coefficients.md` and the `PLAN/Phase2.md` questions at `554f43d2dc`, by reading only: part A covers the front end (registration, sources, reification, tactics), part B the fixed field, isolation, sign tables, cells and replay. Each part re-checks the findings of the earlier review (#11541) in its scope. Sol (Codex, GPT-6.2) gave both an independent second read (`hex-real-coefficients-phase2-sol.md`). The reports are reproduced below; their line numbers refer to `554f43d2dc`.

## Dispositions

Each finding, its severity after Sol's read, and how it was resolved.

| Finding | Severity | Resolution |
| --- | --- | --- |
| B1: each atom's signed remainder chain rebuilt once per root in the fixed-field producer | major | Fixed in #12459: rows are assembled with `FieldRootSigns.Table.buildFrom`, and no chains are built when nothing is isolated. Paired timings: 7–8% faster on goals with roots, unchanged with none. |
| B2: one `FieldBuild.produceWithin` attempt is an unpolled native step | major | The SPEC now states the gap; tracked in #12448. |
| Sol: a fixed-field false verdict was reported before kernel replay, and HexRealTactic treats it as decisive | minor | Fixed in #12461: the false verdict is kernel-checked first; otherwise a non-verdict diagnostic is raised. Costs +0.5–1.5 s per false verdict; true verdicts are unchanged. |
| A1: nested natural powers on the `RealAlgebraicNumber` interpretation path | minor (pathological) | Known limit; added to #11407. |
| A2: the π width ≤ δ claim has no theorem | minor | The SPEC now states it as an unproved claim; proof tracked in #12450. |
| A3: `CommonTactic.prepare` / `prepareCoordinates` forward to the SPEC'd `Coefficients.*`; same-file forwarders | nit | Fixed in #12458. |
| A4: `Registration.correct` unused | nit | Deleted in #12458. |
| A5: `AlgebraicRoot.identify` unused | withdrawn | It is used by conformance; listed as internal in the SPEC. |
| A6: `RootAliases` naming | nit | Added to #11930. |
| A7: real-exponent type tested syntactically at five sites | minor | Fixed in #12458: reducible unfolding at those sites; `isRealPower` keeps the wider test that routes definitional-only aliases to bounded refusal. The SPEC states both rules. |
| A8: `Retry.final` matches message text | nit | No action: the zero-divisor text is also raised as plain text in HexRCF, so a tag-based test needs a HexRCF change; no failing path exists. |
| A9/B13: `HexSignDetTheory` dependency | nit | Kept: `adapters/HexRealCoefficients` files are owned by this library (`scripts/libgraph.py`) and import it directly. |
| A10: the umbrella omits `Retry` | nit | Fixed in #12458. |
| A11 and helper SPEC coverage | nit | The SPEC now lists `Coordinates.buildTotal`, `proveTotal`, `Environment.proveTotalReplay`, `Replay.buildTotal`, `buildTotal_spec` and `buildTotal_checked`, and names the internal declarations. |
| B3, B4, B5, B11, and Sol's linear-scan items | minor | Tracked in #12449. |
| Sol: dense specialization is Θ(T·D) | minor | Kept as a known limit: `RepresentationSpecialize.polynomial` is Θ(T·D) where O(T+D) is possible, and it is kept because the kernel evaluates it in the cell replay (`FieldCells.checkIndex`), its accumulation of terms uses only `+` and `0`, and the definition assumes no algebraic laws; tracked in #12449. Over the `rcf` usefulness corpus the largest static T·D bound is 4050 (`a ^ 2025`, T = 2); every other atom is at most 288. |
| B6: the SPEC named checkers the tactic does not run | minor | The SPEC now states which checker each route replays, and the producer's search signs. |
| B7: parallel legacy producers and checkers | minor | Added to #11920 and #11927. |
| B8: one-line forwarders | nit | Same-file ones fix an argument and carry theorem statements, so they stay; cross-file ones added to #11930. |
| B9: total forms with a `0` or fallback branch not classified | minor | The SPEC now classifies them with the theorems that exclude the branch. |
| B10: kernel per-root chain checks | minor | Added to #11921. |
| B12: declarations in other libraries' namespaces | nit | Added to #11930 and #11741. |
| #11541 findings | — | Re-checked; see the two "#11541" sections below. Finding 1 is partly fixed (its remainder is A1); the rest are fixed. |

---

## Part A

## HexRealCoefficients Phase 2 review, part A (front end: registration, sources, reification, tactics)

Source: `554f43d2dc`, reviewed by reading only; nothing was built or run.
SPEC: `HexRealCoefficients/SPEC/hex-real-coefficients.md`. Line numbers below refer to that tree.

Scope: Finite, CommonTactic, Reify, Relations, Registration, Tactic, Preparation, CommonPrepare,
CommonSource, CommonPresentation, Interpret, LinearAtoms, LinearAtomsSoundness, Pi, RootAliases,
SquareRoot, RationalRoot, EvalGuard, Retry, Basic, AlgebraicBounds, AlgebraicRoot, Coefficients,
Conversion, FiniteIndex, FiniteLiteral, FiniteReplay, the umbrella `HexRealCoefficients.lean`, and the import DAG.

### 1. Phase 2 questions, answered for this scope

- **Data-level placeholders.** None found.
  - There is no `sorry`, `axiom`, `native_decide` or `@[extern]` in scope.
  - `Finite.lean:84-94` uses `implemented_by` only to `evalExpr` a provider's `Bounds`/`Nat`. This is meta code, and the kernel checks each result again (`Finite.lean:463-469`).
  - `throwError "rcf: unreachable"` at `Finite.lean:1716` follows a `repeat` that never exits normally, so it is not a placeholder.
  - Trivial returns such as `none`, `#[]` and `.declined` are genuine declines.
- **Wrong-shape bodies.** None in scope.
  - Supplied-bound powers use square-and-multiply (`Finite.lean:574-587`).
  - Linear-atom replay is a merge walk (`LinearAtoms.lean:63-137`).
  - Field powers use `PolyQuot.natPow` by repeated squaring.
- **`@[extern]`.** None. There is no `HexRealCoefficients/ffi/` directory.
- **Native numeric types.** No `UInt*`, `USize` or `Float` in scope. `Fin` is used for indexing only.
- **Marker grep** (`scaffold`, `for now`, `eventual`, `placeholder`, `Phase 1`, `bridge for`). Neither hit is a violation:
  - `CommonPrepare.lean:445,447` is the binder name `eventually`.
  - `AlgebraicBounds.lean:82` is a docstring: "eventual success for every algebraic source presentation". It states a non-promise.
- **Canonical complexity.**
  - The registered path squares and multiplies (fixed). Linear atoms are `O(k + r)` (fixed).
  - `Relations.lean:266-273` raises a collected polynomial to a power by repeated multiplication. The exponent is at most 64, the terms at most 512, and the loop polls. For sparse multivariate polynomials, repeated multiplication is the standard choice, since repeated squaring is not asymptotically better there. I record no finding.
  - `LinearAtoms.classify` (`:171-184`) uses quadratic list operations over the atoms. This is proposal-side and the atom counts are small, so I record no finding.
  - Pi's series (`Pi.lean:35-37`) has linear depth in 2k with k ≈ 8 at the finest request. No finding.
- **Aliases, duplicated core lemmas, misnamed declarations.** See A3, A5 and A6. I found no local `Nat`/`Int`/`List` lemma that duplicates `Init`.
- **Imports and DAG.** There are no violations; checked by script over all `import` lines.
  - Every top-level library imported by `HexRealCoefficients/*.lean` is a declared dependency (`libraries.yml:738-743`), the Mathlib-free base of a declared `*Theory` dependency, Mathlib/Qq/Lean, or `HexRealTactic` (umbrella only).
  - No module imports an `adapters/` (Samples) module.
  - `HexRCF` and `HexRealTactic` do not import `HexRealCoefficients`.
  - `Basic` reaches 90 modules and not `HexRealCoefficients.Pi`. Only the umbrella imports `Pi`, both `public import` and `public meta import`, as SPEC:15-24 and :352 require.
  - Two nits: A9 (an over-declared dependency) and A10 (umbrella completeness).
- **Lemmas about intermediate quantities the proof strategy needs.**
  - `CommonPrepare.complete` (`CommonPrepare.lean:376-396`) states exactly the hypotheses in SPEC:274-284: `Selects`, `RealNonzero`, nonzero divisors, and `limits.covers (FieldProgram.need …)`. `selects_self` is present (`:336`).
  - Missing: the width law SPEC:344-346 claims for `π`. See A2.
- **Faithfulness of statements.**
  - `Registration` matches SPEC:336-340 field for field.
  - `Finite.requests` matches SPEC:560-561.
  - `LinearAtoms.check_refutes`, `check_sound` and `check_spec` (`LinearAtomsSoundness.lean:599-661`) give both verdicts.
  - `Finite.checkCore` now recovers the divisor inventory itself (see prior finding 3).

### 2. Findings

#### A1: minor (confirmed path, cost not measured). Nested natural powers bypass the uninterruptible-evaluation guards in `RealAlgebraicNumber` interpretation

- **Evidence.**
  - `Interpret.lean:268-278` guards each exponent separately (`EvalGuard.exponent n`).
  - `arithNodes` counts a power as one node (`:352`).
  - The interpreted value is then evaluated natively, with no bit bound, in `FieldRuntime.coefficient` (`FieldRuntime.lean:174-185`: `boundPayloads prepared.value` bounds only `QAdjoin` payloads, followed by `← evalReal prepared.value`).
  - `AlgebraicBounds.value` (`AlgebraicBounds.lean:58-60`) calls it for every non-root closed algebraic source. That function backs `rational?`, `value?` and `nonnegative?`.
- **How it is reached.**
  - `rational?` is called on outermost closed algebraic subterms by `Finite.selectRational` (`Finite.lean:1296`) and by `Relations.coefficients` (`Relations.lean:403`).
  - `nonnegative?` is called by `Relations.nonnegativeBases` (`:200`).
  - So in a goal with `π`, a subterm such as `((((√2 ^ 64) ^ 64) ^ 64) ^ 64) ^ 64` passes every guard. When the original requests fail, the reduced-target search evaluates √2^(64^5) as one native step. On this path the endpoint guard (`Finite.lean:202`) is bypassed.
- **Status.** This is the remaining path of prior finding 1 of #11541. The fixed-field path is now bounded by `FieldCompile`'s bit and work guards (f7c5aa22f9 #11697, 98e60be332 #12122).
- **Rule broken.** SPEC:298-303 says the tactic stops on resource limits only through named limits, "each of which bounds one uninterruptible native step". SPEC:195-198 says these guards exist so that a coefficient cannot run past `maxHeartbeats`.
- **Severity.** Minor under the pathological-input policy. Nested power towers are not natural goals. The prior review measured 12.6 GB on the fixed-field version of this term, so a crash (out of memory) is plausible, which argues for fixing it.
- **Remedy (either).**
  - In `interpretStep`, carry the product of nested natural exponents and root degrees and decline above `maxExponent`. Alternatively, charge `Hex.Reflect.RingExpr.coeffBitBound`-style growth against `EvalGuard.maxBits` before `evalReal`.
  - Or evaluate through the ticked `RealAlgebraicNumber.natPowM` (`HexRealAlgebraic/Ticked.lean:133`).
  - Add a regression case with π beside a nested power.

#### A2: minor. The width claim for `π` has no theorem

- **Evidence.** SPEC:344-346: "registers `Real.pi` with width at most any positive request `δ`, so its enclosures refine past any rational other than `π`". `Pi.lean:15-16` and `:140-142` say the same in docstrings. The derivation lives only in the `piTerms` docstring (`:109-114`).
- **What Lean has.** No declaration proves `0 < δ → (piBounds δ).upper - (piBounds δ).lower ≤ δ`, or the `ApproximationWidth` law that `Registration.lean:51-53` names. The only check is one sample point in `conformance/HexRealTactic/Pi.lean:116-117`.
- **Remedy.** Prove `pi_width` (or the `ApproximationWidth` law) in `Pi.lean`, or weaken SPEC:344-346 to "documented, checked at `2⁻⁷²`".

#### A3: nit. One-line aliases of declarations in the same file

All confirmed:

- `Finite.lean:124`: `private def zeroDivisor : String := Hex.RCF.Reify.zeroDivisor`.
- `Preparation.lean:328-330`: `Environment.closed := Coordinates.closed` and `Environment.restoreOnFailure` wraps `Coordinates.restoreOnFailure`. `:356-357`: `Environment.compose := prepared.toCoordinates.compose`.
- `CommonTactic.lean:1026-1028`: `Coefficients.prepareField := CommonTactic.prepare`. `:1035-1037`: `Coefficients.prepare := CommonTactic.prepareCoordinates`.
- The SPEC names the `Coefficients.*` forms (SPEC:235, :239). The `CommonTactic.*` forms are the duplicates. Conformance calls `CommonTactic.prepareCoordinates` directly (`conformance/HexRCF/FiniteCoordinates.lean:24`, `FiniteSourceTactic.lean:29,35`, `FiniteNestedSources.lean:23`).

Remedy:
- Keep only `Coefficients.prepare` and `Coefficients.prepareField`. Make the `CommonTactic` bodies private, or inline them.
- Point the conformance callers at `Coefficients.prepare`.
- Use `Hex.RCF.Reify.zeroDivisor` and the `Coordinates` helpers directly.

#### A4: minor. `Registration.correct` is unused and has no SPEC line

- **Evidence.** `Registration.lean:67-70` is a one-line wrapper: `ApproximationCorrect.ofConstant _ _ registration.containment`. It has no use in the repository; only its own module docstring at `:18` mentions it.
- **Remedy.** See §3.

#### A5: nit. `AlgebraicRoot.identify` is unused

- **Evidence.** `AlgebraicRoot.lean:315-322` has no caller in the library, conformance or the manual. Callers use `identifyCoordinates`.
- **Remedy.** Delete it (§3).

#### A6: nit. `RootAliases` is misnamed, and two of its theorems are unused

- **Evidence.**
  - The file defines the principal radical `Coefficients.root` with `root_toReal`, `root_nonneg`, `root_pow` and `root_two`. It contains no alias.
  - `root_nonneg` (`RootAliases.lean:44`) and `root_pow` (`:52`) are used nowhere.
  - `root_toReal` and `root_two` are quoted into proof terms by `Interpret.lean:315,322`.
- **Remedy.** Rename the module, for example to `PrincipalRoot`; `Radical.lean` is already taken. Delete `root_nonneg` and `root_pow`, or give them a SPEC line (§3).

#### A7: minor. The real-exponent type test is inconsistent (decline only)

- **Evidence.**
  - `RationalRoot.isRealPower` (`RationalRoot.lean:79-86`) recognizes a real exponent by `isDefEq type ℝ` at default transparency.
  - Other sites test `(← inferType exponent).isConstOf ``Real` syntactically:
    - `Reify.lean:303` (scalar preflight)
    - `Reify.lean:375` (`isNamedSource`)
    - `Interpret.lean:280`
    - `Registration.lean:216` (`exactSyntaxCore`)
  - `RationalRoot.isNotation` (`:75`) tests the power's type argument syntactically.
- **Effect.** A power whose exponent has type `abbrev R := ℝ` counts as a real power for enclosure dispatch (`Finite.lean:475`). The preflight then rejects it with "coefficient exponent must be a natural literal or positive reciprocal root degree". This is the real-exponent analogue of the natural-exponent follow-up on #11541, which #11651 fixed with `isNatExponent` (`EvalGuard.lean:281`). It only causes declines, never a misreading.
- **Remedy.** Add one `isRealExponent` helper (`whnfR` then `isConstOf ``Real`) and use it at all six sites. State the rule beside `isNatExponent` in SPEC:56-65.

#### A8: nit (suspicion). Final verdicts are recognized by exact message text

- **Evidence.** `Retry.final` (`Retry.lean:82-83`) compares the whole rendered message with `falseVerdict` or `Hex.RCF.Reify.zeroDivisor`. If any wrapper adds a note to these messages (`appendNote`, `deepen`, `Core.prependError`), the final verdict silently becomes retryable. I found no current path where that happens before the check.
- **Remedy.** Raise both with a message tag and test the tag, as `separationTag` (`Finite.lean:135`) already does.

#### A9: nit. Over-declared dependency

- **Evidence.** `libraries.yml:739` lists `HexSignDetTheory` for `HexRealCoefficients`. No `HexRealCoefficients/*.lean` file imports it or uses `Hex.SignDet`; only the Samples adapters do (for example `adapters/HexRealCoefficients/BoundarySigns.lean`). `libraries.yml:8` defines `deps` as direct use.
- **Remedy.** Drop it from the line, or note that it covers `HexRealCoefficientsSamples`.

#### A10: nit. The umbrella omits `Retry`

- **Evidence.** `HexRealCoefficients.lean` imports every module except `HexRealCoefficients.Retry`. `Basic` imports it transitively, so this has no effect.
- **Remedy.** Add the import, for a uniform umbrella.

#### A11: minor (known limit). `Coordinates.buildTotal` is one unbounded native step

- **Evidence.** `Preparation.lean:300-317` polls `Core.checkInterrupted` only before and after the pure `Replay.buildCellsTotal` call. The same holds for `Environment.replayWith true` (`:389-402`). This is documented as an explicit complete-producer API, and the tactic does not use it.
- **Remedy.** State in the SPEC that these entry points are not covered by heartbeats (see §3).

### 3. SPEC coverage of the helpers listed in the task

| Declaration | Verdict | Reasoning and action |
|---|---|---|
| `Preparation.lean:300` `Coordinates.buildTotal` (with `proveTotal`, `:321`) | **user-facing** | The manual documents it with a worked example (`HexManual/Chapters/HexRCF/Preparation.lean:61-80`). It is the prepared-coordinate counterpart of `Replay.buildCellsTotal_spec`, which SPEC:295-296 already names. Add a sentence at SPEC:235-237: "`Coordinates.buildTotal`/`proveTotal` use the unbounded producer `Replay.buildCellsTotal`; heartbeats do not interrupt it" (A11). |
| `Replay.lean:244` `buildTotal` (with `buildTotal_checked` and `buildTotal_spec`) | **user-facing** | Part of the fixed-field API, documented in the manual with `buildTotal_spec` (`Preparation.lean:151-170`). Add both to the fixed-field API list at SPEC:239 (`prepareField`, `Replay.check`, `Replay.check_sound`) and beside `buildCellsTotal_spec` at SPEC:295. Cross-boundary (Replay is the other reviewer's file): it nearly duplicates `buildCellsTotal` (`FieldCellProgress.lean:490-496`), differing only in `FieldBuild.produce` versus `FieldCells.produce`. The SPEC should say why both exist. |
| `AlgebraicRoot.lean:315` `identify` | **internal, unused** | Delete it (A5). |
| `RootAliases` `root_toReal`, `root_two` | **internal** | Proof-term building blocks quoted by `Interpret` (`:315`, `:322`). They must stay public because quoted terms reference them from other modules. Say so in the module docstring, and do not add a SPEC line. |
| `RootAliases` `root_nonneg`, `root_pow` | **internal, unused** | Delete them. If `Coefficients.root` is meant as a user coefficient constructor (conformance builds values with it: `CommonFieldPresentation.lean:244`, `IsolationConformance.lean:262`), add it to the grammar at SPEC:41-52 and keep these two as its API (A6). |
| `Registration.lean:67` `Registration.correct` | **unused; delete, or make user-facing** | It is the only link from a `Registration` to hex-ordered-fn's `ApproximationCorrect`, a plausible interoperability lemma, but nothing consumes it and it wraps one line (A4). I recommend deleting it. If it is kept, add one SPEC sentence under "Registered closed constants". |
| `Registration.lean:241` `deferExact` | **internal** | Eligibility check shared by `Tactic.handle` (`Tactic.lean:179`) and `CommonTactic.attempt` (`:967`). It must stay public because both handlers and conformance (`RegisteredConstants.lean:439-483`) call it. SPEC:622-624 already describes the behavior ("as for exact-handler deferral"). Name it there in parentheses, or mark it internal in the module docstring. |
| `Retry.lean` (`retryTag`, `depthTag`, `taggedWith`, `throwRetry`, `throwDepth`, `depthError`, `limit?`, `namingDepth`, `spent`, `falseVerdict`, `final`, `recover`, `tagging`, `replayed`) | **internal** | Meta plumbing for the retry policy that SPEC:396-430 states in prose. It cannot be private because `Finite`, `CommonTactic`, `AlgebraicBounds` and `PolynomialLiteral` use it. Mark the module as an internal implementation of that SPEC section, and make the tags (A8) the documented contract. Do not add a SPEC line per declaration. |

### 4. SPEC declarations in scope: missing, or signature short of the SPEC

- **Present, with signatures matching the SPEC:**
  - `Registration`, `Contains.sqrt`, `Registration.sameSubject`, `Registration.exactSyntax`
  - `Reify.prepare`, `Finite.check`, `Finite.requests`, `Finite.maxChainWork`, `Finite.chainTick`
  - `Relations.reduce?`, `Relations.zero?`, `maxTerms`, `maxExponent`, `maxBits`
  - `AlgebraicBounds.enclose`, `rational?`, `nonnegative?`
  - `Coefficients.prepare`, `prepareField`, `ofField`, `rootDegree`, `Coordinates.authenticate`
  - `CommonPrepare.prepare`, `complete`, `Leaf.Selects`, `selects_self`, `Common.input`
  - `CommonTactic.dispatch`, `CommonTactic.handle`, `Tactic.single`, `Tactic.supplied`, `Tactic.handle`
  - `LinearAtoms.buildM_pure`, `LinearAtoms.check_refutes`
  - `Environment.proveReplay`, `EvalGuard`
  - the options `rcf.algebraic.commonDegree`, `directDepth`, `maxDoublings`, `signRefinements`
- **Private but named in the SPEC:** `CommonTactic.coordinates` (SPEC:643, `CommonTactic.lean:420`) and `Finite.repeatedRoot` (SPEC:632, `Finite.lean:802`). Naming private helpers in the SPEC is acceptable.
- **Short of the SPEC:** the π width law (A2).

### 5. Prior review #11541: status of findings in scope

| # | Finding | Status at `554f43d2dc` |
|---|---|---|
| 1 | Nested powers bypass the exponent guard | **Partly fixed.** The fixed-field path is bounded by f7c5aa22f9 (#11697) and 98e60be332 (#12122). **Still present** on the `RealAlgebraicNumber` interpretation path (`Interpret.lean:268-278`, `AlgebraicBounds.lean:59`, `FieldRuntime.lean:185`); see A1. Tracked by #11541 and #11407. |
| 2 | Bracketing of large roots | Not a gap. Out of scope (`FieldIsolate`). |
| 3 | `checkCore` trusts the caller's divisor inventory | **Fixed** by 891e1e5cfa (#11575). The inventory is recovered at `Finite.lean:1185-1189`. |
| 4 | Opaque `a.toReal` coefficients | **Resolved by a SPEC change** in 6530227fcc (#12097). SPEC:53-54 now refuses an opaque `a`. Code: `Tactic.lean:49-71`, `CommonTactic.lean:142-163,239-244`. The #10358 witness interface remains open. |
| 5a | `LinearAtoms` all-pairs | **Fixed** by 87f7881b7a (#11700). Merge walks at `LinearAtoms.lean:63-78,111-137`. |
| 5b | Registered evidence re-expanded over a shared DAG | **Fixed** by 585f93ac74 (#11577): `Finite.lean:385-387` (union), `:1143-1147` (rejects repeated or transplanted claims). |
| 6a | False verdict reported before replay | **Fixed** by 6a4ab94b92 (#11593). The registered path reports it only after `check_refutes`. |
| 6b | Linear natural-power enclosure | **Fixed** by 6a4ab94b92 (#11593): `Finite.lean:574-587`. |
| 6c | `Coordinates.build` docstring | **Fixed** by 6a4ab94b92 (#11593): `Preparation.lean:279-283`. |
| 6d | `Coefficients.prepareCoordinates` alias | **Fixed** by 6a4ab94b92 (#11593); the declaration is gone. The analogous pairs `Coefficients.prepare` / `prepareField` and the `CommonTactic.*` forms remain (A3). |
| comment | Natural-exponent type must be exactly `ℕ` | **Fixed** by 8a9bc8d5a2 (#11651): `isNatExponent` (`EvalGuard.lean:281`) is used at every natural-power site. The real-exponent analogue remains (A7). |

### 6. Cross-boundary notes (other reviewer's files)

- `FieldRuntime.coefficient` / `evalReal` (`FieldRuntime.lean:174-185`) is where A1's unbounded step runs.
- `Replay.buildTotal` and `FieldCellProgress.buildCellsTotal` nearly duplicate each other (§3).

### Summary

| id | severity | file:line | one line |
|---|---|---|---|
| A1 | minor | Interpret.lean:268; AlgebraicBounds.lean:59 | Nested natural powers evaluate natively and unbounded via `FieldRuntime.coefficient` (remaining path of #11541 finding 1) |
| A2 | minor | Pi.lean:140-157; SPEC:344-346 | Claimed width ≤ δ of `π` enclosures has no theorem |
| A3 | nit | Finite.lean:124; Preparation.lean:328-357; CommonTactic.lean:1026-1037 | One-line aliases of declarations in the same file |
| A4 | minor | Registration.lean:67 | `Registration.correct` unused, no SPEC line; delete or specify |
| A5 | nit | AlgebraicRoot.lean:315 | `identify` unused; delete |
| A6 | nit | RootAliases.lean:44,52 | Module misnamed (no aliases); `root_nonneg`, `root_pow` unused |
| A7 | minor | Reify.lean:303,375; Interpret.lean:280; Registration.lean:216; RationalRoot.lean:75 | Real-exponent type tested syntactically at five sites but by `isDefEq` in `isRealPower` (decline only) |
| A8 | nit | Retry.lean:82-83 | Final verdicts recognized by exact message text; use tags |
| A9 | nit | libraries.yml:739 | `HexSignDetTheory` declared but used only by the Samples adapters |
| A10 | nit | HexRealCoefficients.lean | Umbrella omits `Retry` (transitively imported) |
| A11 | minor | Preparation.lean:300-317 | `buildTotal` / `proveTotalReplay` run one heartbeat-unbounded native step; SPEC should say so |

---

## Part B

## HexRealCoefficients Phase 2 review, part B (fixed field, isolation, sign tables, cells, replay)

Source: `554f43d2dc47ea2a17e9992df3e5c1e84b8485e0`.
SPEC: `HexRealCoefficients/SPEC/hex-real-coefficients.md` (cited `SPEC:line`). All paths below are
relative to `HexRealCoefficients/`.

Method: reading only (no build, no `lake`, no `lean`). The scope is 66 files and 13 615 lines. I read
every data-level `def`/`structure` body in scope in full. For the proof-only files (`*Progress`,
`*Semantics`, `*Assembly`, `Isolations`, `Radical`, `CellFormula`, `Decision`, `SourceMargins`, and
others) I read the statements and checked them against the SPEC. Most proof bodies were skimmed, not
audited. A finding is called **confirmed** when the code shows it directly, and a **suspicion** when it
depends on runtime or kernel behaviour I did not measure.

### Status of the #11541 findings in scope

The earlier review was at 5b4e41d98. Most of its findings concern the front end (`Finite`, `LinearAtoms`,
`Preparation`, `CommonTactic`). These are in part B's scope:

| #11541 item | Status at 554f43d2dc |
|---|---|
| 1. Nested natural powers bypass the 64-exponent guard; pure `a.value ^ n` at `FieldCompile.lean:164` | **Fixed in scope.** The commits are 58383ddd18 (#11607), f7c5aa22f9 (#11697) and 98e60be332 (#12122). `FieldCompile.guardedPow` (`FieldCompile.lean:77-81`) runs `FieldProgram.powBy`, which is binary powering. It polls at every halving, and every square and product passes `guardBits`/`guardWork` (`FieldProgram.lean:116-135`). Each node's value is then bounded by `guardBits` (`FieldCompile.lean:256,264`). Payload leaves are bounded by `FieldCompile.payload` and `FieldRuntime.boundPayloads` (`FieldRuntime.lean:146-171`). The issue's comment that native paths remain refers to front-end paths outside this scope. |
| 2. Bracketing of roots beyond 2^31 (`FieldIsolate.lean:108`) | **Fixed, and was already not reproduced.** f63672c2b9 (#12171) added the Fujiwara fallback (`FieldIsolate.lean:75-88,161-169`), as SPEC:888-896 describes. |
| 6(a). False verdict reported before kernel replay (part: `PolynomialBuild`) | **Fixed** by 6a4ab94b92 (#11593). `PolynomialBuild.check_refutes` is at `PolynomialSoundness.lean:87`. |
| 3, 4, 5a, 5b, 6(b), 6(c), 6(d) | Out of scope (front end). Per the issue thread, 3, 5b, 6(b) and 6(c) are closed. 5a (`LinearAtoms`) and the front-end parts of 1 belong to reviewer A. |

### Phase 2 questions for part B

- **Downstream needs.** `rcf` itself is the only consumer. The fixed-field API the SPEC names is
  present: `Coefficients.prepareField`, `Replay.check`, `Replay.check_sound` (`Replay.lean:70,174`),
  `FieldCells.check` with `forall_formula`/`exists_formula` (`FieldCells.lean:102,196,215`),
  `FieldBuild.produceWithin` (`FieldBuildBudget.lean:70`), `FieldIsolate.fromQuery?`, and
  `FieldRootSigns.Table.buildFrom`. Nothing downstream is blocked.
- **Lemmas on intermediate quantities.** The progress lemmas the completeness proof needs are present
  (`FieldBudgetProgress`, `FieldBuildProgress`, `RadicalProgress`, `IsolationProgress`). I found no
  missing bridge.
- **Faithfulness of statements.** `Replay.check_spec`, `buildTotal_spec`,
  `FieldBuild.produceWithin_eventually`, `Replay.produceWithin_checked`, `PolynomialBuild.check_sound`
  and `check_refutes`, and `FieldCells.forall_formula`/`exists_formula` state what SPEC:227-296 says.
  The mismatches are in SPEC prose about which checker and which builder run (B6, B9).
- **Imports / DAG.** Every external import is a declared dependency. `HexSignDetTheory` is declared
  (libraries.yml:741) but nothing in `HexRealCoefficients/` imports it (B13). In-scope code puts
  declarations into other libraries' namespaces (B12).
- **Data-level placeholders.** None. There is no `sorry`, `axiom`, `native_decide` or `@[extern]` in
  scope. The `implemented_by` uses in `FieldRuntime.lean:50-82` are the standard `evalExpr` meta
  pattern, not placeholders. There are no trivial-return bodies.
- **Wrong shape.** See B1 (per-root chain rebuild where the SPEC'd assembly shares the chain) and B4
  (radical exponent search rebuilds powers). Also see the dead parallel producers and checkers in B7
  and B8.
- **`@[extern]`.** None in scope.
- **Native numeric types.** None in signatures in scope except `Fin`, which is used only for indexing.
- **Grep words.** The only hits are `eventually`, as in mathematical "eventually"
  (`FieldBudgetProgress.lean:14-260`, `FieldBuildProgress.lean:18-389`, `IsolationProgress.lean:12-129`,
  `FieldRoots.lean:80`, `FieldLiteral.lean:541`). All are benign. Related legacy wording is
  "Alternative … API for existing callers" (`FieldBuild.lean:49,98`, `FieldBuildProgress.lean:144,305`)
  and "the default preserves the existing 128-level attempt" (`FieldIsolate.lean:186`). These mark
  dead APIs (B7).
- **Canonical complexity.** Powering is square-and-multiply everywhere in scope: `FieldProgram.powBy`
  and `powPlain`, `DensePoly.natPow`, `Mono.powBySq`, and `MvPoly` `npowBySq`. Findings are B1, B3, B4
  and B5, plus suspicions in B10 and B11.
- **Unguarded pure computation on natural goals.** See B2 (the whole fixed-field producer) and B5 (the
  polynomial path beyond #11790).
- **Aliases and misnamed declarations.** See B8. I found no local lemma that duplicates Lean core in
  scope.

### Findings

#### B1. Major (confirmed by reading; not measured): the fixed-field atom rows rebuild each atom's signed remainder chain once per root

- Location: `FieldRootSigns.lean:170-177`, via `IsolationCheck.lean:80-87`. The caller is the tactic's
  producer at `FieldBuildBudget.lean:92-93`, and also `FieldBuild.lean:287`.
- Evidence:
  ```lean
  -- FieldRootSigns.Table.build
  let entries := formula.polys.map fun atom =>
    (⟨atom, Vector.ofFn fun i =>
      cert.queryAt sign point context head (query atom) i⟩ : …)
  -- IsolationReplay.queryAt
    cert.total.squarefree
    (SignedRemainderChain.build sign (Sturm.normalize sign) head q)
  ```
- What it costs:
  - `queryAt` builds the chain of `head` and `q` inside the per-root closure. With `k` isolated roots
    and `m` atoms, `produceWithin` builds `k·m` chains instead of `m`.
  - Each chain is pseudo-divisions over the number field. Each normalization sign is a full
    Sturm–Tarski query (`FieldBuildBudget.lean:81-82`).
  - Lean's compiler does not hoist a let out of a closure, so the duplication is real at runtime.
- Why it violates the rules: this is a full rebuild where a shared result is canonical. SPEC:884-886
  names `FieldRootSigns.Table.buildFrom` as the row assembly, and its docstring reads "each shared
  across the atom's root intervals" (`FieldRootSigns.lean:132-137`). The polynomial path uses that
  shared form (`PolynomialBuild.lean:97,287-288`). The fixed-field path does not. This is the Phase 2
  canonical-complexity question.
- Remedy: build each atom's chain once and call `FieldRootSigns.Table.buildFrom` (or `buildWith`) from
  `produceWithin` and `FieldBuild.build`. Delete `IsolationReplay.queryAt` and `Table.build`, or define
  them through `buildFrom`. `FieldRootSigns.Table.build_success` and `FieldRootSignsProgress` must move
  to the shared form.

#### B2. Major (confirmed for the code; the SPEC claim is not met): one fixed-field production attempt is an unpolled native computation of unbounded cost

- Location: `FieldLiteral.lean:536-550` (the loop) and `FieldBuildBudget.lean:70-97` (`produceWithin`).
- Evidence:
  ```lean
  -- exhausted attempt is retried with twice the budget. One attempt is native
  -- code; heartbeats and cancellation are checked after every attempt, …
  let mut result := produce doublings
  while result matches .error .exhausted do
    Core.checkSystem "rcf algebraic interval refinement"
  ```
  The docstring at `FieldLiteral.lean:522-523` says: "Individual native root computations do not check
  Lean cancellation or elaboration heartbeats."
- What runs inside one attempt, with no poll, no tick and no work estimate:
  - the carrier product `RepresentationCarrier.product`;
  - the radical (`RadicalCert.buildMonic`: a `DensePoly.gcd` over `PolyQuot`, two `divMod`s, and the
    exponent search of B4);
  - `Sturm.prepare` twice (B5c);
  - the bisection, Fujiwara and gap searches;
  - `roots?` selected-field root solving;
  - all atom chains (B1);
  - the sign table, whose every entry may run a Sturm query.
- Why it violates the rules:
  - SPEC:288-291 says the search "ends with a certificate or when heartbeats run out".
  - SPEC:298-303 says the tactic fails on a true sentence only through named limits, "each of which
    bounds one uninterruptible native step".
  - `produceWithin` is an uninterruptible native step with no named limit. `maxHeartbeats` cannot stop
    a long attempt, and the first attempt alone can run past it. The polynomial path got polled chains
    (#11796, #11827, #11897). The fixed-field path has no counterpart, and #11790 covers only
    `PolynomialRadical.build`.
- I have no measured natural goal that hangs here, so the size of the effect is open. The structure
  allows it on carriers of moderate degree over degree-64 fields, which `rcf.algebraic.commonDegree`
  admits.
- Remedy:
  - Give `produceWithin` a monadic twin with a tick, as `PolynomialBuild.buildResultM`/`chainM` do.
  - Poll in the radical gcd, in each pseudo-division of the chains, and between Sturm queries.
  - Prove it equal to the pure function under a trivial tick, as `buildResultM_pure` is.
  - Until then, state the gap in SPEC:288-303 and track it in an issue (it extends #11790).

#### B3. Minor (confirmed): quadratic deduplication and lookup of sign keys in the producers

- Locations:
  - `FieldBuild.lean:185`: `keys.dedup`, which is Mathlib `pwFilter`, O(K²).
  - `PolynomialSigns.lean:43`: `keys.eraseDups`, O(K²).
  - `FieldLiteral.lean:365`: `keys.all (fun key => (data.signs.lookup? key).isSome)`. `lookup?` is a
    `List.find?` (`LiteralSign.lean:253-254`), so this is O(K²).
  - `FieldLiteral.lean:558-561`: the same pattern for required keys.
- Cost: K is the number of sign keys, about atoms × roots × chain length × 2 endpoints, plus the open
  samples. Each comparison compares `Array Rat` coordinates or `MvPoly` term lists.
- Why it violates the rules: this is the Phase 2 canonical-complexity question about quadratic
  pairings. A sort or hash dedup is O(K log K). The code already builds a sorted index for the kernel
  (`LiteralSign.Index.build`, `SignData.lean:79-82`), so the producer could use it, or a `HashMap`.
- Remedy: dedup by `Field.keyOrder`/`PolynomialSigns.keyOrder` with a merge sort, or by hashing. Check
  coverage through the same `Index`.

#### B4. Minor (confirmed): the radical exponent search rebuilds powers and identities from scratch for every exponent

- Location: `RadicalBuild.lean:21-33,93-99,104-111` (fixed field) and `PolynomialRadical.lean:20-32,63`
  (coefficient polynomials).
- Evidence:
  ```lean
  cofactor := (DensePoly.divMod (DensePoly.natPow core (exponent + 1)) quotient).1 }
  …
  search context product core quotient (List.range (product.natDegree + 1))
  ```
- What it costs, for each candidate exponent:
  - `natPow core (e+1)` is computed from scratch, and computed again inside `RadicalCert.check`
    (`RadicalCheck.lean:35-42`).
  - `product - core * quotient` is recomputed, although it does not depend on `e`.
  - In `PolynomialRadical`, `MvPoly.divExact?` of a fresh `Mono.powBySq core (e+1)` runs per exponent.
- Why it violates the rules: a rebuild where an incremental update is canonical
  (`core^(e+1) = core^e · core`). The needed exponent is also determined by the multiplicities, which
  the gcd steps reveal. The effect is small on squarefree carriers (exponent 0), but tangent goals
  with repeated factors are common in the corpus.
- Remedy: keep a running power, check `product = core * quotient` once, and test only `quotient ∣
  core^(e+1)` incrementally. Alternatively, derive the exponent from the multiplicity structure. The
  unguarded aspect of `PolynomialRadical.build` is already #11790; do not re-file it.

#### B5. Minor (confirmed): other duplicated work in the fixed-field producer

- (a) A retry rebuilds everything. Each retry of `produceWithin` with a doubled budget
  (`FieldLiteral.lean:546-550`) recomputes `Field.prepareSign`, the carrier product, the radical, the
  direct proposal (`FieldIsolate.propose?`), `roots?`, and the root refinement from precision 1
  (`FieldBuildBudget.lean:48-60`). The roots and the radical are independent of the budget, so this is
  a rebuild where an incremental retry (keep `roots`, continue from the last precision) is canonical.
- (b) Missing required keys rebuild the whole table. `FieldLiteral.lean:558-563` rebuilds every
  existing entry (`data.signs.entries.map (·.key) ++ …` into `buildTable`), including its Sturm
  queries, when only `requiredKeys` are missing. `LiteralSign.Table.refine` (`LiteralSign.lean:471-479`)
  likewise rebuilds every entry, including entries Horner already decided. `signRefinements` defaults
  to 0, so (b) affects only the missing-key path by default.
- (c) The squarefree chain is prepared twice. `FieldIsolate.propose?` runs
  `Sturm.prepare sign head .negInf .posInf` (`FieldIsolate.lean:190`), and `IsolationReplay.build`
  runs it again on the same head (`IsolationCheck.lean:66`). These are called back to back in
  `isolateWithin` (`FieldBuildBudget.lean:40-41`).
- Remedy: thread the prepared domain and the roots through the retry. Extend a table with only its new
  keys. Pass the prepared domain from `propose?` to `IsolationReplay.build`.

#### B6. Minor (SPEC accuracy): the SPEC names checkers and builders the tactic does not run

- SPEC:227 says "The kernel decides `FieldCells.check … = true`". What the code does:
  - `CommonTactic` reaches `FiniteLiteral.checkCore`, which decides `FieldCells.checkIndex`
    (`FiniteLiteral.lean:59-68`) and rewrites it by `checkIndex_eq`. That is acceptable.
  - `Tactic.single` (`Tactic.lean:118`) and `Preparation.lean:371` reach
    `FieldLiteral.quoteCertificate`. That decides a different checker,
    `FieldBuild.Result.checkForallIndex`/`checkExistsIndex` (`FieldLiteral.lean:430-432`), with a
    different specialization (`FieldSpecialize.literalPolynomial`, `FieldCarrier.product`), and proves
    the goal through `checkForall_sound`.
- SPEC:884-886 names `FieldRootSigns.Table.buildFrom` as the row assembly. The fixed-field producer
  uses `Table.build` (see B1).
- SPEC:633-636 presents `FieldBuild.proposalSign` as a producer sign that "falls back to `0`". The
  producer actually runs `Sturm.queryPrepared` (`FieldBuildBudget.lean:81-82`). `proposalSign` appears
  only in proofs, as the semantic sign that `prepareSign_spec` is rewritten to (B7).
- Remedy: state which checker each route replays, or retire one route (B7). Fix the two names.

#### B7. Minor (confirmed): parallel dead or legacy producers and checkers ship in `Basic`

- Producers and APIs with no production caller, or used only by conformance or progress proofs:
  - `FieldBuild.build` with `isolateAtWith`/`isolateAt` (`FieldBuild.lean:88-103,267-296`). Its direct
    proposal uses the default depth 128 and ignores `rcf.algebraic.directDepth`.
  - `FieldBuild.proposeCanonical` (`FieldBuild.lean:51-56`, "Alternative canonical root proposal API
    for existing callers").
  - `FieldLiteral.prove`/`proveWithCertificate` (`FieldLiteral.lean:500-512,590-598`). No callers
    anywhere in the tree.
  - The canonical `RealAlgebraicNumber` route: `Specialize.lean`, `Carrier.lean`,
    `IsolationBuild.isolateAt`/`proposeIsolations` (`IsolationBuild.lean:42-55`) and
    `IsolationProgress.isolate` (`IsolationProgress.lean:253`). These are reached only from theorems
    and conformance.
- There are also two kernel checkers for one fixed-field certificate: `FieldBuild.Result.check*`
  (+`Index`), and `FieldCells.check` (+`Index`). There are two public replay APIs: `Replay.check`
  (`Replay.lean:70`) and `Replay.checkCells` (`ReplayCells.lean:37`).
- There are three specializations of an atom into `DensePoly E`, with proved agreements:
  `FieldSpecialize.polynomial`/`literalPolynomial` (`FieldSpecialize.lean:39,105`),
  `RepresentationSpecialize.polynomial` (`CellCheck.lean:163-170`) and `Specialize.polynomial`.
- These are not placeholders. They are second implementations that add proof surface and, through
  B6, SPEC drift. Retiring the `single` handler is #11927, and the general policy is #11920; cite
  those rather than re-filing.
- Remedy: route `Tactic.single`/`Preparation` through `FiniteLiteral`, then delete `FieldBuild.build`,
  `isolateAt*`, `proposeCanonical`, `FieldLiteral.prove*`, `Result.check*Index`, and the
  `RealAlgebraicNumber` isolation route, or state in the SPEC why they stay.

#### B8. Nit (Phase 2 aliases): one-line forwarders

- Same-file aliases with a fixed argument:
  - `FieldBuild.isolateAt`/`isolateAt_checked`/`isolateAt_build` forward to `isolateAtWith*` with
    `proposalSign` (`FieldBuild.lean:99,126,167`).
  - `FieldBuildProgress.isolate`/`isolateFormula` forward to `*Using … (proposalSign …) rfl`
    (`FieldBuildProgress.lean:306,345`).
  - `FieldQuery.covered`/`cached`/`check` (`FieldQuery.lean:42,45,48`), `FieldIsolation.check`
    (`FieldIsolation.lean:42`), `FieldCells.check`/`checkTransport` (`FieldCells.lean:46,102`) and
    `FieldTransport.leadingCheck` (`FieldTransport.lean:87`) only fix `lookup := table.lookup?`.
- Cross-file pure renames:
  - `FieldQuery.coveredWith`/`cachedWith`/`checkWith`/`keys` rename `QueryReplay.*`
    (`FieldQuery.lean:26,31,36,54`).
  - `FieldTransport.leadingWith` renames `QueryReplay.leading` (`FieldTransport.lean:84`).
  - `SignInputs.chain := cert.signOperands` and `SignInputs.certificate := TarskiCertificate.signOperands`
    (`SignInputs.lean:13-30`).
- Remedy: delete the renames and point callers, and the `evidenceLemmas` simp set
  (`FieldLiteral.lean:68-94`), at the originals.

#### B9. Minor (principle 8): total forms with a `0` fallback that the SPEC does not classify

- SPEC:626-641 classifies `PolynomialBuild` signs, `Finite.repeatedRoot`, `FieldBuild.proposalSign`
  and `FieldProgram.get`/`getReal`. These are not classified there:
  - `QueryReplay.cached` (`CellCheck.lean:39-42`, `| none => 0`);
  - `FieldDecisionProgress.finiteSign` (`FieldDecisionProgress.lean:28-32`);
  - `Field.literalSign` (`FieldSignProgress.lean:128-135`);
  - `FieldRootSigns.Table.evidence` (`FieldRootSigns.lean:40-43`, `getD fallback`).
- Each docstring argues that the branch is unreachable or rejected (`cached_eq`, `missing_rejects`,
  `query_checkedWith`, `prepare_isSome`). Design principle 8 requires the SPEC text to cite the
  theorem and state the invariant.
- Remedy: add them to the SPEC:626-641 paragraph with their theorems, or remove the total forms.

#### B10. Minor (suspicion, kernel time): kernel replay checks each atom's chain once per root, and re-specializes atoms per use

- Each row entry is a full `TarskiCertificate` that carries its own `remainders` chain. The replay
  script splits every conjunct into its own `decide +kernel` goal (`FiniteLiteral.lean:64-68`,
  `FieldLiteral.lean:441-444`). So the chain identities of one atom are verified `k` times in the
  kernel, with no cross-goal sharing.
- `query atom` (`RepresentationSpecialize.polynomial` or `FieldSpecialize.literalPolynomial`) is
  re-reduced at every (atom, root) row and every (atom, sector) open sample (`CellCheck.lean:120-127,
  181-189`).
- I did not measure kernel time. The design shares the chain natively but not in the kernel.
- Related: #11921 (one signed-remainder chain producer and checker).
- Remedy: measure on a corpus goal with several roots. If confirmed, check each atom's chain once and
  evaluate only the endpoint sign variations per root.

#### B11. Minor (suspicion, producer time): the search sign of a field element is an uncached full Sturm–Tarski query

- `sign a := Sturm.queryPrepared prepared.val a.coeffs` (`FieldBuildBudget.lean:81-82`,
  `FieldBuild.lean:276-277`). It is called by every bisection count, pivot test, Fujiwara dominance
  test, gap test and chain normalization.
- The sign table first tries exact Horner bounds on the generator interval and falls back to a query
  (`LiteralSign.lean:110-116`). The search sign never tries the cheap test first, and repeated calls
  on the same element are not memoized.
- `count?` evaluates both endpoint chains on every call (`FieldIsolate.lean:21-30`), so `visit?`
  evaluates each midpoint twice and each outer endpoint again at every level.
- Remedy: run `IntervalSign.sign?` on the generator interval first, cache by coordinates, and evaluate
  the chain once per point in `visit?`.

#### B12. Nit (library boundary): declarations placed in other libraries' namespaces

- `Hex.RealFormula.QF.evalSigns` is defined in `CellCheck.lean:196-221`, and `Formula.lean:16` adds to
  `Hex.RealFormula.QF`. These belong in HexRealFormula; the move is tracked by #11741.
- `SourceMargins.lean:24-151` proves `HexRootsTheory.DyadicSquare.openSquare_subset_disc`,
  `DyadicRootIsolation.root_mem_disc` and `RefinedIsolation.root_mem_disc` about HexRoots types. These
  belong in HexRootsTheory.
- `RealFormula.lean:18` opens a namespace `Hex.RCF.RealFormula` beside `Hex.RealFormula`, which
  invites misreading.
- `CellCheck.lean` hosts six unrelated namespaces (`RepresentationCarrier`, `QueryReplay`,
  `IsolationTransport`, `QueryCells`, `RepresentationSpecialize`, `Decision`). For example,
  `RepresentationSpecialize.polynomial` is not in `RepresentationSpecialize.lean`. #11930
  (terminology and directory pass) is the natural home.
- SPEC:878 says the library's namespace is `Hex.RCF.RealCoefficients`.

#### B13. Nit (DAG): a declared dependency that nothing imports

- `libraries.yml:741` lists `HexSignDetTheory`, but no module under `HexRealCoefficients/` imports a
  `HexSignDet*` module.
- `HexPolyZTheory` is used (`RealFormula.lean`, `FieldSignProgress.lean`) but only reached
  transitively.
- This is not a violation of the DAG. Drop `HexSignDetTheory` from the list or import it where it is
  meant to be used.

#### Smaller observations (no action needed or covered elsewhere)

- `FieldIsolate.grow?` (`FieldIsolate.lean:55-58`) doubles the exponent up to 64 times and would
  exhaust memory if `test` never passed.
  - The fixed-field sign is exact, so the test passes.
  - On the polynomial path the dominance enclosure is at least as tight as `lead`'s, which is decided
    positive first (`FieldIsolate.lean:80`), so the test passes once `2^E` outgrows the coefficient
    ratio.
  - It is bounded on every input I could construct, and SPEC:893-896 records the cost.
- `FieldCompile.memoNonzero` (`FieldCompile.lean:194-215`) scans its cache linearly per divisor, which
  is O(D²). D is the number of source divisors and is small.
- `FieldProgram.powNeed` (`FieldProgram.lean:147-157`) recomputes `powPlain` at each level, which is
  O(log² n). It is a specification-side requirement function used only by `run_eq` and completeness,
  not run by the tactic.
- `RepresentationCarrier.product` and `FieldCarrier.product` (`CellCheck.lean:22`,
  `FieldCarrier.lean:26`) multiply repeated atoms into the carrier. The radical then removes the
  multiplicity, at higher gcd degree (B4). Deduplicating atoms before the product would avoid that
  work.
- The polynomial path's isolation search, rows and sign table are also pure and unpolled:
  `FieldIsolate.fromQuery?` (`PolynomialBuild.lean:276`), `FieldRootSigns.Table.buildFrom` (`:288`),
  `PolynomialSigns.build?` (`:291`) and the final `check` (`:293`). SPEC:769-772 lists the unguarded
  steps but omits these. They run after the guarded chains, so their cost is polynomial in the bounded
  chain sizes, and the sign-query part is #11796. The SPEC list should name them.

### SPEC declarations relevant to part B

- Present, with signatures that capture the SPEC:
  - `FieldIsolate.propose?`, `fromQuery?`;
  - `FieldRootSigns.Table.buildFrom`;
  - `FieldCells.check`, `forall_formula`, `exists_formula`, `FieldCells.produce`;
  - `Replay.check`, `check_sound`, `buildCellsTotal_spec`;
  - `FieldBuild.produceWithin`, `produceWithin_decides`, `proposalSign`, `canonical_isSome`,
    `proposalSign_spec`;
  - `FieldProgram.run`, `get`, `getReal`, `value_plain`, `run_eq`;
  - `RepresentationSpecialize.polynomial`;
  - `PolynomialBuild.buildResult`, `buildResultM`, `buildResultM_pure`, `check`, `check_sound`,
    `check_refutes`, `chainWork`, `stepTerms`;
  - `PolynomialSigns.build?`, `PolynomialBounds.sign?`, `PolynomialRadical.build`;
  - `Field.value`;
  - the options `rcf.algebraic.directDepth`, `maxDoublings` and `signRefinements`
    (`FieldLiteral.lean:26-39`).
- Mismatched SPEC prose: SPEC:227 (which checker the kernel decides), SPEC:884-886 (the field path uses
  `Table.build`, not `buildFrom`), and SPEC:633-636 (`proposalSign` is not the producer's sign). See B6.
- Missing from the SPEC: no SPEC text describes the parallel `FieldBuild.Result.check*` checker, the
  `Replay.checkCells` API, or the `RealAlgebraicNumber` isolation route (B7).

### Cross-boundary notes for reviewer A

- `Tactic.single` (`Tactic.lean:118`) and `Preparation.lean:371` are what keep `FieldBuild.Result.check*`
  and `FieldLiteral.quoteCertificate` alive (B6, B7, #11927).
- `FieldRuntime.coefficient` (`FieldRuntime.lean:174-187`) evaluates `Coefficients.interpret`'s value
  natively after `boundPayloads`. Whether `Interpret` bounds every non-payload node before that native
  evaluation is front-end territory (the residue of #11541 finding 1, and #11407).

### Summary

| id | severity | file:line | one line |
|---|---|---|---|
| B1 | major | FieldRootSigns.lean:170-177 (IsolationCheck.lean:80-87) | Fixed-field rows rebuild each atom's remainder chain once per root (k·m chains instead of m); use `buildFrom` |
| B2 | major | FieldLiteral.lean:536-550, FieldBuildBudget.lean:70-97 | One `produceWithin` attempt is unpolled native work with no named limit; SPEC:288-303 claims heartbeats end the search |
| B3 | minor | FieldBuild.lean:185, PolynomialSigns.lean:43, FieldLiteral.lean:365,558 | Quadratic `dedup`/`eraseDups` and linear `lookup?` per key in the producers |
| B4 | minor | RadicalBuild.lean:21-33,99; PolynomialRadical.lean:20-32,63 | Radical exponent search recomputes `core^(e+1)` and the product identity for each exponent |
| B5 | minor | FieldLiteral.lean:546-563, FieldBuildBudget.lean:40-60, IsolationCheck.lean:66 | Retries rebuild radical, roots and refinement; required keys rebuild the whole table; the chain is prepared twice |
| B6 | minor | SPEC:227, 633-636, 884-886; FieldLiteral.lean:430-432 | SPEC names `FieldCells.check`, `buildFrom` and `proposalSign`, but other checkers and builders run |
| B7 | minor | FieldBuild.lean:49-103,267-296; FieldLiteral.lean:500-512,590-598; IsolationBuild.lean:42-55 | Dead or legacy parallel producers, checkers and specializations ship in `Basic` (#11920, #11927) |
| B8 | nit | FieldQuery.lean:26-54, FieldBuild.lean:99-167, FieldTransport.lean:84-87, SignInputs.lean:13-30 | One-line forwarders and renames |
| B9 | minor | CellCheck.lean:39-42, FieldDecisionProgress.lean:28-32, FieldSignProgress.lean:128-135, FieldRootSigns.lean:40-43 | Total forms with a `0` or fallback branch not classified in the SPEC (principle 8) |
| B10 | minor (suspicion) | FiniteLiteral.lean:64-68, CellCheck.lean:120-127 | Kernel checks each atom's chain per root and re-specializes atoms per use (#11921) |
| B11 | minor (suspicion) | FieldBuildBudget.lean:81-82, FieldIsolate.lean:21-30 | Search signs are uncached full Sturm queries with no Horner fast path; `count?` re-evaluates endpoints |
| B12 | nit | CellCheck.lean:196, SourceMargins.lean:24, RealFormula.lean:18 | Declarations in HexRealFormula, HexRootsTheory and look-alike namespaces (#11741, #11930) |
| B13 | nit | libraries.yml:741 | `HexSignDetTheory` declared but not imported |
