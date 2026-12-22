# Phase-2 review: HexCAD

This record has three parts:

1. The first reviewer's independent Phase-2 review, at `558cad772`, with its disposition after Sol's audit. It is reproduced below with private-ledger references replaced by public links, so its line numbers refer to that revision.
2. The HexCAD findings of the cross-library design review (triage G3a, at `6b56117878`).
3. A delta re-check against `main` at `cb134d2476`, by a fresh reviewer agent (non-author), see `hex-cad-phase2-recheck.md`. It confirms how every finding of parts 1 and 2 was resolved and repeats the `PLAN/Phase2.md` scans. Sol (Codex, GPT-6.2) gave it an independent read (`hex-cad-phase2-sol.md`).

---

## Part 1. First review at `558cad772`

- Source: kim-em/hex-dev `origin/main` @ `558cad772`
- Reviewer: Claude, an agent session that did not write the library
- Scope: `HexCAD.lean` and `HexCAD/{Projection,Decompose,Solution,QE,Cert}.lean` (about 1830 lines), read against `HexCAD/SPEC/hex-cad.md`, `SPEC/design-principles.md` §7 and the `PLAN/Phase2.md` questions.
- Read-only review: nothing was built or run.

**Severity.** A **blocker** must be fixed before the token. A **minor** item can be a follow-up.

## Blockers

| # | Location | Issue |
|---|---|---|
| B1 | `HexCAD/Cert.lean:83-85` (`homEval`) | Computes `Σ_j c_j e^{d-j} r^j` with a fresh `LiteralSample.powZ r j` for every term. `powZ` is linear repeated multiplication (`HexCoverings/Sample.lean:85-88`), so a degree-`d` evaluation costs Θ(d²) `ZPoly` products. Horner in `r`, with the powers of `e` built up as it goes, needs only `d`. It runs on the kernel path: `Link.check`, once per chain point and per child below the root, plus once per parent coordinate (`:91`, `:99-100`). Export runs it natively too (`:489`, `:494`). This is the same pattern as HexCoverings' B1 (`BPoly.evalAt` and `termValue`). Fix: rewrite it as Horner and reprove `HexCADTheory.eval_homEval` (`HexCADTheory/Link.lean:37`). |

## Minor (follow-up acceptable)

### Complexity and shape

- **M1, interval powers** (`Decompose.lean:55-60`, `polyBox`). Each term rebuilds `x_i^e` by `e` interval products. A power table per coordinate, built once per call, is the canonical shape. The enclosure is the same, because exact rational interval products are associative. This is native only, on the `nonzeroSign` path of every cell sign. It is degree-1 for the `liftLines` family, so it does not show up in the current bench.
- **M2, export redoes the root isolation the lifting did** (`Cert.lean:566-571`). `exportCoverM` calls `rootsOver` for each member of `famL` and then calls `stackOfM` again for the same family (`:571`). The lifting has already computed both. Constant factor only, no change in complexity.
- **M3, `Projection.file` deduplicates with `insertNew` on a list** (`Projection.lean:88-91`). Filing `F` factors is Θ(F²) polynomial comparisons; a hash set would make it linear. Factor sets are small.
- **M4, duplicated QE attempts** (`QE.lean:318-333`). When McCallum or Lazard is refused, `attempt` already falls back to Collins at the same augmentation. If the result is not projection-definable, `definable .collins` then reruns Collins at augmentation 0 and `n`. A run that is not definable can do up to two whole Collins eliminations twice.
- **M5, `coeffsAfter` is quadratic** (`Cert.lean:201-203`). It uses `eraseDups` plus one filter per distinct tail: Θ(t²) in the number of terms, on the Lazard kernel path (`lazardSteps`). Lazard nullifications are rare and the term counts are small.

### Aliases, dead code, duplicates

- **M6, `checkQE` is a one-line alias of `replay`** (`Cert.lean:348-359`). The SPEC itself says "`checkQE` is `replay`" (`hex-cad.md:171`). That alias was left over when `checkQE` used to refuse Lazard. Keep `checkQE`, the name the headline theorem and the tactic use, and delete `replay`. Call sites: `HexCADTheory/Cert.lean:651` and `conformance/HexCAD/Conformance.lean:476-507`.
- **M7, conformance tests a copy of the projection, not the projection itself.** `buildM` inlines the McCallum and Lazard projections (`Projection.lean:254-261`). `mcCallumRaw(M)` and `lazardRaw(M)` (`:171-201`) are a separate copy that only conformance exercises (`Conformance.lean:91-102`). `buildM` should call them, or conformance should test `buildM`.
- **M8, unreferenced pure wrappers.** These have no callers in the repository: `fileDerivs`, `closeDeriv` (`Projection.lean:106,126`); `AtomInfo.ofAtom?` and `Matrix.ofQF?` (`Decompose.lean:213,227`); `selectFactors` (`Solution.lean:79`); `pointWith` (`Cert.lean:513`). They are for Phase 6's zero-reference review.

### Documentation and SPEC

- **M9, `Projection.lean`'s module docstring is out of date** (`:14-15`). Its first line says "under Collins' or McCallum's operator", but Lazard's operator is implemented and described further down the same docstring.
- **M10, `Cover`'s docstring has a garbled sentence** (`Cert.lean:142-143`): "Under Lazard's McCallum's and Lazard's operators".
- **M11, the SPEC misplaces `checkQE_sound`.** Its soundness paragraph cites `HexCADTheory/McCallum.lean` (`hex-cad.md:173-175`). The theorem is in `HexCADTheory/Lazard.lean:230`. This is fixed in the HexCADTheory SPEC refresh.

## Phase-2 questions

- **Placeholders and trivial returns.** None. Every `def` computes its documented value. `exportCertM` returns a trivial cover for `N = 0`, but it is correct there: `replay` ignores the certificate for a closed matrix (`Cert.lean:350-351`).
- **Algorithmic shape against the SPEC.** These match:
  - the Collins projection reused from HexCoverings;
  - Hong's augmentation (`closeDerivM`);
  - McCallum and Lazard projections with the squarefree-basis check and primitivity certification (`primCertM`);
  - stacks from `rootsOver`, with Lazard evaluations for nullified factors under Lazard (`stackOfM`, `lazardExps`);
  - signs from stack bookkeeping plus interval evaluation at doubling precision, with an exact fallback (`nonzeroSign`);
  - partial mode (`liftStack`, Collins and Hong);
  - the Brown solution formula (`selectFactorsM`, `widenM`, `pruneM`, smaller of the formula and its complement);
  - the augmented retry, and re-evaluation at the free samples (`qeRunM`).
- **Complexity.** B1 is the blocker; M1 to M5 are minor. Stacks sort their roots with `mergeSort` and index them by binary search, which gives the `Θ(n³ log n)` `liftLines` model of the SPEC. That model still has no retained measurement; it is a Phase-4 item.
- **Externs and native types.** HexCAD has no `@[extern]` and no native numeric types.
- **Grep words.** The grep for scaffold, for now, eventual, placeholder, Phase 1 and "bridge for" finds nothing.
- **DAG.** The imports are `HexCoverings.*` and `HexRealFormula.Prenex`, which matches `libraries.yml` (`[HexCoverings, HexRealFormula]`). No Mathlib.
- **Downstream API.** Everything `HexCADTheory` and `HexRealTactic` use exists, including the `EIO` entry points (`qeRunEIO`, `exportCertEIO`, `proveEIO`). The open-PR consumer `HexVirtualSubstTheory/CAD.lean` (#11278) goes through the tactic.

## Disposition after Sol's independent audit

Sol judged this review inadequate as first written. Each Sol finding was checked against the source; the classification below replaces the one above.

### Blockers with the fix in HexCAD

- **A.** `homEval` (Cert.lean:83): homogeneous Horner, with `eval_homEval` reproved. Reuses the HexCoverings helper.
- **B.** `divDerivK` (Cert.lean:194) and `divDerivIn` (Decompose.lean:91) use `Hex.Nat.choose`, the exponential Pascal recursion; its `@[csimp]` helps compiled code only. Fix: use `Hex.Nat.binom`, with `binom_eq_choose` in `kpoly_divDerivK`.
- **C.** Native costs:
  - `polyBox` (Decompose.lean:55): a power table per coordinate.
  - `Projection.file` (Projection.lean:88): keyed deduplication.
  - `qeRunM` (QE.lean:134-149): no repeated attempts.
  - `widenM`, `selectFactorsM` and `pruneM` (Solution.lean): incremental checks.
- **D.** On the Lazard kernel path: `coeffsAfter` (Cert.lean:201) groups in one pass, and `lazardSteps` (Cert.lean:210) stops re-appending its obligations.
- **E.** Export reuses the lifting's per-member roots and stack (Cert.lean:566-571). This is sequenced after #11497, which edits the same lines.
- **F.** The alias `replay` is deleted.
- **G.** The `liftLines` model: every cell records one sign per factor of its level, so the decomposition's output alone is Θ(n⁴):
  - Θ(n³) top cells × n line factors;
  - Θ(n²) base cells × Θ(n²) level-1 factors.

  The SPEC's Θ(n³ log n) is wrong. The SPEC and the bench model are corrected to Θ(n⁴) (#11552), and Phase 4 measures it.

### Blockers with the fix in HexCoverings

- The compiled producer computes PSCs and eliminants by Laplace expansion (HexCoverings/Projection.lean:47-85, Lifting.lean:246).
- `factOf` re-isolates a member's roots for every point (RefuteExport.lean:188).
- `BPoly.evalAt` and `LiteralSample.termValue` rebuild powers.

HexCAD's token waits for these fixes.

### Sol findings rejected, with evidence

- **`closeDerivM` "should process each new factor's immediate derivative once."** That shortcut does not yield Hong's augmented projection. Thom's lemma for `f` needs sign conditions on every successive derivative `f, f', f'', …`. If `f' = c ∏ gᵢ^{eᵢ}`, then `f''` is a sum of products involving the `gᵢ'`, so the signs of the `gᵢ` and `gᵢ'` do not determine its sign. The factors of `f''` are therefore not in the closure of the factors of immediate derivatives. `fileDerivsM` files every successive derivative of each member, which is what Thom's lemma needs. The repeated factoring is a constant factor, not a change in complexity.
- **`buildM` skips the basis check at the first level (`k = 0`).** The SPEC sanctions this (hex-cad.md, "The producer does not project the first level…"), and the producer is still correct without it. The first level is lifted over `ℝ⁰`. Its cells are the roots of its factors and the open intervals between them, so every lower-level projection member is order-invariant, and Lazard-valuation-invariant, on every first-level cell. Nothing about the first level's factor set needs a basis condition for the producer's decomposition to be correct. The checker's basis check at the first level decides whether a certificate is accepted, and export falls back to Collins if it fails. The fix here is a docstring: `buildM` refuses non-basis levels above the first only.
- **Checker list indexing is "quadratic traversal"** (`children[c]?` and `contains` over `pts`, Cert.lean:324-329). This is O(m²) per cover, for a stack of `m = 2r + 1` cells. Every cell already checks a root-count fact per member, which is Θ(m·F) with `F` members. Also `r ≤ F·d`, so `m = O(F·d)` and the index cost has the same order as the work every cell does anyway. Kept as minor. The repeated bound lookup inside `checkSector` is HexCoverings code, outside this review.
- **`Stack.signs` searches the root list linearly** (Decompose.lean:152). That costs `deg` per factor per cell, which is bounded by the size of the sign output itself. Minor.

### Measured dispositions

- **B (`Hex.Nat.binom`).** Kept. Six AB/BA pairs on one leased core over 4 Lazard `cad` goals:

  | | wall | type checking |
  |---|---|---|
  | before | 19.96 s | 16.82 s |
  | after | 19.95 s | 16.84 s |

  The cost is neutral, and the change removes the exponential worst case (#11536).
- **C, `polyBox` power table.** Rejected by measurement. Six AB/BA pairs of `hexcad_bench` fixed cases: the table version is 1.009-1.025× slower on all 7 cases (Kahan 1.020, Davenport–Heintz 1.025). The fixed families have degrees 1-4, so allocating the table costs more than the multiplications it saves. The enclosure is identical either way. Minor.
- **C, `qeRunM`.** Kept: it removes the duplicate Collins attempts on the non-definable path, and the attempt order on the definable path is unchanged.
- **D, `coeffsAfter` grouping and `lazardSteps` appends.** Rejected with evidence. `coeffsAfter` costs Θ(t·g) for a member of t terms with g distinct suffixes, and the kernel cost is measurable on large dense members: `decide +kernel` on `(lazardSteps g [2, 2]).2.length` takes 0.27 s for a dense 125-term member and 2.08 s for a dense 343-term member with exponents `[3, 3]`. Only nullified members (`Fibre.exps` nonempty) reach `lazardSteps`, though. Exporting every HexCAD corpus case under Lazard's operator gives 3 nullified fibres in total: product-value has 1, with 2 terms and 2 obligations, and quadratic-root has 2, with at most 3 terms and 3 obligations. The other 13 cases have none, and the conformance nullified goals have 2-term members. Each obligation also costs a `checkSign` at the parent sample, which is at least linear in its size. A paired measurement on `cad` goals would therefore measure noise. The faster grouping needs a stable sort plus a proof that each group equals `coeffAt`, which is not justified here. The append in `lazardSteps` runs once per base level (k ≤ n), so it adds O(k·|obls|). Minor.
- **A, homogenized Horner in `homEval`.** Dropped: the data does not support it. All runs are AB/BA pairs on one leased core, before = #11536, kernel type-checking time summed over the goals:
  - `let q := go cs` variant, 5 low-degree goals, 6 pairs: type checking 14.79 → 14.03 s mean, medians 14.17 → 14.05 s. Wall 20.57 → 20.32 s.
  - Same variant, 3 goals with samples of degree 5–9 (`x^5 = 2`, `x^4 = 3 ∧ y^2 = x`, `x^3 = 2 ∧ y^3 = x`), 3 pairs: type checking 2.68 → 2.84 s (+6%), and slower in every pair. Wall 17.77 → 18.66 s.
  - `match go cs with | (v, s)` variant, the degree 5–9 goals, 3 pairs: type checking 3.30 → 3.19 s, wall 19.10 → 19.38 s. Inconclusive.
  - The same `match` variant, the 5 low-degree goals, 3 pairs: type checking 14.23 → 14.23 s, wall 20.31 → 20.19 s. Neutral.

  In the kernel, the per-coefficient powers cost no more than the Horner products. The quadratic term count is unchanged either way, since each step multiplies by `r`.
- **E, export reuses the members' roots for the stack.** Kept. `exportCertM` isolated every member's roots twice over each sample, once for `roots` and once more inside `stackOfM`. It now merges `roots`. Four AB/BA pairs on one leased core, `Cert.certify` over all 15 corpus cases under each of the three operators, 3 repetitions, with 135/135 certified in both arms: before 40.6 / 40.6 / 40.8 / 44.5 s, after 38.5 / 38.9 / 38.7 / 38.4 s. The medians are 40.7 and 38.6 s, so the change is about 5% faster, and faster in every pair. The re-isolation per point inside `factOf` belongs to HexCoverings.

---

## Part 2. Design-review findings for HexCAD (triage G3a, `6b56117878`)

The cross-library design review read HexCAD and HexCADTheory twice, independently: Fable (CAD-1…18) and Astra (CAD-1…3, CADT-1…2). Triage G3a re-checked every finding against `6b56117878` by reading the code; nothing was built. These are its HexCAD findings and dispositions. Findings merged with a HexCoverings finding carry both labels.

| Finding | Triage disposition |
|---|---|
| Astra CAD-1: `cad` declines a true `P ↔ R` whose answer has a factor outside the projection of `P` (release-blocker) | FIX: fall back to `proveTrue` on the whole equivalence. Adding the answer's polynomials to the projection is a later ISSUE |
| Fable CAD-1: the `exportDegree` product bound fires before the tower branch of `presentation` | FIX: on the tower branch bound the exact field degree; long term, ISSUE (COV-05, triangular or tower samples) |
| Fable CAD-2: export computes a sample's presentation three times per point | FIX: return the `Presentation` from `exportSample` and pass the parent's down |
| Fable CAD-3 + COV-20: roots re-isolated across samples, levels and export | ISSUE |
| Fable CAD-4 + CAD-8b + COV-06: three compiled lifting paths with no tick and no named guard (release-blocker) | DECIDE: ruled that every compiled stretch reaches a tick within about 1 s (see #12104) |
| Fable CAD-5: the Collins projection check runs at level 0 | FIX |
| Fable CAD-6: the SPEC says HexCAD adds no second projection or lifting implementation | FIX (SPEC) |
| Fable CAD-8: `freeCells` runs twice and is unpolled | FIX: store the cells in `Run` |
| Fable CAD-9: the limits text omits the export guards; the operator downgrade is silent | FIX |
| Fable CAD-10 + COV-09 + Astra CAD-3: dead twins and helpers | FIX: delete them |
| Fable CAD-11: `mcCallumRaw(M)` and `lazardRaw(M)` are tested but never used | FIX |
| Fable CAD-12: two unreachable branches | FIX: delete them |
| Fable CAD-13: `checkQE_formula` has no axiom check and no use | FIX |
| Fable CAD-15 + COV-14: SPEC measurement journals and plans | ISSUE |
| Fable CAD-16 + COV-19: overloaded and coined names | ISSUE |
| Fable CAD-17: `homEval` recomputes `r^j` for every `j` | FIX: homogeneous Horner |
| Fable CAD-18: a signature clash reruns projection and lifting from scratch | ISSUE |
| Astra CAD-2: solution-formula minimization is O(Y·N·w²) | ISSUE (low) |
| Astra CADT-1 + COV-03: the ticked node and cover walks are unproved copies | ISSUE: one walk generic in the monad, with an `Id` theorem |
| Astra CADT-2: a "false" report rests on compiled, unproved evidence | FIX: call it a compiled diagnosis |

---

## Part 3. Delta re-check at `cb134d2476`

Reviewer: fresh reviewer agent (non-author), see `hex-cad-phase2-recheck.md`. Sol gave an independent read at `be484b634d` (`hex-cad-phase2-sol.md`). This part re-checks every finding of Parts 1 and 2 against the source at `cb134d2476`, and repeats the `PLAN/Phase2.md` scans. The re-check was read-only except for the fixes it led to: #12238, #12261, #12272, #12292, #12367 and the docstrings and solution-formula loops of the HexCAD token PR. The line numbers in this part refer to `cb134d2476` with the HexCAD token PR's docstrings.

### First-review findings (Part 1)

| Item | Status | Evidence |
|---|---|---|
| A (B1): `homEval` | dropped by measurement in Part 1, then made homogeneous Horner by #12019 for Fable CAD-17 | `HexCAD/Cert.lean:84-86` (`homEval.go`); `HexCADTheory/Link.lean:36` (`eval_homEval_go`) |
| B: kernel binomials | fixed by #11536 | `Hex.Nat.binom` at `HexCAD/Cert.lean:205` and `HexCAD/Decompose.lean:102` |
| C, M1: `polyBox` power table | rejected by measurement (Part 1) | unchanged |
| C, M3: `Projection.file` deduplication | fixed by #12261 | `Projection.Filed`: one hash set per level, under the `BEq` of `MvPoly`. Projection descriptors and `qe` outputs are byte-identical on the CAD corpus under all three operators, and paired timing on the largest case is neutral |
| C, M4: repeated Collins attempts in `qeRunM` | fixed by #11542 | `HexCAD/QE.lean:162-172` (the `tried` augmentations) |
| C: incremental checks in `widenM`, `selectFactorsM` and `pruneM` | fixed in the HexCAD token PR, which implements both remedies below; #11959 stays open for reusing levels after a signature clash | `selectFactorsM` (`HexCAD/Solution.lean:68-77`) runs `w` trials, each restricting and hashing every signature (`restrict` :53-54, `disjoint` :62-64): O(w²·(Y+N)) for `w` factors and `Y`, `N` true and false signatures. `widenM` (:80-94) checks up to three candidates per position against every false signature with `Term.admits` (:49-50): O(w²·N) per term, at the width `selectFactorsM` kept (`describeM` :136-141). `pruneM` (:98-117) already updates its counts. A sweep at Y = N = 64 (pinned to one automatically selected CPU, three runs per width, all kept) gives local exponents in `w` from 8 to 512 of 1.35–2.07 for `selectFactorsM` (0.32 ms to 463 ms) and 1.81–2.22 for `widenM` over all 64 terms (3.0 ms to 8.9 s). On every HexCAD corpus case under all three operators, `w` ≤ 15 (`kahan-centre`, Collins), `Y + N` ≤ 35 and the kept width ≤ 3, about 1 ms. The `cad` tactic does reach these loops: it treats local real variables as free parameters, and `proveIff` (`HexCADTheory/Tactic.lean:244-250`) reaches `solutionM` through `certificate`, `proveEIO`, `proveM` and `qeRunM`, which builds a solution formula whenever there is a free coordinate (`HexCAD/QE.lean:135-140`). The conformance example `(a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0` (`conformance/HexCADTheory/Conformance.lean:93-94`) takes this path. On the rcf usefulness corpus, 122 of 505 goals under `rcf` and 389 of the 443 goals with binders under the `cad` method reach `solutionM` (577 calls, `w` ≤ 16 and ≤ 27 respectively, median 3); the previous and new bodies give equal formulas on every call. Both loops tick through the tactic's `Core.checkSystem` (`HexRealFormulaTheory/Reify.lean:23-24`, passed down by `qeRunM` at `HexCAD/QE.lean:140`): `selectFactorsM` once per trial (:72) and `widenM` once per position (:84), so the longest gap at `w` = 512 is one trial, about 1 ms. Remedies, both implemented in the HexCAD token PR with output identical to the previous bodies; a selection trial costs `O(Y + N)` plus `O(w)` for each exact comparison it attempts (each pair of a true and a false signature with equal hashes, including a real clash, after which the trial stops). With signs in `{-1, 0, 1}`, distinct restrictions share a hash only through a 64-bit sum coincidence, so a trial is expected to attempt `O(1)` comparisons; adversarial collisions could force `Y·N` comparisons per trial, `Θ(w²·Y·N)` in all: per-false-signature counts of rejecting positions in `widenM` (O(Y·N·w), about 25 lines) and an additive per-coordinate signature hash in `selectFactorsM` (expected O(w·(Y+N)), about 30 lines). Paired against the previous bodies at Y = N = 64 (five trial-major trials alternating AB and BA, pinned to one automatically selected CPU, all kept, equal output in every trial), the solution formula takes 8.54–8.82 ms before and 3.66–3.75 ms after at `w` = 48, and 30.2–31.6 ms before and 5.28–5.41 ms after at `w` = 128. On the cells of `P_20` (`w` = 40) it takes 32.2–33.7 ms before and 3.44–3.60 ms after. The numbers above are the record of the sweep. The #11959 comment 7896248420 gives the earlier assessment, a constant-factor cost, which this row supersedes. |
| D, M5: `coeffsAfter`, `lazardSteps` | rejected with evidence (Part 1: kernel timings and a corpus count of nullified fibres) | unchanged |
| E, M2: export re-isolates roots | fixed by #11566 | `HexCAD/Cert.lean:706-708` (the members' roots) and `:713-714` (the stack's roots merged from them) |
| F, M6: the alias `replay` | deleted by #11536 | no `def replay`; `checkQE` at `HexCAD/Cert.lean:359` |
| G: the `liftLines` model | Θ(n⁴), fixed by #11552 | `HexCAD/SPEC/hex-cad.md:628` |
| HexCoverings blockers (compiled Laplace, re-isolation in `factOf`, power rebuilds) | fixed in HexCoverings | `status/hex-coverings.scaffolding-reviewed` |
| M7: raw projections tested, not used | fixed by #12019 (Fable CAD-11) | `buildFromM` calls `mcCallumRawM` and `lazardRawM` (`HexCAD/Projection.lean:302-307`), which both call `basisResM` (`:231`, `:250`) |
| M8: unreferenced wrappers | `fileDerivs`, `closeDeriv` and `selectFactors` deleted by #12019 (Fable CAD-10), `pointWith` by #11730; `AtomInfo.ofAtom?` and `Matrix.ofQF?` deleted by #12367 | |
| M9: module docstring omits Lazard | fixed by #12261 | `HexCAD/Projection.lean:14-15` |
| M10: garbled `Cover` docstring | fixed in the HexCAD token PR, which also names the Lazard evaluation of a nullified member | `HexCAD/Cert.lean:148-152` |
| M11: the SPEC misplaces `checkQE_sound` | fixed by #11533 | `HexCAD/SPEC/hex-cad.md:238-248` |

### Design-review findings (Part 2)

| Finding | Status | Evidence |
|---|---|---|
| Astra CAD-1 | fixed by #12008; the projection extension is #11958 | `HexCADTheory/Tactic.lean:302-305`; `conformance/HexCADTheory/Conformance.lean:51-53` |
| Fable CAD-1 | fixed at sample export by #12272; a sample whose degree product exceeds `exportDegree` and whose largest coordinate has degree above `towerDegree` (16) still declines by the product unless its coordinates are read off | `HexCoverings/Model.lean` (`presentationWithin`, `degreesDivide`, `towerDegree`); the conformance proof of `∃ x y, y ^ 9 = 2 ∧ x = y ^ 2` (`conformance/HexCADTheory/Conformance.lean`) |
| Fable CAD-2 | carried on #11951 (comment); its tick aspect was tracked in #12104, now closed | |
| Fable CAD-3 | carried as #11951 | |
| Fable CAD-4, CAD-8b | partly fixed: ticked under that ruling, and #12225 ticks `linkOf` (the longest gap on S4 from 908 ms to 75 ms). The pure `linkWith` span (Horner evaluation, sign witnesses and the walk over the parent's coordinates) still runs without a tick; it is at most the 75 ms longest gap on S4, and its growth on larger inputs is carried as #12332. the work for #12132 ticked `Cover.canonical` and measured the alias scans and fibre checks clear | `linkOfM_id` (`HexCAD/Cert.lean:639`) |
| Fable CAD-5 | fixed by #12019 | `HexCAD/Cert.lean:267`; the estimator matches it after #12238 (`HexCAD/LaplaceWork.lean:29`) |
| Fable CAD-6 | fixed by #12019 | |
| Fable CAD-8 | fixed by #12008, with the cells collected under ticks by #12010 | `Run.cells` (`HexCAD/QE.lean:81`), read at `HexCAD/Cert.lean:931` |
| Fable CAD-9 | fixed by #12008 and #12061 | `HexCAD/SPEC/hex-cad.md:92` (the projection guard) and `:123-149` (`exportDegree`, `exportFuel`, `replayDetSize`); the operator fallback is traced at `HexCADTheory/Tactic.lean:184` |
| Fable CAD-10, CAD-12 | fixed by #12019 and #12008 | |
| Fable CAD-11 | fixed by #12019 | as M7 |
| Fable CAD-13 | fixed by #12019; the restated proof was removed by #12238 | `HexCADTheory/Formula.lean:186`, `:209` (`#print axioms checkQE_formula`); used by the conformance `cad_formula` driver (`conformance/HexCADTheory/Conformance.lean:341`) |
| Fable CAD-15 | carried as #11954 | |
| Fable CAD-16 | carried as #11955 and #11787 | |
| Fable CAD-17 | fixed by #12019 | as A |
| Fable CAD-18, Astra CAD-2 | CAD-18 (reusing levels after a signature clash) carried as #11959; Astra CAD-2 (`widenM`, `pruneM`) fixed in the HexCAD token PR for `widenM` (see the incremental-checks row), with `pruneM`'s removal pass already incremental | |
| Astra CADT-1 | fixed by #12059: the ticked walks are proved equal to the pure checks they precompute, and the soundness theorem and the tactic use `checkQE` itself | `projOKM_id`, `checkNodeM_id`, `checkCoverM_id`, `checkQEM_id` (`HexCAD/Cert.lean:491-555`) |
| Astra CADT-2 | fixed | `HexCAD/SPEC/hex-cad.md:334` ("a compiled diagnosis, not a proof") |

**Fable CAD-1.** #12272 bounds the degree of the field export works in. It bounds the largest coordinate degree first, and recovers the others in that coordinate's field only when their degrees divide it (exact: a subfield's degree divides the field's). When the product of the degrees exceeds `exportDegree`, it recovers only up to `towerDegree` (16), because the recovery's power table costs 0.9 s at degree 16 and 74 s at 32. It applies the product bound only before the primitive-element search. Tower samples whose product exceeds 64 now export when their largest coordinate has degree at most 16 or their coordinates are read off; above that they still decline by the product. Every sample main admitted keeps its result: the skipped recovery would have returned `none` (`ofAlgebraics?_mapM_eq_none`, #12292), and the link exporter's unbounded `presentation` is unchanged. On the `rcf` usefulness corpus (505 goals, main and #12272 in an AB/BA pair) no goal was lost; one goal near the 60 s timeout proved in both #12272 runs and timed out in both main runs. The slow power table is #12270.

### New findings of this re-check

| Finding | Status |
|---|---|
| `LaplaceWork.projOK` counted Collins' projection at `k = 0`, which the checker skips | fixed by #12238 (`HexCAD/LaplaceWork.lean:29`) |
| `checkQE_formula` re-proved `checkQE_sound_prenex` | fixed by #12238 (`HexCADTheory/Formula.lean:186`) |
| The corpus replay carried a copy of `quoteOperator` | fixed by #12238 (`conformance/HexCADTheory/Replay.lean:59`) |
| `buildM`'s docstring said a McCallum or Lazard level that is not a squarefree basis is refused, but the first level is not projected | fixed in the HexCAD token PR (`HexCAD/Projection.lean`) |
| `Projection.file` deduplicated on a list | fixed by #12261 (as M3) |
| The Laplace-work estimator's docstrings claimed more coverage than it has (#12221 (ii)) | fixed in the HexCAD token PR: on a certificate export did not produce, the estimate can be off in either direction (`HexCoverings/LaplaceWork.lean`) |
| `LaplaceWork.qe` deduplicates by `(k, fam)` and ignores `rc` (#12221 (i)) | open; export never produces the case |
| The replay times a second Collins check (#12221 (iii)) | open; conformance timing only |

### `PLAN/Phase2.md` scans at `cb134d2476`

- **Grep words** (`scaffold`, `for now`, `eventual`, `placeholder`, `Phase 1`, `bridge for`) in `HexCAD.lean` and `HexCAD/`: no hit.
- **Forbidden constructs:** no `sorry`, `axiom` or `native_decide`.
- **Externs and native types:** no `@[extern]`, and no `UInt64`, `UInt32`, `UInt8`, `Float` or `USize` at `cb134d2476`. The HexCAD token PR adds `UInt64` signature hashes (`coordHash`, `keptHash`, `disjointKept` in `HexCAD/Solution.lean`), whose bodies use native `UInt64` arithmetic (`mixHash`, wrapping `+` and `-`).
- **Imports:** `HexCoverings.*`, `HexRealFormula.Prenex` and `Std`, which matches `libraries.yml` (`[HexCoverings, HexRealFormula]`). No Mathlib.
- **SPEC coverage:** every HexCAD declaration that `HexCAD/SPEC/hex-cad.md` names exists. The T7 decomposition certificate (`hex-cad.md:382-398`) has no declaration and is carried in `reports/deferrals/HexCAD.md` (#11096).
- **Placeholders:** none at the data level. Every `def` added since `558cad772` computes its documented value: the ticked twins and their `_id` theorems, `LaplaceWork`, `Projection.Filed` and the projection guard.
