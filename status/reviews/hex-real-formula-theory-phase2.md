# Phase-2 review: HexRealFormulaTheory

- Source sha: 60022e5f55 (kim-em/hex-dev origin/main)
- Reviewer: independent reviewer agent (Opus; not the scaffolding author)
- Read-only review; dispositions are in `status/hex-real-formula-theory.scaffolding-reviewed`.

Two items must be fixed before the token. The bigger one is M1: prenex conversion is still cubic for chains of quantified conjuncts, #11605 did not fix it, and #11940 only partly describes it.

### BLOCKING

**B1. M1: prenex conversion re-widens the accumulated matrix at every join.**
- **Where:** `HexRealFormulaTheory/Normalization.lean:39-65`, called from `Scoped.toPrenexWith` at `:97-113`.
- **What is wrong:** each `Prenex.join` renames both operands' matrices to the new arity. In a nested join, the side that already holds the earlier conjuncts gets renamed again at every level above it.
  - Left-associated chain: `joinMatrix :49` widens the whole accumulated left matrix by one binder at each stage.
  - Right-associated chain: `joinLE :57`, through `Prenex.widen :44` and `Prenex.rename`, rebuilds the whole accumulated right matrix at each stage. Lean parses `A ∧ B ∧ C` right-associated, so this is the default form.
- **Cost:** take n conjuncts `∃xᵢ Aᵢ`, each Aᵢ with T terms, over p free parameters, with dense exponent vectors.
  - Work: Σₖ k·T·(p+k+1) = Θ(T(pn² + n³)).
  - Output: Θ(nT(p+n)).
  - So it is a factor Θ(n) above output-linear, about n/3 when p ≪ n. A balanced tree gets a log n factor instead.
- **Why it blocks:**
  - The factor is not a constant. It grows with the number of quantified operands.
  - `formulaNodes = 20000` allows n of about 6600, and the pass is uncancellable compiled code.
  - The kernel also evaluates it: `literalParts` proves `kernelParts (Scoped.toPrenex e) = lit` by `rfl` (`HexVirtualSubstTheory/Meta.lean:194-199`), and the certificate and refute modes do the same (`HexVirtualSubstTheory/Tactic.lean:272-274, 301-303`). There, `QF.rename` is the insertion fold (`HexMvPoly/Structural.lean:38-44`) and `Prenex.rename` nests `extend` once per binder (`HexRealFormula/Syntax.lean:627-633`).
- **Remedy:** the one an earlier Sol review proposed.
  1. One pass counts the binders of each scoped subtree.
  2. A second pass assigns each binder its final coordinate and renames each matrix leaf once, by one direct map into arity p + total binders.
  3. Prove it with one generalized `*_correct` by induction.
  4. Keep the output identical, so `prefixMap` and `Tree.prefix` order are unchanged, and pass the kernel List-only path.

**B2. Variable abstraction scans the variable array once per free variable it visits.** This is the same pattern #11863 fixed in Phase 2.
- **Where:**
  - `HexRealFormulaTheory/Reify/Assemble.lean:345-347`: `closeRun` uses `Expr.abstract nested` on the proof and both sides.
  - `HexRealFormulaTheory/Reify.lean:96-98`: `universalAt` uses `mkLambdaFVars params` on the source, proof and valuation.
- **What is wrong:** Lean's `abstract` searches the substitution array linearly for every free variable it visits (`src/kernel/abstract.cpp:14-31` in a local lean4 checkout). That is Θ(F·k) for F free-variable visits and a run of k binders, or Θ(F·n) for n parameters, where Θ(F) is canonical.
- **Why now:** the goals #12006 targets have hundreds of binders in one run. #12117 left this at the same order as the old per-binder closing.
- **Remedy:** reuse the hash-indexed `abstractIds` that already exists at `Reify.lean:242-259`, moved into `Reify/Parse.lean` or `Reify/Assemble.lean`. Use it in `closeRun` and in `universalAt`.
- **Caveat:** I have not measured it. If you rule that the reachable k makes it negligible, record it as a follow-up instead.

### NON-BLOCKING

- **#11940 needs correcting.** It says "left-associated" only. Right-associated chains, and any join whose two sides both carry binders, are also affected (B1). It should also mention the kernel-path rename cost: insertion fold plus nested `extend`. #11941 covers only `ofTerms` decode, not this.
- **Misleading docstring.** `Normalization.lean:60-64` says "Each matrix is renamed at most once, at its final arity". That holds for one `join` call, not for `Scoped.toPrenex`. Fix it with B1.
- **`atomPoly` rebuilds per-scope data for every atom.** `Assemble.lean:189-203` rebuilds `indexMap scope` and the `targets` array for each atom, Θ(width + m) each time. `scopeProjection` (`:92-97`) already computes the same data once per scope.
  - This is a constant factor, because each atom's projected terms are dense vectors of length `width` anyway.
  - Fix: cache `targets` with the projection. New follow-up.
- **`elimLets` re-walks the body once per enclosing `let`.** `Reify.lean:224-235`: a chain of k nested `let`s costs Θ(k·|body|), and the docstring at `:262-268` admits it.
  - Batching the chain into one `instantiateBeta` (which already takes an array, as `unfoldLets` does for context lets) gives Θ(|body| + Σ|vᵢ|).
  - This is meta-level preprocessing used by HexRealTactic and virtual substitution. New follow-up.
- **Unused alias.** `QF.iff_correct` (`Semantics.lean:81-82`) is now `Iff.rfl`, and #11891 removed its last user. Delete it. `Scoped.iff_correct` (`ReifyProof.lean:752`) is also `Iff.rfl`, but it is used as the typing step at `Assemble.lean:305`, so it is fine.
- **Dead code in `Tree`.**
  - `Tree.source` (`Parse.lean:33-36`) has no users in the repo.
  - The `source` field of `not`, `binary` and `quant` nodes is never read.
  - `openRun` (`Parse.lean:248-264`) gives every `quant` node of a run the run's outermost source.
  - Delete them or document them.
- **#11755 is stale.**
  - Its term-budget bullet is moot under decision 21(d).
  - Polling is now done at every collected node (`Parse.lean:245`), every arithmetic step (`Arithmetic.lean:317`) and every assembly step (`Assemble.lean:383`).
  - These loops still do not poll: `Parse.lean:123, 144, 162`, `Assemble.lean:44, 62, 340, 350`, `Reify.lean:95, 277`.
  - Refresh the issue.
- **Already tracked, still present:**
  - #11756: the coordinate tactic fallback at `Assemble.lean:138-139`. `Mathlib.Tactic.FinCases` is imported (`:10`) only for it.
  - #11757: `contextHyps` at `Reify.lean:357-360`.
  - #11941: the duplicate `Collect` copy of `MvPoly.ofTerms`, `ReifyProof.lean:58-453`.
- **Disclosed trust gap.** `Result.scopedValue` (`Reify.lean:43-48`) is built in parallel with `scopedFormula`, and nothing proves they agree. It is disclosed, every proof goes through the kernel, and consumers treat false verdicts as diagnostic only. Mention it in the token.

### CONFIRMED-CLEAN

- **Placeholders:** no `sorry`, `axiom`, `native_decide`, `admit` or `@[extern]`, and no trivial body in `HexRealFormulaTheory/**/*.lean`.
- **Wrong-shape bodies:** none apart from B1. `Poly.project` (`ReifyProof.lean:468`) has a csimp to `ofTerms`. The `iff` case of `toPrenexWith` (`:101-113`) uses every polarity it computes. `Tree.size` (`Parse.lean:42-53`) matches the expansion.
- **Fake externs and native-type detours:** none. There are no externs and no `UInt`/`Float` code.
- **Grep list** (`scaffold`, `for now`, `eventual`, `placeholder`, `Phase 1`, `bridge for`): no hits.
- **Imports and DAG:** they match `libraries.yml:97-98` and SPEC line 14. The direct `meta import HexReflect.Session` is already noted in #11758.
- **Statement faithfulness:** no extra hypotheses in any headline theorem.
  - `QF.nnf_correct` at `Semantics.lean:73`.
  - `QF.rename_correct`, `Prenex.rename_correct` and `Poly.rename_correct` at `Semantics.lean:91, 114, 84`.
  - `QF.kernel_correct` at `Evaluation.lean:292`. The decode-success premise in `Body.decode_correct` (`:254`) is the SPEC's raw-data well-formedness condition.
  - `QF.evalRat_correct` and `Body.evalRat_correct` at `Evaluation.lean:160, 240`.
  - `Scoped.toPrenex_correct` at `Normalization.lean:238`.
  - `Poly.reorder_correct` at `Variables.lean:75`.
  - `Reify.Result.proof` is `∀ ρ`, built as `toPrenex_correct ∘ transport` at `Reify.lean:104-108`. Selected assumptions become explicit antecedents (`:317-322`).
- **Aliases and core duplicates:** only `QF.iff_correct`, listed above. `QF.moveLast_correct` (`Variables.lean:20-22`) specializes a lemma from another file, which is acceptable.
- **Missing downstream API:** already covered by #11758.

### M1 VERDICT

M1 is the cubic prenex conversion of quantified conjunct chains. #11605 removed only the per-binder re-widening inside a single join. This is a Phase-2 wrong-complexity item, not a constant-factor or finite-range one: the factor grows with the number of quantified operands, the default right-associated `∧` triggers it, and it runs in uncancellable compiled code and in kernel replay. Fix it before the token.

### SPEC WORDING

**1. Line 164** (HEAD), stale under decision 21(d):
&gt; "- Thread the term and coefficient-bit budgets through the consumer, and"

`HexReflect/Budget.lean:45-52` has exactly one dimension, `coefficientBits`, and it is a per-operation limit, not a running total (`:29-31`). The reifier charges it before every lcm, product, power and division (`Arithmetic.lean:162, 223, 329, 356, 375`) and folds in the ring batch's usage (`Reify.lean:142-143`).

A replacement naming `coefficientBits` is accurate. I suggest making the per-operation point explicit:
&gt; "- Pass hex-reflect's `coefficientBits` guard, its budget's only dimension (decision 21(d)), to the ring batch, and apply the same per-operation limit to every rational the reifier evaluates, before the bignum operation runs; and"

**2. Lines 168-169**, which the code contradicts (#11755):
&gt; "the reifier's loops call `Core.checkSystem` once per step"

Either add polls to the loops listed above, or narrow the sentence to "the collection walk, the arithmetic walk and assembly call `Core.checkSystem` once per node".

**3. Lines 195-197 and 202-204** ignore arity:
&gt; "so that work can be linear in `Tree.nodeCount`" … "`Config.formulaNodes` (20000) is therefore an *uninterruptible-evaluation guard*"

With dense exponent vectors, prenex output is Θ(nodes × final arity), and today's work is a further factor n above that (B1). After B1, I propose:
&gt; "so that work is linear in its output, `Tree.nodeCount` times the final arity under dense exponent vectors"

**4. Lines 262-264** ("prenex conversion of a biconditional with a quantified operand is output-sensitive") are correct as the target, but the code does not meet them until B1 lands. No wording change is needed.