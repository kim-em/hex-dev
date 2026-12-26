# hex-real-tactic

One tactic for real arithmetic. `HexRealTactic` makes `rcf` the single
front-end for the decision procedures over `ℝ`. It reads the shape of the
goal, keeps the methods that can apply, and tries them in a fixed order, set
by measured cost (§ Dispatch order), until one closes the goal. The table
lists the methods in that order:

| Method | Tactic | Library | Goals |
| --- | --- | --- | --- |
| univariate | `rcf` | [hex-rcf](../../HexRCF/SPEC/hex-rcf.md) | one quantified real variable, ℤ/ℚ, algebraic and registered-constant coefficients |
| Positivstellensatz | `rcf (method := .psatz)` | [hex-virtual-subst](../../HexVirtualSubst/SPEC/hex-virtual-subst.md) | universal polynomial goals refuted by products of the hypotheses, the negated goal and squares |
| virtual substitution | `virtual_subst` | [hex-virtual-subst](../../HexVirtualSubst/SPEC/hex-virtual-subst.md) | any quantifier structure, low degree in the quantified variables |
| coverings | `nra` | [hex-coverings](../../HexCoverings/SPEC/hex-coverings.md) | one block of `∀` or of `∃` over a quantifier-free polynomial body |
| CAD | `cad` | [hex-cad](../../HexCAD/SPEC/hex-cad.md) | any polynomial first-order goal, including quantifier elimination `P ↔ R` |

A linear sentence over `ℚ` is first replaced by the same sentence over `ℝ`
(§ Rational goals), which the methods then decide.

The front-end adds no trusted step. Each method closes the goal through its
own kernel-checked certificate and soundness theorem, with one exception: the
registered-constant handlers of the univariate method (`HexRealCoefficients`)
prove some goals, by direct containment, from the facts of a constant's
enclosure with `norm_num` and `nlinarith`, whose proofs the kernel checks
like any other proof term. The proof construction `rcf` ships uses no
axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and no
`native_decide`. `Hex.RCF.checkProof` audits the axiom dependencies of the
proof term returned by every successful handler of the univariate method,
including handlers a caller installs. Outside that audit, declarations the
caller supplies carry their own dependencies into the term. These are a hint
proof that is used, a term of the goal (purification applies its proof to the
goal's original terms), and anything the shipped tactics consult in the
environment while building the proof, such as rewrite theorems in the simp set `push_cast` reads in the
rational transfer, `positivity` and `norm_num` extensions that purification
uses to prove guards, and optional `Real.pi` bounds.

## Headline correctness theorem

```lean
theorem Hex.RealTactic.Rational.Formula.transfer {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (φ : Formula) (ρ : List ℚ) :
    denote ℚ φ ρ ↔ denote K φ (ρ.map (↑))
```

(`HexRealTactic/Rational.lean`). A linear formula has the same meaning over
`ℚ` and over every ordered field, for rational values of its free variables.
It is this library's single headline correctness theorem, and the rational
path (§ Rational goals) uses it. The proof follows the algorithm:
`qe_correct` shows that Ferrante–Rackoff elimination of the quantifiers
preserves meaning over every ordered field, `qe_qf` that its output is
quantifier-free, and `transfer_qf` that a quantifier-free linear formula
means the same over `ℚ` and over `K`. The tactic applies it to sentences, as `transfer_nil`.

The end-to-end post-condition of `rcf` is that a goal it closes is true.
`rcf` is a metaprogram: it constructs a proof term for the elaborated goal, and
the kernel checks it, so the kernel enforces the post-condition by checking every
proof term `rcf` produces (for the axioms that term may use, see the start of
this SPEC).
`HexRealTactic` imports Mathlib, so it is its own theory companion.
`Rational.Formula.transfer` is the headline for the semantic content this
library adds, the transfer of linear goals from `ℚ` to ordered fields, and it
covers the rational path only. The other paths rest on the closing lemmas of
the libraries that own their methods, together with the kernel's check; these
lemmas are admissible under clause (b) of PLAN/Conventions.md § Headline
correctness theorem as public checker API. Route by route:

- univariate → `Hex.RCF.check_sound`.
- common-field rational lowering (when reification of a goal yields no
  coefficients and `rationalGuards` accepts its divisors, or when source
  planning leaves no algebraic leaf) → `Hex.RCF.proveRationalGoal`, closing on
  `Hex.RCF.check_sound`, lifted back by `Iff.mp` with the reification's
  sentence equivalence.
- virtual substitution, scoped → `Hex.VirtualSubst.decideScoped_correct`.
- virtual substitution, refutation (`psatz`) →
  `Hex.VirtualSubst.refuteSentence_correct`.
- virtual substitution, prenex → `Hex.VirtualSubst.traceDecide` (traced
  replay), `Hex.VirtualSubst.decideLit_correct` (with `virtual_subst.trace`
  off), `Hex.VirtualSubst.RCF.checkLit_sound` (one-quantifier residual
  fallback).
- Gaussian preprocessing → `Hex.VirtualSubst.Kernel.traceStep`,
  `Hex.VirtualSubst.Kernel.traceSwap` (exchanges),
  `Hex.VirtualSubst.Kernel.traceBatch` (batch elimination).
- coverings, universal → `HexCoveringsTheory.Covering.checkRefutationWith_sound_not`;
  existential (the model route of `nra`) → `HexCoveringsTheory.checkModel_sound_qf`.
- CAD, prenex → `HexCADTheory.checkQE_sound_prenex`; CAD, `P ↔ R` →
  `HexCADTheory.iff_of_imp_iff` to discharge hypotheses on the
  quantifier-elimination route, and, with a quantified right-hand side or an
  unfactored answer, the whole equivalence through `checkQE_sound_prenex`.
- `Hex.RCF.RealCoefficients` checkers → those named below for path 14,
  `FieldCells.exists_formula`, `FieldBuild.Result.checkForall_sound` and
  `FieldBuild.Result.checkExists_sound` (transported by `Selected.valuation`
  or `Selected.field_valuation`), `PolynomialBuild.check_sound`,
  `LinearAtoms.check_sound`.
- direct containment for registered constants → each leaf by `norm_num`
  followed by `nlinarith` on any remaining subgoals, an existential body's
  proof wrapped with `Exists.intro` at the selected witness; a coefficient
  rewrite proves the rewritten goal by the enclosure handler again or, for a
  relation rewrite that it declines, by `Hex.RCF.proveRationalGoal`,
  `CommonTactic.handle` or `Tactic.handle` on the reduced target, and
  transports the proof back by `Eq.mpr`. The kernel checks all of these
  proofs like any other.
- handlers a caller installs through `@[rcf_handler]` → no fixed closing
  lemma: admission by `Hex.RCF.checkProof` (the `checkProof` audit) and the
  kernel's check.
- front-end assembly → `And.intro` for split conjunctions; `cases` on
  disjunctive and conjunctive hypotheses; projections and `Eq` transport for
  local equations; `Purify.purify`, which applies the proof of the
  generalized goal to the original terms and supplies the graph or bound
  lemma of each purified term where there is one (an opaque term is
  generalized with no constraint); `Denominators.clear`, which proves the
  goal by `Iff.mpr` of an equivalence assembled from the `Denominators`
  lemmas and the connectives' congruences (§ Clearing denominators); a dummy
  `∀ _ : ℝ` binder for a closed goal
  given to the univariate method, whose proof is then specialized at `0`
  (closed goals and the two comparisons of separation);
  `Purify.Standard.lt_trans`, `Purify.Standard.le_of_lt`,
  `Purify.Standard.ne_of_lt` and `Purify.Standard.ne_of_gt` for separation;
  and, inside the owning tactics, `not_exists` in `nra` for negated
  existential goals.

The other paths rest on the soundness lemmas of the methods `rcf` runs and
on the bridge theorems of this library that its front end applies; the
bridges are not headlines. The table lists, for one sample goal of each
path, the method `rcf` dispatched to, the `Hex.RealTactic` bridges in its
proof term and the method-library theorems the proof term uses, including
goals that preprocessing closes before any method runs (path 12) and
bridges applied after a method has proved its parts (separation on path 14).
The evidence is the scan in
`reports/bench-results/hex-real-tactic-headline-scan/`, in three parts:

- `Scan.lean.txt` (output `scan.out`) collects the constants of the type and
  value of each sample proof, following the auxiliary declarations of the
  scan's own module, and records the `Hex.RealTactic` constants among them;
  the Bridges column lists the theorems among these, leaving out
  constructors and definitions.
- `Scan2.lean.txt` (output `scan2.out`) enumerates, by the same walk, the
  theorems of `Hex.RCF`, `Hex.VirtualSubst`, `Hex.Coverings`,
  `HexCoveringsTheory`, `Hex.CAD` and `HexCADTheory` that each proof term
  uses; the last column names the principal one, and the prose below names
  the supporting ones. It then walks the full imported Hex constant
  closure of each of them, searching only for `Hex.RCF.check_sound`,
  `HexCADTheory.checkQE_formula`, `checkRefutationWith_sound` and the
  virtual-substitution elimination theorems `qe_correct`,
  `eliminate_correct` and `qe_residual`.
- `Scan3.lean.txt` (output `scan3.out`) repeats both walks for path 14 with
  `import HexRealTactic` alone.

The closure walks need no search for `Hex.RealTactic` constants: `HexRCF`,
`HexVirtualSubstTheory`, `HexCoveringsTheory` and `HexCADTheory` do not
depend on `HexRealTactic` (their `deps` in `libraries.yml`), so no theorem
of theirs can mention one. `HexRealCoefficients` does depend on it, which is
why path 14 with that library imported is stated separately below.

| # | Path | Dispatched to | Bridges (`Hex.RealTactic`) | Principal method lemma in the proof term |
| --- | --- | --- | --- | --- |
| 1 | univariate, `∀ x : ℝ, x ^ 2 + 1 > 0` | univariate | none | `Hex.RCF.check_sound` |
| 2 | Positivstellensatz, `∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y` | `psatz` | none | `Hex.VirtualSubst.refuteSentence_correct` |
| 3 | virtual substitution, `∀ a b : ℝ, a < b → ∃ x : ℝ, a < x ∧ x < b` | `virtual_subst` | none | `Hex.VirtualSubst.decideScoped_correct` |
| 4 | coverings, `∀ x y : ℝ, x ^ 3 * y ^ 3 + 1 > 0 ∨ x * y < 0` | `nra` | none | `HexCoveringsTheory.Covering.checkRefutationWith_sound_not` |
| 5 | coverings, `∀ x y : ℝ, x * x + y * y = 1 → x < 2` with `(method := .nra)` | `nra` | none | `HexCoveringsTheory.Covering.checkRefutationWith_sound_not` |
| 6 | CAD, `∀ x : ℝ, ∃ y : ℝ, y ^ 3 + x * y + 1 = 0` | `cad` | none | `HexCADTheory.checkQE_sound_prenex` |
| 7 | CAD quantifier elimination, `(∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0` with `(method := .cad)` | `cad` | none | `HexCADTheory.checkQE_sound_prenex` |
| 8 | rational, `∀ x y : ℚ, x < y → ∃ z : ℚ, x < z ∧ z < y` | transfer, then `virtual_subst` | `Rational.Formula.transfer_nil` and the reification lemmas `all_iff`, `ex_iff`, `imp_iff`, `and_iff`, `lt_iff` | `Hex.VirtualSubst.decideScoped_correct` |
| 9 | local hypotheses, `(ha : 0 < a) (hab : a < b) : a ^ 2 < b ^ 2` | `psatz` | none | `Hex.VirtualSubst.refuteSentence_correct` |
| 10 | cleared division, `∀ x y : ℝ, y ≠ 0 → x / y * y = x` | clearing denominators, then `psatz` | `Denominators.eq`, `Denominators.div`, `Denominators.mul`, `Denominators.leaf`, `Denominators.num_ne`, `Denominators.mul_ne`, `Denominators.one_ne` | `Hex.VirtualSubst.refuteSentence_correct` |
| 11 | purified `√` and `abs`, `∀ x : ℝ, √(x ^ 2) = abs x` | purification, then `psatz` | `Purify.sqrt_graph_of_nonneg`, `Purify.abs_graph` | `Hex.VirtualSubst.refuteSentence_correct` |
| 12 | linear substitution, `∀ x y : ℝ, y = x + 1 → y ^ 2 > x ^ 2 + 2 * x` with `(methods := [.nra])` | substitution (`Gauss.substitute`) closes the goal; `nra` is never run | `Gauss.ofParts` | `Hex.VirtualSubst.Kernel.traceStep` |
| 13 | conjunction, `∀ x : ℝ, x ^ 2 ≥ 0 ∧ x ^ 2 + 1 > 0 ∧ (x - 1) ^ 2 ≥ 0` | split, then univariate on each conjunct | none | `Hex.RCF.check_sound` |
| 14 | closed comparison, `√2 + √3 < √10` | depends on the imports (below) | depends on the imports | depends on the imports |
| 15 | closed comparison, `(2 : ℝ) * 3 < 7` | univariate | none | `Hex.RCF.check_sound` |
| 16 | purified division, `∀ x y : ℝ, x / y * y = x ∨ y = 0` | purification, then `psatz` | `Purify.div_graph` | `Hex.VirtualSubst.refuteSentence_correct` |

On 10 of the 16 sample goals (paths 1 to 7, 9, 13 and 15) the proof term
contains no `Hex.RealTactic` constant: its soundness rests on the
method-library theorems in its proof term and the kernel's check of the
term, and this library adds no proof obligation. On paths 1, 13 and 15 the
certificate soundness theorem is `Hex.RCF.check_sound`, and the proof term
also contains the supporting lemmas `Hex.RCF.RealExpr.check_sound`,
`Hex.RCF.Atom.toProp_iff_natScale` and `Hex.RCF.Sentence.forallReal_iff`.
On paths 6 and 7 the tactic applies `checkQE_sound_prenex` directly;
`HexCADTheory`'s `checkQE_formula` is derived from it
(`HexCADTheory/Formula.lean:202`). On path 12 the goal closes inside
`Gauss.substitute`, through `Gauss.ofParts`, `Hex.VirtualSubst.Kernel.traceStep` and a
`simp only` step that discharges the reduced goal, and `runSubstituted` (`HexRealTactic/Tactic.lean`)
returns before `nra` runs, although the trace labels the attempt `nra`; the
proof term contains no `HexCoveringsTheory` theorem. The
virtual-substitution lemmas `rcf` relies on are among the closing lemmas
that [#12447](https://github.com/kim-em/hex-dev/issues/12447) asks
`HexVirtualSubstTheory` to name as its family of headline theorems:
`decideScoped_correct` (paths 3 and 8 here), `decideLit_correct`,
`traceDecide` (fed by `Kernel.traceStep`, `Kernel.traceSwap` and
`Kernel.traceBatch`), `RCF.checkLit_sound` and `refuteSentence_correct`
(paths 2, 9 to 11 and 16, the `psatz` route, where the leaf check is inside
`Kernel.refuteSentence`). The sixth, `decideCert_correct`, closes the
certificate mode of the standalone `virtual_subst` tactic, which `rcf` does
not use (`rcf` runs the default configuration). On path 12, `Kernel.traceStep` is
the only `Hex.VirtualSubst` theorem that `Scan2` reports in the proof term;
the bridge `Gauss.ofParts` itself applies `Hex.VirtualSubst.kernelParts_correct`.

Path 14 depends on the `@[rcf_handler]` extension point of the univariate
method, which `HexRealCoefficients` registers (§ Placement and naming):

- With `HexRealTactic` alone, no handler reads `√2`, so the univariate method
  fails, the goal is purified (`ρ₁ := √2`, `ρ₂ := √3`, `ρ₃ := √10`) and
  `psatz` proves it. The bridge is `Purify.sqrt_graph_of_nonneg`, and the
  method lemma `Hex.VirtualSubst.refuteSentence_correct` (`scan3.out`).
- With `HexRealCoefficients.Basic` imported (the import of `Scan.lean.txt`
  and `Scan2.lean.txt`), the comparison is separated
  (`HexRealTactic/Separate.lean`) and the univariate method proves each half
  through the `HexRealCoefficients` lemmas in the proof term, checker
  soundness together with evaluation and representation equalities:
  `CommonPresentation.checkPolynomials_sound` and `generator_eval`,
  `Field.literalRep_mk`, `literalRep_real` and `value_add`,
  `FieldCells.checkIndex_eq`, `forall_formula`, `signs_checked` and
  `specialize`, `FieldQuery.cachedIndex_eq` and `SquareRoot.selected`, all in
  `Hex.RCF.RealCoefficients`, and three auxiliary proofs in the term. The bridge is `Purify.Standard.lt_trans`
  (`scan.out`, `scan2.out`).

Every other theorem of this library is a step of the proof of `transfer`,
or a bridge of the same kind as those above that the same step uses on
another shape, or a statement the front end reads: the other graph and
bound lemmas of purification (`HexRealTactic/Purify.lean`, including
`pow_bound`, `rpow_bound`, `natCast_bound` and `exp_bound`, which
`Purify.constraint` applies), the other comparison lemmas
of `Purify.Standard` that separation uses, the `Purify.Standard` statements
by which purification recognises the standard arithmetic operations, and the
remaining reification lemmas of `HexRealTactic/Rational.lean` (the
`*_iff` lemmas and `true_iff'`, `false_iff'`), which
`HexRealTactic/Transfer.lean` applies.

## Placement and naming

`HexRealTactic` is a Mathlib library that imports `HexRCF`,
`HexVirtualSubstTheory`, `HexCoveringsTheory` and `HexCADTheory`. It is not
released. The transfer of linear goals over `ℚ` to `ℝ` and its
correctness proof are in `HexRealTactic/Rational.lean` and
`HexRealTactic/Transfer.lean`. Released `hex-rcf` does not import it, and its dependency surface
does not change.

Closed real coefficients reach the univariate method through the
`@[rcf_handler]` handlers in the environment. The handlers for `Real.sqrt`,
roots and registered constants such as `Real.pi` live in the library
`HexRealCoefficients`, which depends on `HexRealTactic`; its umbrella imports
`HexRealTactic` and `π`, so `import HexRealCoefficients` brings in the whole
family.

`HexRCF` declares the univariate `rcf`. `HexRealTactic` declares a second
`rcf` syntax, `rcf optConfig (" [" term,* "]")?`, at higher parser priority.
A file that does not import `HexRealTactic` gets the univariate tactic, as
released. A file that imports it gets the front-end for every `rcf` it
parses. Syntax quoted as `(tactic| rcf)` in a module that does not import
`HexRealTactic` keeps the univariate tactic. The
front-end reaches the univariate method as `(method := .rcf)`, through
`Hex.RCF.proveGoal`. The method tactics `virtual_subst`, `nra` and `cad`
remain available as the entry points of their methods.

The front-end runs at least at default transparency
(`withAtLeastTransparency .default`), so a caller at reducible transparency,
such as `simp`'s discharger or `with_reducible`, gets the same outcome and the
same report as a plain call, and a caller at `.all` keeps `.all`. The methods'
definitional checks unfold ordinary definitions, such as the denotation of the
reflected syntax, and fail at reducible transparency. The method tactics do
not raise the transparency.

## Options

- `(method := .m)` runs the method `m` (`.psatz`, `.rcf`, `.virtualSubst`,
  `.nra`, `.cad`) and nothing else, even where the shape pass would skip it. Its own
  error is reported verbatim. The default `.auto` dispatches.
- `(methods := [.m₁, …])` restricts the methods dispatch may try. The order
  stays the dispatch order.
- `(purify := false)` turns off purification and the closed-goal rule
  (§ Purification); `(separate := false)` keeps the closed-goal rule but
  turns off its rational separation.
- `(denominators := false)` turns off clearing denominators
  (§ Clearing denominators).
- `[h₁, …]` are the hypotheses handed to `virtual_subst`, which uses only
  the hypotheses it is given. Without them it first receives the hypotheses
  that `nra` and `cad` use on their own: those of the local context that
  reify quantifier-free over its real variables. If it fails with these, it
  runs again with none, since a hypothesis the goal does not need can raise
  its degree. The first run keeps the attempt's limits; the rerun has what
  the first run left of the call's budget, finite even under
  `maxHeartbeats 0` (§ Dispatch). The error reported is that of the first run, unless the
  rerun runs out of heartbeats under a nonzero limit: then it is the rerun's timeout. The hints are
  also the hypotheses of `psatz`, which otherwise uses those that `nra` and
  `cad` use, once. The univariate method uses no hypotheses other than the
  coefficient aliases of its variables (§ Dispatch).

`set_option trace.rcf.dispatch true` logs the shape, each method that was
skipped and why, and the outcome and wall time of each attempt.
`set_option trace.rcf.limits true` logs whether each stage runs under a
heartbeat limit (§ Dispatch).

## Unique existence

After the options and hints are elaborated, and before anything else, also
when a method is pinned, each `∃! x, P x` in the target is rewritten by the
definition of `ExistsUnique` to `∃ x, P x ∧ ∀ y, P y → y = x`, with `P`
applied by β-reduction (`ExistsUnique.expandTarget`). Occurrences inside `P`
are rewritten too. The rewritten target is definitionally equal to the stated
one, so the proof closes the stated goal with no further step. Hypotheses are
not rewritten. A target with no `ExistsUnique` is left as it is. Where the
rewritten quantifiers remain in the formula a method reads, the goal has a
nested quantifier, so `univariate`, `psatz` and `nra` do not apply to it;
`virtual_subst` and `cad` remain candidates, under their usual conditions
(§ Shape pass, § Dispatch), and purification (§ Purification) runs as for any
goal. Metadata inside the application `ExistsUnique p` is read through. The
occurrences inside `P` and its domain are rewritten once, before `P` is
applied to the two witnesses. As in the definition, `P` appears twice in the
rewritten formula, so `k` nested `∃!` whose innermost body mentions every
witness give `2 ^ k` copies of that body. The note is inserted into the error's text, so expressions in an
error keep their text but lose their hover information, and the message keeps
its outermost tag, such as a named error's. Rendering also drops the mark by
which Lean leaves unlogged an error that only follows an earlier elaboration
error, so such an error on a rewritten goal is logged. When `rcf` fails on a rewritten goal, its
error carries, below its first line,

```
  ∃! was expanded by its definition: ∃! x, P x to ∃ x, P x ∧ ∀ y, P y → y = x.
```

Interrupts and runtime exceptions, such as heartbeat exhaustion, propagate
unchanged.

## Rational goals

After the `∃!` rewriting, also
when a method is pinned, a goal over `ℚ` is replaced by the same sentence
over `ℝ`. A goal is over `ℚ` when its target contains a binder of type `ℚ`, an `Exists` over `ℚ`,
or a comparison `=`, `≠`, `<`, `≤`, `>`, `≥` of rationals; the detection visits each distinct
subterm of the target once, does not read the value of a `let`, and stops at the first one. So
`let p : Prop := (0 : ℚ) < 1; p` is not detected and goes to the methods over `ℝ`, while a binder
or comparison over `ℚ` anywhere in the target, even in an argument that is not used, makes the
goal over `ℚ`. Types are compared with `ℚ` by `isDefEq` at reducible transparency, at a fresh
metavariable depth, and with `zeta`, `zetaDelta` and `zetaUnused` off: an `abbrev` of `ℚ` counts,
while neither a `let` inside the type nor a local definition is unfolded, so an alias of `ℚ` bound
by a `let`, in the target or in the local context, does not count. A goal that is not over `ℚ` is
left as it is, also when it mentions rationals in other ways, such as a cast `(q : ℝ)`, the type
or value of a `let`, or the value of a local definition. A goal over `ℚ` whose target or the type
of a reverted local has a `let`, or whose reverted locals include a local definition, declines with
``rcf: let-bound terms in ℚ goals are not supported; use `intro` or `simp only []` first``.

Every variable of type `ℚ` of the local context is reverted into the goal,
with every hypothesis that mentions it, so the goal becomes a sentence with
the hypotheses as antecedents. A hypothesis about a rational variable is
never dropped: when it is not linear, the goal declines. A hint `[h]` that
is a proof among the reverted hypotheses is accepted and dropped; any other hint on a goal over `ℚ`, a rational variable `[x]`
included, declines with `rcf: hints are not used on goals over ℚ; hypotheses
about rational variables are already part of the goal`. The hints are checked
before the goal is read.

The sentence must be *linear over `ℚ`*: it is built from `∀ x : ℚ`,
`∃ x : ℚ`, `¬`, `∧`, `∨`, `→`, `↔`, `True`, `False` and comparisons of
rationals, whose sides are linear terms. A binder of type `ℚ` is a
quantifier also when its variable is unused. A linear term is built from the
bound variables and rational constants by `+`, `-` and negation, a product
with a factor whose linear form is constant, a quotient or inverse of a term
that mentions no rational variable, and a power with a literal natural exponent whose
base is constant or whose exponent is `0` or `1`. A constant is read as its
exact rational value: numerals, decimals such as `0.5`, and the operations
above, with `q / 0 = 0` and `0⁻¹ = 0` as in `ℚ`; any other term of type `ℚ`
that mentions no rational variable, such as `((3 : ℕ) : ℚ)` or `((7 / 2 : ℕ) : ℚ)`, is evaluated by
the `norm_num` core evaluator (`Mathlib.Meta.NormNum.derive`), without simp
lemmas, after every literal exponent of `^` in it passes the guard below and every decimal in it
has a literal mantissa and a literal exponent that passes it, and declines when it gives no rational value: `max 1 2`, or a cast
`(n : ℚ)` of a natural number variable. A power of a constant and the
exponent of a decimal are evaluated only when the exponent passes Lean's
`exponentiation.threshold` (`checkExponent`, 256 by default), the guard that
`norm_num` applies to each power; `(2 : ℚ) ^ 1000000000` and `|(1e300 : ℚ)|` decline, and so
does a decimal whose mantissa or exponent is not a literal. The guard covers the applications of
`^` and the decimals that appear in the term itself. Two known limits, as for closed real
coefficients (#12032): nested powers such as `((2 : ℚ) ^ 200) ^ 200` pass the guard at each level
and can still build very large constants, and a constant behind a definition that `norm_num`
unfolds, such as `abbrev big : ℚ := 1e300`, is not checked. Each comparison is read as
an atom `∑ cᵢ xᵢ + d ⋈ 0` with rational coefficients, `⋈` one of `<`, `≤`,
`=`; `≠` is the negation of `=`, and `>`, `≥` swap the sides. Every other
goal over `ℚ` declines with

```
rcf: over ℚ only linear sentences are supported (found x * y)
```

naming the first term or proposition that is not in the fragment: a product
of two terms with variables, a power of a variable above `1`, a division by a
term with a variable, a quantifier over another type, a comparison over
another type, or any other head. `¬∃ x : ℚ, x ^ 2 = 2` is true over `ℚ` and
false over `ℝ`, and declines.

The formula `φ` read from the goal has a meaning `denote K φ` in every
ordered field `K`. The theorem

```
Formula.transfer (φ : Formula) (ρ : List ℚ) :
  denote ℚ φ ρ ↔ denote K φ (ρ.map (↑))
```

states that a linear formula has the same truth value over `ℚ` and over any
ordered field, for rational values of its free variables: ordered divisible
abelian groups admit quantifier elimination. Its proof eliminates the
quantifiers by the Ferrante–Rackoff method, correct in every ordered field:
`∃ x, φ` holds exactly when `φ` holds at `-∞`, at `+∞`, or at the midpoint of
two roots of its atoms in `x`, a root paired with itself included. A
quantifier-free formula transfers because the cast is an ordered field
embedding. The elimination is a proof device: no proof evaluates it.

The goal over `ℚ` and the sentence over `ℝ` are each proved equivalent to
`denote` of the same formula, one congruence lemma per connective and
quantifier, and one identity per comparison relating its two sides to its
atom. Each identity is proved by `simp only` unfolding the atom, then
`push_cast` if it applies, then `ring1`, or `norm_num` followed by `ring1`;
this runs once over `ℚ` and once over `ℝ` for each comparison. A comparison
whose identity is not proved, for instance because of an unusual instance,
declines with the message above naming the comparison; when only the final
assembly fails, the decline names the whole goal. The goal is closed by
`transfer` from a proof of the sentence over
`ℝ`, which becomes the goal for the rest of the tactic: the universal
conjunction split, the shape pass and dispatch. Errors and false verdicts are
reported for the sentence over `ℝ`, whose truth value is the goal's.

Nonlinear goals over `ℚ` are outside the fragment even when they are true,
such as `∃ x y : ℚ, x ^ 2 + y ^ 2 = 1 ∧ x > 0`: the theory of `ℚ` as an
ordered field is undecidable, and its sentences need not keep their truth
value in `ℝ`.

## Shape pass

The front-end reads off the goal without reifying it, after unfolding
local definitions as the methods do. It reads the goal as the reifiers do:
through the connectives, implications, real quantifiers and real
comparisons. A binder is real when its type is closed
and definitionally `ℝ`; a binder of any other type is read as an
implication. The pass reads:

- the leading block of real quantifiers, `∀ x : ℝ` and `∃ x : ℝ`, through
  antecedents such as `x > 0 →` or `x ∈ Set.Ioc a b →`, that is, binders
  whose type is not `ℝ`;
- whether a real quantifier occurs anywhere else (nested);
- the number of real quantifiers;
- the real variables of the local context that occur as operands in the
  arithmetic of a real comparison, or anywhere in a non-polynomial term
  there;
- a non-polynomial real term in the arithmetic of a real comparison, read
  through the polynomial operations and those that purification interprets
  (division, inverse, `|·|`, `max`, `min`):
  `Real.pi`, `Real.sqrt`, `NNReal.sqrt`, `Real.exp`, `Real.log`,
  `Real.sin`, `Real.cos`, `Real.tan`, `Real.arctan`, `Real.rpow`, or a power
  with a real exponent.

The pass visits each subterm once, identifying subterms by pointer, so a
subterm shared in memory is visited once; it reads a head through at most six
arguments and infers no type. It checks each distinct quantifier, local and
comparison type against `ℝ` by definitional unfolding, a Lean operation that
may walk the type's application arguments, so types sharing a long
application prefix can cost time quadratic in its length. Reading a
hypothesis `y = c` as a coefficient alias removes the metadata around its
sides without a memo, so hypotheses whose sides share a long metadata chain
can cost time quadratic in its length (#11771). Local definitions
are unfolded first,
visiting each distinct subterm once per enclosing run of directly nested
`let`s (a chain `let x₁ := v₁; let x₂ := v₂; …` counts once) and binder depth at
which it occurs below one, and finding each definition of the context by its
id. The value of each definition is unfolded the same way, separately, so a
term shared by the values of several definitions is read once for each of
them (#11769). A local definition of a function is beta-reduced
at its applications, which instantiates its body once per application in
memory and binder depth, in each removal of a `let` and again when the
definitions are replaced (#11769).
Only the local definitions that the term reaches, directly or through the
value of another, are unfolded, so an unused definition costs nothing. A
chain of definitions each applying the previous one twice,
`fᵢ₊₁ p := fᵢ (fᵢ p)`, unfolds to a term whose size and depth double with each
definition. Each unfolding, of the target or of one hypothesis, starts with
`unfoldNodes` (2¹⁸): every node it visits with a bound variable to replace,
beta-reductions included and whether or not it builds a new term there, is
charged against it, and the unfolding declines by name as soon as it runs out
(§ Limits). It polls for heartbeats and cancellation every 1024 nodes.
A goal built with sharing and without `let`s is read with one visit per
subterm in memory.
The univariate method itself receives the goal with only its own `let`s
unfolded: it keeps the local definitions of the context, so that a
hypothesis about one still gives a coefficient alias. Reading a binder of another type as an
implication, and searching only that arithmetic, can only let more methods
through.

A method is skipped only when the goal is outside the inputs it accepts:

- univariate: unless the goal has exactly one real quantifier, at its head,
  or none (below), and no real variable of the local context, unless a
  hypothesis `y = c` or `c = y` with `y` a local and `c` closed may let the
  method read `y`, or a local definition, as the coefficient `c`;
- `psatz`, `virtual_subst`, `nra`, `cad`: when the goal has a non-polynomial
  term. The shared reifier refuses every non-variable atom.
- `psatz`: when a real quantifier is nested or the block has an `∃`; it
  refutes the negated matrix of a universal sentence.
- `nra`: when a quantifier is nested, or when the block mixes `∀` and `∃`, or
  when an existential goal mentions real variables of the local context. A
  negated real `∃` in the block, `¬∃ x, P`, counts as the `∀` of `¬P`, which
  `nra` proves (`not_exists`); the univariate method and `psatz` skip it.

The pass never skips a method that could prove the goal, with one exception:
`psatz` prenexes its goal, so run alone it also proves some nested goals that
prenex to one block of `∀`, which dispatch leaves to the complete methods. A goal it lets
through may still be refused by the method, which then fails at the method's
own reifier.

## Universal conjunctions

Before the shape pass, when no method is pinned, a goal
`∀ x₁ … xₖ : ℝ, A₁ ∧ … ∧ Aₙ` (at least one binder, every binder over `ℝ`,
the body a tree of `∧`) is split into the goals `∀ x₁ … xₖ, Aᵢ`, each
dispatched as below; the other goals are kept. A conjunct that is again such
a block is split in turn, under the binders of both blocks. Splitting needs
every conjunct to have no quantifier of its own, read syntactically: an `∃`,
a dependent `∀`, or a `∀` over `ℝ`, used or not, that does not open such a
block. Otherwise, and for a goal that opens with `∃`, mixes quantifiers or
has an antecedent before the conjunction, the goal is dispatched whole. The
scan and the assembly remember each subterm, so a goal built with sharing is
read once and a repeated conjunct is proved once. The proofs are joined by
`And.intro` under one `fun x₁ … xₖ`, so the kernel checks `n` small
certificates in place of one joint certificate, which for the univariate
method grows quadratically in `n` (#11902).

The goal is the conjunction of its conjuncts, so it is proved exactly when
each one is. The first conjunct that fails ends the tactic, restoring the
state before the split, and the error names it, by its position among the
distinct conjuncts and its statement, above that conjunct's own report. The
head says how that report ends: `is false, so the goal is false` for a
verified false verdict that ended the conjunct's dispatch (§ Dispatch), when
the negation of the goal's closure, built from the conjunct's checked
refutation through the projection of the goal onto the conjunct under its
binders (`Refute.lift`, by `And.left` and `And.right`), is also kernel-checked;
`is false, but the goal's negation was not checked from it` when it is not, as
when the lift runs out of heartbeats or the refutation uses an auxiliary
declaration that a rollback inside the conjunct's dispatch discarded; `is not proved: it
ran out of heartbeats` or `is not proved: it reached a fixed limit` for those
stops, and `is not proved` otherwise.
Under a nonzero `maxHeartbeats` the conjuncts share the call's budget
(§ Dispatch): each is dispatched with what the split and the earlier
conjuncts left in place of the whole limit, and its rows name that budget, so no conjunct starts once the limit is spent,
and no attempt on a conjunct runs longer than what remained when the
conjunct started, in the elaborator or in a method's kernel check of an
auxiliary declaration, never above a lower `maxHeartbeats` option set
inside the proof; the kernel check of the finished proof reads the caller's
limit, as for an unsplit goal. Heartbeat exhaustion anywhere in a conjunct's
dispatch is that conjunct's failure. A conjunct reached once the limit is
spent (§ Dispatch), or with less than the kernel's unit of 1000 heartbeats
left, is not tried, and the error says so.
Under `maxHeartbeats 0`, each conjunct is dispatched as an unsplit goal is.

## Dispatch

When no method proves a goal that quantifies over `ℕ`, `ℤ` or `ℚ` and in
which the constant `ℝ` occurs nowhere, whatever `method` or `methods` say,
the failure is the one line `rcf: only quantifiers over ℝ are supported
(found ℤ)`, naming the type of the first such quantifier, in place of the
methods' reports: no method reads arithmetic over those types. The check is
a syntactic scan of the goal as stated. It only replaces an ordinary
failure, so it never stops a method from proving a goal; a runtime
exception such as heartbeat exhaustion is reported unchanged. A goal over `ℚ`
never reaches this check: [Rational goals](#rational-goals) has already
replaced it by a sentence over `ℝ` or declined it with its own message.

Dispatch tries the applicable allowed methods in the order below. Each
attempt runs on a saved state. A failure, including a runtime exception
such as heartbeat exhaustion, restores the state and moves to the next
method. Interrupts propagate.

`maxHeartbeats` bounds the whole `rcf` call, as it does every other
tactic: under a nonzero limit, the shape scans, the split into conjuncts,
the attempts, their reruns and purification share what the declaration has
left once `rcf`'s configuration and hints are elaborated, less a reserve of a fiftieth of the limit for the
report and for the elaborator's steps after it. Each stage runs on a fresh
counter limited to what is left, and a stage reached once less than a
thousandth of the limit is left does not run. The kernel's checks of
auxiliary declarations keep the `maxHeartbeats` option (the attempts on a
cleared goal lower it to their share, § Clearing denominators), since such a check
can run outside the stage. The kernel stops a check by a count of its own
steps, which the shared budget does not include (§ Kernel replay and
`maxHeartbeats`), but a check run in the elaborator's thread, as
`virtual_subst`'s replays are, also counts its allocations on that thread's
counter, and can take it past the limit before the kernel stops. When a
stage ends, and when the call ends, proved or not, `rcf` therefore lowers the
counter to the point where the limit less the reserve is used up, if it is
past it, never below its value when the stage or the call began; under
`set_option trace.rcf.limits true` each such step is traced. Later stages
then see the limit spent, and the reserve is left for the report and the
caller's steps after it, which would otherwise fail with Lean's bare
heartbeat timeout in place of the report. This bounds what the call leaves
charged to the caller's counter, not the work it does: a kernel check is
bounded by its own limit of `maxHeartbeats × 1000` kernel steps (none when that
option is `0`), each costing
several allocation heartbeats, beyond the elaborator's limit, and neither
limit bounds the kernel's uncounted start or one long compiled call between
checks (§ Kernel replay and `maxHeartbeats`, § No size budgets). So an attempt that runs out of heartbeats leaves
the later ones little or nothing (a stage nested in an attempt keeps its own
reserve, which the attempt can still spend), and the cheaper methods, tried first, are the ones
that always run; a method that does not run has the row `not tried: this
call's maxHeartbeats was spent before it`, and a rerun that does not run
leaves the first run's error. A rerun that runs out of heartbeats under a
nonzero limit reports its own timeout in place of the first run's decline. When a shape scan or the split runs out, no
method was tried, and the error is the one line `rcf: no method proved the
goal; <stage> ran out of heartbeats at maxHeartbeats N, before any method
was tried.` The report names the call's limit. A pinned method runs as one
such stage, keeping the reserve, and its heartbeat exhaustion is Lean's
timeout message naming the call's limit; a kernel timeout in it propagates as
the kernel reports it. The reserve is a margin,
not a guarantee: Lean stops a stage only when it checks its heartbeats, so
one long call between checks (see § No size budgets) can still take a stage
past its limit, which the lowering above then settles, and pretty-printing
an error message runs on a counter of its own.

Under `maxHeartbeats 0`, only the final attempt runs without a limit: the
last applicable method on the original goal or, when none applies, the last
applicable method on the purified goal (on the goal with its denominators
cleared when purification does not run, § Clearing denominators). Every earlier attempt gets a fresh,
finite allowance at Lean's default, for the elaborator and the kernel, so an
attempt that would run indefinitely cannot keep the later ones from running.
Purification and its shape scan get the same allowance, except when the
final attempt is on the purified goal: then they keep the caller's limit,
as does the dispatch shape scan, since the final attempt cannot run without
them. Within the final or pinned `virtual_subst` attempt without hints, the
run with the context's hypotheses is the one without a limit; its rerun
without hypotheses, a heuristic, gets the finite allowance. A nonzero
`maxHeartbeats` is shared by every stage, as above.

A verified false verdict ends dispatch when there are no hints and the local
context does not constrain the goal's variables: it has no propositional
hypothesis, local definitions included, and no local whose type mentions
another local, such as `h : PLift (0 < x)`. A false verdict is *verified* when
the negation of the goal's closure `∀ Γ, T` is kernel-checked (§ Verified false
verdicts); any other false verdict is a failure like any other. A method decides the goal under the hypotheses it
used, and the methods use different ones. The univariate method uses only
coefficient aliases (§ Shape pass): for each variable `y` of the goal, the
first hypothesis `y = c` or `c = y` with `c` closed, which it reads through a
checked substitution. The report of unused hypotheses omits the alias of each
variable that the shape pass finds in a real term of the goal.
Existential `nra` uses none. `nra`, `cad` and `virtual_subst` drop
hypotheses that do not reify. With an unconstrained context every method
decides the same sentence, so no later method can prove a goal one of them
found false. With hypotheses, a false verdict falls through like any other
failure.

A method that dropped a hypothesis never reports the goal false. Its false
verdict decides only the weaker goal without that hypothesis, so it reports
the goal undecided (`<method>: could not decide the goal: without the
hypotheses it did not use, …`) and names each dropped hypothesis with why it
was not used, such as the reifier's refusal of `(x - 9) / (x + 1)`. The
front-end wraps a false verdict of the univariate method the same way when
the local context has a propositional hypothesis other than an alias
exempted by the shape scan; it recognizes that method's false verdicts by
their start (`univariateFalse`), so a new false verdict of the univariate
method must be added there. An undecided verdict is not in
`falseVerdicts`. The front-end recognizes a verdict by the start of its message
(`falseVerdicts`). A verdict whose wording changes is treated as an ordinary
failure, so the only cost is the remaining attempts.

### Verified false verdicts

`rcf` says that a goal is false only when that is verified: the negation of the
closure `∀ Γ, T` of the goal `Γ ⊢ T` over its local context is a kernel-checked
proof. The closure is over every local but the auxiliary declarations, the
recursive references to the declaration being defined, which a proof by `rcf`
cannot use. A local definition, `let` or `have`, enters the closure with its
stored value; a refutation of that instance also refutes the statement
generalized over the local, and the evidence names each local definition the
instance depends on, one that occurs in the target, in the type of a local
that is not a definition, or in the value or type of a definition it depends
on, as
`name := value`, as in `Counterexample (checked by norm_num): x = 0, with
r := 2`; a value that prints longer than a shown number may be is given by its
length. A local of another type without a value, such
as an opaque `n : ℕ`, still leaves the verdict unverified. A method's false verdict is not trusted, including the univariate
method's replayed refutations, which are proved for the sentence that method
read and not for the goal with every local. Each false verdict is verified, or
not, by `Refute.check` (`HexRealTactic/Refute.lean`), which runs at most once
per call:

1. the leading binders and antecedents of the target are introduced in a copy
   of the goal;
2. the candidate is a model of the negated goal found by `nra`'s compiled
   search, on the goal or, when that finds none, on its purification with the
   defining constraints that reify; each real local of the copy must get a
   rational value. The candidate is only a guess: its source is not trusted,
   and a search that reads less than the goal only yields candidates that may
   fail to check;
3. the closure is instantiated at the candidate, on the statement as written,
   so that Lean's conventions `a / 0 = 0`, `0⁻¹ = 0` and `√e = 0` for `e < 0`
   are evaluated and never assumed; each hypothesis instance and the negated
   conclusion, which are closed, are proved in the empty context by
   `norm_num`;
4. what `norm_num` leaves of a closed instance, or the whole instance when it
   fails, as `¬ 1 - Real.pi + 2 > 0`, and a negated conclusion with a real
   quantifier left, as `¬ ∃ y, y * y < 0`, are *residues*, proved by dispatch
   itself (`Refute.asResidue`) with what is left of the check's budget: a
   closed one by the univariate method only, which reads closed real
   coefficients, and one with a quantifier by every method the call allows
   (`methods`), with the univariate method reading a closed goal whatever
   `purify` says. Each runs within what is left of the call's limit, and its
   kernel checks within what was left when it started. A real quantifier is recognized syntactically, by a binder of type
   `ℝ`. Inside that proof
   no check runs, so the check never runs inside itself; the `rcf.dispatch`
   trace names the residue. A goal with real locals and a quantifier inside
   its target has no candidate;
5. the proof of `¬ ∀ Γ, T` is checked by the kernel as a theorem whose
   transitive dependencies use only the standard axioms and no unsafe
   declaration (`Hex.RCF.checkProof`), within what was left of the limit when
   the check began. A kernel timeout there is reported as the check running
   out of heartbeats.

The check runs with what is left of the call's budget (`capped`), finite under
`maxHeartbeats 0`, and is skipped once the budget is spent. A verified false
verdict found at the end of dispatch, with hypotheses or hints, or on the
purified goal, changes the header of the report to `rcf: the goal is false.`;
the report then gives no advice. The evidence is the report's last line:
`Counterexample (checked by norm_num): x = 1, y = 2 (satisfies hx, hxy)`,
naming the hypotheses that the instance satisfies, with `rcf` among the tools
when a residue was proved (`norm_num and rcf` when both were used), or `Its negation is proved (checked by rcf).` when
the goal has no real local. An unverified false verdict on the goal or on the
cleared goal leaves the header `rcf: no method proved the goal.` and adds
`The goal may be false: <method> reports a false verdict, which was not
verified: <why>.`, where the reason names the candidate that did not check and
the instance that neither `norm_num` nor the univariate method proved, or why
there was no candidate. When only the purified goal has a false verdict, the
report says `No counterexample to the goal was verified: <why>.` after the
purified rows. A pinned method's false verdict is checked the same
way, also when it follows a header such as a branch's or is a coefficient
handler's error with a line that begins `the goal is false`: `rcf (method := m)` keeps `m`'s error, followed by the evidence when it is
verified, and otherwise puts it under the header `rcf: <method> reports a
false verdict, which was not verified: <why>.`; `virtual_subst`'s remark that
its verdict is diagnostic is dropped there. A coefficient handler's error is its own
text: one whose lines neither begin with `the goal is false` nor with a
method's verdict, as in `handler: the goal is false`, is not recognized and is
reported as the handler wrote it.

When every method fails or is skipped, the error has a header, one row per
attempted method in dispatch order, a row per method whose shape test
failed or that the spent budget kept from running, in dispatch order, one line for the methods that `methods` excludes, and then any
advice:

```
rcf: no method proved the goal; 1 attempt ran out of heartbeats.
  psatz          <reason>
  nra            stopped at maxHeartbeats 200000, in nra (31.0 s)
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 2
  cad            not tried: this call's maxHeartbeats was spent before it
  not allowed by `methods`: virtual_subst
Try: the methods share the declaration's maxHeartbeats, the cheaper ones first. To give them more, write `set_option maxHeartbeats 2000000 in` before the declaration; `rcf (method := .nra)` then runs the method that stopped last alone.
```

A row's reason is the method's own error without the method's name and the
`failed: ` and `real-formula: ` heads. The report rewrites it in four cases:

* a heartbeat stop (Lean's maximum-heartbeats error, from elaboration or the
  kernel) becomes `stopped at maxHeartbeats N`, with the stage Lean's message
  names, or, for the kernel's `(kernel) deterministic timeout`, `kernel check
  timed out at maxHeartbeats N`, where N is the kernel's own limit. Under
  `maxHeartbeats 0` they read `stopped at its allowance of N under
  maxHeartbeats 0` and `kernel check timed out at its allowance of N under
  maxHeartbeats 0`, since there all attempts but one have a finite allowance. A
  typeclass-synthesis timeout, governed by
  `synthInstance.maxHeartbeats`, keeps Lean's message;
* a reason whose first line says that a limit named as an
  uninterruptible-evaluation guard was exceeded or exhausted calls it
  `(fixed limit)`, unless the line ends with `Hex.Reflect.denseRemedy`: the
  guards on dense coefficients follow `maxHeartbeats`, and the reason says how
  to raise them;
* `virtual_subst` keeps only why its first route declined, without the
  reason's constructor name; the report then says that the pinned method
  gives the full reason;
* a false verdict on the purified goal reads as not deciding the goal.

The univariate method is named `univariate`. An attempt that took a second or
more shows its time, unless the option `rcf.times` is `false`. The advice is:

* when an attempt on the original goal stopped at its heartbeats, the
  command-level `set_option maxHeartbeats` with ten times the budget, which
  the methods then share, and, as an alternative, the last such method
  pinned. A tactic-level `set_option maxHeartbeats` does not
  change the limit of the running declaration. Under `maxHeartbeats 0`, the
  advice is that method pinned, which runs it alone;
* when every attempt stopped at a fixed limit, that no option raises it;
* when an attempt reported a false verdict that was not verified, that the
  goal may be false and why it was not verified, naming a method other than
  `virtual_subst` when there is one, since that method's false verdict has no
  witness;
* after purification with a false verdict on the purified goal, to state the
  facts the proof needs about the purified terms with `have`.

When every attempted method reports a comparison that is not between real
numbers, and purification adds nothing to the report (nothing was purified,
or `methods` allows no method after purification), the error is that single
fact, with what the methods name of the comparison, and suggests `exfalso` for
contradictory hypotheses. Otherwise the report is the usual one.

A false verdict that ends dispatch has the header `rcf: the goal is false, so
no further method was tried.`, the rows of the attempts so far, and the line
of the evidence (§ Verified false verdicts). In the rows, `virtual_subst`'s
false verdict reads `the closed computation is false`; the header says what it
means for the goal. The false
verdict of `nra` on a universal goal names its model of the negated goal:
exact values for rational coordinates and six-decimal approximations,
`≈`, for irrational ones, which nothing checks; an irrational coordinate with
large coefficients, or of a large generator, is reported only as irrational.

## Linear substitution

Before `virtual_subst`, `nra` or `cad` runs without hints, on the goal or on
the purified goal, the real variables that an equation determines linearly are
eliminated (`HexRealTactic/Gauss.lean`): the cost of coverings and
decompositions grows quickly with the number of variables.

- A hypothesis `a = b`, or a real equation among the conjuncts of a
  hypothesis (as in the defining constraint `b ≠ 0 ∧ t * b = 1` of a purified
  inverse), in which a real local `x` occurs linearly with a nonzero integer
  coefficient gives `x = t` by `linear_combination`, and `x` is substituted
  away.
- The goal's innermost quantifier blocks are then reduced by the Gauss
  elimination of `virtual_subst`, replayed by the kernel, and the reduced
  goal is unfolded back into real arithmetic. Bound variables that survive
  keep their names, so a counterexample names the original variables.

Each step replaces the goal by an equivalent one, so a verdict on the reduced
goal is a verdict on the original. The pass draws on the method attempt's
heartbeats: a failure leaves the goal as it was, and a timeout ends the
attempt where it happened. When `virtual_subst` fails on a goal the
substitution changed, short of running out of heartbeats, it runs again on
the goal as it was, with what is left of the attempt's heartbeats. `psatz`
and the univariate method see the goal as stated.

A hypothesis that is a disjunction whose sides both have a real equation
among their conjuncts, such as the defining constraint
`(0 ≤ e ∧ ρ = e) ∨ (e < 0 ∧ ρ = -e)` of a purified `|e|` (or of `max`, `min`,
a quotient or an inverse), splits the goal first: one goal per choice of a side
of each such hypothesis, with that side's conjuncts as hypotheses, at most four
hypotheses (sixteen goals). Each goal is substituted and proved by the method in
turn, on what is left of the attempt's heartbeats. The goal is proved when
every branch is; the first branch that fails fails the attempt, and its
report row names the branch's conditions and how many branches were proved
before it:

```text
  nra  branch x < 0 (1 of 2 branches proved before it): the formula it read from the purified goal is false, which does not decide the goal
```

With more than four such hypotheses nothing is split, and the trace class
`rcf.dispatch` says so.

## Clearing denominators

The shared reifier and the univariate method refuse division by an
expression that mentions a variable. When no method proves the goal and its
target has such a quotient or inverse, dispatch clears the denominators
whose sign is known (`HexRealTactic/Denominators.lean`) before purification,
and tries the methods of the dispatch order, those that `methods` allows and
the shape of the cleared goal admits, on the cleared goal. If none proves
it, purification runs on the goal as stated, as below.

The leading `∀` binders and antecedents of the target are introduced (a
leading `∃` is not), its comparisons outside binders are cleared, and the
introduced locals are reverted, so the cleared goal has the quantifier shape
of the goal. Each side `e` of a real comparison is read into a numerator `n`
and a denominator `d`, products of subterms of `e`, with a proof of
`e * d = n`, one lemma per operation (`Denominators.add`, `sub`, `mul`, `neg`,
`pow`, `div`, `inv`, `addSame` and `subSame` for two terms with the same
denominator, which keep it, and `divConst` for a quotient by a term without a
variable, which stays in the numerator). A term with no division by a
variable is its own numerator, with denominator `1`. Nothing is expanded: the
methods' reifiers read the products. With `l * dl = nl` and `r * dr = nr`, an
order comparison needs `0 < b` for each divisor `b`, and `l ≤ r` becomes
`nl * dr ≤ nr * dl` by `div_le_div_iff₀` and `l < r` becomes
`nl * dr < nr * dl` by `div_lt_div_iff₀` (`Denominators.le`, `lt`; `ge` and
`gt` state `l ≥ r` and `l > r` as `nr * dl ≤ nl * dr` and
`nr * dl < nl * dr`); `l = r` and `l ≠ r` need `b ≠ 0`, and become
`nl * dr = nr * dl` and its negation by `div_eq_div_iff`
(`Denominators.eq`, `ne`). The sign of a divisor comes from
a hypothesis or an introduced antecedent, or from `positivity`
(`Purify.pos`, `Purify.nonzero`). The step is an equivalence through the
connectives (`and_congr`, `or_congr`, `not_congr`, `imp_congr`,
`iff_congr`) under the hypotheses that gave the signs, so a false verdict on
the cleared goal, from a method that read those hypotheses, is a false
verdict on the goal under the hypotheses the method read; a method that did
not read one of them reports the goal undecided, as for any dropped
hypothesis (§ Dispatch). The verdict follows the rule of § Dispatch: it ends dispatch when there are no hints and the context does not
constrain the goal's variables. The report shows the cleared attempts under
`After clearing denominators (by <divisors>):`.

The step declines, and dispatch goes on to purification with only a
`denominators: not cleared: <why>` line in the `rcf.dispatch` trace, when
a divisor has no known sign of the kind needed (`0 ≤ b`, `b < 0` or `b ≠ 0`
alone do not clear an order comparison), when a divisor to clear is in a
comparison under a binder inside the goal or in a proposition it does not
read, when an operation it reads on the way to a divisor, or the order of a
comparison it rewrites, is not the standard one on `ℝ` (a term without a
division by a variable is carried unchanged, and the methods judge it), when the goal has a `let` or mentions a local
definition, when the target has no divisor to clear outside its leading
binders, when the cleared goal still divides by a variable, antecedents
included (a quotient in an antecedent that the reverting brought back), when
the shape scan finds a non-polynomial term in the cleared goal, or above the
caps. Otherwise the methods' own reifiers judge the cleared goal, as any
goal: one with a term they do not read, such as `|x|`, fails each attempt,
and purification of the goal follows. A comparison may clear at most
`maxDivisors = 8` occurrences of a quotient or inverse by a variable, each
counted, and its estimated degree may be at most `maxDegree = 12`. The
estimate is `max (deg nl + deg dr) (deg nr + deg dl)`, the degrees read from
the expression trees of the numerators and denominators built: each quotient
contributes the degree of its divisor's numerator to the denominator, and two
terms with the same denominator, merged by `addSame` or `subSame`,
contribute it once to the degree but both to the count. A term the estimate
does not read as an operation, such as an application of a definition that a
reifier unfolds, counts as degree `1`, so the cap bounds the estimate, not
the degree a reifier finally reads. The clearing and
the shape scan of the cleared goal run with a bounded allowance. Under a
nonzero `maxHeartbeats`, when purification follows, the attempts on the
cleared goal share at most half of what is left of the call's budget, after
the reserve of § Dispatch, above the thousandth of the limit at which a stage
no longer runs; each attempt runs with what is left of that half, and the
kernel's checks in them with the `maxHeartbeats` option lowered to it (or a
lower nonzero option). Purification then runs on the original goal with the
rest, which is more than that thousandth, so a cleared goal that exhausts its
half does not keep purification from running. The halves are as exact as
Lean's heartbeat checks, which run between steps: an attempt can overrun its
half by what one step spends, which the lowering of § Dispatch takes back
when the attempt ends, and the failure rows cost a little outside it, so
when the call's budget is close to spent, purification can still find it
spent. When the half is less than the
kernel's unit of `1000` heartbeats, no attempt on the cleared goal starts. The
rows of attempts stopped there name that half, or the lower option when a
kernel check stopped under it, and an attempt that the spent half kept from
starting says so. Without purification to follow, the
attempts share the call's budget as in § Dispatch. Under `maxHeartbeats 0`
each attempt on the cleared goal runs with the bounded allowance of
§ Dispatch, and the last one is the final one, without a limit, only when no
method applied to the goal and purification does not run.

## Purification

When no method proves the goal, dispatch *purifies* it
(`HexRealTactic/Purify.lean`) and tries `psatz`, `virtual_subst`, `nra` and
`cad` again on the result, in that order, those of them that `methods`
allows; with none allowed, it does not purify. `psatz` comes first because
a purified goal often needs only a product of two hypotheses, which its low
rungs find quickly: on `|t1*v1 - t2| * t1 * √5 < 1 → 0 < t1 →
|t1*v1 - t2| * (√5 * t1^2) < 1 * t1`
([#12172](https://github.com/kim-em/hex-dev/issues/12172)), `virtual_subst`
also proves the purified goal. When this order was chosen its kernel check
took about 20 s (single observation,
[#12189](https://github.com/kim-em/hex-dev/pull/12189), not retained). At
the current code it proves the purified goal in 0.52 s by the
`rcf.dispatch` trace, in one pinned run
(`reports/data/hex-real-tactic-purified-virtual-subst.json`); Lean's profiler
reports 0.35 s of type checking for the whole run.
`(purify := false)` turns this off, together with the
closed-goal rule below. Purification runs with what the attempts before it
left of the call's budget. If
it fails, heartbeat exhaustion included, the report of the attempts before
it is kept and gains a row `purification` with the error.

Each real term outside the grammar of the shared reifier becomes a fresh real
variable `ρᵢ`, with a hypothesis stating its defining constraint. The terms
are read in the target, after unfolding local definitions, and in every
propositional hypothesis other than local definitions and implementation
details, which the methods do not use: through the connectives, the real
quantifiers, the real comparisons and the endpoints and element of a
membership `x ∈ Set.Ioo a b` of a real `x` and the other intervals the
reifier reads. They
are numbered innermost first. The real arguments of an interpreted term and
of a bounded opaque term (`Real.exp e`, `x ^ y` with a real `y`, `x ^ n` with
a symbolic natural `n`) are read before it, so `Real.exp (√x)` gives `√x`
first; the arguments of any other opaque term are not read, so it is
replaced as a whole. A term equal to an earlier one up to reducible unfolding
and instances, such as `‖t‖` reached through `NormedRing.toNorm` and through
`SeminormedRing.toNorm`, gets the earlier term's variable, and its own
constraint, if any, is stated on that variable too. It is compared only
with the earlier terms of the same constant head and argument count, read as
above, so a term whose head is not read this way is compared with none, and
`n` distinct terms of one head make up to `n(n-1)/2` comparisons. Such a
term that mentions a local reverted for the replacement below, a hypothesis
or a local depending on one, is left in place. All of them are then replaced at once: the
hypotheses that mention one are reverted, each occurrence of a term is
replaced by its variable, and the variables and hypotheses are introduced
again. Each traversal reads each subterm once, and the head of an
application from at most its last six arguments and metadata nodes, so a goal
built with sharing is never expanded into its tree. The Lean operations it
calls are not bounded this way: classifying a hypothesis as a proposition,
reducing a comparison's type, and comparing two separately built copies of a
term each walk an application's arguments, so propositions or terms that
share a long application prefix can cost time quadratic in its length.
Reading a natural literal, such as an exponent, removes the metadata around
it without a memo, with the same cost for literals that share a long metadata
chain (#11771). The
report of the replaced terms is rendered once per term, in the purified
context, whose names are made printable once for all the terms. If the
replaced goal does not type-check, as when a term occurs inside a dependent
type, the goal is not purified.

A term is in the grammar when its head is a polynomial operation of the
reifier and, for a division, the divisor is a closed term of the grammar
with a nonzero rational value and no division by zero inside. A scalar is a term of the reifier's scalar
grammar: numerals, decimal literals, casts from `ℕ`, `ℤ` and `ℚ`, and
arithmetic with literal natural exponents, each operation evaluated as in its
own type (truncated subtraction in `ℕ`, rounded division in `ℕ` and `ℤ`). Its
value is computed directly, not by `norm_num`, once per distinct
subterm, and
a value of more than `maxBits` = 4096 bits is discarded: such a scalar has
no value, so it is not in the grammar where one is needed, as a divisor or
as a literal or cast read whole, and is purified by its row of the table
below. When that row is opaque, the report names it (below). A power or a decimal literal is not computed when a
lower estimate of its size already exceeds 4096 bits; one whose estimate is
at most 4096 bits, such as `2 ^ 4096`, is computed and, if larger, then
discarded. Lean's `q / 0 = 0` gives a scalar division by zero the
value `0`, as `norm_num` does. `ℝ` and the scalar types `ℕ`, `ℤ` and `ℚ` are
read up to reducible unfolding and the natural exponent type up to
definitional unfolding. Hints
are first added as hypotheses, so they are purified too, and `psatz` and
`virtual_subst` then receive them together with the constraints and the antecedents
introduced below.

| Term | Constraint on `t` |
| --- | --- |
| `a / b` | `(b ≠ 0 ∧ t * b = a) ∨ (b = 0 ∧ t = 0)`; `b ≠ 0 ∧ t * b = a` when `b ≠ 0` is proved |
| `b⁻¹` | the same with `a = 1` |
| `√e` | `0 ≤ t ∧ (t ^ 2 = e ∨ (e < 0 ∧ t = 0))`; `0 ≤ e ∧ 0 ≤ t ∧ t ^ 2 = e` when `0 ≤ e` is proved |
| `\|e\|` | `(0 ≤ e ∧ t = e) ∨ (e < 0 ∧ t = -e)` |
| `max a b`, `min a b` | `(b ≤ a ∧ t = a) ∨ (a < b ∧ t = b)`, `(a ≤ b ∧ t = a) ∨ (b < a ∧ t = b)` |
| `x ^ y` or `Real.rpow x y`, `y` a numeral `k` | `t = x ^ k` |
| `x ^ y` or `Real.rpow x y` with real `y`, `x ^ n` with non-literal `n : ℕ` | `(x < 0 ∨ 0 ≤ t) ∧ (x ≤ 0 ∨ 0 < t)` |
| `↑n` for `n : ℕ` | `0 ≤ t` |
| `Real.exp x` | `0 < t` |
| `Real.pi` | `3.14 < t ∧ t < 3.15` when `Real.pi_gt_d2` is in the environment, else `3 < t ∧ t < 4` when `Real.pi_gt_three` is, else `0 < t` |
| any other term, such as `f x`, `‖v‖`, `Real.log x`, `↑z` | none |

The first six rows are *interpreted*: their constraint has exactly one
solution, the term's value, including Lean's `a / 0 = 0`, `0⁻¹ = 0` and
`√e = 0` for `e < 0`. The proved guard of a shortened constraint is part of
the constraint, so it does not depend on a hypothesis a method might drop.
The guard is found among the hypotheses, the constraints of the terms before
it and their conjuncts, looked up by their comparison up to its orientation,
metadata and beta-reduction at the head of a side, or by `positivity`, or by `norm_num` when the term
is closed. A lookup tries every fact sharing the guard's comparison key,
which leaves out the order instance and the instance of a zero numeral, so it
is linear in those facts (#11768). The other rows are *opaque*: a weakening. A constraint is stated
on the term exactly as it occurs, once the term is checked to be
definitionally the operation of its row; an operation under another
instance, such as a division by a non-standard `HDiv ℝ ℝ ℝ`, is opaque.

The standard operations are fixed by the statements of
`Hex.RealTactic.Purify.Standard`, one per operation of `ℕ`, `ℤ`, `ℚ` and
`ℝ`, under the instances they elaborate to in this library. Purification
reads an operation as polynomial, or as a closed scalar with a value, or as
an interpreted or bounded row, only when its type and instance arguments
agree with that statement's left side at instance transparency, the
operands not compared. Every other operation, under a nonstandard local
instance or a scoped one that takes priority, is opaque as a whole: its
arguments are not read. Separation builds its rational and the comparisons
it proves from the same statements, and its estimates read only standard
operations.

The leading block of `∀ x : ℝ` binders of the target, with the antecedents
between them, is introduced first when the target has a term to purify, so
that terms in those variables can be replaced. A term that depends on any
other bound variable, under an `∃` or a nested quantifier, stays, and the
methods refuse it as before, except `|e|`, `max a b` and `min a b` under
the standard instances, which are expanded in the target before the other
terms are collected, antecedents of the leading block included. The target
is read through `∧`, `∨`, `↔`, `¬`, `→`, `∀` and `∃`, and each real
comparison through the standard polynomial operations of its sides, as the
reifier reads them (a power only with a literal natural exponent, a
quotient only by a closed scalar with a nonzero value), and the arguments
of these three terms; a term inside another function or a nonstandard
operation is not entered, nor a comparison under a nonstandard order. Each comparison holding one is rewritten by an
equivalence, so the rewrite is valid at every position,
under `¬`, on either side of `→` and `↔`, and under every quantifier. When
the term is a whole side of `<` or `≤` (`>` and `≥` read reversed) the
rewrite is direct, with no case split: `|t| < d` becomes `-d < t ∧ t < d`,
`|t| ≤ d` becomes `-d ≤ t ∧ t ≤ d`, `d < |t|` becomes `d < t ∨ d < -t`,
`d ≤ |t|` becomes `d ≤ t ∨ d ≤ -t`, and `max` and `min` become the
conjunction or disjunction of the two comparisons (`max_lt_iff`,
`le_max_iff` and the like). Every other position, `=` and `≠` and a term
inside arithmetic, is split on the cases of the term's constraint in the
table above: `P |t|` becomes `(0 ≤ t ∧ P t) ∨ (t < 0 ∧ P (-t))`, `P (max a
b)` becomes `(b ≤ a ∧ P a) ∨ (a < b ∧ P b)` and `P (min a b)` becomes
`(a ≤ b ∧ P a) ∨ (b < a ∧ P b)`, innermost term first, every syntactic
occurrence of the term at once; when the abstracted comparison does not
type-check, it is left in place. A split makes two copies of the
comparison, each beside its case condition. At most 4 splits are made
along one branch of a comparison, and at most 64 copies in the target: a
split of a comparison of the target counts 2, a split of a copy 1 more,
and a repeated comparison counts each time, so a comparison split k times
on every branch counts 2^k. Direct rewrites count toward neither bound. Past
either bound purification fails with `expanding |·|, max and min under
binders needs more case splits than allowed`. A term in the leading
block's variables or the context's locals is not expanded but purified as
above, and the hypotheses are not expanded. A target whose leading block
has a binder whose type mentions an earlier binder is not expanded. The
report's parentheses then name `|·|, max and min under binders expanded in
N steps`, the number of rewrites in the expanded target, after the
purified terms.

A proof of the purified goal proves the original goal by instantiating each
`ρᵢ` with its term; the methods still close it only through their own
certificates. A failure after purification never decides the original goal,
since opaque terms are generalized and methods drop hypotheses. A false
verdict there does not decide the goal. When `psatz` fails on the purified
goal and a hypothesis mentions only purified variables that the target does
not need, it is retried once (`Purify.Result.unrelated`). The target needs
the variables it mentions and every variable that a needed variable's
constraint mentions. The candidates for clearing are those hypotheses and
the constraints and variables that then nothing needs; Lean clears them in
reverse context order, so a hypothesis goes before the variables it
mentions, and skips any that a remaining local depends on. The retry
runs only if this preparation finishes within what is left of the call's
budget and clears
at least one local, and it omits exactly the locals cleared, with hints
filtered the same way. The cleared goal has fewer hypotheses, a stronger
statement, so a proof of it proves the purified goal, and the variables it
keeps stay bound as locals. The report shows the first attempt's reason,
and its time includes the retry. The error gains the lines

```
After purification (ρ₁ := 1 / x, ρ₂ := √(x + 1)):
  psatz          <the method's reason>
  virtual_subst  <the method's reason>
  nra            the formula it read from the purified goal is false, which does not decide the goal
```

with `(opaque terms generalized)` inside the parentheses when an opaque term
was replaced. When the opaque terms include closed scalars whose value
exceeded the guard `maxBits`, the note names their variables:
`(opaque terms generalized; ρ₂ is a closed scalar whose evaluation exceeded
maxBits = 4096 bits)`.

A goal without real quantifiers, such as `√2 < 1.4143`, `3 < π`, or
`a * a < 6` under `h : a = √2 + 1`, is given to the univariate method as
`∀ _x : ℝ, G`, which is equivalent, so that its coefficient handlers can
decide it. A real variable of such a goal must be read as a coefficient
through a hypothesis, as in the skip rule above, and the separation below
runs only on a comparison whose sides are closed once it is exposed.

The univariate method reads each maximal closed subterm as one coordinate
and decides a comparison of two coordinates in a common field, whose degree
is the product of theirs: `√2 + √3 < √10` needs degree 8, and with
`(separate := false)` it is proved within `maxHeartbeats 50000`
(`sqrt_sum_lt_whole` in `conformance/HexRealTactic/Coefficients.lean`, which
runs under that limit). A closed comparison `a < b`, `a ≤ b`, `a > b`, `a ≥ b` or
`a ≠ b` is first separated by a rational (`HexRealTactic/Separate.lean`), so that each side is decided in a field of its own degree.
Both sides are estimated in floating point, each subterm in memory once for
each orientation tried, a metadata wrapper included. When the gap is above a
relative threshold of `10⁻⁹`, `q` is a decimal with few digits in its middle
half, chosen from the rounded endpoints,
and the method proves `a < q` and `q < b`, one coordinate each; `lt_trans`
gives the comparison. The estimate only chooses `q`. If either half fails,
the comparison itself goes to the method, so nothing is declined. When the
estimates order the sides the other way and the method proves `b < a`, the
goal is reported false with that proposition (`rcf: the closed comparison
is false: it proves …`), after checking that it refutes the goal, so a
comparison under another order instance on `ℝ` is not refuted. Its sides
are closed, so this verdict reads no hypothesis, and it ends
dispatch by the same rule (§ Dispatch): with no hints and an unconstrained
context. Otherwise the other methods run, and with propositional hypotheses
the verdict is reported as `could not decide`. A comparison with a side in
the scalar grammar of § Purification already has one coordinate and is not
separated; a natural exponent is estimated only when it is a literal, its
type read up to definitional unfolding as in § Purification. The univariate
method, which proves each half, takes a natural exponent whose type is `ℕ`
up to reducible unfolding, as the coefficient grammar of `HexRealCoefficients`
states, so it decides a closed comparison with a power such as
`√2 ^ (3 : Count)` under `abbrev Count := ℕ`, while it declines a power of a
non-rational coefficient such as `√2` whose exponent type is an ordinary, not
reducible, `def` equal to `ℕ`. The floating-point
estimates carry no error bound, so a divisor near zero or a non-finite value
skips separation, and a wrong estimate only makes a half fail. When
separation was tried, the comparison itself runs with what separation left
of the attempt's budget.

## Dispatch order

The order is univariate, `psatz`, `virtual_subst`, `nra`, `cad`.

Every goal of `scripts/bench/real_tactic_dispatch.py` is elaborated with
each method that the shape pass lets through, as `rcf (methods := [.m])`, which
is exactly the attempt dispatch would make. The `rcf.dispatch` trace times
each attempt in wall-clock time. That covers search, certificate construction
and the kernel replay of auxiliary theorems, for successes and for failures.
A method the shape pass rules out costs nothing and is marked skipped.

The table gives the median of four runs: one AB/BA pair, where arm A runs
the methods of each goal in the order univariate, `virtual_subst`, `nra`,
`cad` and arm B in reverse. Each run is one `lake lean` process pinned with
`taskset` to a CPU chosen by `scripts/bench/idle_core.py`, on the shared
development host with load average 51 to 212 (context, not a filter). The
runs are in `reports/data/hex-real-tactic-dispatch.json`, together with an
earlier pair and audit arm taken before dispatch passed `nra` a determinant
budget, which has since been removed (§ No size budgets). The two sets agree on every outcome. The largest change is `nra` on
`n4`, which failed after 72 s then and after 180 ms with the budget. The order effect is
small next to the gaps between methods. The median ratio of arm A to arm B
times is 1.00 to 1.02 per method, and the largest max/min spread of a cell
over the four runs is 1.76. No rerun was needed.

| Goal | Statement | univariate | `virtual_subst` | `nra` | `cad` |
| --- | --- | --- | --- | --- | --- |
| u1 | `∀ x : ℝ, x ^ 2 + 1 > 0` | proved 6 ms | proved 123 ms | proved 214 ms | proved 304 ms |
| u2 | `∃ x : ℝ, x ^ 3 = 2` | proved 6 ms | proved 138 ms | proved 204 ms | proved 764 ms |
| u3 | `∀ x : ℝ, x ^ 6 - 3 * x ^ 2 + 3 > 0` | proved 4 ms | proved 152 ms | proved 752 ms | failed 101 ms |
| u4 | `∃ x : ℝ, x ^ 5 - x - 1 = 0` | proved 6 ms | proved 170 ms | failed 90.8 s | failed 99 ms |
| u5 | `∀ x : ℝ, x ^ 2 > 0` | failed 4 ms | failed 83 ms | failed 99 ms | failed 80 ms |
| q1 | `∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y` | skipped | proved 162 ms | proved 1.2 s | proved 1.1 s |
| q2 | `∀ a b : ℝ, a < b → ∃ x : ℝ, a < x ∧ x < b` | skipped | proved 270 ms | skipped | proved 3.4 s |
| q3 | `∀ b : ℝ, ∃ x : ℝ, x ^ 2 + b * x - 1 = 0` | skipped | proved 189 ms | skipped | proved 1.8 s |
| q4 | `(x : ℝ) (hx : x > 0) : x * x * x > 0` | skipped | proved 217 ms | proved 396 ms | proved 413 ms |
| n1 | `∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 ∧ y > 0` | skipped | proved 255 ms | proved 372 ms | proved 2.2 s |
| n2 | `∀ x y : ℝ, x * x + y * y = 1 → x < 2` | skipped | proved 211 ms | proved 1.1 s | proved 2.2 s |
| n3 | `∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 ≥ x * y + y * z + z * x` | skipped | proved 334 ms | proved 7.8 s | proved 6.6 s |
| n4 | `∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y` | skipped | failed 129 ms | failed 180 ms | failed 173 ms |
| n5 | `∃ x y : ℝ, x ^ 3 - y ^ 2 = 1 ∧ x + y > 3` | skipped | proved 504 ms | proved 369 ms | proved 6.6 s |
| n6 | `∀ x y : ℝ, x ^ 3 * y ^ 3 + 1 > 0 ∨ x * y < 0` | skipped | failed 137 ms | proved 2.0 s | proved 3.3 s |
| c1 | `∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0` | skipped | proved 191 ms | skipped | proved 733 ms |
| c2 | `∃ x : ℝ, ∀ y : ℝ, x ≤ y ^ 2` | skipped | proved 158 ms | skipped | proved 472 ms |
| c3 | `(a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0` | skipped | proved 412 ms | skipped | proved 3.7 s |
| c4 | `∀ x : ℝ, ∃ y : ℝ, y ^ 3 + x * y + 1 = 0` | skipped | failed 126 ms | skipped | proved 6.3 s |
| c5 | `∀ x : ℝ, ∃ y : ℝ, y ^ 5 + x * y + 1 = 0` | skipped | failed 125 ms | skipped | proved 28.6 s (one run, below) |

The four runs of the table recorded a `cad` decline of `c5` in 111 ms,
before #12272. The decline came from the export guard, which then bounded
the product of a sample's coordinate degrees. Since #12272 the guard bounds
the field export evaluates in, and `cad` proves `c5`. An unpinned run after
#12272 took about 112 s of tactic time (single observation, not retained).
The cell now shows one pinned run at the current code,
`reports/data/hex-real-tactic-dispatch-c5.json`: `cad` proves `c5` in
28.6 s, and `virtual_subst` fails in 59 ms. That run is not one of the four
runs behind the rest of the table, whose other cells have not been
re-measured.

How the measurements set the order:

- **Univariate first.** On one-variable goals it takes 4 to 6 ms, more than
  15 times less than any other method. Its failure is just as cheap.
- **`virtual_subst` second.** It proves 15 of the 20 goals, including every
  quadratic, block and alternating goal that any method proves except `n6`
  and `c4` in the four runs, and `c5`, which `cad` proves since #12272 (the
  pinned run above). Each proof takes 120 to 510 ms, less than `nra` and `cad` on
  every goal but `n5`. It declines in 80 to 140 ms, so falling through it is
  cheap.
- **`nra` before `cad`.** `nra` and `cad` are reached only when the methods
  before them fail. Where both prove the goal, `nra` is faster on `u1`,
  `u2`, `q4`, `n1`, `n2`, `n5` and `n6`, by factors from 1.04 to 18. On
  `n6`, the one block goal only these two prove, it takes 2.0 s against
  3.3 s. It is slower on `q1` (9%) and `n3` (19%).

`psatz` was placed second from `reports/data/hex-real-tactic-dispatch-psatz.json`:
the same harness and goals with `psatz` added, four runs in an AB/BA pair
with arm A in the order univariate, `psatz`, `virtual_subst`, `nra`, `cad`,
load average 108 to 266. Its median times:

| Goal | `psatz` | Goal | `psatz` |
| --- | --- | --- | --- |
| u1 | failed 96 ms | q4 | proved 167 ms |
| u3 | failed 86 ms | n2 | failed 100 ms |
| u5 | failed 76 ms | n3 | proved 272 ms |
| q1 | proved 138 ms | n4 | failed 113 ms |
| n6 | failed 112 ms | others | skipped (existential) |

- **After the univariate method.** A `psatz` attempt costs 76 to 113 ms
  even when it fails at once: reifying the goal and evaluating its kernel
  form, which `virtual_subst` also pays. In first place it would add that to
  the univariate wins it is not skipped on, which are wins of 5 to 14 ms: on
  `u1` and `u3` it fails in 96 and 86 ms, and the shape pass skips it on the
  existential `u2` and `u4`. Second, it costs a univariate goal
  nothing, since the univariate method proves it first or ends dispatch with
  a verified false verdict.
- **Before `virtual_subst`.** It proves `q1`, `q4` and `n3` 13 to 40% faster
  than `virtual_subst`, and fails in about the time `virtual_subst` takes to
  decline. On the goals only later methods prove, a failed `psatz` adds 100
  to 112 ms (`n2`, `n6`). Its value is the polynomial goals on which `rcf`
  without it did not finish within 60 s when it was added. #11386
  selected ten goals on which `rcf` timed out at 60 s (competition
  inequalities and Mathlib `nlinarith` goals,
  [#11386](https://github.com/kim-em/hex-dev/pull/11386)); `psatz` proved
  nine of them then, and the tenth, the product bounded on a box
  (`zulip:z14`), with the degeneracy case splits of the second search
  ([#11460](https://github.com/kim-em/hex-dev/pull/11460)) (single
  observations, not retained). In
  `reports/data/rcf-usefulness/method-attempts.jsonl`, at the tree its `rev`
  field records, another method alone proves 7 of the ten, 4 of them within
  1.7 s (`virtual_subst` on `aime_1984_p15`, line 536, and on the
  `VerySmallDoubling.lean` goals at 476:8 and 545:2, lines 435 and 568;
  `nra` and `virtual_subst` on `Poisson.lean:93:29`, lines 1651 and
  2340). One pinned run at the current code reruns the ten after the
  degeneracy splits,
  `reports/data/hex-real-tactic-psatz-ten.jsonl` (the `m:psatz` arm of the
  usefulness harness on `minif2f:Test/imo_1964_p2`,
  `minif2f:Valid/imo_1961_p1`, `minif2f:Test/imo_1983_p6`,
  `compfiles:imo1984_p1`, `minif2f:Test/amc12b_2002_p19`,
  `minif2f:Valid/aime_1984_p15`, the `VerySmallDoubling.lean` goals at 476:8
  and 545:2, `Poisson.lean:93:29` and `zulip:z14`), each is proved, with
  `ms` from 144 to 372.
- **On the larger benchmarks.** On the 53 instances of
  `reports/data/hex-real-tactic-sweep-instances.txt`
  (`scripts/bench/real_tactic_sweep.py`, its `psatz` arm, and `rcf` without
  `psatz` as `rcf (methods := [.rcf, .virtualSubst, .nra, .cad])`), `rcf`
  decides 27 instances with and without `psatz`, losing none, and `psatz`
  alone decides 2 (single observation, #11386, not retained). When `psatz`
  was added, `rcf` proved 10 more goals of the 486-goal `rcf` usefulness
  corpus, all of which `psatz` alone proves: 8 on which it had timed out at 60 s
  and 2 on which it had failed. It lost one borderline goal
  (`Imo2008Q4.lean:54:6`) that times out at 60 s in both arms when rerun.
  With the degeneracy splits (#11460), on the 313 goals on which `psatz` had
  failed, it proved the box (`zulip:z14`) and, depending on host load, the
  borderline goal again, and lost none (single observations, not retained).
  `reports/data/rcf-usefulness/method-attempts.jsonl` retains each method
  alone and `rcf` on the 486 goals of the corpus, on the tree its `rev`
  field records. By its `status` field, `psatz` alone (rows with `arm` `"m:psatz"`) proves 175
  goals, 4 of which no other method alone proves, and `rcf` (`arm` `"rcf"`)
  proves 318, among them every goal `psatz` proves. On the 311 goals `psatz`
  fails on, its `ms` field is 114 ms at the median, 629 ms at the 95th
  percentile and at most 937 ms.

Every method runs on the original goal: a failed attempt restores the saved
state, so when `virtual_subst` eliminates some quantifiers and then declines,
the residual formula is not handed to `nra` or `cad`. A hand-off was tried on
the SMT-LIB instances of the coverings sweep that `virtual_subst` does not
decide; `nra` and `cad` decided the residual on only one of them (observed
once, not retained).

On larger SMT-LIB goals, the time `virtual_subst` takes before `nra` runs
matters. `reports/data/hex-real-tactic-sweep.json` has the `rcf.dispatch`
trace times on two trees:

- The tree with DAG-aware coverings reflection (#11302) ran all twelve cases
  of the four `hycomp/simple_ballistics_reach.01` instances that plain `nra`
  proves. The
  cases are the goals the SMT-LIB translation produces by splitting Boolean
  variables, three per instance. Dispatch proves every one through `nra`;
  the `nra` attempt takes 2.8 to 44 s. Before it, `virtual_subst` declines in 1.7 to
  40 s on nine cases, but on the three cases of `seq_lazy_lemmas_global_0`
  it runs 25 to 29 minutes first.
- The tree that adds ranked `virtual_subst` elimination with early size
  checks (#11306) ran the three `seq_lazy_lemmas_global_0` cases and
  `kissing_2_4`.
  `virtual_subst` proves the three cases in about 18 s each. On
  `kissing_2_4` it declines after 10 s and `nra` refutes the goal in 12.6 s;
  without #11306, `by virtual_subst` timed out at 900 s on this goal in
  the end-to-end run of the `virtual_subst` coverage sweep
  (`reports/20261214-virtual-subst-reorder.md`, the `kissing/kissing_2_4`
  row: 901 s in the `gauss` column).

Dispatch keeps its fixed method order for these goals. The slow declines are
a cost of `virtual_subst` that #11306 removes, and running `nra` first on
large goals was not measured.

## No size budgets

The methods are sound on every input and are judged by what they decide on
the goal corpus, not by a fixed input size. So `nra` has no cell, sample or
projection degree budget and no determinant bound, and `cad` has no cell
budget and no projection degree bound: neither declines a goal for its size.
Instead their main loops tick. The attempts share the call's
`maxHeartbeats` budget (§ Dispatch), and the compiled search, projection, lifting and
export loops of `nra` and `cad` call `Core.checkSystem` before each sample,
root isolation, factorization, determinant, stack member, cell and exported
member, and through the compiled self-checks `Covering.checkRefutationWithM`
and `Cert.checkQEM`, which replay the exported certificate once before the
kernel does. On realistic and moderately large goals an attempt that runs
long therefore ends at the heartbeat limit, and dispatch goes on to the next
method, or on cancellation, which ends `rcf`. On pathological inputs a single call between two
polls, such as one root isolation or `cad`'s free-cell collection, can run far
past the limit: on a 262145-bit literal `nra` takes 886 s and `cad` 278 s to
reach it (single observation,
[#12046](https://github.com/kim-em/hex-dev/issues/12046), not a retained
benchmark). Such
inputs are documented as [known limits](#known-limits) rather than guarded.

The limits that remain name themselves, with their values, in the error of an
attempt that stops at one (§ Limits). The uninterruptible-evaluation guards
`exportDegree` and `exportFuel` of the `nra` and `cad` exporters bound single
compiled calls (see [hex-coverings](../../HexCoverings/SPEC/hex-coverings.md#search-termination-and-fall-through)),
`virtual_subst` keeps `maxNodes` and `maxTerms` (a block whose every
binder is estimated to exceed them declines with `sizeEstimate`), and `psatz`
stops at the top of its `(k, D)` ladder or at its guards `maxColumns`,
`centered`, `exactSize` and `splits`, or when its last search spends its work
units or cannot pay for a step (`work`, or `splitWork` for the search with degeneracy splits; see
[hex-virtual-subst](../../HexVirtualSubst/SPEC/hex-virtual-subst.md), and
[#11905](https://github.com/kim-em/hex-dev/issues/11905) for the list).
These work bounds are strategy bounds with a fixed default, not size budgets:
they do not decline a goal for its size, they end an incomplete method's
attempt once more work is unlikely to pay, so that the next method runs. They
are reachable only through `Psatz.Options`, not through tactic syntax. They are
kept because removing them costs time and proves nothing more on the
measured slow goals (single observation: a paired AB/BA on the 8 slowest
`psatz` goals of the usefulness corpus, with no work bound on the last
search, [#11917](https://github.com/kim-em/hex-dev/pull/11917), not a
retained benchmark). At the dispatch allowance (`maxHeartbeats 200000`) the
six failures went from 0.17–0.89 s to 1.2–3.8 s, two of them to the
heartbeat limit, and uncapped from 0.15–0.87 s to 1.2–14.2 s. No goal was
gained or lost.

On the 53 real-tactic sweep instances at the default `maxHeartbeats`
(paired AB/BA trials, one pinned CPU each, with a wall-clock cap), removing
the budgets ([#11409](https://github.com/kim-em/hex-dev/pull/11409)) let
both `rcf` and `nra` decide four more instances
(`zankl/matrix-1-all-11`, `-33`, `zankl/matrix-2-all-23` and `-25`) and
lost none; `cad` decided the same instances in both trees. An attempt that
the budgets used to end in an early decline, and that still fails, now runs
longer, to the heartbeat limit; the four `nra` attempts behind the gains
decide their goals in 18 to 95 s. The goals that ran to the wall clock before the change still do,
in both trees: `zankl/matrix-1-all-9` and `-21` (`rcf`, `nra`),
`zankl/matrix-2-all-9` (`rcf`, `cad`) and `zankl/matrix-1-all-7`, `-15`
and `-20` (`cad`). At `maxHeartbeats 0`, `rcf` and `nra` decide
`zankl/matrix-1-all-01`, `-11`, `-33`, `-34` and `zankl/matrix-2-all-23`
and `-25`, where the budgets declined them or `rcf` ran to the wall clock.
These are paired observations from #11409, not retained.

## Limits

Besides `maxHeartbeats`, Lean's `maxRecDepth` and
`synthInstance.maxHeartbeats`, and cancellation, the limits below are the ones
a method is designed to stop at. The error of an attempt that stops at one says
which limit it was, with its value, unless the table says otherwise. On
pathological inputs an attempt can also end in a way no limit names, such as
a stack overflow or a failure inside Lean; those inputs are
[known limits](#known-limits). An
*uninterruptible-evaluation guard* bounds a single compiled call that
neither heartbeats nor cancellation can stop; not every such call has one, and
the unguarded ones are [known limits](#known-limits) too. Where its message says so,
the report of `rcf` writes *(fixed limit)* instead (§ Dispatch). The option
column gives what raises a limit. An option set with `set_option` applies
under `rcf` too, but `rcf` passes no configuration to a method, so a limit
raised by a method's own configuration is raised only by calling that
method directly: `virtual_subst (maxSteps := n)`, or for `psatz` the
`Psatz.Options` argument of `provePsatz`, which no tactic syntax exposes,
since `rcf (method := .psatz)` uses the defaults. A limit with none is raised
by nothing. Under `maxHeartbeats 0`, every attempt but the final one, as §
Dispatch defines it, also runs under the allowance `maxHeartbeats`
`Hex.Reflect.defaultMaxHeartbeats` (200000).

The shared reifier (`psatz`, `virtual_subst`, `nra`, `cad`, and the
closed-coefficient handlers of the univariate method):

| Limit | Value | Option | Reported as | Library |
| --- | --- | --- | --- | --- |
| `coefficientBits` | 2¹⁸ bits | none | `coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested N` | [hex-reflect](../../HexReflect/SPEC/hex-reflect.md) |
| `formulaNodes` | 20000 | none | `formula nodes after biconditional expansion (uninterruptible-evaluation guard) exceeded: limit 20000, …` | [hex-real-formula](../../HexRealFormula/SPEC/hex-real-formula.md) |
| `unfoldNodes` | 2¹⁸ nodes visited per unfolding | none | `nodes visited by unfolding local definitions (uninterruptible-evaluation guard) exceeded: limit 262144`, also from purification, which unfolds first; from dispatch's shape scan, before any method, as `rcf: nodes visited by unfolding local definitions (fixed limit) exceeded: limit 262144` | hex-real-formula |

The univariate method:

| Limit | Value | Option | Reported as | Library |
| --- | --- | --- | --- | --- |
| `maxClosedBits` | 2¹⁸ bits | none | `coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested N` | [hex-rcf](../../HexRCF/SPEC/hex-rcf.md) |
| `maxCoefficientBits` | 4096 bits | none | `polynomial coefficient bits (uninterruptible-evaluation guard) exceeded: limit 4096` | hex-rcf |
| `maxRawBits` | 16384 bits | none | `reflected coefficient bits (uninterruptible-evaluation guard) exceeded: limit 16384` | hex-rcf |
| `maxTreeNodes` | 100000 | none | `a closed coefficient expands to more than 100000 syntax nodes`, or `a comparison outside the reflected syntax …` | hex-rcf |
| `maxFormulaNodes` | 20000 | none | `the formula has more than 20000 connectives and atoms` | hex-rcf |
| `rcf.algebraic.commonDegree` | 64 | `rcf.algebraic.commonDegree` | `common-field degree (rcf.algebraic.commonDegree) exceeded: limit 64, …` | [hex-real-coefficients](../../HexRealCoefficients/SPEC/hex-real-coefficients.md) |
| `rcf.algebraic.maxDoublings` | 10 | `rcf.algebraic.maxDoublings` | the initial budget of fixed-field refinement: an exhausted attempt is retried with twice the budget, so the search ends with a certificate, when heartbeats run out, and the error then names the heartbeat limit (`rcf algebraic interval refinement`), or at a named limit (`fieldWorkLimit`, `rcf.algebraic.maxSignKeys`); the prepared finite search reports `prepared finite search exhausted; increase rcf.algebraic.maxDoublings (currently N) or rcf.algebraic.directDepth (currently D)` | hex-real-coefficients |
| `rcf.algebraic.directDepth` | 256 | `rcf.algebraic.directDepth` | as `maxDoublings` in fixed-field refinement; in polynomial cell construction, `polynomial root isolation remains unresolved with the current search limits …`, which does not name it | hex-real-coefficients |
| `rcf.algebraic.maxSignKeys` | 32768 | `rcf.algebraic.maxSignKeys` | `the fixed-field certificate needs K sign keys at <stage>, above rcf.algebraic.maxSignKeys (32768); …`, before the sign table is built or keys are checked against it | hex-real-coefficients |
| `EvalGuard.maxExponent` | 64 | none | `coefficient exponent (uninterruptible-evaluation guard) exceeded: limit 64, …` | hex-real-coefficients |
| `EvalGuard.maxNodes` | 100000 | none | `coefficient tree nodes (uninterruptible-evaluation guard) exceeded: limit 100000, …` | hex-real-coefficients |
| `EvalGuard.maxBits` | 2¹⁸ bits | none | `coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested N` | hex-real-coefficients |
| `EvalGuard.maxEndpointBits` | 2²⁴ bits | none | `coefficient bits (uninterruptible-evaluation guard) exceeded: limit 16777216, requested N` | hex-real-coefficients |
| `fieldWorkLimit` | 2²³ bits | none | `field operation bits (uninterruptible-evaluation guard) exceeded: limit 8388608, requested N` | hex-real-coefficients |
| `maxChainWork` | 10¹⁰ | none | `remainder-chain work W of one pseudo-division exceeds the limit 10000000000` | hex-real-coefficients |

`psatz`, whose error is `psatz: <guard>; no Positivstellensatz certificate`
and, run alone, a second line saying that other methods may still apply:

| Limit | Value | Option | Reported as | Library |
| --- | --- | --- | --- | --- |
| `ladder` | top rung `(4, 4)` | `Psatz.Options.ladder` | `ladder exhausted at (k, D) = (4, 4)` | [hex-virtual-subst](../../HexVirtualSubst/SPEC/hex-virtual-subst.md) |
| `maxColumns` | 3000 | `Psatz.Options.maxColumns` | `linear program columns exceeded: limit 3000 at …`, or `square family columns exceeded: limit 3000, requested N` | hex-virtual-subst |
| `centered` | 4 variables | `Psatz.Options.centered` | `centered-square variables exceeded: limit 4, requested N` | hex-virtual-subst |
| `exactSize` | 60000 entries | `Psatz.Options.exactSize` | `exact retry tableau entries exceeded: limit 60000, requested N at …` | hex-virtual-subst |
| `splits` | 8 | `Psatz.Options.splits` | `degeneracy splits exhausted: limit 8` | hex-virtual-subst |
| `work`, `splitWork` | 40,000,000 units each | `Psatz.Options.work`, `Psatz.Options.splitWork` | `work units exceeded: limit 40000000` | hex-virtual-subst |
| `coefficientBits` (psatz) | 2¹⁸ bits | `Psatz.Options.coefficientBits` | `coefficient bits exceeded: limit 262144, requested N` | hex-virtual-subst |

`virtual_subst`, whose row in the report of `rcf` keeps only why its first
route declined; the pinned method reports the others (§ Dispatch):

| Limit | Value | Option | Reported as | Library |
| --- | --- | --- | --- | --- |
| `maxSteps` | 100000 test points | `virtual_subst (maxSteps := n)` | `stepBudget: more than maxSteps = 100000 test points` | hex-virtual-subst |
| `maxNodes` | 1000000 | `virtual_subst (maxNodes := n)` | `nodeBudget: … exceeds maxNodes = 1000000`, or `sizeEstimate: …` | hex-virtual-subst |
| `maxTerms` | 1000000 | `virtual_subst (maxTerms := n)` | `termBudget: … exceeds maxTerms = 1000000`, or `sizeEstimate: …` | hex-virtual-subst |
| `denseGuard` | `maxHeartbeats × 1000` coefficients, 2 × 10⁸ under `maxHeartbeats 0` | `maxHeartbeats` | `dense residual coefficients (uninterruptible-evaluation guard) exceeded: limit L, requested N; ` and `Hex.Reflect.denseRemedy` | hex-virtual-subst |

`virtual_subst`'s `maxReplay` and `maxSearch` apply only to its
`certificate` and `refute` modes, which `rcf` does not use.

`nra` and `cad`:

| Limit | Value | Option | Reported as | Library |
| --- | --- | --- | --- | --- |
| `exportDegree` | 64 | none | `sample field degree (uninterruptible-evaluation guard) exportDegree = 64 exceeded: …` | [hex-coverings](../../HexCoverings/SPEC/hex-coverings.md#search-termination-and-fall-through) |
| `exportFuel` | 12 doublings | none | `isolation precision (uninterruptible-evaluation guard) exportFuel = 12 exhausted: …` | hex-coverings |
| `denseLimit` | `maxHeartbeats` × 1000 coefficients, 2 × 10⁸ under `maxHeartbeats 0` | `maxHeartbeats` | `dense coefficients (uninterruptible-evaluation guard) exceeded: limit L, requested N; ` and `Hex.Reflect.denseRemedy`, checked on the reified input before any search or projection | hex-coverings |
| `projectionSize` | as `denseLimit` | `maxHeartbeats` | `projection coefficients (uninterruptible-evaluation guard) exceeded: limit L, requested N; ` and `Hex.Reflect.denseRemedy`, checked on every projection polynomial of the run and of certificate export before it is factored | hex-coverings |

Purification stops no method, but `maxBits` (4096 bits) can weaken the
purified goal: a closed scalar whose evaluation exceeds it has no value, and
when it is purified as an opaque term, the purification line of the report
names the guard and its variable (§ Purification).

The coefficient rewrite of the registered-constant handler stops no method
either: a comparison beyond `Relations.maxTerms` (512 terms), `maxExponent` (64)
or `maxBits` (4096, a coefficient's numerator and denominator `Nat.log2` summed)
is kept as it is, and when the handler then fails, its
error ends with the line `the coefficient rewrite was declined: …`, naming the
first bound that declined with its value and the requested size
([hex-real-coefficients](../../HexRealCoefficients/SPEC/hex-real-coefficients.md)).

Other constants are strategy choices that change which route runs, not
whether a method can finish: `replayDetSize` (8) sends a projection to
Collins' operator, `eliminantCap` (1024) to direct isolation over a common
field, the bisection fuel of `Hex.Coverings.Enclose` (128) to a Tarski
certificate. The `psatz` work bounds `work` and `splitWork` do end its
search; they are strategy bounds too, because the next method then runs (§ No
size budgets). The `virtual_subst` rerun without context hypotheses is
bounded by the attempt's allowance; it is strategy, because it only hands off
to the final with-hypotheses run, which is unbounded at `maxHeartbeats 0`.

These limits do not name themselves in the error:

| Limit | Value | Library |
| --- | --- | --- |
| precision ladder of a registered constant's enclosure | 2⁻⁶⁴ | hex-real-coefficients |
| gap search between adjacent roots of a constant-coefficient polynomial | 64 tries | hex-real-coefficients |
| unfolding fuel of the polynomial-syntax parser | 16 | hex-rcf |
| a Gauss pivot above `maxTerms`, skipped and reported as `degreeExceeded` | 1000000 | hex-virtual-subst |

### Known limits

The tactics are sound on every input, and their main loops tick, so
cancellation and `maxHeartbeats` stop them on realistic and moderately large
goals. The inputs below are pathological in size or construction. On them a
tactic runs slowly, runs a long stretch with no tick, or fails in a way the
limits above do not name. They are documented, not guarded. Each entry gives
the input family, the size at which the behaviour appears, what is observed,
and the issue that records the measurements. Their figures are single
observations, not retained benchmarks: they document limits on pathological
inputs, not performance claims.

- **Unspecialized ticked loops.** A ticked loop that runs with its monad
  still a parameter (dictionary-passing `bind`) grows the native stack by
  one or more frames per bind, even when it is tail-recursive. Specialized
  at a concrete monad, the same loops run in constant stack. Compiled, a
  generic loop with one bind per iteration overflows the stack at
  3 × 10⁷ iterations and one with three binds, the shape of `rowsM`, at
  3 × 10⁶; the overflow aborts the process. Interpreted code, which runs the
  tactic modules that emit no C, fails earlier, at about 2.5 × 10⁶ binds per
  chain, with the catchable error `deep recursion was detected at
  'interpreter'`. `pseudoDivModM` binds about 2·d·m times per division, so a
  remainder-chain step at degree 10⁶ is about 4 × 10⁶ binds. This applies
  wherever a call site reaches one of these loops unspecialized:
  - HexPoly `rowsM`, `divModLoopM`, `modLoopM` and `pseudoDivModM` (#12148);
  - MvPoly heap multiplication (`HeapMul.loopM`, `mulHeapM`), heap division
    (`HeapDiv.divModLoopM`, `nextLeadM`) and `DenseMul.accumulateM`
    (#12157);
  - HexResultant `powNatM`, `divScalarM`, `pscAtAuxM` and the
    `subresultantAux*M` loops, and HexBerlekamp `Packed.reduceLoopM`
    (#12158);
  - the other ticked loops of HexMvGcd, HexMvFactor, HexBerlekamp,
    HexBerlekampZassenhaus, HexResultant, HexMvPoly, HexMvHensel,
    HexCoverings and HexHensel, which have no derived bound on their bind
    count (#12159).
- **Nested ℕ powers.** Lean's power evaluators check each exponent against
  `exponentiation.threshold` (256) but not the size of the result, so a
  nested power such as `(((2 ^ 256) ^ 256) ^ 256) ^ 256` (2³² bits) passes
  every check. `Meta.evalNat`, `whnf`, `isDefEq` (also at reducible
  transparency) and `Meta.reduce` take 0.6 to 0.7 s on it, and do not finish
  within 60 s with one more level (2⁴⁰ bits). Repeated squaring through
  library recursion has the same effect without a power in the term: `whnf`
  and `isDefEq` take about 9 s on `Nat.repeat (fun x => x * x) 30 2`
  (2³⁰ bits). Hex tactics run these evaluators on user terms, for example
  in the `simp`/`norm_num`/`push_cast` prefix of `rcf_ring` on
  `x + ((T : ℕ) : ℝ) = x` with `T` such a power, and every `simp` and
  `decide` call the RCF-family tactics make on a goal is exposed in the same
  way (#12147). Single observation (#12147), not a retained benchmark.
- **Scientific literals in a registered `Real.rpow` exponent.** When the
  exponent of a registered `@[rcf_constant]` `Real.rpow` subject contains a
  scientific literal `OfScientific.ofScientific m false k`, `norm_num`
  computes `10 ^ k` natively, and from `k = 2 ^ 32` the process stops with
  `INTERNAL PANIC: Nat.pow exponent is too big`. The literal can reach
  `norm_num` through a `let`, a beta-redex chain or a projection of a
  constructor, for example
  `Real.rpow 2 (let k : ℕ := 4294967296; OfScientific.ofScientific 1 false k)`,
  so no syntactic check on the subject bounds `k`. Reaching it needs an
  adversarially constructed subject (#12124).
- **Heads the closed bit scan does not model.** The coefficient bit scan
  before `norm_num` gives no bound to heads such as `Real.sqrt`, so
  `coefficientBits` does not stop a power of `Real.sqrt 4`, and `norm_num`
  evaluates it without a tick. `∀ x : ℝ, x ^ 2 + (((Real.sqrt (9/4) ^ 256)
  ^ 256) ^ 256) ^ 16 > 0` is still elaborating when a 300 s wall-clock cap
  stops it, at the default `maxHeartbeats` and at 20000 alike; under
  `rcf (methods := [.rcf])`, `∀ x : ℝ, x + (((Real.sqrt 4 ^ 256) ^ 256) ^
  256) ^ 32 ≥ 0` (a coefficient of about 2²⁹ bits) does not finish within
  900 s. `norm_num`'s `deriveRat` alone takes 10.5 to 10.9 s on
  `√((((√4 ^ 256) ^ 256) ^ 256) ^ 4)`, and on the goal
  `∀ x : ℝ, x + Real.sqrt ((((Real.sqrt 4 ^ 256) ^ 256) ^ 256) ^ 4) ≥ 0`
  a cancellation requested 2 s in takes effect 8.7 s later. Conversely, the
  scan charges the base of a closed `b ^ 0` as written:
  `∀ x : ℝ, x ^ 2 + Real.sqrt (((((2 : ℝ) ^ 64) ^ 64) ^ 64) ^ 64) ^ 0 > 0`
  declines at `coefficientBits` (requested 262145) although the coefficient
  is 1 (#12032). Single observation (#12032), not a retained benchmark.
- **Products of admitted literal powers.** `coefficientBits` bounds single
  literal powers; products and powers of multi-term polynomials are limited
  only by heartbeats. Under a raised budget (`coefficientBits := 2 ^ 64`,
  against the default 2¹⁸), a product of admitted powers can exceed the
  kernel's numeral limit: with the default `LEAN_NAT_MAX_SIZE` the kernel
  accepts a 2²⁹ + 1-bit numeral and refuses a 2³⁰ + 1-bit one. Eight factors
  `2 ^ (2 ^ 27)` times an atom give a 2³⁰ + 1-bit coefficient, and after
  27 s the reflection fails with `generated proof is ill-typed`; without
  `checkProofs` it returns a proof that the kernel refuses (#12081). Single observation (#12081), not a retained benchmark.
- **Large-degree quadratics in `nra`.** On
  `y ^ 2 + (x ^ d + 1) * y + (2 * x ^ d + 1) < 0` with `d = 1.2 × 10⁸`,
  `nra`'s `solveEIO` has two long gaps between ticks. `MvPoly.intContentInM`
  builds a dense view of `d + 1` coefficient polynomials, almost all zero,
  and walks it about five times with no tick: 2.8 s (#12070). One step of
  the ticked `DensePoly.divModLoopM`, in the extended gcd of
  `MvPoly.imageCoprimeM`, subtracts over the whole dense divisor of about
  1.2 × 10⁸ coefficients: 1.9 s (#12071). Single observation (#12070, #12071), not a retained benchmark.
- **Factoring `x ^ 900 + 1`.** `ZPoly.factorize (x ^ 900 + 1)` gives no
  result within 900 s; the time is in the recombination search over the
  many modular factors of its 9 cyclotomic factors. In `nra`,
  `∃ y z : ℝ, (z ^ 900 + 1) * y = 0 ∧ y > 0` stops at the heartbeat limit
  (4.4 s at the default `maxHeartbeats`). Without a heartbeat limit,
  `solveEIO` on the same formula ticks through about 125 s of
  direct-combination search before it reaches lattice recombination
  (#12003). Single observation (#12003), not a retained benchmark.
- **Large literal coefficients in `nra` and `cad`.** On
  `∀ x : ℝ, x + (((2 : ℝ) ^ 64) ^ 64) ^ 64 ≥ 0` (a 262145-bit constant)
  `nra` and `cad` stop at the default heartbeat limit, but only after 886 s
  and 278 s: heartbeats count allocations, not the size of big-integer
  operations, so the big-integer work of the search adds few of them
  (#12046). The same holds for the integer arithmetic of the monadic
  root-isolation and refinement routines of HexRoots (#12100). Single observation (#12046), not a retained benchmark.
- **A degree-144 eliminant in `cad`.** In the lifting of the `kahan-axis`
  problem under Collins' operator, specializing one coefficient over a
  sample with two irrational coordinates computes a canonical sum whose
  eliminant has degree 144 and 1165-bit coefficients. The whole
  specialization (`Sample.eval`) is one span with no tick, and the rational
  square-free core gcd inside `AlgebraicRoot.withEliminant?` alone runs for
  more than 774 s (#12050). Single observation (#12050), not a retained benchmark.
- **Exact complex-root isolation at degree 78.** When the floating-point
  seed of `ZPoly.isolateComplexRoots?` is rejected, the exact branch
  (`exactAtoms?`) runs with no interruption point. On a squarefree core of
  degree 78 (coefficients up to 137 bits, root separation 0.098), taken
  from a `kahan-axis` run under Collins' operator, it runs past 600 s:
  subdivision rounds 2 to 19 take 16 to 36 s each, in the Graeffe
  iterations of `rootFree`, and round 20 does not finish before a 660 s
  cap (#12009). Single observation (#12009), not a retained benchmark.
- **Many-atom univariate conjunctions in one certificate.** A conjunction
  of `n` distinct one-variable atoms that § Universal conjunctions does not
  split, such as one under an `∃` or under further connectives, is proved,
  when the univariate method accepts the goal, with one joint certificate. For the atoms
  `0 < x * x + i`, `i ≤ n`, the certificate grows about as `n²`
  (1.6 × 10⁶ objects at `n = 300`) and the builder faster: 1.0 s, 18 s and
  108 s at `n` = 100, 200 and 300. With the univariate method called
  directly, so that the goal is not split,
  `∀ x : ℝ, 0 < x * x + 1 ∧ … ∧ 0 < x * x + 300` takes about 119 s in the
  kernel's certificate check and about 29 GB of memory (#11902). Single observation (#11902), not a retained benchmark.
- **Real quantifiers separated by other binders.** On
  `∀ x₀ : ℝ, True → ∀ x₁ : ℝ, True → … → ∀ xₙ₋₁ : ℝ, True → xₙ₋₁ > 0`,
  reification at `maxHeartbeats 0` grows about as `n³` in time and memory:
  16 s and 5.5 GB at
  `n = 512`, 121 to 130 s and 26 GB at `n = 1024`, and at `n = 2048` it
  exceeds a 32 GB memory cap. The let-expression traversals `unfoldLets`
  and `elimLets` are quadratic in the chain length; `unfoldLets` takes
  about 233 s on a chain of 8192, and both exceed 600 s at 16384. With
  `maxRecDepth 1000000`, none of these traversals overflows the native stack
  up to the sizes at which memory, the 20000-node guard or the time limit
  stops them: each failing run ends in a clean error, the memory cap or the
  timeout (#12005). Single observation (#12005), not a retained benchmark.
- **Shared terms in the expansion under binders.** The expansion of `|·|`,
  `max` and `min` under binders opens each binder with a fresh local, so a
  proposition shared under `n` nested `∀` and `∃` binders, as a term
  elaborator can build it with linear size, is read once per path, `2ⁿ`
  times, even when nothing is expanded. Each proposition and comparison
  read polls `Core.checkSystem`, so cancellation stops it, and so do
  heartbeats, except under `maxHeartbeats 0` when no method applied to the
  original goal. The test for a local bound inside the target rescans shared
  arithmetic, which is quadratic in the depth of a shared sum such as
  `tᵢ₊₁ = tᵢ + tᵢ`. Both cases were found in review and are not measured.
- **Fixed-field payload leaves.** A payload leaf that the guarded field
  interpreter does not decompose (an opaque constant, a power with a
  non-literal exponent, a `QAdjoin.ofCoeffs` coordinate list) is evaluated
  natively, and its coordinate bits are checked only afterwards, so neither
  heartbeats nor cancellation stop the evaluation. With `g` the real cube
  root of 2 as an algebraic number (`CubeTwo.realAlgebraic.toAlgebraic`, a
  conformance fixture in `HexRealCoefficients.Fixtures`) and the leaf `QAdjoin.ofCoeffs g c`,
  `c := ((1 + g.toQAdjoin) ^ N).coeffs`, the evaluation takes 0.39 s at
  `N = 10⁷`, 7.2 s at `10⁸` and 121 s at `10⁹` before the coefficient-bits
  decline, at `maxHeartbeats 20000`. At the default `maxHeartbeats`, the leaf
  `QAdjoin.ofCoeffs g (g.toQAdjoin ^ (10 ^ 10 : ℕ)).coeffs` runs 58 s before
  declining (#12055). Single observation (#12055), not a retained benchmark.
- **Many irrational sample points in `nra` export.** On the family `Q k`,
  `x * y = 0 ∧ 0 ≤ z ∧ z ≤ k ∧ ⋀_{i ≤ k} 4 (z − i) ^ 2 − 3 + x ^ 2 y ^ 2 > 0`
  (unsatisfiable, with `k + 1` quadratic members whose roots `i ± √3 / 2`
  are irrational), the export has stretches with no tick that grow with
  `k`; the durations below are of those stretches themselves.
  The longest gap between ticks is at most 87 ms at `Q 32` and 321 ms at
  `Q 64`, and at most 63 ms on every goal of the `nra` corpus. At `Q 128` one
  `factOf` call in `pointOfM`, a Horner evaluation in `BPoly.evalAt`, takes
  1.28 s with no tick (#12161). At `Q 256` `Point.counts` checks every fact
  of a chain point with no tick, giving gaps of 4.8 to 5.0 s (#12160), and
  1.4 s pass between the last tick and the return of `solveEIO` (#12132,
  comment 7864320421). Single observation (#12160, #12161, #12132), not a retained benchmark.
- **Freeing an unused `cad` certificate.** When the quantifier-free answer
  given to `cad` is wrong (the outcome `wrong`), `proveM` drops the
  certificate of the answer it computed itself after checking it, and
  freeing it runs with no tick: 972 ms at `N 64`, the 64-member
  nullified-fibre goal of #12132 (#12132, comment 7864320421). Single observation (#12132), not a retained benchmark.
- **The pure link span in `cad` export.** `Cert.linkWith`, the Horner
  evaluation, sign witnesses and walk over the parent sample's coordinates
  that `linkOfM` runs for each link of the export, has no tick. On S4 the
  longest gap between ticks after #12225, which includes this span, is
  75 ms; its growth on larger inputs is unmeasured (#12332). Single observation (#12332), not a retained benchmark.
- **SignDet benchmark at parameter 128.** On the benchmark input `input s`
  (head `x ^ 2 − 1` and `s` copies of the query `x`),
  `Hex.SignDetBench.runMatrices` at parameter 128 takes about 1.10 ms or
  about 0.79 ms per call depending on the build, with equal result hashes.
  Almost all of the extra samples are in mimalloc's page and arena
  management: mimalloc's share is 40.2 % of the samples in the slower build
  against 14.7 % in the faster one, and no symbol of the computation gains
  time.
  `runProducts` at 128 shows the same signature and is 5 to 15 % slower.
  Every other parameter is within 10 % (#12144). Single observation (#12144), not a retained benchmark.
- **Exactifying a sample coordinate.** On
  `x ^ 16 - 3 * x + 1 = 0 ∧ 0 < x ∧ y * y = x ∧ 0 < y`, sample evaluation in
  the covering search (`Sample.evalM`, through `AlgebraicNumber.addM` and
  `exactEliminantM`, to `AlgebraicRoot.exactM?`) runs about 26 to 31 s with no
  tick on the shared host. The span starts inside one factor's
  `AlgebraicRoot.exactFactorWithM?` attempt and ends at the next factor's, and
  stack samples taken during it are inside GMP (#12177). Single observation (#12177), not a retained benchmark.

Some realistic goals are beyond the covering search of `nra`; on these
`nra` stops cleanly at its heartbeat limit. Each entry gives its
measurements in full, and cites the issue that records the work, where there
is one.

- **`imo2000_q2`.** The goal
  `(A - 1 + 1 / B) * (B - 1 + 1 / C) * (C - 1 + 1 / A) ≤ 1`, with `A`, `B`
  and `C` positive and `A * B * C = 1`, is true. `nra` declines the
  divisions, and purification adds `ρ₁ * B = 1`, `ρ₂ * C = 1` and
  `ρ₃ * A = 1`, giving 6 variables with `A * B * C = 1`. The `nra` attempt
  on the purified goal exhausts its allowance of 200000 heartbeats (Lean's
  default) after 185 s. With no heartbeat limit, `solveEIO` (the covering
  search and certificate export) on the purified goal has not returned when
  a 900 s wall-clock cap stops it, nor has it on the goal with denominators
  cleared by hand,
  `(A * B - B + 1) * (B * C - C + 1) * (C * A - A + 1) ≤ A * B * C` in
  3 variables with `A * B * C = 1`. Stack samples of the purified attempt
  and of the search on the cleared goal put the time in the covering
  search: in the resultants that form the eliminant over a sample prefix
  with irrational coordinates, and in real-root isolation of eliminants.
  Purification and reification take well under a second, and the kernel
  check is never reached. Observed once, not retained.
- **`imo2005_q3`.** The goal
  `(x ^ 5 - x ^ 2) / (x ^ 5 + y ^ 2 + z ^ 2) + … ≥ 0` (cyclic in `x`, `y`,
  `z`), with `x`, `y` and `z` positive and `x * y * z ≥ 1`, is true.
  Purification gives 6 variables, with three denominators of degree 5. The
  `nra` attempt on the purified goal exhausts the same allowance after
  179 s. With no heartbeat limit, `solveEIO` has not returned when a 900 s
  wall-clock cap stops it, both on the purified goal and on the goal with
  denominators cleared by hand, a polynomial of total degree 15
  in 3 variables. Observed once, not retained.
- **Two conjugate octic roots.** The goal
  `x ^ 8 - 3 * x + 1 = 0 ∧ 0 < x ∧ y ^ 8 - 3 * y + 1 = 0 ∧ 0 < y ∧ x < y`
  is satisfiable: the octic has two positive real roots. Because `x` and `y`
  are roots of the same irreducible polynomial, the export of the sample
  point does not take its fast path for a pair of roots. It computes the
  coordinates over a primitive element of `ℚ(x, y)`, with one canonical
  product per power of the generator, through eliminants of degree up to
  about 512. In one observation at main `24eb775931`, `nra` exhausts its
  allowance of 200000 heartbeats after 403 s, and the longest gap between
  ticks is 109 ms (#12306); the trace-pairing coordinate recovery it spends
  the time in is #12176. Single observation (#12306), not a retained benchmark.

On the goal below, `nra` finds and exports the refutation quickly, but the
kernel check of the certificate takes longer than the 60 s timeout of the
usefulness corpus. It is a known limit with no realistic fix in view, so
the corpus keeps it as a timeout. Measuring the kernel time spent on the
root-count facts is
[#12322](https://github.com/kim-em/hex-dev/issues/12322).

- **`algebra_amgm_sqrtxymulxmyeqxpy_xpygeq4`.** The goal `x + y ≥ 4`,
  with `x` and `y` positive, `y ≤ x` and
  `Real.sqrt (x * y) * (x - y) = x + y`, is true. Before purification
  `psatz`, `virtual_subst`, `nra` and `cad` all fail on `Real.sqrt`.
  Purification adds `ρ₁ = Real.sqrt (x * y)` with `0 ≤ ρ₁` and
  `ρ₁ ^ 2 = x * y`, giving 3 variables. `virtual_subst` then declines
  (degree 3), and `nra` proves the goal at the default `maxHeartbeats`,
  in 89 s on one pinned CPU of the shared host. The stages of the attempt,
  measured in a separate run, are:
  - reification, 0.08 s;
  - `solveEIO` (the covering search and certificate export, McCallum's
    projection), 5.0 s;
  - quoting the certificate, 3.1 s, giving a 33.9M-node term, counted
    without sharing;
  - the Laplace work estimate, 0;
  - the kernel check of `Covering.checkRefutationWith`, 80 to 87 s, about
    90 % of the attempt.

  The certificate has 51 coverings, with 161 cells and 99 chain points:
  260 sample points, 34, 141 and 85 at the three levels. Of these, 126 have
  a rational sample. The generators of the rest have degree 2 (60 points),
  3 (13), 4 (55), 6 (1), 8 (4) and 9 (1). No coordinate coefficient
  exceeds 31 bits. The sample literals are 0.43M of the 33.8M nodes of the
  quoted covering. Each point's root-count facts account for almost all
  the rest. Each of the 217 distinct samples, checked alone in the kernel
  (`LiteralSample.check`), takes at most 196 ms, the degree-9 sample, and
  6.5 s in all. No single sample dominates. How the rest of the kernel time
  divides is not measured. These figures were observed once and are not
  retained.

## Kernel replay and `maxHeartbeats`

`cad` and `nra` close a goal by asking the kernel to check `check = true`,
where `check` is the fully applied checker (`checkQE`,
`Covering.checkRefutationWith` or `checkModel`) on the exported certificate.
After its first counted step, both `maxHeartbeats` and cancellation stop this
replay, so it has no uninterruptible-evaluation guard (#11435). Its limits
differ from the elaborator's in three ways:

- **Units.** The kernel receives `maxHeartbeats × 1000`, but counts it in
  kernel steps: one per `whnf_core`, `infer_type_core` or `is_def_eq_core`
  call, on a counter separate from the elaborator's count of small
  allocations. It checks for cancellation at the same points. The default
  therefore allows 200M kernel steps. On the replays measured, one kernel step
  cost about 3.6 allocation heartbeats (sphere-product, `cad`), 5.6 (Kahan,
  `cad`) and 6 (zankl `matrix-1-all-43`, `nra`). At those rates 200M steps is
  720M, 1.12G and 1.2G allocation heartbeats. These replays take about 100M,
  150M and 30M kernel steps, so the default does not stop them (single
  observations, #11435, not a retained benchmark). The kernel
  stops with `(kernel) deterministic timeout` once its count exceeds
  `maxHeartbeats × 1000`; `maxHeartbeats 0` disables the limit.
- **Scope.** The kernel's counter is per thread, and running a task resets
  it. Each replay runs in a task of its own (`Hex.Coverings.Tactic.kernelCheck`),
  under `Elab.async` or not, so it starts from zero and its work is not charged
  against the elaborator's budget for the goal. The attempt waits for the
  task, so a replay that the kernel rejects or stops is an error of the
  attempt, and the report names it like any other ending
  (`HexRealTactic/ReportTests.lean`).
- **Uncounted start.** Before its first counted step the kernel runs
  `sharecommon` over the declaration's value and type, then checks the type
  for metavariables and free variables. Neither heartbeats nor cancellation
  can stop this part. Re-adding each replay's declaration on a thread whose
  kernel count already exceeded the limit, so that the kernel stopped at its
  first counted step, took 4.7 to 7.6 s for sphere-product (6.9M objects in the
  checked term), 7.4 to 9.2 s for `matrix-1-all-43` (5.05M) and 17.6 s for
  Kahan (15.9M): 0.7 to 1.8 µs per object. The project accepts this cost
  rather than guarding it (#11435). Single observation (#11435), not a retained benchmark.

## Tests

`HexRealTactic/Tests.lean` (library `HexRealTacticTests`) holds the tests.
The closed-coefficient goals, `Real.sqrt 2` and `π` through a registered
enclosure, are in `conformance/HexRealTactic/Coefficients.lean`, because
they import `HexRealCoefficients`. The tests cover:

- representative goals of each method;
- hypothesis hints;
- one test per `method :=` value whose error is that method's own false
  verdict;
- `methods :=` restrictions;
- shapes and hypotheses: an antecedent inside a block, a false verdict that
  ignored a hypothesis falling through, and the `virtual_subst` rerun
  without hypotheses;
- the all-methods-failed and false-verdict errors;
- purification: division, inverse, square root, absolute value, `max`,
  `min`, literal real exponents, opaque terms and casts, nested terms,
  the leading block, hints, and a true goal whose purified form is false;
- closed goals under a dummy quantifier and rational separation, in the
  conformance file;
- linear substitution (`HexRealTactic/GaussTests.lean`): hypothesis and
  block equations, conjunctive hypotheses, sibling goals, the names of
  surviving binders in a counterexample, and split disjunctions with the
  report of a failing branch;
- the method tactics on their own;
- the axioms of proved theorems.

`HexRealTactic/RationalTests.lean` tests goals over `ℚ`: the `zulip-exists`
rows of the usefulness corpus, quantifier alternation, rational constants
and division by `0`, rational variables of the local context with linear and
nonlinear hypotheses, a pinned method, the declines, and the axioms.
