# hex-virtual-subst

Virtual substitution for real polynomial formulas, eliminating one variable
at a time: of degree at most two in every atom, or of any degree when an
equation is linear in it with an integer coefficient (a Gauss pivot). The output is a formula in
the remaining variables with no radicals, reciprocals, infinitesimals, or
infinities. The shared language is the separate
[hex-real-formula](../../HexRealFormula/SPEC/hex-real-formula.md) library. This document also specifies
`hex-virtual-subst-theory` and its `virtual_subst` tactic.
Its main correspondence and correctness theorems are listed in
[hex-virtual-subst-theory](../../HexVirtualSubstTheory/SPEC/hex-virtual-subst-theory.md).

## Scope, dependencies, and proof order

`HexVirtualSubst`, namespace `Hex.VirtualSubst`, is Mathlib-free and depends
on `HexRealFormula` and `HexMvPoly`. It owns coefficient extraction, guarded
test points, substitution tables, elimination, and certificate checking.
`HexVirtualSubstTheory` depends on that core, `HexRealFormulaTheory`,
`HexMvPolyTheory`, `HexRCF`, and Mathlib. It proves the elimination-set and
local sign theorems over `ℝ`, connects executable formulas to `toProp`, owns
the reverse translation of a residual into RCF's sentence language
(`HexVirtualSubstTheory.Residue`, which
`HexRealCoefficients.RealFormula` imports), and implements the tactic.
The theorems are stated over `ℝ`.

`HexVirtualSubst` sets `precompileModules`: the tactic runs the eliminator and
both producers during elaboration, where interpreted execution is far slower
than native code: 16 to 26 times on the bench inputs of `qeChain` and `roots`
([performance report](../../reports/hex-virtual-subst-performance.md), "Interpreted and
native execution"). The tactic-level timings in the
[precompile note](../../reports/20261211-virtual-subst-precompile.md) are a single
observation, not a retained benchmark.

The library has two routes: **exact reflection**, a total, budgeted eliminator
over the kernel form, with equivalence on success; and a compiled certificate
producer and checker, reusing those same substitution lemmas. No algebraic-number,
root-isolation, CAD, or cubic implementation is needed for the quadratic
core. RCF is a companion fast path, not a core dependency. The new formula
frontend and its beyond-H0 reifier are prerequisites. The library is
implemented in parallel with [hex-coverings](../../HexCoverings/SPEC/hex-coverings.md).

## Elimination sets

The reference kernel eliminates the last coordinate and splits exponent lists
there directly, so within one elimination the coordinate map is the identity.
Choosing another binder of a block of like quantifiers is a separate exchange
of coordinates first (see the composition section).
After normalization every atom is
`p(x) = a*x² + b*x + c`, where `a,b,c : Poly n`. The eligibility check bounds
**each atom's degree in x**, not total degree or the degree of a product of
atoms. Symbolic leading coefficients must be split by their value at the
remaining valuation; syntactic nonzeroness is not a nonvanishing proof.

For each atom polynomial, include the following guarded formal roots. Here
`D = b² - 4*a*c`; root labels do not assert their numerical ordering.

| Case | Guard | Formal roots |
| --- | --- | --- |
| Quadratic | `a ≠ 0 ∧ D ≥ 0` | `(-b - √D)/(2*a)`, `(-b + √D)/(2*a)` |
| Linear degeneration | `a = 0 ∧ b ≠ 0` | `-c/b` |
| Constant degeneration | `a = 0 ∧ b = 0` | None; retain the comparison on `c` |

For every listed root include both `r` and `r + ε`, with the same guard.
Also include `−∞`, guarded by `True`, once. Zero polynomials contribute no
actual boundary. When `D=0` the repeated roots may remain duplicated;
deduplication is optional and must preserve coverage. `a<0` is allowed:
never infer that the minus-labelled root is the smaller one. The reference
generator emits the single root `-b/(2*a)` when `D` is the zero polynomial,
drops a point whose guard folds to `false`, and records the vanishing leading
coefficient of a linear root's guard so that substitution drops that
coefficient from the same atom polynomial (a guard-local exact reduction).

The reference generator emits at most `6*m+1` syntactic test points for `m`
distinct atom polynomials, counting both quadratic and linear guarded
alternatives. At a fixed valuation at most `4*m+1` are active before
deduplication. Thus the often-quoted factor `2*m+1` is not a bound for this
unpruned symbolic list. Replacing this generator requires a coverage theorem
for the replacement.

A formula is read over a list of reals, `holds ρ φ`, with the eliminated
coordinate last. `Bounded n φ` says that every atom polynomial of `φ` has
degree at most two in coordinate `n`. `eliminateAt n pts φ` is the disjunction,
over the test points `pts`, of each point's guard and the Boolean extension of
the atom rules below. `eliminate n φ` uses the complete list above
(`testPoints n φ`). When no Gauss pivot applies and the degree bound holds,
the eliminator runs `Kernel.elimSet n φ`: the restricted set of the first
qualifying top-level equation
(see [Equational constraints](#equational-constraints)), otherwise
`testPoints n φ`. The central companion theorems are
(`HexVirtualSubstTheory/Correct.lean`, `HexVirtualSubstTheory/Restricted.lean`):

```lean
theorem eliminate_correct (ρ : List ℝ) (φ : Formula) (hφ : Bounded ρ.length φ) :
    (∃ x, holds (ρ ++ [x]) φ) ↔ holds ρ (eliminate ρ.length φ)

theorem elimSet_correct (ρ : List ℝ) (φ : Formula) (hφ : Bounded ρ.length φ) :
    (∃ x, holds (ρ ++ [x]) φ) ↔
      holds ρ (eliminateAt ρ.length (Kernel.elimSet ρ.length φ) φ)
```

`elimSet_correct` is the step that `elimCore_sound` composes into
`elim_sound` (`HexVirtualSubstTheory/Soundness.lean`).

Both implications are required. Finite roots are evaluated literally.
`r+ε` means truth on some interval `(r,r+η)` with `η>0`; `−∞` means truth
below some finite bound. These are eventual truth predicates, not elements
of `ℝ`. Each atom has an eventually constant sign on these intervals, and
finitely many atoms have a common interval. This proves Boolean substitution
including negation, not just conjunction. Conversely, a satisfying point
is a root, lies before all roots, or lies in an interval immediately right
of some root. All atom signs are constant in each such interval. This
finite sign decomposition proves completeness without computing or sorting
any roots in the executable algorithm.

The formal precedent is Scharager–Cordwell–Mitsch–Platzer, FM 2021
([AFP entry](https://isa-afp.org/entries/Virtual_Substitution.html)). The
paper credits Katherine Cordwell; the current AFP entry uses her name
[Katherine Kosaian](https://sites.google.com/view/katherinekosaian/).
The Cordwell–Tan–Platzer paper is the separate BKR work. AFP's
[GeneralVSProofs](https://isa-afp.org/browser_info/current/AFP/Virtual_Substitution/GeneralVSProofs.html)
`gen_qe_eval'` assumes `all_degree_2 var L` and a valuation-prefix length
condition, proves the existential equivalence for a conjunction of atoms,
and establishes independence from the eliminated coordinate. Here fixed arity
and `QF n` encode that independence; the deliberately redundant list extends
the same boundary argument directly to Boolean formulas, avoiding mandatory
DNF. This is a different executable enumeration, not a claim that AFP's
optimized generator is identical. Its
[ExportProofs](https://isa-afp.org/browser_info/current/AFP/Virtual_Substitution/ExportProofs.html)
`VSGeneral` preserves semantics; that alone does not assert that every
arbitrary-degree input is reduced to a quantifier-free formula.

### Gauss pivots

Before the degree check, the eliminator looks for a **Gauss pivot**: a
top-level equational conjunct `b*x + c = 0` of the existential matrix with `b`
a nonzero integer. Top-level is polarity-aware, so it reaches an equation
through negation, a conjunction, or a negated disjunction (`¬ (p ≠ 0 ∨ ψ)`).
Then `∃ x, φ ↔ φ[x := -c/b]` with no test points, and the substitution is
exact at every degree. Each atom `p ⋈ 0` becomes `b^e * p(-c/b) ⋈ 0`, where `e`
is the degree of `p` in `x` rounded up to even. That makes the result an
integer polynomial with the sign of `p(-c/b)`. The pivot therefore lifts the
quadratic bound for every atom of the step; without a pivot, `x³ = y` is
still refused. The rule is proved separately from `eliminate_correct`
(`Gauss.exists_iff`): any witness satisfies the equation, so it is the root.

An atom free of `x` has `e = 0`, so its substitution only drops the last
exponent of each term; that case is done directly, without the products.
The power `(-c)^k` is formed by repeated squaring, and each atom's rows are
merged in balanced rounds. A power `b^j` of a unit `b = ±1` is formed without
`Nat.pow`, which the kernel declines at a large exponent. A pivot is tried only when a capped estimate of its
expansion work fits what remains of `maxTerms`. For a term of degree `k` in
`x`, the estimate charges `tc^k` (where `tc` is the term count of `c`, at least
one), times the `2 * bitLen k + 1` products of the squaring (`bitLen 0 = 0`),
times `1 + g_b * (e - k) + g_c * k` coefficient words: `g_b` for each of the
`e - k` powers of `b` and `g_c` for each of the `k` powers of `c`, where `e` is
the atom's scaling exponent, `g_b` is the number of 64-bit words of `|b|` and
`g_c` that of `tc` times the largest absolute coefficient of `c`, each zero when
that value is at most one. The estimate sums these over every term of every
atom occurrence, and the arithmetic saturates at one more than the cap, so no
large power is formed. The work of every pivot tried is
deducted from one shared allowance, and a pivot whose output fails the node or
term check falls through to the next. For `∀ x`, eliminated as `¬ ∃ x, ¬ φ`,
that check applies after the outer negation. Without a pivot that fits, the quadratic
test points apply. The step counts as one test point against `maxSteps`.

A parametric coefficient `b(ȳ)*x + c` is not a pivot. It needs the case split
`(b ≠ 0 ∧ φ[-c/b]) ∨ (b = 0 ∧ c = 0 ∧ ∃ x, φ)`, whose second disjunct still
needs elimination at its own degree.

### Equational constraints

Without a Gauss pivot, a top-level equational conjunct can still restrict the
elimination set (Weispfenning, AAECC 1997, the equational case of the
quadratic elimination set). Take `p = 0` found as the pivots are, with `p` of
degree at most two in `x` and some coefficient of `p` in `x` a nonzero integer
constant. Then `p` vanishes identically at no value of the parameters, so
every witness of `∃ x, φ` is one of the roots of `p`. The finite root points of
`p` (`Kernel.rootPoints`: its quadratic roots and its linear root, each under
its guard) are therefore an elimination set by themselves. No `−∞` or `+ ε`
point is needed, and no other atom contributes boundaries. `Kernel.elimSet`
takes the first such equation, and the full set `testPoints` when there is
none. The full set is needed only where all coefficients can vanish at once,
since there the equation holds for every `x`. The constant coefficient is a
sufficient syntactic certificate that they cannot; an equation such as
`y*x + (1 - y) = 0`, whose coefficients never vanish together, still takes the
full set.

The proof reuses the completeness argument: a root of a polynomial that does
not vanish identically is the value of one of its guarded root points
(`root_point`), and substitution at a root point is exact
(`substitute_eventually`). Every restricted point is a point of `testPoints`
(`elimSet_sub`), so soundness and arity carry over (`elimSet_correct`). The
other atoms must still be of degree at most two in `x`. The ranking's size
bound counts at most two quadratic roots and one linear root for the
restricted set (`Kernel.pointBound`).

## Substitution tables

All displayed expressions below are abbreviations for integer-polynomial
atoms and Boolean combinations. They specify the complete reference rules;
they are not requests for a radical datatype in the output language.

### Finite roots

Represent a root by `(u + v*√D)/w` under `D≥0 ∧ w≠0`. Quadratic roots use
`(u,v,w)=(-b,±1,2*a)` and linear roots use `(-c,0,b)` with `D=0`. For an atom
polynomial `q(x)=α*x²+β*x+γ`, compute `(U, V)`, which satisfy the identity

```text
U = α*(u² + v²*D) + β*u*w + γ*w²
V = 2*α*u*v + β*v*w
w² * q((u+v*√D)/w) = U + V*√D.
```

`Root.value` computes `(U, V)`, and `Root.value_eq` proves this identity once
over the reals, from `√D² = D` under `D≥0` and `w≠0`; the finite-root identity
is not checked per instance. The denominator `w²` is strictly positive even
if `w<0`. The identity by itself does not prove the order or guard conditions.

For `D≥0`, define `H=U²-V²*D` and the polynomial sign formulas:

```text
Z(U,V,D) := H=0 ∧ U*V≤0
P(U,V,D) := (D=0 ∧ U>0) ∨
  (D>0 ∧ ((V=0 ∧ U>0) ∨
           (V>0 ∧ (U≥0 ∨ H<0)) ∨
           (V<0 ∧ U>0 ∧ H>0)))
N(U,V,D) := P(-U,-V,D)
```

These mean zero, positive, and negative for `U+V*√D`, respectively. The
`D=0` branch and the sign conditions accompanying squaring are essential.
Under the root guard substitute every comparison by this table:

| Atom | Finite-root result |
| --- | --- |
| `q = 0` | `Z` |
| `q ≠ 0` | `P ∨ N` |
| `q < 0` | `N` |
| `q ≤ 0` | `N ∨ Z` |
| `q > 0` | `P` |
| `q ≥ 0` | `P ∨ Z` |

### A root plus ε

Use the finite-root rules to obtain predicates `Zᵢ,Pᵢ,Nᵢ` for the signs of
`q(r)`, `q'(r)`, and `q''(r)`, for `i=0,1,2`. Since `q''(r) = 2*α` is
independent of `r`, `Z₂,P₂,N₂` compare `α` itself. Set

```text
Zε := Z₀ ∧ Z₁ ∧ Z₂
Pε := P₀ ∨ (Z₀ ∧ P₁) ∨ (Z₀ ∧ Z₁ ∧ P₂)
Nε := N₀ ∨ (Z₀ ∧ N₁) ∨ (Z₀ ∧ Z₁ ∧ N₂).
```

The six rows of the finite-root table apply with `Zε,Pε,Nε`. In particular,
equality just to the right of a root requires all derivatives to vanish;
`q(r)=0` alone is insufficient. For the atom polynomial that generated `r`,
whose guard excludes the identically zero case, `Zε` is `False`.
`eps_sameSign` gives the sign of a quadratic in powers of `y - r` from its
first nonzero coefficient, and `Root.epsSign_correct` applies it through the
exact Taylor identity `q(r+h)=q(r)+q'(r)*h+q''(r)*h²/2`; the sign holds
for sufficiently small **positive** `h`, including the all-zero
case, and a common positive bound holds for a finite formula
(`substitute_eventually`). `ε` is not a
user-selectable small rational.

### Negative infinity

For `q(x)=α*x²+β*x+γ`, let

```text
Z∞ := α=0 ∧ β=0 ∧ γ=0
P∞ := α>0 ∨ (α=0 ∧ β<0) ∨ (α=0 ∧ β=0 ∧ γ>0)
N∞ := α<0 ∨ (α=0 ∧ β>0) ∨ (α=0 ∧ β=0 ∧ γ<0).
```

Again all six comparisons use the same table with `Z∞,P∞,N∞`.
`negInf_sameSign` is proved by eventual dominance of the highest nonzero term. The odd
linear term reverses sign at negative infinity. Constants and the zero
polynomial require no limiting argument.

## Reflection and certificates

The public reflection API `elim : QF (n+1) → Budget → ElimResult n` has
constructors `success (ψ : QF n)` and `declined (reason : Reason)`. Reasons
distinguish unsupported input from budget exhaustion; the caller retains
the original input. It substitutes the root of a Gauss pivot when one
applies; otherwise it validates degree, generates the elimination set (the
roots of an equational constraint when one applies, else the entire guarded
set), and substitutes one test point at a time (`Kernel.disjuncts`). It declines once
the terms of the atoms substituted so far and of the guards of the test points
taken so far exceed the term budget, or the nodes of the disjuncts completed so
far exceed the node budget, so a size decline stops near the budget, past it by
at most one atom or one disjunct, rather than building the whole output. The
term count precedes Boolean folding: each substituted atom is charged before
its siblings fold, and each guard is charged even when its disjunct folds to
`false`, so a sibling that folds to `false`, or a later disjunct that folds to
`true`, would have discarded what was counted, and the step declines all the
same. The node count is taken after each disjunct folds. A decline is a budget
decision, not a verdict. It performs only proved exact local reductions.
The completed disjunction is then simplified (`Formula.simplify`): every atom is
made primitive with positive leading coefficient, constant atoms fold,
negations move to the atoms (a biconditional stays one node over its
simplified operands, the negation moved into the right one, and a constant
operand folds it; when both operands are biconditional-free and share an atom
polynomial, the smallest of it and its two expansions is kept, an expansion on
a tie; a chain that had a biconditional child before simplification, has a
simplified biconditional child whose operands are biconditional-free and share
an atom polynomial, and has no simplified child of its own connective likewise
keeps the smallest of itself and its two chains with every such child
expanded), the comparisons of one polynomial within a chain
of conjunctions or disjunctions merge into one sign condition, and repeated
children are removed. Its equivalence is proved (`holds_simplify`), so the
kernel replays it, and the final node and term check applies to the simplified
output. `elim_sound` states

```text
elim φ budget = success ψ →
∀ ρ, ψ.toProp ρ ↔ ∃ x, φ.toProp (append ρ x).
```

This public `QF` API is a wrapper: `toKernel` supplies a well-formed list
input to the private kernel eliminator, and validated decoding reconstructs
its `QF` output. The raw kernel entry point `Kernel.elim n φ` validates the
declared arity `n+1` of every exponent list and rejects malformed input before
elimination. Its equivalence is proved for the raw list semantics, which needs
no canonicality hypothesis: list evaluation is a ring homomorphism on arbitrary
term lists. The wrapper composes that theorem with the encoder and the
arity-checking decoder round trips; a decoder failure would be reported as
`malformed`. Arity preservation (`elim_ne_malformed`) proves that the wrapper
never reports `malformed` on its own well-formed input.
The implementation and degree checks reduce over the list kernel form from
[HexMvPoly.Kernel](../../HexMvPoly/Kernel.lean), using `decide +kernel`, never
`native_decide`. The certificate APIs use the same validated boundary.
The completeness contract for eligible inputs is successful exact elimination
given sufficient budget, without claiming a bound independent of output size.

The compiled certificate route separates two types of claims:

| Checker | Soundness theorem |
| --- | --- |
| `Kernel.checkElim q n φ p` | Acceptance implies `∀ρ, p.output.toProp ρ ↔ ∃x, φ.toProp (append ρ x)` for `q = ∃`, dually for `∀` (`Kernel.checkElim_sound`). |
| `Kernel.checkRefute n φ r` | Acceptance implies `∀ρ, ¬∃x, φ.toProp (append ρ x)` (`Kernel.checkRefute_sound`). |

The checkers' soundness lemmas are proved in `HexVirtualSubstTheory`, whose
headline theorems are listed in its SPEC, §Headline correctness theorems;
this library states no headline theorem of its own.

The prenex eliminator `qeM` and the checkers `decideCertM` and
`refuteSentenceM`, which the tactic runs during elaboration through their
`EIO` wrappers, are generic in a `tick` action, and at `m := Id` they compute
the corresponding pure kernel functions (`qeM_id`, `decideCertM_id` and
`refuteSentenceM_id`, with the step lemmas they rest on), which whole-run
replay evaluates. Soundness does not depend on them; they are
regression guards that the result found during elaboration is the one the
kernel then checks.

The checker, not the producer, supplies everything coverage depends on: it
regenerates the complete set of required test points, binds each branch to the
actual input atom, and applies the tables with their guards. A subset of test
points can demonstrate existence but cannot certify elimination or
refutation. Missing branches, altered comparisons, stale inputs, forged
coefficients, and unproved guards must be rejected. No hash, external CAS,
or compiled Boolean enters a theorem hypothesis as trusted evidence.
A certificate records only what the checker cannot cheaply rederive: the
proposed output nodes and the rewrite or refutation trace with its identity
witnesses.
Replay still enumerates the complete set; it replaces search for
simplifications with identity and rule checking. It makes no
claim to avoid polynomial arithmetic or exhaustive coverage in the kernel.

For `checkElim`, output is the exact disjunction reconstructed by these rules,
after the simplification `Kernel.elim` applies (`Formula.simplify`); traces
rewrite that simplified output.
Its exact rewrite trace permits polynomial normalization, constant folding,
comparison scaling by a checked nonzero rational (reversing order if negative),
and guard-local polynomial rewrites `p-q = Σ hᵢ*gᵢ` under explicit equalities
`gᵢ=0`. The latter are checked polynomial identities, proving equality of
values and hence equivalence of every comparison under the guard. A guard
may never be inferred from a sibling disjunct. Each rewrite is proved once.

After these rewrites, a budgeted kernel truth-table checker may prove
propositional equivalence: assign each distinct normalized polynomial one
of the three signs, interpret all six comparisons by that sign, and check
both formulas agree for every sign assignment. Real trichotomy proves
soundness; dependence between distinct polynomials need not be decided.
This permits absorption and comparison complementation. The test can be
exponential and has its own node/step accounting. A producer may always
emit the unchanged exact output, avoiding this test. These are the permitted
exact rules; there is no generic semantic-equivalence oracle inside
`checkElim`. This route retains exactness through quantifier alternation.

The implemented checker regenerates the exact output itself, so the
producer never supplies point keys, coefficient witnesses, or branches: a
proposal cannot omit a required point. A proposal is an output with a rewrite
trace. `Kernel.checkElim q n φ p budget maxRows` runs the exact elimination
of the last coordinate under `q`, applies the trace's checked steps to it
(`fold`: normalization and constant folding; `scale`: `a*p = b*q` with
`a, b ≠ 0`, reversing the comparison when `a*b < 0`; `guarded`: at a
conjunction `G ∧ B`, `p - q = Σ hᵢ*gᵢ` inside `B` where each `gᵢ = 0` is a
conjunct of `G`; every step's witnesses and every intermediate formula must
fit `maxTerms` and `maxNodes`, and the trace has at most `maxSteps` steps),
checks that the output has arity `n` and is within `maxNodes` and `maxTerms`,
and accepts when the output is the rewritten
formula or both normalized formulas agree on every sign assignment of at most
`maxRows` rows (`Kernel.checkElim_sound`). Steps address one occurrence by a
child-index path, so there is no global replacement and no polarity
condition. `Kernel.checkPrefix` takes one proposal per quantifier in prefix
order and checks innermost first, so each later elimination consumes the
accepted (smaller) proposal; `decideCert_correct` closes sentences, and
`Kernel.failure` diagnoses a rejection as `replayBudget`,
`certificateRejected`, `malformed` or the elimination's own decline at its
coordinate. The reference producer removes
repeated conjuncts and disjuncts and folds constants with an empty trace,
proposing the exact output when the table would exceed the replay budget.

For `checkRefute`, the only semantic simplification extension is a checked
**weakening** `D → W` of each disjunct; a refutation of `W` then refutes `D`.
There is no separate trace operation: a leaf projects premises by naming the
conjuncts it uses, and a constant leaf checks a failing constant comparison.
Normalize inequality premises to `pᵢ≥0` or `pᵢ>0`
by negating polynomials for the opposite orientation. Check the identity
`q = Σ λᵢ*pᵢ + Σ μⱼ*eⱼ`, with `eⱼ=0` the equality premises and every
`λᵢ≥0`. This proves `q≥0`. A strict conclusion additionally requires a
strict premise with a **strictly positive** multiplier. Equality multipliers
`μⱼ` are arbitrary; polynomial inequality multipliers need separately
checked sign evidence under the same branch assumptions. A `≠` premise is
rejected by this rule; a prior checked split into `<` or `>` may expose
usable signed premises. Missing orientation or sign evidence is rejection.

The reference refutation checker first computes verified NNF, with negation
absorbed into comparisons and biconditionals kept, a negation moved into the
left operand. `Formula` is a tree, so a branch-local rewrite rebuilds the path
to the affected occurrence and leaves every other occurrence unchanged. This
also applies to guard-local exact rewrites. A global replacement requires an
unconditional implication valid at every occurrence and, if Boolean negations
are retained, positive polarity along **every** path to the replaced node.
Checking only the currently visited path or its local
assumptions is insufficient. Dropping a disjunct is not weakening.

Core refutation leaves use checked constant contradictions, incompatible
sign comparisons on the same normalized polynomial, or the preceding
linear-combination rule deriving a negative constant as nonnegative (or a
nonpositive constant as strictly positive). Compound branches are checked by
budgeted propositional decomposition; full coverage is required. Additional
existential elimination of remaining parameters recurses through the same
checker, with a decreasing variable count. An unfinished branch rejects the
certificate. A refutation certificate has no RCF leaf. RCF enters only on the
prenex reflection route, for a one-quantifier residual.

The implemented `Kernel.checkRefute n φ r` validates `φ` at arity `n + 1` and
refutes `∃ x, φ` by refuting the NNF conjunct list of `φ`
(`Kernel.checkRefute_sound`). A
refutation node either eliminates the last coordinate exactly and refutes the
NNF of the output (`elim`), exchanges coordinate `j` of the current arity with
the last one in every conjunct, after checking `j` is in range and every conjunct valid at
that arity, and refutes the result (`swap`), splits a disjunctive conjunct, a biconditional
`p ↔ q` as the NNF of `¬p ∧ ¬q` and `q ∧ p`, a `p ≠ 0`
conjunct as `p < 0` and `p > 0`, or a `p ≥ 0` (`p ≤ 0`) conjunct as `p > 0`
(`p < 0`) and `p = 0`, into two refuted cases (`branch`), or closes
with a leaf: a `false` conjunct, a failing
constant comparison, a clash of two
comparisons of one normalized polynomial that no sign satisfies, or the
linear rule above with nonnegative integer multipliers on inequality
premises, polynomial multipliers on equality premises, and added squares
`sₖ²` as the separately checked nonnegative terms. A leaf names only the
conjuncts it uses, which is the projection weakening; replacing a conjunct by
a checked consequence is not implemented. `Kernel.proveForall` refutes the
negated matrix of a universal closure, and `refuteSentence_correct` proves a
universal sentence. Checking costs one pass per certificate node, so the
certificate's size bounds the replay. Compiled checking of refutations above 32 nodes keeps the
conjuncts in `Seq` (`HexVirtualSubst/Seq.lean`), a persistent height-balanced
sequence: a split costs logarithmic time in the number of conjuncts plus the
replaced case (`refuteChain` and `produceChain` in the
[performance report](../../reports/hex-virtual-subst-performance.md)), and pending branches wait on a worklist, not the native stack. The reference producer eliminates every
coordinate and splits the constant branches, charging every node to one work
budget shared by both cases of a split (the tactic's `maxSearch`). At each
elimination it ranks and tries the coordinates as `Kernel.qe` does for one
block of existential quantifiers (`Kernel.candidates`), from the conjunct list of
the negated matrix rather than from the matrix itself, then tries the last
coordinate if the ranking omitted it, and records an exchange, a node of its own,
when the chosen coordinate is not the last. Ties are broken by the innermost
current coordinate: unlike `Kernel.qe`, the producer does not carry source
binders across exchanges. It makes no claim to succeed whenever prenex elimination of the
sentence does: the two rank different formulas. Certificates with squares come
from outside producers. This producer and the Positivstellensatz producer keep a branch's
conjuncts, when there are more than 16, in a `Seq` whose summaries give the index of the first closed
conjunct, of the first disjunction or biconditional whose two cases close at once, of the
first disjunction or biconditional, and of the first `≠` split candidate with
the number of candidates (`Tagged`), so a node finds its next step at the root.
Once the conjuncts are flat, a case that replaces one of `c` conjuncts by `m`
costs `O(m log (c + m))` sequence steps; eliminations and leaf searches still
read the whole list. Pending cases wait on a list of tasks, not the native
stack.

The Positivstellensatz leaf `psatz` extends the linear rule to products: it
accepts `Σ wₜ·Πᵢ fᵢ·Πₖ sₖ² + Σ μⱼ·eⱼ` that normalizes to a contradictory
constant, where each factor `fᵢ` is an inequality conjunct read as `p ≥ 0` or
`p > 0`, or a `p ≠ 0` conjunct read as `p·p > 0`, the weights `wₜ` are natural
numbers, and the `μⱼ` are polynomial multipliers of equality conjuncts. A
product is strict when its weight is positive, every factor is strict, and it
has no squares; the constant must be negative, or zero with a strict product.
The products are summed by balanced merging, so the kernel replays one
polynomial identity (`Leaf.check_sound`). Its replay cost is that of expanding
the products, not the size of the certificate: a product of `k` factors is
multiplied out, and a `≠` factor is squared at each use.

`Psatz.produce` searches for such leaves in compiled code, splitting
disjunctive and biconditional conjuncts into branches, and also the first `p ≠ 0` conjunct with
`p` of degree at least two when there are at most three such conjuncts. For
each branch it solves a linear program over the weights of all products of at
most `k` pool items of total degree at most `D`, the coefficients of the
equality multipliers, and a constant, with the identity as equality rows and
the constant plus the strict weights normalized to one. The `(k, D)` ladder
runs from `(1, 2)` to `(4, 4)`; the pool is the factors alone, then with the
squares `(xᵢ - xⱼ)²` of the variable differences, and for at most four
variables also `(xᵢ + xⱼ - 2xₖ)²`; a family is built when the search reaches
it, and skipped if it alone has more squares than the column cap. A
floating-point phase-one simplex (Dantzig's rule, Bland's rule after a run of
degenerate pivots, right-hand sides perturbed to break the degeneracy of the
zero rows) finds a basis; the basis columns are solved exactly over `ℚ` and
scaled to integers, and when that fails a small program is solved again by the
exact simplex. The leaf is accepted only if `Leaf.check` accepts it, so
rounding can make the producer decline but not produce a wrong leaf. One work
budget bounds the whole search: each tableau entry allocated or updated by a
pivot costs one unit (32 in the exact simplex and in exact reconstruction,
which counts only the rows it updates), and each refutation node one; building
a linear program's columns and rows and checking a reconstructed leaf are not
charged, and are bounded by the column cap. A rung whose equality multiples,
counted without enumerating them, or whose products exceed the column cap is
skipped as soon as they do. A program the floating-point simplex finds
infeasible is not solved again exactly: the low rungs are mostly infeasible,
and exact solves of them spend the work that the rung with the certificate
needs. A tableau is charged before it is allocated, in one step that no
heartbeat check interrupts, so a search whose work cannot pay for it ends
before allocating it.

When that search fails and some conjunct has a non-strict linear atom (also
under a disjunction), or a linear atom of either kind under a biconditional,
whose case `¬p ∧ ¬q` makes a strict atom non-strict, a second search, with its
own work budget and at most eight splits, makes degeneracy case splits. A certificate may need a
non-strict factor to be strict, as the bilinear interpolation
`(b-a)(d-c)(x-uv) + …` bounding `uv` on a box needs `a < b` and `c < d`. In
this search, every non-strict linear factor counts as strict in the
normalization row. A certificate that needs such an assumption, and that no
ordinary program up to the same rung replaces, splits the first assumed
conjunct `p ≥ 0` into `p > 0` and `p = 0`, and each case is searched afresh:
in `p > 0` the certificate needs one assumption fewer (it may still need the
others, which are split in turn), and in `p = 0` the factor becomes an
equality multiplier. Each split removes a non-strict conjunct, so every path
ends. Restricting the assumptions to linear factors matters: assuming every
non-strict factor strict proposes splits of product hypotheses such as `bc - x
≥ 0`, and on the box goal grows the tree from four leaves to about eighty.

The search is `Psatz.produceM`, generic in a `tick` action that runs at every
refutation node, before every linear program and at every simplex and
elimination pivot; `Psatz.produce` is it with no action. Every such check goes
through `Psatz.charge`, with the step's work units, the one place where a
weight for the size of a step (for instance its big-integer entries) would be
added; today each check is a plain tick. The tactic calls the
`EIO` entry point `Psatz.produceEIO` with `Core.checkSystem`, so
`maxHeartbeats` and cancellation stop the search, and the work budgets bound
it when the heartbeat limit is lifted (see `SPEC/benchmarking.md`, "Compiled
solvers called from tactics").

When the search finds no certificate, `produceM` returns the structural guard
at which it stopped, with the guard's value (`Psatz.Decline`), and the error of
`rcf (method := .psatz)` states both, for example `psatz: ladder exhausted at
(k, D) = (4, 4); no Positivstellensatz certificate`, and a second line says
that other methods may still apply; the report of `rcf` drops that line. The
guards are the fields
of `Psatz.Options`, with these defaults:

- `ladder`, top `(4, 4)`: every rung was tried.
- `maxColumns = 3000`: the last rung has more columns, or a square family
  alone has more squares.
- `centered = 4`: the conjuncts have more variables, so the centered squares
  are left out.
- `exactSize = 60000`: the last rung's floating-point simplex was unsure or
  its vertex did not reconstruct, and its tableau has more entries, so it is not
  solved again exactly.
- `splits = 8`: a branch with a non-strict linear conjunct ran its whole ladder
  when the degeneracy splits had run out.
- `work = 40,000,000`, and `splitWork = 40,000,000` for the search with
  degeneracy splits: the last search spent its work units, or could not pay
  for a step it needed. These are strategy bounds: without them a failing
  search that does not exhaust its ladder runs until a heartbeat limit, if
  there is one, stops it; on the
  eight slowest goals of the usefulness corpus for `psatz`, paired runs put a
  failure at 1.2 to 14 s without them and 0.15 to 0.9 s with them under
  `maxHeartbeats 0`, and at 1.2 to 3.8 s without them and 0.17 to 0.9 s with
  them under dispatch's allowance, and they lost no proof (single observation,
  #11917, not a retained benchmark).
- `coefficientBits = 2^18`: a coefficient of the conjuncts has more bits, so
  no search runs. `work` charges an exact tableau entry whatever its size, and
  big-integer arithmetic allocates few of the small objects that heartbeats
  count, so on such a coefficient the exact simplex is bounded by neither:
  the conjunct `x + 2^262144 < 0` kept the search running for about 500 s
  under the default `maxHeartbeats` (single observation, #12242, not a retained
  benchmark). The guard bounds the conjuncts'
  coefficients only: a product column of rung `(k, D)` has coefficients of
  up to about `2k` times as many bits, and exact pivoting grows them
  further. Charging an exact entry by its size is tracked in
  [#12230](https://github.com/kim-em/hex-dev/issues/12230).

The guard reported is the coefficient bound if no search ran, else the work
bound if the last search run spent all its units, and otherwise that of the first branch without a certificate in it: the
guard that cut its last rung or square family short;
else the split count, if it had run out on a non-strict linear conjunct; else
the ladder, by its last rung (`ladder = []` for an empty one). A family that does not apply (fewer than two or three
variables) is not a guard. The `≠` split rule (at most three such conjuncts)
is not a guard either: an unsplit `p ≠ 0` stays in the pool as the factor
`p·p > 0`. In dispatch a psatz decline moves on to the next method, as any
failed method does. The list of guards is tracked in
[#11905](https://github.com/kim-em/hex-dev/issues/11905).

Dolzmann–Sturm equivalence-based simplification guides the **untrusted
search only**. There is no trusted call to that simplifier. Even a
mathematically valid simplification needs a supported proof trace to affect
the checked result. A weakening certificate cannot be reused as a QE
equivalence, passed through negative polarity, or used to prove an
existential by proving its weaker output. For a universal goal the tactic
may instead refute its existential negation, checking every disjunct.
If a weakened refutation does not finish, retry the exact route within the
remaining budget or decline; it is not a `false` verdict.

## Composition and tactic surface

`qe : Prenex n → Budget → QeOutcome n` has constructors
`success (ψ : QF n)` and `residual (p : Prenex n) (reason : Reason)`.
It recursively eliminates the innermost quantifier. Existentials use `elim`;
universals use `¬ elim (¬φ)`, since substitution handles negation nodes.
Each step is an equivalence for **all** remaining parameter valuations.
Recompute degrees after every step. Equal adjacent quantifiers may be
permuted with a proof and explicit coordinate maps; never commute an
existential across a universal.

The list-form `Kernel.qe` does permute them. It splits the prefix into
maximal blocks of like quantifiers and eliminates the innermost block first.
At each step of a block it ranks the block's coordinates and tries them in
rank order, moving the candidate to the innermost coordinate by an exchange
(`Formula.swapTo`). The first elimination that succeeds is taken.

- **Rank** (`Order.orderBy`, on the normalized matrix):
  1. a coordinate with a Gauss pivot;
  2. then the least degree;
  3. then the innermost source binder.

  The block tracks the source binder of each coordinate. An exchange moves the
  innermost binder into the eliminated one's slot.
- **Refusal.** When every candidate declines, the residual keeps the whole
  remaining block over the unpermuted matrix. The reason is that of the first
  candidate, naming its source binder.
- **Feasibility** (`Kernel.feasible`). A size decline still builds output up
  to the budget, so a candidate is attempted only if:
  - it has a pivot, whose work Gauss caps; or
  - its degree exceeds two, a cheap decline; or
  - `Kernel.pointBound` times the matrix's node and term counts fits the
    budgets. It bounds the size of the elimination set without computing the
    discriminants of atoms with nonconstant coefficients, which cost as much as
    the test points themselves. Such an atom counts four quadratic points and
    two linear ones, the latter only when its quadratic coefficient is not a
    nonzero constant. An atom with constant coefficients counts its own points.
    The compiled code collects the matrix's distinct atom polynomials once
    per step, through a balanced search tree ordered by `ListPoly.cmp`
    (`ListPoly.distinct`, compiled as `distinctImpl`; lists of at most 48
    entries keep the unbalanced tree). The rank (`Order.orderBy`) and the degree cutoff read
    the degree of every coordinate from one pass over them (`Kernel.degrees`,
    equal entrywise to `Kernel.degreeAt`), and each candidate's point bound
    (`Kernel.pointBoundOf`) reads their images and those of the ordered
    restricting equations under its exchange; on a valid
    matrix the exchange is injective, so the decision is that of the exchanged
    matrix.

  The prediction is a heuristic. Constant folding can shrink an output below
  it, so a skipped candidate might have fit; the reified-order retry still
  attempts the innermost coordinate. A step with no feasible candidate
  declines with `sizeEstimate` before any attempt, and its message names
  both budgets.
- **Cost.** Each attempted candidate gets the full step budget.
- **Proof.** Exchanging two coordinates of a block is an equivalence
  (`prenexToProp_swap`): it is evaluation at the point with those entries
  exchanged, a bijection of the block's values.
- **Reified order.** `Budget.reorder := false` eliminates innermost first.
  The ranked order is greedy, and its first step can leave a residual that the
  reified order would not, such as `∃ x y z, x = yz ∧ x³ = 1`: pivoting on `x`
  leaves `(yz)³ = 1` in two binders. So when the ranked order does not finish,
  the tactic retries the prenex route in the reified order before declining,
  and reports the ranked order's decline, followed by the reified order's when
  it differs.
- **Kernel check.** The kernel does not repeat the search for successful
  steps. The compiled
  eliminator (`qeM`) reports each step's coordinate and output, and
  the proof checks the run step by step: for each step, one closed `rfl`
  lemma for the exchange (`Formula.swapTo j m φₖ = σₖ`) and one for the
  elimination (`Kernel.elimQuant q m σₖ B = .success φₖ₊₁`), composed by
  `Kernel.traceStep` and closed by `traceDecide` (or `traceLit_correct` for
  `eliminate`). When the run succeeds, a prefix of a block's steps may be
  checked as one batch of at least two Gauss steps instead (`Meta.traceItems`),
  falling back to the steps one by one: the exchanges moving the coordinates
  those steps eliminate to the last positions, one lemma each
  (`Kernel.traceSwap`, from one validity check of the input), and one lemma
  `Kernel.elimBatch q m sel σ = some φ'` (`Kernel.traceBatch`), which
  normalizes once, substitutes each pivot's root in turn without simplifying
  in between (`Gauss.batch`, an equation index per coordinate into the current
  formula's equations, searched afresh by the meta code), and simplifies
  once. Inside the batch an atom free of the coordinate being eliminated keeps
  its exponent vectors (`Gauss.substKeep`); the exponent entries such atoms
  retain are dropped once, before simplifying (`Gauss.truncate`), which
  evaluation permits because it stops at the last coordinate. Pivots may mention coordinates
  substituted later (`Gauss.batch_correct` needs no independence). The meta
  code takes the batch only when each pivot passes the work estimate, every
  intermediate formula and the output fit the node and term budgets, and
  rerunning the compiled eliminator from the output still succeeds. The prenex split of the reified formula (`kernelParts`) is
  its own lemma. Each lemma's inputs are literals; a single term would make
  the kernel, which unfolds by name, rebuild earlier steps' outputs inside
  later ones. With `set_option virtual_subst.trace false` (for the tactic) or
  `trace := false` (for `Meta.eliminate`) the kernel instead reduces
  `Kernel.decide?` (`Kernel.qe`) once, given the recorded order as a plan
  (`plan : List (List Nat)`, per maximal block, outermost first), which
  replaces each step's ranked candidates by the coordinate taken; a step with
  no entry, or one outside the block, ranks as usual. `decideLit_correct` and
  `qeLit_correct` transport it. The `rcf` residual route checks with a plan
  the same way, so the kernel still ranks and attempts the candidates of the
  step that left the residual.

The dependent `qe` on `Prenex` keeps the reified order. Compositional rewriting of an innermost
quantified frontend subformula uses the same exact theorem before global
prenex conversion, particularly for biconditionals: `Kernel.nested` eliminates
each side of a `↔` node once and combines the quantifier-free results.

A stalled computation returns `residual p reason`; if no progress was made,
`p` is the original input. Both constructors are computational data. The
companion proves `qe_correct` for success and `qe_residual` for residuals:
`qe input budget = residual p reason → ∀ρ, p.toProp ρ ↔ input.toProp ρ`.
The tactic reconstructs this equivalence (from reflection or accepted step
certificates), retaining the parameter map; it does not label a residual a
quantifier-free answer. Degree above two after substitution is expected.
Hand a single remaining quantified coordinate with no symbolic parameters to
RCF, even above degree two; the translation and sentence-equivalence obligations
are specified in [hex-real-formula](../../HexRealFormula/SPEC/hex-real-formula.md#relation-to-hex-rcf).
The implemented hand-off is one Boolean computation, `RCF.check qs φ budget
cert`: it runs the prenex eliminator on a sentence, requires a residual with
exactly one quantifier (so no symbolic parameter remains; the tactic closes
parameters universally) and a decodable matrix, and checks the `rcf`
certificate `cert` for the resulting sentence (`RCF.sentence`). The tactic
builds the certificate through `Hex.RCF.build?EIO`, which stops at
`maxHeartbeats` and on cancellation. Before translating, it keeps one
uninterruptible-evaluation guard: the translation allocates one dense
coefficient per power of every term in a single step, which no heartbeat check
interrupts, so a residual needing more dense coefficients than the heartbeat
limit in Core's units, `maxHeartbeats * 1000`, is declined by name
(`dense residual coefficients (uninterruptible-evaluation guard)`,
`denseGuard`). An unlimited `maxHeartbeats` of `0` counts as the default
limit (`Hex.Reflect.effectiveMaxHeartbeats`), so the cutoff is then 200000000.
The decline fails `virtual_subst`, and the `rcf` front end goes on to its next
method. `RCF.check_sound`
composes `qeParts_residual`, `sentence_correct` and `Hex.RCF.check_sound`, so the
kernel checks the elimination and the certificate in one auxiliary lemma. The
tactic takes this route when the prenex eliminator leaves such a residual,
reporting the route `reflect (prenex) + rcf`; any other residual is reported
with the reason the hand-off declined. Composing proofs this way does not depend
on `rcf` accepting the unfolded syntax. Paired fresh-module runs reported in
[#11105](https://github.com/kim-em/hex-dev/pull/11105#issuecomment-7645214721),
four samples on each of five goals and not a retained benchmark, compared it with
leaving the residual as a goal, unfolding it with `simp only` and `norm_num` and
running `rcf`. Kernel times were comparable, and the reported per-goal module-time
savings of composition ranged from 0.26 to 1.38 s over the five goals,
attributed to avoiding that unfolding.
Evaluate `QF 0` by exact rational arithmetic in the kernel. A parameterized
`QF n` is an exact QE output, not a closed decision.

Full CAD may consume any residual with the same equivalence contract.
Coverings may consume an existential refutation problem in their supported
fragment; they cannot replace arbitrary quantifier alternation. A
`virtual_subst` decline fails the tactic with its reason. In the `rcf` front
end, the failed attempt restores the original goal and the next enabled method
runs on it; a residual is not handed on
([hex-real-tactic](../../HexRealTactic/SPEC/hex-real-tactic.md)).
No runtime dependency on Redlog or Isabelle is introduced.

The companion exposes:

- `virtual_subst`: prove a supported real-arithmetic goal, optionally using
  explicitly selected hypotheses, by exact reflection initially and by
  certificate replay when available. Free real locals remain parameters
  in equivalence theorems; a proof tactic may explicitly universally close
  them, preserving dependencies and the selected assumptions as antecedents.
- `virtual_subst?`: the same checked proof attempt with a suggested invocation
  and a route/size report; it is not a counterexample prover.
- `virtual_subst (mode := reflect)` and `(mode := certificate)`: explicit
  proof routes; `maxSteps`, `maxNodes`, `maxTerms`, and `maxReplay` budgets
  are separate from Lean's heartbeats. Each applies to one elimination step:
  `maxSteps` bounds its test points before substitution, and `maxNodes` and
  `maxTerms` bound the formula it produces. Default mode is reflection;
  `(mode := certificate)` replays the truth-table checker above on the prenex
  form, with `maxReplay` bounding its rows per quantifier (default `243`, the
  largest tested power of three that kept kernel replay under a quarter of a
  second on all six certificate goals profiled in the
  [precompile report](../../reports/20261211-virtual-subst-precompile.md), a
  single observation, not a retained benchmark), and `(mode := refute)` proves a
  universal sentence by a produced refutation of its negated matrix, with
  `maxSearch` bounding the producer's nodes. An over-budget certificate
  diagnostic suggests the reflection route.
- A meta-level QE API returning the output and source equivalence, for
  downstream tactics that need formulas rather than goal closure.

Diagnostics name the stage and reason-specific details (for
`degreeExceeded`, the variable, or on the nested route the binder depth, with
its degree and the bound; for `stepBudget`,
the configured `maxSteps`), and the prenex diagnostic the remaining prefix. Stable reasons include `degreeExceeded`,
`pivotBudget` (Gauss elimination was tried, the coordinate has at least one
linear pivot, every pivot's estimated work exceeded what remained of
`maxTerms` (an attempt that runs and whose result does not fit spends its
estimate; one whose estimate exceeds the remainder spends nothing) or its result exceeded
`maxNodes` or `maxTerms`, and the coordinate has degree above two),
`stepBudget`, `nodeBudget`, `termBudget`, `sizeEstimate`, `replayBudget`, and
`certificateRejected`. As a **tactic surface
policy**, a closed computation of `false` is diagnostic only, following
[hex-rcf](../../HexRCF/SPEC/hex-rcf.md): neither tactic closes the goal or emits
an automatic proof of its negation. Unlike RCF's one-sided decision contract,
the exact QE and reification equivalences here do mathematically support
transporting a verified false result to a negation proof. That fact is
available through the equivalence API; it does not change the tactic policy.
Failure to refute a weakening is unknown, not false. Likewise a closed
computation of `false` from the selected hypotheses, when the local context has
others, reports the goal undecided and names the unselected hypotheses (the
`rcf` front-end names the ones that do not reify, with the reifier's reason).
Tactic failure leaves
the original goal intact.

## Design sanity checks

These are implementation acceptance examples and mathematical checks of the
rules, not claims of tactic support already present.

1. `∀ x y : ℝ, x²+y² ≥ 2*x*y`. Commute the universal binders to eliminate
   `x` first, or eliminate `y` symmetrically. Refute `(x-y)²<0`. The
   discriminant is zero; at the repeated root `x=y`, `q=0`; immediately to
   its right `q'=0` and `q''=2>0`; at `−∞` the leading coefficient is
   positive. Every counterexample branch is false, for every `y`.
2. `∀ a b c : ℝ, (∃ x, a*x²+b*x+c=0) ↔
   (a=0 ∧ (b≠0 ∨ c=0)) ∨ (a≠0 ∧ b²-4*a*c≥0)`.
   Eliminate the displayed existential as a subformula, keeping `a,b,c`
   free. The quadratic guard supplies exactly the discriminant condition;
   the linear guard supplies a root regardless of `c`; when `a=b=0`,
   the infinity branch reduces to `c=0`. Root-plus-ε equality contributes
   no extra nonconstant roots. Guard-local identities simplify the linear
   root value `a*c²` using `a=0`. The exact output is
   `(a≠0 ∧ D≥0) ∨ (a=0 ∧ b≠0) ∨ (a=0 ∧ b=0 ∧ c=0)`.
   After rewriting the existential by its equivalence, close the remaining
   equivalence to the stated right-hand side with the sign truth-table
   checker (Boolean absorption), then universally close parameters.
   Test both signs of `a`, all three signs of the discriminant, and
   `a=b=c=0` separately.
   The prenex form, which `(mode := certificate)` replays, copies the
   existential into both polarities of the `↔`; after `x` is eliminated, the
   output has degree five in `a`, so that route declines with
   `degreeExceeded` under the degree-two bound.
3. `∀ ε : ℝ, ε>0 → ∃ δ : ℝ, δ>0 ∧ 2*δ<ε`. In `δ`, boundaries are `0`
   and `ε/2`; at `0+ε'` the derivative signs give `δ>0` and `2*δ-ε<0`
   exactly when `ε>0`. Use the quantified-subformula route: the existential
   alone eliminates to `ε>0`, and the implication is a tautology. A fixture
   using the global prenex route instead retains the `ε≤0` alternative and
   eliminates the guarded matrix to `True`. The formal `ε'` is distinct
   from the real bound variable `ε`; no fixed rational choice for it is sound.
4. `∀ y : ℝ, ∃ x : ℝ, x³=y`. The innermost atom has degree three in `x`
   with a remaining symbolic parameter `y`. Return `degreeExceeded`
   (`variable=x`, `degree=3`, `bound=2`); the RCF hand-off is ineligible.
   Contrast `∃ x : ℝ, x³=2`, which takes the univariate RCF path.

## Complexity and Phase 4

Let `L` be the matrix's expanded Boolean tree size and `m≤L` its number of
distinct normalized atom polynomials. Each table replaces an atom by at most
a fixed constant number `C` of atoms. Without DNF or heuristic simplification,
one elimination has structural bound
`L' ≤ C*(6*m+1)*(L+1)`, with guards included by enlarging `C`.
Therefore `L'=O(L²)` and repeated successful eliminations satisfy
`L_k ≤ (C'*(L_0+1))^(2^k)` for a fixed constant `C'`. This is a conservative
upper bound, not a prediction for every family. Quantifier count alone is
not a useful runtime bound. DAG sharing may help execution but does not
justify reporting a smaller expanded formula bound.

The polynomial work is additional. If every input coefficient `a,b,c` has
degree at most `d` in a remaining coordinate, the displayed finite-root
rules have `deg D≤2d`, `deg U≤3d`, `deg V≤2d`, and
`deg(U²-V²D)≤6d`; derivative and infinity rules obey the same conservative
`6d` bound. Thus even a biquadratic input can produce atoms beyond quadratic
in the next coordinate. Term counts and coefficient bit lengths can grow
through sparse products and squaring; express cost using measured operand
sizes and the underlying polynomial arithmetic, never unit-cost integers.
A certificate can save search in the kernel but does not promise small
replay or eliminate the coverage obligation.

The Phase-4 compiled track benchmarks coefficient extraction, test-point
generation, atom substitution, `elim`, `qe`, both certificate checkers and
the producer. Use independent one-parameter ladders:

| Axis | Input family and observation |
| --- | --- |
| Atoms | Increasing distinct affine/quadratic boundaries in one eliminated variable; include symbolic leading coefficients and repeated roots. Record generated versus active points and output nodes. |
| Variables | Chains of linear inequalities with increasing prefix length, then independent quadratic blocks; fixed small atom count per block. Record each elimination's input/output size. |
| Degree growth | `x²+y²=0 ∧ x+y²=0` produces the condition `y⁴+y²=0`; vary parameter exponents/monomial support, and measure the later degree refusal separately from successful runs. |
| Arithmetic | Fix syntax and vary coefficient bit length, arity, and sparse coefficient support independently. Report normalization and polynomial-replay costs. |
| Boolean structure | Conjunctions, disjunctions, and alternating Boolean nesting; compare tree versus DAG counts and exact versus weakened-refutation traces. |

Give each compiled operation an independently derived family complexity
claim under [benchmarking](../../SPEC/benchmarking.md); use a one-sided bound where
output growth prevents a sharp model. Compare reflection's compiled core
and certificate production/checking on identical exact-output cases;
refutation timings are a separate group. Redlog and exported Isabelle are
external comparators on their common supported inputs, with pinned settings,
outputs, and unsupported outcomes retained. CI builds representative
`virtual_subst` examples under the
[proof-probe rules](../../SPEC/benchmarking.md#proof-probe-example-files);
`scripts/bench/fresh_module_sweep.py` remains available for diagnosing proof
build costs. Keep Mathlib out of compiled bench imports. Record shared-host activity,
automatically selected CPU affinity, all completed samples, and the policy's
trial-major schedule; no quiet-host filtering or retry-until-clean runs.

## Conformance and oracle protocol

Use versioned JSONL fixtures with the formula schema from hex-real-formula,
elimination coordinate, requested route, budgets, expected result kind,
exact output formula for QE or a refutation trace for refutation, and
certificate data when applicable. Store integers exactly and
include seed and tool versions. `core` covers every comparison at all three
point kinds, linear/constant degenerations, both signs of denominators,
`D<0`, `D=0`, `D>0`, coincident roots, identically zero polynomials, vacuous
binders, alternation, and the four acceptance examples. Include negative
certificates: omitted linear branch, missing guard, forged scaling or guard
identity in a rewrite trace, reversed inequality, strengthened disjunct, and
a stale input: a proposal checked against a changed input formula. A
proposal carries only an output and a trace, so it has no input digest or
radical identity to forge: the checker regenerates roots and radical values
from the input it is given by running the elimination.

The independent oracles are Redlog in open-source REDUCE and AFP's exported
SML code. Use `load_package redlog; rlset ofsf;` followed by `rlqe` on closed
fixtures, and on the universal closure of `input ↔ output` for **exact**
parameterized QE fixtures. A parameterized refutation fixture instead checks
`∀ params, ¬∃x φ`; for a weakening step check `∀ params, D → W` and the
claimed refutation of `W`. Never demand `D ↔ W`. Replay-budget refusals
and unsupported inputs are separate outcomes, not oracle truth values.
Pin REDUCE revision and all switches; reject a still-quantified or timed-out
answer as unsupported/exhausted, never as false. See the
[rlqe contract](https://www.redlog.eu/documentation/service.php?key=rlqe).

Build the SML export from a pinned Isabelle/AFP release using
[Exports](https://isa-afp.org/browser_info/current/AFP/Virtual_Substitution/Exports.html)
(`VSGeneral`, `is_quantifier_free`, and exact rational constructors), recording
the SML compiler and driver revision. Check variable order, comparisons, and
rational encodings with hand-computed fixtures before cross-checking. Compare
closed decisions only when the export fully solves the input; for open exact
outputs, compare rational specializations and ask Redlog to decide the
universally closed equivalence. Different formula text is not a mismatch,
and finite sampling is not an equivalence proof. The Isabelle export is an
independent conformance oracle, not a Lean trust dependency.

Neither REDUCE nor the Isabelle export is available as a pinned apt or pip
package for the CI image. Pinned Z3 (`scripts/oracle/virtual_subst_z3.py`) and
Redlog (`scripts/oracle/virtual_subst_redlog.py`) run in CI. Redlog
and the Isabelle export (`scripts/oracle/virtual_subst_isabelle.py`) are built
from pinned sources by `scripts/oracle/setup_virtual_subst_redlog.sh` and
`scripts/oracle/setup_virtual_subst_isabelle.sh`. All three are entries of the same
oracle tail; the Isabelle export is `if_available`, so a missing install is a
skip. For an exact `∃` fixture Z3 checks
`φ ∧ ¬ψ` unsatisfiable (quantifier-free) and `ψ ∧ ∀x ¬φ` unsatisfiable
(quantified), dually for `∀`, and it decides closed sentences or their
negations. Each query runs under a deterministic resource limit, and a Z3
`unknown` fails the run. The seeded eliminations Z3 does not decide within that
limit but Redlog does are emitted to a separate `local` fixture
(`conformance-fixtures/HexVirtualSubst/local.jsonl`, `hexvirtualsubst_emit_fixtures
local`), whose every record Redlog must decide; seeds no pinned oracle decides are
emitted in no fixture (#12201).

Under [testing](../../SPEC/testing.md), Redlog is `required` in `ci` and for
the pinned `local` acceptance campaign (`--profile local`). CI builds it once with
the setup script, from the REDUCE snapshot and the GNU autotools releases it pins
by SHA-256. CI caches the install of about 90 MB under the script's hash, which
covers every pin. A cold build takes about seven minutes on four cores; a cached
run reuses the install and does not rebuild it. Redlog checks the `ci` fixture and the `local`
fixture in about a minute. The Isabelle export stays `if_available` in `ci`, so
it skips there even under `HEX_REQUIRE_ORACLES=1`, and is `required` under
`--profile local`. Its release ships no generated code, and extracting it needs
the Isabelle session build. Its evidence is the recorded campaign in
[reports/hex-virtual-subst-oracles.md](../../reports/hex-virtual-subst-oracles.md).
Pinned Z3 stays `if_available` and is installed in the CI image, so it runs
there. `core` uses committed expected outcomes and kernel proofs. Skips are
recorded in the job summary.
These oracles are entries of the existing oracle runner in the single CI job,
following [CI](../../SPEC/CI.md); there is no job or matrix per oracle.
Bound CI fixtures; retain larger growth cases for local runs. Every mismatch
must retain full input, output, certificate, and settings for replay.

## Manual and extensions

The manual presents the squared-difference proof, the parameterized quadratic
root criterion, and the positive-δ example, explaining guards and the
right-hand interval meaning of ε. Show a degree refusal and its residual
formula, an RCF fast path, and a deliberately rejected certificate. Separate
an exact QE result from a refutation-only weakening.

Cubic substitution (Weispfenning, ISSAC 1994; Košta 2016) is outside this
library. The elimination set covers a coordinate of degree at most two. A
coordinate of higher degree that no Gauss pivot removes is declined with
`degreeExceeded`, or with `pivotBudget` when Gauss elimination was tried
(`maxSteps > 0`) and the budgets refused every pivot, although the tactic may still close such a goal through its
`rcf` fallback. Adding cubic substitution requires root descriptions or Thom
encodings, degeneration and clustering, its own completeness theorem and rule
tables, revised degree and complexity contracts, and independent fixtures; it
must not be enabled by raising the quadratic degree bound. Relation-sensitive
test points beyond the equation restriction of `elimSet`, guard pruning beyond the implemented rules (dropping a point
whose guard folds to `false`, and `Root.reduce` dropping a known-zero leading
coefficient), and fields other than `ℝ` are likewise
outside the proved scope.

## References

- Loos–Weispfenning, [Applying Linear Quantifier Elimination](https://doi.org/10.1093/comjnl/36.5.450), 1993.
- Weispfenning, [Quantifier elimination for real algebra—the quadratic case and beyond](https://doi.org/10.1007/s002000050055), AAECC 1997.
- Weispfenning, [Quantifier elimination for real algebra—the cubic case](https://doi.org/10.1145/190347.190425), ISSAC 1994.
- Košta, [New Concepts for Real Quantifier Elimination by Virtual Substitution](https://publikationen.sulb.uni-saarland.de/bitstream/20.500.11880/26735/1/mkosta_dissertation.pdf), Saarland thesis, 2016.
- Dolzmann–Sturm, [Simplification of Quantifier-Free Formulae over Ordered Fields](https://doi.org/10.1006/jsco.1997.0123), JSC 1997.
- Scharager–Cordwell–Mitsch–Platzer, [Verified Quadratic Virtual Substitution for Real Arithmetic](https://doi.org/10.1007/978-3-030-90870-6_11), FM 2021, and the AFP theories linked above.
- Nipkow, [Linear Quantifier Elimination](https://www21.in.tum.de/~nipkow/pubs/jar10.html), JAR 2010.
- [Decision-procedure alignment analysis](../../reports/decision-procedures-alignment.md#weispfenning-virtual-substitution).
