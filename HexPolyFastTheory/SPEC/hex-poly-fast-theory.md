# hex-poly-fast-theory (operation counts, depends on hex-poly-fast, Mathlib and cslib)

This planned library is hex-poly-fast's theory companion. It proves
coefficient-operation bounds for the
operation-parametric multiplication workers specified by
[hex-poly-fast](../../HexPolyFast/SPEC/hex-poly-fast.md). It uses the query
complexity definitions from
[cslib](https://github.com/leanprover/cslib). It is the only theory companion
that imports cslib as well as Mathlib. `HexPolyFast` remains free of Mathlib
and cslib.

## No executable surface

The library's API is definitions and theorems about operations owned by
`HexPolyFast`. It therefore has no executable runtime contract, no
conformance module, no external oracle, no bench targets, and no headline
performance report, per
[PLAN/Phase3.md §Mathlib libraries](../../PLAN/Phase3.md#mathlib-libraries)
and [testing](../../SPEC/testing.md#banned-anti-patterns). The operations it
analyses are benchmarked and conformance-tested by their Mathlib-free owner,
`HexPolyFast`.

The specified results concern base-ring additions, subtractions, and
multiplications issued by the proof-facing workers. They do not estimate
elapsed time, allocation, machine instructions, or packed-word operations.

## Motivation

The complexity table in `HexPolyFast` constrains implementation structure and
benchmark behaviour. It does not itself prove an operation count. A proof is
useful for the Schönhage recursion because the bound depends on parameter
selection at every recursive level, including the amount of padding and the
balance between the transform length and the inner modulus length.

Output equality alone cannot support such a result. Every lawful `MulPlan`
returns schoolbook multiplication, regardless of its implementation. The
counted definitions must therefore expose the operations performed by the
specific worker being analysed. `HexPolyFast` supplies one worker body
parametric in its coefficient operations. The identity interpretation gives
the proof-facing definition. The free interpretation gives the program whose
queries this library counts.

A raw array definition selected by `@[csimp]` is covered only when it is
defined as `Id.run` of the counted worker at `idOps`, as
[hex-poly-fast §Operation-parametric workers](../../HexPolyFast/SPEC/hex-poly-fast.md)
allows when a benchmark shows no regression. A raw body that stays separate
has an output-equality theorem only, and no bound in this SPEC applies to
it.

## Dependency and pin policy

cslib depends on Mathlib, so this library will follow the build restrictions
for proof-only libraries that import Mathlib. It will have no
`precompileModules` setting and no benchmark or conformance target.
Computational libraries may not import it.

The query-complexity framework landed in cslib as PR
[#401](https://github.com/leanprover/cslib/pull/401), merge commit
`1ade21e1bd8d03a4ca9f6f632a15c032926054f7`. The dependency is pinned to the
cslib tag `v4.37.0`, commit `563b555c8d96cd552e9943adf7bf560801c12603`. That
tag builds with `leanprover/lean4:v4.37.0`, and its `lake-manifest.json` locks
Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` together with the same
batteries, aesop, Qq, plausible, ProofWidgets, importGraph, LeanSearchClient,
and Cli revisions as this monorepo. Adding it therefore moves no existing
lock. Each later toolchain bump moves cslib to its matching tag in the same
commit that moves Mathlib. If no matching tag exists, the bump either waits
or pins a cslib `main` commit whose manifest uses the new Mathlib revision.
Commits from unmerged pull-request branches are not used.

The library imports only the query modules it uses:
`Cslib.Algorithms.Lean.Query.FreeM`, `Cslib.Algorithms.Lean.Query.Bounds`,
and `Cslib.Algorithms.Lean.Query.Arith.Defs`. It never imports the `Cslib`
umbrella module, so the rest of cslib does not enter its build closure.

## Query model

The counted program type is `Cslib.FreeM (Cslib.Query.ArithQuery R) α`. The
query type in `Cslib.Algorithms.Lean.Query.Arith.Defs` is:

```lean
inductive ArithQuery (R : Type) : Type → Type where
  | add (a b : R) : ArithQuery R R
  | sub (a b : R) : ArithQuery R R
  | mul (a b : R) : ArithQuery R R
```

`ArithQuery.honest` returns the corresponding operation from the `Add`, `Sub`,
and `Mul` instances. `ArithQuery` takes `R : Type`, so the counted theorems are
stated for coefficient rings in `Type`, while the workers in hex-poly-fast stay
universe-polymorphic. The cost
function `ArithQuery.weight c_add c_mul` assigns `c_add` to addition and
subtraction and assigns `c_mul` to multiplication. This is the only weight
family used by the obliviousness and upper-bound theorems.

The free interpretation of `CoeffOps` is:

```lean
def freeOps : CoeffOps (FreeM (ArithQuery R)) R where
  add := ArithQuery.doAdd
  sub := ArithQuery.doSub
  mul := ArithQuery.doMul
```

`ArithQuery.doAdd`, `doSub`, and `doMul` are cslib's `FreeM.lift` wrappers
for the three constructors.
The fixed-length triadic operations expand into queries over `R`. Carrier
addition and subtraction issue one query for each affected coefficient.
Multiplication by a power of `y` issues additions or subtractions according
to the triadic fold. A pointwise carrier product calls the same recursive
worker. Quotient-ring operations are not counted as primitive queries.

If the upstream arithmetic example changes before the dependency is updated,
this library may define an equivalent local query type. The public cost
statements retain separate addition and multiplication weights.

## Specialization

Each worker will have an interpretation theorem. The Karatsuba theorem has
the following required form, with the actual worker arguments retained in the
implemented statement:

```lean
theorem karatsubaWorker_eval (cutoff fuel : Nat) (a b : Array R) :
    (karatsubaWorker freeOps cutoff fuel a b).eval ArithQuery.honest =
      Id.run (karatsubaWorker idOps cutoff fuel a b)
```

There is an analogous theorem for `schoenhageWorker` with the counted
Karatsuba base. The proof interprets each `FreeM.lift` by the corresponding
identity operation and follows the worker recursion. These theorems identify
the result of the free program under the honest oracle with the proof-facing
worker. They make no statement about a raw `@[csimp]` replacement.

## Cost obliviousness

Queries contain their operands. An arbitrary oracle can change an operand
used by a later query, so query values and complete query traces need not be
oracle-independent. The required property concerns only the
constructor-determined weight:

```lean
def CostOblivious (p : FreeM (ArithQuery R) α)
    (c_add c_mul : Nat) : Prop :=
  ∀ o₁ o₂,
    p.cost o₁ (ArithQuery.weight c_add c_mul) =
      p.cost o₂ (ArithQuery.weight c_add c_mul)
```

The Karatsuba program and the Schönhage program with that counted Karatsuba
base must satisfy `CostOblivious` for every pair of natural weights. Their
branches may depend on array lengths, cutoffs, and schedule data. They must not
depend on coefficient values or oracle answers. Fixed-length triadic values
are necessary for this statement because trimming an intermediate value would
introduce coefficient-dependent branches.

No theorem claims obliviousness for an arbitrary function on `ArithQuery`.
Such a function could inspect the operands stored in a query.

## Bounds

cslib's `UpperBound` counts queries with unit weight. This library also needs
a weighted form:

```lean
def WeightedBound {T : Type} [AddMonoid T] [LE T]
    (prog : α → FreeM Q β) (size : α → Nat)
    (weight : {ι : Type} → Q ι → T) (bound : Nat → T) : Prop :=
  ∀ (oracle : {ι : Type} → Q ι → ι) (n : Nat) (x : α),
    size x ≤ n → (prog x).cost oracle weight ≤ bound n
```

The implemented statements may use a pair of natural numbers to record
addition and multiplication counts before applying
`ArithQuery.weight c_add c_mul`. Either formulation must imply the weighted
inequalities below for all natural `c_add` and `c_mul`.

### Karatsuba

The first result covers the proof-facing dispatcher, including its balanced,
blocked, and unbalanced paths. If `m ≥ n > 0` and the cutoff is `c`, its cost
is bounded by

```text
ceil(m / n) * (A(c) * 3 ^ Nat.clog 2 n + B(c) * n)
```

after multiplication and addition weights are incorporated into the explicit
functions `A` and `B`. The proof states their definitions. A theorem for only
the balanced textbook recurrence does not satisfy this contract.

### Schönhage

Write `K = 3^k`. For any valid `SchoenhageSchedule N`, the triadic worker
satisfies a recurrence of the form

```text
T(N) ≤ 2 * K * T(L) + A * K * L * k + B * K * L + D * N
```

where `A`, `B`, and `D` are explicit functions of `c_add` and `c_mul`. The
term `K * L * k` counts the coefficient operations in the two radix-3
transforms and their inverse transforms. This term cannot be replaced by
`N * k` for an arbitrary value of `SchoenhageSchedule N`.

The chooser supplies the facts needed to solve the recurrence. There are
positive constants `C0`, `cK0`, `cK1`, `cL0`, and `cL1`, and a threshold
`s0`, such that every requested product length `s ≥ s0` has a padded
half-length `N` and schedule `σ` satisfying:

```text
s ≤ 2 * N ≤ C0 * s
schedule? N = some σ
N ≤ cK0 * σ.K * σ.K
σ.K * σ.K ≤ cK1 * N
N ≤ cL0 * σ.L * σ.L
σ.L * σ.L ≤ cL1 * N
```

Thus `K` and `L` are within constant factors of `sqrt N`, and the transform
term is bounded by a constant multiple of `N * k`. The chooser also proves
recursive completeness: whenever a generated `L` remains above the
Karatsuba cutoff, `schedule? L` returns a schedule satisfying the same
balance inequalities. These facts bound the number of schedule steps by an
explicit constant multiple of
`Nat.clog 3 (Nat.clog 3 N + 1) + 1`.

The global theorem will fix the base case to the counted Karatsuba worker with
cutoff `c`. For inputs whose two lengths are at most `n`, it supplies an
explicit constant `C` depending on `c`, `c_add`, `c_mul`, and the chooser
constants such that the cost is at most

```text
C * n * (Nat.clog 3 n + 1) *
  (Nat.clog 3 (Nat.clog 3 n + 1) + 1)
```

for every `n`. The added ones cover zero, constant, and other small inputs.
The public `schoenhagePlan` may accept any lawful base plan, and its
correctness theorem applies to that general form. No operation bound follows
for a caller-supplied base plan unless it has its own parametric worker,
specialization theorem, obliviousness theorem, and weighted bound.

## Non-claims

- The theorems do not bound a raw array definition selected by `@[csimp]`
  unless it is `Id.run` of the counted worker.
- The theorems do not bound `GF2Poly` word operations. One word XOR represents
  64 coefficient additions, and the packed base cases use carry-less
  multiplication.
- The theorems do not bound time or memory.
- No lower bound is claimed. cslib's general lower-bound lemma requires finite
  query response types, which excludes `ArithQuery R` for an arbitrary
  infinite ring.

## Infrastructure

Implementation of this planned library requires the following changes:

- `lakefile.lean` requires cslib at the selected revision.
- `libraries.yml` records `mathlib: true` and `cslib: true`. The schema
  parser and validators must accept the `cslib` field.
- `scripts/libgraph.py` recognizes `Cslib` as an external import root.
  `scripts/check_dag.py` permits `Cslib.*` imports only in libraries marked
  `cslib: true` and applies the Mathlib-importing build restrictions to them.
- The library builds in the existing CI job. No workflow or additional job is
  added.

The release code already obtains external revisions from
`lake-manifest.json`. Publishing the library as `leanprover/hex-poly-fast-theory`
also needs the generated mirror Lake file to require cslib, the first external
requirement other than Mathlib and TauCeti. Until that is supported, the
library is not listed in `scripts/release/released.yml` and stays in this
monorepo only.

## Milestones

1. **Query definitions and Karatsuba.** Add the cslib dependency and the
   `libraries.yml` entry. Define `freeOps`, `CostOblivious`, and
   `WeightedBound`. Refactor the proof-facing Karatsuba definition through
   `karatsubaWorker`, then prove specialization, obliviousness, and the
   dispatcher bound.
2. **Schönhage.** Prove specialization and obliviousness for
   `schoenhageWorker`. Prove the per-schedule recurrence, bounded padding,
   chooser balance, recursive completeness, and the global bound with the
   counted Karatsuba base.
3. **cslib update.** Propose `CostOblivious` and `WeightedBound` upstream if
   they are useful outside Hex. Replace local definitions with accepted cslib
   definitions when their statements agree, at the next cslib release tag
   that matches this monorepo's toolchain.

The obliviousness and chooser theorems are part of the corresponding bound
milestone. An honest-oracle-only inequality does not complete either
milestone.

## File organisation

```text
HexPolyFastTheory/
  Query.lean        -- freeOps, CostOblivious, WeightedBound
  Karatsuba.lean    -- specialization, obliviousness, dispatcher bound
  Schoenhage.lean   -- specialization, recurrence, chooser facts, global bound
HexPolyFastTheory.lean
```

The eventual library entry has this shape:

```yaml
  HexPolyFastTheory:
    deps: [HexPolyFast]
    mathlib: true
    cslib: true
    done_through: 0
    status: planned
```

## References

- cslib PR [#401, query complexity framework](https://github.com/leanprover/cslib/pull/401):
  `FreeM`, `eval`, `cost`, `countQueries`, `UpperBound`, and `ArithQuery`.
- Arnold Schönhage, *Schnelle Multiplikation von Polynomen über Körpern
  der Charakteristik 2*, Acta Informatica 7 (1977), 395-398.
- Richard P. Brent, Pierrick Gaudry, Emmanuel Thomé, and Paul Zimmermann,
  [*Faster Multiplication in GF(2)[x]*](https://doi.org/10.1007/978-3-540-79456-1_10),
  ANTS-VIII (2008), LNCS 5011, 153-166.
