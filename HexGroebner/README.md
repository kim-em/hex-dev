# HexGroebner

Mathlib-free finite-field F4 under [the governing contract](../SPEC/Libraries/hex-groebner.md).

![HexGroebner F4 cactus history](../reports/bench-results/hexgroebner-cactus-history.svg)

Inputs solved against per-input time on the fixed 90-system corpus, one thread.
Hex's curve steps through `main`'s performance merges; default msolve is the
target. The [per-family ratio table](../reports/bench-results/hexgroebner-cactus.md)
shows which families still lose. `scripts/bench/groebner_cactus.py` regenerates
the figures and adds a frame.

`Hex.Groebner.computeWith` performs deterministic prime-field F4 candidate
production. Its explicit context fixes the prime field, variable count and
lawful lex, grlex, grevlex or block (elimination) order. Raw terms are validated, repeated monomials
combined, zero coefficients removed and supports sorted. Critical pairs use
explicit total-degree or sugar-degree batching and are held in a persistent leftist heap; product and resolved-dependency chain criteria
discard unneeded pairs. Symbolic preprocessing closes a selected batch under a
basis-specific divisibility trie and constructs one joint Macaulay matrix.
Under `grlex` and `grevlex` a round's trie holds only the basis elements that
are still eligible for new pairs (`PairQueue.restrict`): the leading monomial
of an element Gebauer–Möller installation retired is a multiple of an eligible
element's, so the trie of the eligible elements finds a reducer for the same
monomials as the trie of the whole basis. On triangular inputs, whose bases
retire most elements, rebuilding the whole-basis trie every round took about
half of the run time. Under `lex` and block orders the trie keeps the whole
basis: a retired element's pairs with the elements that retired it are often
still queued there, and reducing by the retired element performs those
reductions early (on the conformance fixtures, dropping retired reducers under
these orders costs 20% more rounds).
Deterministic rounds back-substitute the new monic pivots among themselves in a
second elimination call, unless one is the unit; sampled rounds do not.
The chain test visits indexed LCM divisors; final tail reductions share one
immutable reducer index.
Symbolic support membership uses a bitmap of stable arena identifiers. It grows
as reducer products are interned and preserves first-occurrence queue order.
The workspace retains the bitmap across preparations and checkpoints. Growth
counts against the parent work and packed-byte limits once; the next preparation
clears only the previously visited identifiers and charges that clearing work.
Cache hits and separate-tail normal forms reuse the paid-for bitmap payload.
Deterministic, sampled and certificate-producing loops move the workspace out
of the old round state before running the next computation. Column sorting
consumes the visited queue; the sorted columns also identify bits to clear.
Externally retained checkpoints and shared raw buffers preserve their snapshots
through ordinary copy-on-write.
With `nativeMonomials := true`, a bounded operation validates and queues slices
of at most 4096 packed identifiers. Shared and borrowed buffers retain their
contents; disabling native monomial operations selects the portable definition.
Under a graded order the closure loop itself (`SymbolicMatrix.close`) runs
natively (`ffi/close_attempt.c`, linked by `HexGroebnerCloseNative`): each
iteration of `SymbolicMatrix.step` that `SymbolicMatrix.admits` accepts, before
it changes any state, is performed in C, and every other iteration runs the
Lean step, so the result is that of `close` (`close_eq_closeFast`).
`conformance/HexGroebner/CloseConformance.lean` compares the native attempt
with `SymbolicMatrix.attemptPortable`; the selftest `ffi/close_attempt_selftest.c`
(run by `check_groebner_rows.sh`) compares it with an independent C model of
`step` on reducer choices, with the exported Lean definitions stubbed, and the
mutants of `scripts/bench/groebner_close_mutants.py` must each fail it.
Signature symbolic preprocessing's reducer loop (`Signature.addReducers`) runs
natively in the same way (`ffi/reducer_rows.c`, carried by
`HexGroebnerCloseNative`): each iteration of `Signature.reducerStep` that
`Signature.admits` accepts is performed in C, and every other one runs in Lean
(`addReducers_eq_addReducersFast`). `conformance/HexGroebner/ReducerRowsConformance.lean`
compares the native attempt with `Signature.attemptPortable` on labelled states of
the F4 fixtures, and `ffi/reducer_rows_selftest.c` with an independent C model;
its mutants are recorded in the same script.
The [support-queue measurements](../reports/bench-results/hexgroebner-support.md)
separate primitive timings, complete F4 candidate timings and independent checks.
The [known-pivot projection measurements](../reports/bench-results/hexgroebner-tables.md)
include exact four-row XOR tables, complete matrix comparisons and matched F4 controls.
Joint matrix elimination stably orders targets by decreasing leading-column
index, then increasing support size, retaining input order for equal keys.
This starts with smaller leading monomials in the decreasing monomial column
map. Sorting work is
charged before the sort. Independent normal forms retain their input order;
traced production moves each target's derivation root with its polynomial.
Known reducer pivots retain their contracts with either scheduling strategy.
`Limits.threads` (default 1) parallelizes untraced delayed prime-field and
sparse F2 matrix frames: helper threads reduce targets by the known
reducers alone (prime fields in the sixteen-target jobs described below),
and the calling thread finishes the targets in input order
against earlier target pivots. Since a row reduced to zero at every pivot
column is unique, rows, decline decisions and every counter are identical for
every thread count; a parallel failure restarts that target sequentially. The
[thread-scaling measurements](../reports/bench-results/hexgroebner-threads.md)
retain samples at 1–16 threads and matched msolve `-t N` runs.
F4 checkpoints retain a `ReducerCache` of multiplied reducers from the same
append-only monomial arena. A batch whose pair priority still has queued pairs
also records the reducer chosen for each column monomial. Later batches of that
priority keep an earlier choice while that basis element still divides the
monomial, so they rebuild the same reducer rows and hit the cache instead of
switching to a reducer the index now prefers. A priority that fits in one batch
records nothing. Stable IDs survive exponent-width changes.
Minimal-basis selection keeps the first representative of each minimal leading
monomial. Its read-only scan accumulates work locally and commits the exact
successful or exhausted prefix once. Traced and untraced drivers share this
selection without changing carried derivations or monomial/scratch payloads.
The monomial hash index is an open-addressed array of eight-byte slots with
linear probing, grown before it is more than an eighth full, so most
monomials sit in their home slot: each slot holds an identifier plus one
and the upper half of its mixed hash as a tag. Tags and hashes only filter
candidates; exact exponent comparison decides equality. Index
growth, rebuilding work and peak packed payload are charged before allocation.
A bounded owned native operation can complete lookup or insertion within the
current width and index capacity, for up to 2047 variables and 4096 additional
work units. Unsupported shapes, widening, index growth and tight allowances
return the unchanged table; portable continuation starts after the native frame
returns. Multiplied polynomial supports use slices of at most
`productTerms` = 65536 identifiers, reduced to
`max(1, floor(productQuantum/(3*arity+4)))` as arity grows, leaving room
for extra occupied probed slots, so a support is normally one slice. A
one-term slice would retain the scalar loop to reuse its workspace.
A native batch can complete product lookups and same-width, same-capacity
insertions within `productQuantum` = 4194304 total charged work units, using one
scratch allocation sized by the slice and returning stable identifiers
and the complete final workspace and table work. Errors, widening, index growth
and unsupported geometry defer the unchanged table to scalar operations.
Every slice uses the remaining parent allowances. Conformance compares the
complete slice loop with the original scalar failure prefixes.
For u8 and u16 arenas with full 64-bit hashes, the provider forms each
product row in the arena's own width and compares packed rows directly. Rows
are added and compared one 64-bit word at a time, ending with a word that may
overlap the previous one; on x86 with AVX-512BW/VL, u8 rows of at most 16
coordinates use one masked 16-byte add or comparison that touches exactly the
row's bytes. A coordinate beyond the width defers the whole batch, as the coordinate-array
route does when it reaches that insertion. A probe reads one slot per step and
an exponent row only on a tag match. Results, tables, workspaces and work counters are
unchanged; the [row-formation measurements](../reports/bench-results/hexgroebner-row-formation.md)
also retain a rejected per-round release of the monomial arena.
`productsWith_spec` proves the pure wrapper equal to its scalar model;
conformance checks the C provider's result and exact admission decisions.
Explicit borrowed-support aliases use controlled copies that preserve the linear
mark, including when the table is shared. Other arena sharing retains Lean's
nonlinearity diagnostics. The private exponent plan uses the conservative
4096-coordinate scratch bound; successful insertion bytes are at most 5460,
since `terms*(3*arity+1) ≤ 4096` and each coordinate uses at most four bytes.
The complete private plan remains below 32 KiB. Independent product rows are
prepared together, accumulating exact coordinate-weighted hashes. The planner
reserves all coordinate work before traversal and retains each prepared row in
private scratch until collision lookup and insertion planning finish. Source row
pointers are computed once after identifier validation; the coordinate loop
then reuses them without repeating row-index multiplications. A failed
reservation or preparation leaves the table unchanged for scalar continuation.
Successful batches retain the scalar model's complete final workspace and work.
Shared and aliased buffers retain their original contents. Field/order metadata is checked before
reuse, and the complete base payload identifies the basis polynomial. A cache
hit checks the complete base polynomial, comparing at most 4096 bytes per native
call; basis changes cannot silently reuse a different row. Sugar and certificate
derivations are rebuilt from the current basis. F4 keeps one private cache for
the whole pair phase and its final interreduction, so products formed in one
round are found again in later ones. The cache has two generations bounded by
product payload: new products enter the young generation, which becomes the old
generation once it would pass 512 MiB, dropping the previous old one; a hit in
the old generation moves the entry back to the young one. Each generation holds
at most 512 MiB of product payload or a single larger product. When the hits
served while the young generation filled returned less than a sixteenth of its
product payload, aging instead drops both generations and halves a budget
above 32 MiB, never below it, so a cache that is rarely reused stops holding memory. The cache
charges eight logical key bytes per insertion
and all comparison work to the parent allowance, and shares already charged
polynomial buffers.
When key storage would not fit, multiplication continues without caching that
product. A hit compares the complete base polynomial and returns the stored
product without re-reading its exponents. A nonempty cache is therefore a trusted
precondition of the raw calls that accept one (`SymbolicMatrix.prepareWith`,
`PairRows.prepare`, `Signature.Symbolic.prepare`): it must come from the same
workspace, like the polynomials and initial reducers passed with it. The F4
drivers meet this by construction.
The [cache measurements](../reports/bench-results/hexgroebner-arena-cache.md)
retain full-system results, small-case regressions and fixed-benchmark variability.
Final minimal-leading-monomial selection and tail reduction produce canonical
monic, sorted, reduced output. Empty/all-zero input produces an empty basis;
the unit ideal produces `[1]`, including zero-variable inputs. Ordinary
characteristic-two polynomials receive no implicit field equations.

`computeWith` success is an **unchecked candidate**, carrying the field/order
identity, canonical interchange polynomials and explicit random state.
Deterministic execution consumes no random samples. `basisWith` computes and
independently certifies a basis; `certifyWith` constructs and checks a certificate
for explicit candidate data. Their canonical natural-residue inputs are
distinct from `computeWith` raw interchange arrays. `checkBasis` independently
replays a complete certificate. `Certificate.BasisVerification.verifyWith`
checks a supplied witness under cumulative replay limits and returns a sealed
`CheckedBasis` on acceptance.

`PrimeField.ofZMod64` reuses actual primality and bounds evidence. Every prime
`2 ≤ p < 2^31` is supported on this route; larger primes use the generic
adapter `Adapter.primeOf` (below). A context can also carry a proof from
`Hex.Nat.isPrimeTrial_isPrime`; no unchecked primality flag is accepted.
`Polynomial.toMvPoly` and `ofMvPoly` preserve the fixed-arity interchange terms.

```lean
def field : Hex.Groebner.PrimeField :=
  ⟨7, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩

def candidate : Hex.Groebner.ComputeResult :=
  Hex.Groebner.computeWith ⟨field, 2, .grevlex⟩ {} #[
    #[⟨#[2, 0], 1⟩, ⟨#[0, 1], 6⟩],
    #[⟨#[1, 1], 1⟩, ⟨#[0, 0], 6⟩]]
```

The same system can be computed with complete independent certification:

```lean
def checked : Hex.Groebner.BasisResult ⟨field, 2, .grevlex⟩
    #[[([2, 0], 1), ([0, 1], 6)], [([1, 1], 1), ([0, 0], 6)]] none :=
  Hex.Groebner.basisWith ⟨field, 2, .grevlex⟩ {}
    #[[([2, 0], 1), ([0, 1], 6)], [([1, 1], 1), ([0, 0], 6)]]
```

A successful receipt's `value` supplies the checked basis for `normalFormWith`
and `memberWith`. `HexGroebnerTheory.basisWith_sound` proves that its polynomials
are the reduced Gröbner basis of these exact generators. The downstream
[`PolynomialExample`](../HexGroebnerTheory/PolynomialExample.lean) states
`x ∉ (x² − y, xy − 1)` directly with Mathlib polynomials over `ZMod 7` and proves
it by ordinary kernel replay of a generated certificate.

This example needs the additional basis polynomial `y² - x`; checking only
ideal-membership identities for the two original generators would miss that
S-pair obligation. Candidate production alone supplies no Lean ideal theorem.

### Extension-field adapters

An `Adapter` fixes an exact field presentation: characteristic, degree,
defining polynomial, arithmetic and the natural code of every element. Certificates
store codes, and every checker (`Setting.checkBasis`, `checkDivision`,
`Setting.checkMember`, `Setting.checkNonmember`) is the prime-field checker
run over the adapter's code arithmetic; prime contexts are the special case
`Coefficients.prime p`. `Adapter.gfq` presents a `HexGFqField` quotient field
`F_p[a]/(f)` by the base-`p` digits of reduced representatives, retaining the
`hf` positive-degree and irreducibility evidence. `Adapter.gf2n` presents the
packed single-word field `HexGF2.GF2n` by its bit pattern, with carry-less
multiplication; `Adapter.binary?` admits raw words only for `0 < n < 64`, a
word `irr < 2^n` holding the coefficients below `x^n`, and a modulus
`x^n + irr` passing the checked Rabin test, rejecting constant, oversized and
reducible moduli. `Adapter.gf2nPoly` presents the arbitrary-degree packed
field `HexGF2.GF2nPoly f` by the bit pattern of its reduced representative,
installing `GF2nPoly.fieldOfDegreePos` from the positive-degree proof;
`Adapter.gf2nPoly?` admits a raw `GF2Poly` modulus only with positive degree
and a passing Rabin test, rejecting `0`, `1` and reducible moduli. Its
arithmetic is reported as `.polynomial`: the code operations are `GF2nPoly`'s
own, with no native fast range. Its native elimination is the table kernel of
fields of at most `Coefficients.Table.binaryLimit` elements and, up to degree
63, the carry-less kernel of `Adapter.gf2n` for the same modulus, whose codes
are the same bit patterns; larger fields (`GF(2^64)`, the `GF(2^128)` of
GHASH) run the portable elimination of the generic route. Equal cardinalities
do not make presentations interchangeable: the defining polynomial is part of the adapter identity, and
so is the arithmetic, so `gf2nPoly` and `gf2n` of the same modulus are
different adapters although their codes coincide.

These fields use the generic route (`Arithmetic.extension` or `Arithmetic.binary`)
over packed monomials, one natural number per term. Its producer is F4
(`HexGroebner.ExtensionF4`): the generators are echelonized as one matrix,
then each round takes all pairs of least LCM degree, forms both monomial
multiples of every pair and completes the matrix by symbolic preprocessing;
new pivots join the basis through the Gebauer–Möller pair update, and the
result is interreduced. `HexGroebner.ExtensionMatrix` eliminates each matrix
with a dense accumulator, natively when the adapter supplies a kernel
(`Adapter.kernel`, `ffi/extension_eliminate.c`, carrier
`HexGroebnerExtensionNative`): logarithm tables for quotient fields of at most
`Coefficients.Table.limit` (`2^16`) elements and for the packed fields of
`Adapter.gf2n` and `Adapter.gf2nPoly` of at most
`Coefficients.Table.binaryLimit` (`2^12`), with exclusive-or sums for the
latter, and carry-less products with one delayed reduction per column for
`GF(2^n)`, `n ≤ 63`, above that size (128-bit sums above `n = 32`). Its Lean
body is the portable elimination on the admitted range; other fields run that
elimination in the adapter's arithmetic. The elimination interface mirrors the prime-field
`eliminateWith` (`Echelon`, `Pivot`, `RowOp`, a work allowance and an
optional trace), so that a shared elimination over a field interface can
later absorb both. Inputs with at most four variables and fewer than 40
generator terms over a table field take the merge-based Buchberger producer
instead, which is faster there; `Extension.route` makes the choice,
`Limits.route` fixes it, and `Adapter.Basis.route` reports it. The unchecked
F4 candidate of `Adapter.computeWith` over a packed `GF(2^n)` of `Adapter.gf2n`
or `Adapter.gf2nPoly` with a native kernel and `n ≤ 32`, or over a tabulated
quotient field `GF(p^k)` (`CodeF4.admits`), runs instead on the prime route's symbolic machinery
(`HexGroebner.CodeF4`): the shared `MonomialTable`, `PairQueue`, `PairRows`,
`SymbolicMatrix.prepareWith` with its divisibility trie and reducer choices,
and the `ReducerCache`, in the context of the prime subfield `GF(p)`, since
none of them reads a coefficient. Packed rows carry the
field codes at the width of the field size and go to the same kernel through
`Elimination.attemptPacked`; an independent-reduction mode of that kernel
reduces the final tails. An exponent beyond 32 bits falls back to the packed
layouts. Checked results keep the generic producer. Elimination
traces become the same shared derivation nodes as merge steps, and the
cofactors and S-pair quotient rows of the certificate come from one matrix
each, with the same quotients as term-by-term division. Code
arithmetic is native on a bounded range (`HexGroebner.FieldCodes`, carrier
`HexGroebnerFieldNative`): quotient fields with `p < 2^31` and `p^k < 2^32`,
packed fields with `n < 64`, each falling back to the exported portable
definition. Quotient fields of at most `Coefficients.Table.limit` elements,
and packed fields of at most `Coefficients.Table.binaryLimit`, use
exponential, logarithm and Zech tables built from that arithmetic and trusted
only after `Coefficients.Table.valid` checks them;
`HexGroebnerTheory.Presentation.tabulate` proves the table arithmetic presents
the same field. Producers use the tables directly (`Adapter.fast`).
Certificates use digit codes: codes are added digit by digit modulo `p`
(exclusive or for packed fields), which `HexGroebnerTheory.Presentation.digits`
proves is the field sum, and multiplied by the field's own arithmetic
(`Coefficients.digits`) or, when the field has validated tables, by those
tables carried as data (`Coefficients.logs`, chosen by
`Coefficients.digitCodes`; `HexGroebnerTheory.Presentation.digitCodes`). The route's certificates are the prime route's: shared forward and backward
derivations and the sparse S-pair witnesses, each a quotient row strictly
below the pair LCM or a chain-criterion reference. `Setting.checkBasis`
replays them with the same checker as prime fields. Digitwise addition of
codes below `p^k` is the group `(ℤ/p)^k` whatever the product, so compiled
replay of digit codes is native: `Certificate.containment` evaluates shared
derivations (`ffi/containment_digits.c`, carrier
`HexGroebnerContainmentNative`), `Certificate.combination` accumulates
sparse quotient rows (`ffi/combination_digits.c`) and `Certificate.pairs`
replays the whole S-pair list, parsing the basis once
(`ffi/pairs_digits.c`, carrier `HexGroebnerPairsNative`). Each forms every
product with the adapter's multiplication, memoized, or for `Coefficients.logs`
by lookups in copies of the tables, returns `none` when one is not a code or an
exponent leaves its range, and then the portable check runs; `containment_eq`, `combination_eq` and `pairs_eq` state that the
dispatch is the specification.
`Adapter.computeWith` returns an unchecked candidate only and records no
derivation; every success of `basisWith`, `certifyWith`, `divideWith`,
`normalFormWith` and `memberWith` carries an accepted certificate, a `certifyWith` success is
exactly the supplied candidate, and the work allowance covers the independent
replay, which is charged from the recorded node sizes before it runs.
`HexGroebnerTheory.Presentation.gfq`, `Presentation.gf2n` and
`Presentation.gf2nPoly` present the Mathlib fields, and
`HexGroebnerTheory.Adapter.basisWith_sound`, `divideWith_sound`,
`normalFormWith_sound` and `memberWith_sound` give the reduced basis, normal form and membership answers
for any presentation of the adapter's codes. `HexGroebnerTheory.ExtensionExample`
replays a literal `𝔽₄` certificate by `decide +kernel`.

Coverage is partial. The prime-field F4 machinery (pair queue, monomial
table, packed coefficient widths, signature route and sampling) is
prime-field only; the extension-field F4 shares its algorithm, not its code,
and has no native elimination for `GF(p^k)` above `Coefficients.Table.limit`
elements or for packed `GF(2^n)` with `n > 63`. Singular compares
in every presented field (`(p,a)` with Hex's `minpoly`, and its Zech tables for
`q < 2^16` through an explicit isomorphism); msolve 0.11 computes reduced
bases over exactly two extension fields, GF(16) = `F_2[t]/(t^4+t+1)` and
GF(256) = `F_2[t]/(t^8+t^4+t^3+t+1)`, which are the packed Hex fields
`binary? 4 0b0011` and `binary? 8 0x1B`. `scripts/bench/groebner_extension_compare.py`
runs adjacent AB/BA comparisons with the `hexgroebner_extension` driver and
checks every timed result; `--cases wide` adds katsura-7 to -9, dense quadrics
in up to nine variables, dense cubics in five and six, and noon-5 to -7, on
which F4 and the certificate take very different shares of a checked run. On randomized-coefficient cyclic-5 (23 basis
elements) a checked `basisWith` takes 5–7 ms on the shared development host,
of which the unchecked F4 candidate is 1.3–1.5 ms, against about 1 ms for
Singular's `std` with Zech tables and 7–55 ms with `minpoly`. Whole processes,
including startup, take 14–17 ms for Hex, about 20 ms for Singular with tables,
26–77 ms for Singular with `minpoly` and 31 ms for msolve. Over the corpus of
cyclic-4 and -5, katsura-3 and -4 and dense quadrics in four variables, the
unchecked candidate takes 0.97 times Singular's `std` with tables (geometric
mean), and 0.84 times on cyclic-6, katsura-5 and -6 and dense-5, where the
checked whole process ranges from 0.86 to 1.8 times Singular with tables and
0.5 to 2.2 times msolve; the remainder of a checked run is certificate
production and independent replay. F4 replaced the Buchberger producer on
cyclic-6 at 0.35–0.42 of its checked time.

### Primes at and above `2^31`

The optimized prime route (`PrimeField`, `ZMod64.Bounds`, the native matrix
kernels and packed widths) covers only `2 ≤ p < 2^31`. Larger primes use the
generic adapter `Adapter.primeOf p hp`: residues as natural codes below `p`
with ordinary residue arithmetic (`Coefficients.prime p`), for any prime `p`
with supplied `Hex.Nat.Prime p` evidence and no bound on `p`. Below `2^62`
it installs a native elimination kernel (`Extension.Field.prime`): 64-bit
residues, accumulator cells kept lazily in `[0, 2p)` and products by Shoup's
method with 128-bit arithmetic, one target at a time. From `2^62` on there is
no kernel and elimination takes the portable route, for any prime. Either way
the extension-field F4 producer runs, `Adapter.Basis.route` reports it, and its
results are accepted only through the same independent checker;
`HexGroebnerTheory.Presentation.primeOf` presents `ZMod p`, so the generic
soundness theorems apply. `Adapter.prime` is `primeOf` at the field's modulus,
so the generic route of the optimized range uses the same kernel. On the shared
development host, cyclic-7 at `2^61 - 1` took 0.5 s with the kernel against
20 s on the portable route, and 0.05 s at `2^31 - 1` on the optimized route;
these are host-specific observations. The kernel is not competitive with the
optimized route below `2^31`, which has the shared F4 machinery and grouped
vector kernels. The library takes supplied
primality evidence only; trial division (`isPrimeTrial`) does not scale to
these primes, so the `hexgroebner_extension` driver admits a raw `prime:<p>`
field through HexPrimality's checked `Hex.Nat.isPrime?` decision and refuses
composite moduli and exhausted searches. `WidePrimeConformance` certifies the
extension fixture systems over primes just above `2^31` and `2^32` and near
`2^61`, `2^62` and `2^64`, and checks that the generic route returns the
optimized route's basis at `2^31 - 1`.

`resumeWith` accepts a sealed state and larger absolute cumulative allowances.
Its immutable identity retains the generators, field, order and seed. Input
normalization, each F4 round and final interreduction are atomic basis/pair
checkpoints. On exhaustion, no partially processed batch loses unresolved pairs;
temporary interned monomials and charged work survive. Retrying a stage charges
its repeated work. Invalid input, internal invariant failures, representation
exhaustion and consumed allowances remain distinct. `Limits.packedBytes` bounds monomial arenas plus
cumulative packed polynomial/matrix allocation, eight bytes per reducer-cache
insertion, and decoded interchange scalar
payload; it excludes headers and allocator capacity. Pair attempts, rounds,
basis size, cumulative matrix rows/entries, monomials and variables have
separate bounds.
Batch size has a minimum of one. Nested hashing, widening, sorting, polynomial
arithmetic and matrix work share the remaining parent allowance. These are
operational counters, not predictions of elapsed time. `Statistics.matrixTargets`
counts target rows in calls that reach the elimination kernel; `matrixReductions` counts
completed pivot applications, and `matrixZeroRows` counts rows found zero. These
include failed-call prefixes and repeated work after an atomic-stage retry.
Zero rows include inputs that were already empty. F4 symbolic reducers have
distinct leading columns, so successful F4 calls count zero rows only among
targets. The conformance corpus checks matrix-counter agreement between
successful uninterrupted traced and unchecked computations with the same
strategy. Exhaustion and resumption can produce different prefixes and repeated
work. These counts describe algebraic work rather than elapsed time or the
probability of a sampling miss.

`Sampled.computeWith context limits generators random config` selects seeded
candidate production with random combinations in pair rounds. Input normalization
and final interreduction retain deterministic F4. `Sampling.Config` fixes block
size (1–4096) and a positive total-zero stopping count; the count does not reset
after a new pivot. Full-field coefficients use `Hex.Rand` rejection draws. No
uniformity, independence or rank-preservation probability is asserted for this
pseudorandom generator. Block sugar labels bound all contributing rows.

The optional `minimumTargets` argument selects deterministic elimination for
pair matrices below that target count, after the same pair selection and symbolic
preprocessing. Its default is zero. The sealed continuation and candidate retain
the policy; deterministic batches consume parent allowances without drawing random
words. `hexgroebner_sample --min-targets N` exposes the same option. This does
not turn sampled candidates into checked bases. Final certification remains
independent. The cutoff can improve small-matrix costs, but is not a universal
performance choice across fields and systems.

When a minimum target count is requested, a smaller pair matrix uses atomic
deterministic elimination within its preparation slice. The `matrixSteps`
quantum applies to sampled matrices. A deterministic batch can contain many
reducers even when its target count is small; exhaustion retries selection,
preprocessing and elimination, charging repeated work. A changed resumed
batch-size cap can change the cutoff decision. Pending sampled matrices retain
their selected rows and advanced random state.

`Sampled.Result.candidate` carries an unchecked `Sampled.Candidate`, ordinary work
statistics and separate sampling counts. The candidate retains the initial random
state, sampling controls and monomial-arena counts alongside the advanced state.
Independent complete-basis certification
remains necessary. The conformance corpus includes deliberate rank misses that
certification rejects.

`LasVegas.basisWith` is the checked probabilistic route. It runs seeded sampled
F4, converts the decoded candidate and passes it to `Checked.certifyFrom`; only
the resulting `Checked.Basis` receipt reaches `Result.success`, tagged with its
route (`sampled k` or `deterministic`). A rejected candidate is retried from the
advanced random state, attempt `k` using `zeroTests * 2^k` zero tests, up to
`Config.attempts` (default two). A candidate that drew no random words is not
retried. Then deterministic checked F4 runs within the remaining allowance.
Internal sampled matrix failures go straight to that fallback. Conversion,
every sampled attempt, certification and fallback share one cumulative
work/allocation allowance; the pair, round, matrix-entry and matrix-row counts
of sampled runs and of rejected traced certifications are subtracted from the
corresponding parent caps of later stages, and a resumed call whose lowered cap
is already exceeded reports exhaustion. The initial scheduling choice is sealed
in the state.
Exhaustion, address and representation failures expose a sealed `LasVegas.State`
that retains the stage, its nested continuation, the next random state and the
accumulated statistics. Invalid sampling configuration consumes no work or random
words. `HexGroebnerTheory.LasVegas.basisWith_sound` follows from the receipt alone.

Each sampled candidate goes through the candidate-first `certifyWith` checks, so
a rank miss is usually rejected before any traced F4 run. A rejection reports the
F4 counters of any traced run it made, which the Las Vegas route charges against
later attempts.

`Trace.learnWith` runs the deterministic route that `Limits.route` selects, as
`computeCore` does, and also records a reusable trace. Since the default route
is `.auto`, by default it learns a signature run on supported contexts (grevlex
over a prime above 2); `route := .f4` learns a plain F4 trace. A plain trace
records the supports of the normalized generators and of the autoreduced input basis,
and for every pair batch its column map, the multiplied reducer and target rows
and the supports and sugars of the new basis elements, together with the monomial arena,
the pair scheduling and the final leading monomials. `Trace.applyWith` rebuilds
exactly those rows from the current basis over any admitted prime, skipping
pair selection, criteria and symbolic preprocessing; it installs no pairs. It
checks the variable count, order and generator supports, the input-basis
supports and sugars, that every rebuilt row lies within its recorded columns,
the exact supports and sugars of every batch's new basis elements and the final
leading monomials. Every recorded target is reduced again. The check is per
batch, not per target: a changed cancellation is rejected when it changes the
number, supports or sugars of the batch's new elements; otherwise the batch
yields the same basis elements up to coefficients, and by induction a validated
application builds the same matrices as fresh F4 on the new generators. A
changed support, a vanished coefficient, an unlucky pivot or such a changed
cancellation is reported as a `Trace.Mismatch`; it is never a completed answer.
Application is one atomic bounded call whose exhaustion reports its counters,
including the growth of its monomial arena beyond the trace's. The applied candidate is unchecked, and `Trace.basisWith`
accepts it only through `Checked.certifyFrom`. A mismatch, an internal failure
or a rejected candidate continues with deterministic checked F4 within the
remaining allowance. A sealed `Trace.State` resumes every stage, keeps every
F4 counter of an exhausted application charged and keeps the original
scheduling. `HexGroebnerTheory.Trace.basisWith_sound` follows from the receipt
alone.

A signature run that completes its labelled phase records the supports and
order of the reduced row echelon input generators, which fix the indexed
generators, and for every labelled round that built a matrix its columns, its
rows in signature order (packed source element, multiplier and mode), the
selected signatures, the pivot rows and which of them became new elements, and
the supports and sugars of the new elements. Applying it recomputes the reduced
row echelon generators, checks their supports and sugars, rebuilds every
recorded row within its columns, reduces the rows in the recorded order by the
signature elimination and requires the recorded pivot pattern and new
elements; a changed pivot is `Trace.Mismatch.pivots`. A validated labelled
application builds the same rows as a fresh `.signature` run. Under `.auto` the
handover tests also read multiply-add counts, which depend on the coefficients,
so application follows the recorded schedule rather than retesting the policy:
a run that handed over records only the plain F4 run from the autoreduced input
basis, which is the input plain F4 restarts from, and applies as a plain trace
whatever round a fresh run would hand over at. Certification decides in every
case. Pair hints from signature runs to plain F4 are not recorded. Replay cost
tracks the learned route: a labelled replay costs about what its learning run
did, as a plain replay does, so it is faster than plain replay where the
signature route pays off (noon, eco) and as slow as the signature route where it
does not. `.auto` hands over on such inputs (cyclic) and learns a plain trace;
forcing `.signature` there makes replay slow too.
The [sampling measurements](../reports/bench-results/hexgroebner-sampling.md)
retain the negative and inconclusive development campaigns. Sampling remains
slower overall than deterministic F4 on that suite and is explicitly opt-in.

A sealed `Sampled.State` fixes context, inputs, scheduling and sampling controls.
It preserves the selected pair batch, column map, advanced random state, accepted
coefficient and partial combination/scan/gather on exhaustion. Resumption charges
only new matrix work; atomic output decoding or basis-update retries charge their
repeated work. `Sampled.resumeWith` also accepts a scheduling quantum: its
`suspended` result retains unfinished work without claiming budget exhaustion.
Each call performs at most one million outer slices, each with at most 64 matrix
phases. The optional matrix quantum is clamped to 1–64 phases. Library callers
continue `.suspended` states when they want completion; the CLI does this
automatically. Native combination, scan and gather calls inspect at most 4096 entries.
Combination bounds omit untouched columns and extend when reducers introduce a
later column. Inversion reserves its multiplication cost and the gather column-sweep charge
before charging work, so phase resumption does not repeat an inverse prefix.
Gather normalization is charged incrementally as output entries are appended.

Sampling charges random words, combination updates, validation, initialization,
elimination, output and subsequent F4 work to the parent allowances. The row
allowance and matrix row/target counters include original inputs and generated
combinations. `Sampled.Statistics.inputTargets` and `combinations` separate these
classes. A generated row is counted when submitted to elimination; a pending
combination retains its consumed words if the row allowance is exhausted.
`Sampling.next_spec` and `advance_spec` prove agreement with scalar phases;
compiled native/scalar and sanitizer checks cover actual foreign execution.

`Limits.densePivots` optionally prepares checked dense pivot buffers for
untraced deterministic M31 matrices (`p = 2147483647`). It defaults to `false`;
the driver accepts `--dense-pivots true|false`. Other fields, certificate
production and sampled computation retain their existing sparse kernels.
Admission requires 128–4096 nonzero entries, at most 65536 matrix columns,
a non-contiguous span at least three-quarter full, and sufficient parent work
and packed-byte allowances. Fully contiguous pivots use the existing sparse
kernel's contiguous SIMD path. Matrices without any admitted cache also keep
that path.

Each cache retains its immutable sparse source. The typed cache proves exact
coefficient equality, source-array correspondence and whether any dense buffer
is active. Preparation reserves its entire bounded cost before traversing the
row. Dense updates preserve zero gaps, every intermediate cursor and the first
malformed-target prefix; partial pending reductions use locally bounded dense packets or sparse updates. A call
advances at most 4096 logical updates and 8192 dense cells. Cache preparation
and payload count against the same parent allowances as elimination. The
continuation and whole-eliminator correspondence proofs include these charges.
Bulk elimination retains its ordinary frame eligibility. Its validated monic
rows determine exact preparation charges without materializing unused caches;
the same parent-budget refusal rules and fixed work quantum still apply.
The low-level `MatrixLimits.densePivots` also charges requested preparation in
reference and traced calls, preserving the exact shared counter contract; those
routes discard caches. Scalar row updates remain scalar, while explicitly
requested preparation uses its bounded native provider. The polynomial
certificate producer does not enable that low-level policy.
This option does not establish a full-system speedup or the performance milestone.

`Limits.delayedReduction` uses exact UInt64 accumulators for untraced
matrices over primes `3 ≤ p < 2^31` whose known reducers have mean row length
at least 20 and at least six entries per column (`Elimination.prefersDelayed`).
Shorter or sparser reducer blocks keep immediate reduction, which is faster
there, with grouped known-pivot reduction as without it. The policy defaults to
`true` for candidate production; traced and certificate-producing matrices keep
immediate reduction. The deterministic driver accepts
`--delayed-reduction true|false` and records the requested policy. The
low-level `MatrixLimits.delayedReduction` still defaults to `false`. The
[default-policy measurements](../reports/bench-results/hexgroebner-delayed-default.md)
give the per-matrix crossover and compare the dispatch with immediate reduction
on medium development systems; the [grouped-kernel report](../reports/bench-results/hexgroebner-group.md)
re-derives it with grouping.
Each leading column is visited once, so each accumulator cell receives at most
`columns` products bounded by `(p-1)^2` for primes below `2^16`. Wider primes
keep each cell below `p^2`; a product and cell sum is below `2*p^2 < 2^63`,
and one exact correction preserves its residue modulo `p`. Residues are taken before zero tests,
inversion and normalization. AVX2 processes exact four-lane products and sums,
with guarded contiguous loads/stores or gathers. Four-byte coefficients also
use eight-lane AVX-512F updates when CPU support and OS register state permit;
consecutive columns use vector loads/stores and other columns use gather/scatter.
Rows with fewer than eight updates retain AVX2, and other hosts use scalar updates.
This delayed-reduction dispatch is enabled independently of the opt-in sixteen-lane
ordinary sparse scan described below. Measurements on the AMD EPYC 9455 support
this choice; performance on other AVX-512 microarchitectures remains unmeasured.
Native builds defining `HEX_GROEBNER_NO_AVX512` retain AVX2 without this path.
All outputs, labels and logical counters agree with the reference route.
The separate dimension ceilings are 131072 columns, 131072 known reducers and
4096 targets, subject to a joint `2^38` conservative shape bound and `2^34`
charged-work cap. Additional accumulator bytes and forty-byte pivot descriptors
fit the parent's packed-byte allowance. Scan and gather leave the private
accumulator zero for reuse. Private buffers never escape the call. Declined frames
continue through the existing reference-equivalent routes; a late refusal may
repeat a bounded prefix of physical work without changing logical counters.
Cancellation is observed between calls. Other fields retain their existing route.
Measured kernels, full-system cases, source bindings and raw samples are described
in [the prime-field elimination report](../reports/bench-results/hexgroebner-prime.md).

Delayed frames with at least 32 nonempty targets first reduce the targets by the
known reducers in jobs of sixteen consecutive targets, following msolve's
`reduce_dense_rows_by_known_pivots` (`HexGroebner/ffi/matrix_group.h`). A job
keeps its targets in one interleaved UInt32 accumulator of canonical residues;
each known pivot whose column is nonzero in some lane updates all sixteen lanes
with one AVX-512F (or two AVX2, or scalar) Shoup multiply-subtract per entry,
without gathers or scatters. Below `2^16` a job holds 32 targets in UInt16
lanes updated by Montgomery products; with AVX-512BW and `p < 2^15` the lanes
use Shoup products instead and keep each cell lazily in `[0,2p)`, reduced to
`[0,p)` whenever it is read. The calling thread then moves each remainder into
the UInt64 accumulator and finishes it against earlier target pivots with the
delayed scan. Target pivots vanish at every known leading column, so the applied
pivots, rows and every counter equal the sequential frame's. Jobs lease their
work from the allowance remaining when grouping starts and reserve every loaded
entry, visited known head, pivot application and remainder scan before
performing it; a lease exhaustion or any later failure
releases the grouped payload and restarts the current target sequentially with
its earlier counters. Jobs are released in order, including jobs whose targets
are all empty, before their buffers are reused. The payload,
`(columns+8)+44*knownReducers+ring*(65*columns+71+job)+threads*worker` bytes
(`job` and `worker` are the private job and thread records) with `ring = 1`, or
`min(2*threads,jobs)` with helpers, is reserved against the
packed-byte allowance while grouping; frames where it does not fit with helpers
try one job buffer and otherwise run sequentially, so the portable body is
unchanged. [Grouped-kernel measurements](../reports/bench-results/hexgroebner-group.md)
retain every sample.

Delayed frames that install target pivots also add them to the known pivots
every `ring` jobs: once the calling thread has finished every target of a
chunk, its new pivots join the sorted known heads, and later jobs reduce by
them in the same lanes. Each new pivot was reduced by every pivot present at
its installation, so it vanishes at every earlier known head, and the
exactness argument above covers the extended set; rows and counters are
unchanged. Without this, every target would apply each earlier target pivot on
its own, so frame time would grow faster than the number of targets. An
extension can move every current head, so it waits until the work charged
since the previous one is at least their number; deferred pivots join at a
later chunk. The payload additionally reserves `44*min(targets,free columns)`
bytes for the extended heads and `52*min(targets,free columns)` bytes for
sorting them. To admit a whole degree class,
delayed frames take up to `2^20` targets, with a `2^48` shape bound and a
`2^48` charged-work cap.

Packed F2 frames with at least 32 nonempty targets, and sparse F2 frames with at
least four (as msolve's `rows_per_group_gf2`), use the same grouped schedule
with msolve's bit-sliced GF(2) layout (`neogb/la_gf2.c`). A job holds up to 512
consecutive targets, one bit per target in each column's cell of one to eight
UInt64 words (the fewest that hold every target of the frame). A known pivot
whose head cell is nonzero applies to every target of the job with one XOR of
that cell into each of its tail cells (AVX-512F, AVX2 or scalar), so each pivot
is read once per job instead of once per target. With AVX-512F the job keeps
each counter of its lane records in its own array and charges an applied pivot
to every active lane with masked adds and maxima, in UInt32 lanes when the sum
of the known pivot sizes and every sugar fit in 32 bits, otherwise in UInt64
lanes. When the job's nonzero columns number at most `columns/64` blocks of 64,
it transposes each block so that a target's remainder bits are contiguous, and
the remainder pass visits only that target's set bits; a block whose columns
are consecutive free columns moves into the remainder's bit vector by one
shift instead. The calling thread finishes
every remainder on a bit vector over the frame's free columns, those without a
known leading column: it applies the earlier target pivots, kept as bit vectors
over the same columns, in column order, and gathers and installs the result.
Past the leading column it visits only the set bits that head a target pivot,
found by a word-wise AND with a bit map of those heads.
Remainders and target pivots vanish at every known column, so this visits
exactly the columns where the sparse scan can apply a pivot or find the leading
column; it applies the same pivots and charges the same scan, update and gather
totals, so rows and counters equal the sequential frame's and any failure takes
the sequential restart above. Besides the shared known-pivot copies, each job
buffer reserves `16*words*columns+4*columns+8*(floor(columns/64)+1)+63` bytes plus its lane records, and
the dense remainders reserve `4*columns+8*free+(8*w+40)*min(targets,free)+16*w+128`
bytes with `w = ceil(free/64)`; when they do not fit, remainders take the sparse
scan, and when the jobs do not fit the frame runs sequentially. Packed frames
move each job remainder into their bit accumulator and finish it with the packed
scan instead; they skip their known-pivot projection, and so group only when the
packed physical bound holds without its table savings.
[Sparse F2 grouping measurements](../reports/bench-results/hexgroebner-f2-group.md)
retain every sample.

`Limits.binaryPivots` optionally uses specialized private workspaces
in untraced ordinary F₂ matrix frames. It defaults to `true`; the deterministic
driver accepts `--binary-pivots true|false` and records the requested policy.
This preserves ordinary polynomial semantics, including distinct monomials
`x` and `x²`. Other fields retain their existing route. Packed admission permits at
most 131072 columns, 131072 reducers and 4096 targets as separate dimension
ceilings, subject to joint bounds of `2^38`
reference work and `2^34` packing/scalar/word visits. The private bitmap stores
at most the lesser of the row and column counts in pivot rows, plus one
accumulator. Each pivot also stores its length, final column and sugar in a
private 16-byte metadata record, avoiding repeated object traversal during word
updates. Frames with at least 64 columns, four known reducers and 64 targets
first project every target through the known reducers in column order, then
eliminate by target pivots in their original order. Private target bitmaps and
last-column/sugar records preserve the reference scan extent and labels. Four
consecutive dense known pivots use a reusable 16-row XOR table. Its triangular
head-pattern map selects exactly the reference pivots; cancelled tails still
retain every selected row's work, end column and sugar. A sparse pivot interrupts
the group and uses its ordinary update. Their
initialization, copies and reduction visits are included in the physical bound.
Each group replaces at most four full-width known-row updates by one table
update. Admission deducts that exact worst-case saving while retaining table
construction and mask-selection charges. An early lower bound rejects frames
whose prefix alone exceeds the cap; the complete check follows known-pivot
installation and precedes target elimination. The physical cap is `2^34`.
The bitmap and metadata payload fits the remaining packed-byte allowance
alongside the complete sparse-reference charges. Those logical counters remain
identical; the private buffers never escape the call. Sparse wide pivots toggle
their existing immutable column lists; denser pivots use exact word XOR.
Only dense pivots initialize and populate
their private packed row; all table members satisfy the same density test.
The accumulator initializes separately. The complete virtual payload remains
reserved against the parent allowance. Native conformance fills the initially
uninitialized storage with a nonzero pattern to expose accidental sparse-row reads.
Word scans and gathers decode the same byte layout on every host.

Requested F₂ frames beyond 131072 columns or known reducers use sparse borrowed
pivot descriptors and UInt64 parity accumulators. Their limits are `2^20`
columns, reducers and targets, a `2^48` conservative shape bound and `2^48`
charged work, so a degree class within those bounds and the parent allowances
runs natively. Extra payload is `7*columns + 40*min(rows,columns)`, reserved against
the parent allowance. Duplicate heads decline during installation; validation
uses no larger stack bitmap. Within the packed dimension ceilings, a bounded
header pass also selects sparse pivots when the packed private payload exceeds
the parent allowance, or even maximal possible table savings leave more than
`2^34` word visits. Every four-row table consumes four dense known reducers,
so their count divided by four bounds the possible savings. Other F₂ frames
keep their packed implementation. Selection precedes allocation and elimination;
a packed attempt that declines, for example above its 4096 targets, is retried
once as a sparse frame. Packed-only conformance retains the original
admission boundaries independently.
Sparse-frame refusal releases the workspace and continues through the reference
matrix path; the discarded charged prefix is bounded per frame.
The [sparse F₂ measurements](../reports/bench-results/hexgroebner-sparse.md)
retain complete matched outputs, packed-only controls, rejected experiments and
the measured held-out gap to msolve.

A byte-allowance refusal can discard a partially or fully processed native frame
before the reference continuation succeeds. Speculation is bounded per frame;
multiple matrix calls can incur it. The reservation is conservative: reference workspace charges coexist with the
private accumulator allowance, and empty or sparse-only pivots still reserve
bitmap rows. The certificate producer leaves this low-level policy disabled.
A call has no cancellation point inside the native frame; the `2^34` visit
ceiling is a finite work bound, not a wall-clock latency guarantee.
This policy has no fastest-open-source claim.

The packed-payload allowance is not a process-memory limit: it excludes
hash tables, tree nodes, object headers and allocator capacity. Structural
monomial, pair-attempt, basis and variable bounds also limit metadata growth.
Accounting for live heap overhead remains an outstanding memory-control
requirement of the SPEC.

Monomial identifiers index an append-only packed arena, with cached degree,
semantic hash and support mask. Index probes use full exponent equality checks.
Exponent storage widens from 8 to 16 to 32 bits before overflow, preserving
identifiers and hashes. Larger exponents produce representation exhaustion.
Divisibility masks only reject candidates; trie paths inspect exact exponents.
Immutable reducer indices also retain a validated packed tree when small enough.
The validated format admits at most 2^20 nodes and 2^20-1 edges. Lookup preserves
sparse-row preference, higher-degree tie breaking and LIFO traversal ties.
Lean assigns explicit priorities once; native lookup selects the least admitted
priority without implementing the F4 preference policy. Checked descendant
priority bounds skip non-improving subtrees; a divisor attaining the root bound
ends the search because no remaining leaf can improve its priority.
Its stack of at most 32768 entries (inline up to 16384 nodes) and 32768-unit
query quantum cover every walk of at most 32768 node/edge charges; a longer
walk declines and the query retains ordinary traversal under the parent
allowance, as do unsupported formats. Trees of at most 16384 nodes never reach
the quantum. Validation separately inspects each node/edge record once.
Encoding and validation charge the parent work and packed-byte allowances;
insufficient preparation allowances and larger trees retain ordinary traversal.
Queries use the current arena and exponent width, so stable IDs remain valid
after arena extension or widening. The portable packed model and the original
node traversal independently check results and exact exhaustion prefixes.
The native harness includes maximum-stack read-only guard-page probes.
Polynomials use separate packed stable-identifier and coefficient buffers.
Coefficients occupy one byte below modulus 256, two below 65536, and four for
larger supported primes. Interchange decoding occurs outside the hot loops.
Packed scalar reads retain their byte-based kernel definition and compile through
a proved rewrite to one complete range check and unboxed indices. Reducer lookup
accumulates work locally and commits its exact charged prefix once, including
exhaustion. [Matched observations](../reports/bench-results/hexgroebner-access.md)
retain the incremental gains, variability and unresolved cyclic-case result.

Cached 64-bit metadata uses `Packed.read64`. Its byte-based kernel definition
is preserved while a proved compiler rewrite selects checked unboxed reads.
The equality covers all byte arrays and offsets, with an explicit platform
address bound; it needs no custom native binding. The
[metadata measurements](../reports/bench-results/hexgroebner-metadata.md) retain
full-system and registered lean-bench comparisons, including slower variants.

For arities 1 through 4096, `MonomialTable.combineOwned` uses bounded native
packed preparation and full-coordinate collision comparisons. LCM, product and
exact quotient share one owned reusable buffer for u32 coordinates and cached
metadata. `Limits.nativeMonomials := false` retains the coordinate-array route;
zero and larger arities use it automatically. Both routes preserve stable IDs,
exact overflow rejection and successful work counters. Both backends reserve the same workspace payload after the first monomial,
including when the physical buffer has not yet been allocated or was consumed
by a failed operation. Byte and monomial-count exhaustion are explicit distinct
errors. The single-monomial operation copies shared workspaces and reuses
uniquely owned buffers. A successful lookup batch allocates a fresh final
workspace and result slice. Native primitives have transparent portable bodies,
check geometry before access and preserve borrowed source bytes under aliasing.
The `*Arrays` benchmarks compare complete candidates on these two routes.

Monomial ordering and divisibility use read-only native coordinate comparisons
for lex, grlex and grevlex at arities through 4096 and u8/u16/u32 exponent storage. Cached degree and mask
filters run first. Arbitrary-precision indices are checked before narrowing;
complete row spans are checked before native reads. Larger arities and
unsupported shapes retain the portable coordinate loops. The primitives have
transparent portable bodies and preserve borrowed buffers.

`eliminateWith` accepts a fixed column count, canonical sparse reducer rows and
target rows. Columns must follow decreasing monomial order. Reducers with free
leading columns install directly; other rows scan their active interval,
extending it when a pivot introduces a later term. Empty rows bypass the dense
accumulator. Target rows reduce against reducers and earlier target pivots.
Outputs are monic echelon rows in the original column order. `fromTarget`
identifies added row-space dimension. The retained reducer rows span the input
reducer space. Pivot metadata retains the normalization scalar and propagated
sugar, allowing ordinary remainders to preserve their original coefficients.
Untraced native elimination over odd primes, and over F₂ when
`Limits.binaryPivots` is off, first tries a complete matrix frame on the 64-bit
ABI, with at most 4096 columns, 1024 known reducers, 64 targets and a conservative
`2^20` work quantum; F₂ frames under the default `binaryPivots` follow the
packed admission rules of `Limits.binaryPivots`. Unsupported shapes continue outside the native frame.
Cancellation is observed between these bounded calls; the whole-matrix quantum
is coarser than a scan or gather chunk. Native scan and row-extraction calls
within this frame or the ordinary route process at most 4096 transitions or
columns. A scan transition visits a column, updates one sparse entry, or completes
one reduction; a long row resumes with its work already reserved. Row extraction
normalizes nonzero entries and clears the accumulator. Both operations retain
charged prefixes on exhaustion, including the ordering of trace-node and byte
failures. `eliminateWith (... native := false)` and `Limits.nativeRows := false`
select the scalar Lean reference. Both routes produce identical pivots,
provenance, sugar and resource counters. The transparent portable definitions
also support ordinary-kernel replay independently of the C implementation.
Owned accumulator/output buffers use copy-on-write when aliased; input pivot
buffers remain borrowed.

The ordinary matrix loop also uses native validation for rows of at most 65,537
entries and at most 2^32−1 ambient columns on 64-bit hosts, with input counters
below 2^62. Calls decline before charges outside that geometry. Native zeroed
buffer allocation admits at most one MiB per call; larger buffers use the
portable allocator. Both bindings borrow inputs and return fresh owned results.
`Matrix.validateWith_spec` and `Matrix.zerosWith_spec` equate their Lean models
to the original operations, including exact first errors and charge prefixes.
The C implementations are audited and compared independently. Disabling native
rows also disables these validation/allocation calls. The existing column-map
builder separately uses the 4096-byte append-zero provider in chunks.

The five Groebner native objects use the host `cc` by default. To choose a
specific compiler, run `lake -R -KhexGroebnerCC=/absolute/path/to/clang build HexGroebner`.
The compiler path string and flags are part of the object build traces; compiler
contents and PATH resolution are not. Prefer absolute immutable paths, and clean
native objects and any enabled artifact cache after upgrading a compiler in place.
Set `TMPDIR` to a writable directory when the build environment restricts `/tmp`. Other
libraries and Lean-generated C retain their own compiler choices. Lake retains
this setting across later plain builds; use `-R` when changing it.
`lake -R build` restores defaults and
resets other `-K` settings too. The freeze tool's `--native-cc` option makes
compiler commands absolute before detached builds while preserving symlink invocation
names. It records compiler identities and any `--compiler-input` files supplied.
[Compiler observations](../reports/bench-results/hexgroebner-compiler.md) keep
Groebner-only and broader compiler changes separate, with no overall speed claim.

The native scan dispatches once per bounded call to specialized one-, two- or
four-byte scalar loops. In characteristic two, validated subtraction uses exact
XOR. Other scalar products use uint128 Barrett reduction when
available and exact word remainder otherwise. One- and two-byte residues use a
32-bit reciprocal; four-byte residues use a 64-bit reciprocal. Products fit below
`p² < 2^62`; subtraction uses an unsigned wrap mask.
[Scalar F2 observations](../reports/bench-results/hexgroebner-xor.md) retain
matched development comparisons and the remaining msolve gap.
On x86 with runtime AVX2 support, odd moduli use eight exact products at a time.
Sixteen-lane dispatch is opt-in: run
`lake -R -KhexGroebnerAVX512=true build` to enable it, and `lake -R build`
to restore the default. Lake retains these settings for later plain builds;
reconfiguration resets other `-K` settings too, so supply any you need again.
With that option, AVX-512F/DQ/BW/VL and the corresponding
OS register state available, the ordinary sparse scan first attempts sixteen exact products. Refused packets
continue through the eight-lane and scalar paths in order. The optional dense
pivot cache retains its existing AVX2 path.
One- and two-byte coefficients use a 32-bit Barrett reciprocal: the product is
below `2^32`, so the approximate quotient is low by at most one. Four-byte
coefficients use Montgomery products. The factor alone is temporarily converted
to Montgomery form; stored coefficients remain canonical residues. For
`R = 2^32`, the unreduced numerator is below `p² + R*p < 3*2^62`, so unsigned
64-bit lanes cannot overflow and one correction suffices.

For `p = 2^31 - 1`, a separate dispatch uses exact Mersenne folding on both contiguous
and scattered vectors. The folded product is below
`2*p`, so one subtraction gives the canonical residue. The native harness counts
these folds inside complete F4 calls and checks both vector layouts separately. Contiguous columns
use vector loads/stores; other supports use gathers and scalar stores. Narrow
gathers mask the requested scalar out of a four-byte read and require that the
entire read lies within the logical buffer. Boundary vectors use scalar updates.
A vector is validated before mutation; a malformed vector falls back to scalar handling
so the exact failure prefix is preserved. Other architectures and CPUs use the
scalar implementation. No floating-point arithmetic or global ISA flag is
required. CPU detection checks CPUID and the OS-enabled YMM/ZMM state, caches the
result atomically and needs no compiler-runtime CPU model symbols.
The internal `HEX_GROEBNER_NO_AVX512` test define retains AVX2 dispatch;
`HEX_GROEBNER_NO_AVX2` disables both vector providers. [Matched observations](../reports/bench-results/hexgroebner-avx512.md)
show kernel improvements on the measured Zen 5 host without an overall F4 speed claim.
Performance on other microarchitectures and unmeasured coefficient widths remains
unevaluated; the default remains AVX2 or scalar.

`scripts/ci/check_groebner_rows.sh` runs the standalone native tests, including
`ffi/certificate_native_selftest.c` (certificate replay and quotient
combinations, single and batched, against a dense reference), and the
compiled matrix harness. `scripts/ci/check_groebner_matrix.py` compares all six
opt-in/forced-AVX2/scalar and Barrett/remainder build combinations with the portable model,
including valid strided vectors and even moduli. Native call counters ensure
that the linked test implementations actually run; successful contiguous and
strided SIMD calls are counted separately at each of the three coefficient
widths. `HEX_GROEBNER_REQUIRE_AVX2=1` requires
hardware SIMD coverage. `HEX_GROEBNER_REQUIRE_AVX512=1` requires actual
sixteen-lane execution in the automatic variants. Set `HEX_GROEBNER_SANITIZE=1` for UBSan and ASan on
C-owned memory (the kernel buffers themselves are Lean sarrays), and
`HEX_GROEBNER_NATIVE_LOG_DIR` to retain its generated Lake project. The compiled
variant harness uses ELF linker wrapping on Linux; ordinary Lean conformance
and standalone tests apply on other platforms too. Sanitizer runtime and loader
overrides for Nix hosts are documented in the script. Lean's mimalloc buffers
lack ASan heap redzones; the standalone SIMD tests instead place each buffer's
last valid byte immediately before a protected page and exercise contiguous,
strided and rejected boundary vectors. UBSan failures are fatal regardless of
`UBSAN_OPTIONS`.

The [small-field measurements](../reports/bench-results/hexgroebner-small-fields.md)
retain matched production comparisons, full-system observations and alternative
accumulator measurements. These extend the registered matrix cases to moduli
251 and 32003 and add a cyclic-6 case at modulus 32003.

`reduceRowsWith` instead reduces every target independently against the same
reducer echelon space. It preserves scalars, input order and zero rows; no target
becomes a pivot for another target. Final interreduction shares symbolic closure
across nonzero tails and uses this mode. `Limits.batchInterreduce := false`
retains separate tail calls. The `*Separate` lean-bench registrations compare
these routes under identical fields, inputs and allowances.

`ColumnMap` assigns matrix positions using packed u32 positions plus one for
identifier prefixes with at most eight slots per column, or exact open-addressed
u32 key/value buckets for sparse IDs. Full keys resolve every hash collision.
Geometry alone selects the representation; unsupported IDs, addressability and
insertion chains beyond 64 probes retain the hash-map route. Every attempted
probe and initialized packed payload is charged, including a discarded index.
Rows reserve the maximum recorded probe count per entry; sorting reserves
two such lookups per comparison. Consequently this
conservative work model and cumulative packed-byte charges can exhaust earlier
than the old unit-cost hash map. Both candidate and certificate row construction
use the same map. Bounded native translation consumes at most 4096 IDs per call;
`nativeRows := false` retains its scalar Lean model. Marked borrowed/output
alias handling is defensive support for C callers with one output owner; it
does not extend Lean’s marked-linearity contract to shared marked values. The
encoder creates fresh unmarked output. Kernel benchmarks cover
construction, translation and complete map/output hashing over fixed sizes.

`MatrixLimits` bounds one call's columns, rows, input/output nonzeros, packed
payload, work and optional provenance nodes. Packed payload counts input,
workspace and output buffers plus 64 logical bytes per recorded derivation
operation; it excludes other headers and allocator capacity, and
may count shared buffers twice. Work covers row visits, sparse updates
(including their products), dense-column visits, normalization/inversion
products and workspace bytes initialized. Monic sparse rows reuse their
buffers. Dense scans reserve blocks of at most 64 positions. Counters survive
errors. Matrix calls expose no partial echelon result as success.

Optional `RowOp` provenance shares input, scaled-addition and scaling nodes.
References point backward and each output pivot refers to its derivation.
This data alone does not certify a Gröbner basis: both ideal containments,
all final S-pair reductions and reducedness remain separate obligations.

`Certificate.Basis` supplies shared derivations for both ideal containments and
an ordered list of S-pair justifications. The Mathlib-free `checkBasis`
validates canonical residue lists, nonzero monic reduced output, decreasing
leading order, both containments and every S-pair. A `Pair.reduce` entry is a
sparse quotient row: it lists only the nonzero quotients `(k, q)` of
`S(gᵢ, gⱼ) = ∑ q·gₖ`, and every product must have leading monomial strictly
below `lcm(lm gᵢ, lm gⱼ)` (an LCM representation, which a zero-remainder
division always is). The bound is checked as `lm q · lm gₖ < lcm`, which
dominates the product's degree, so no product is formed for it. The identity
is decided by `Certificate.combination`, whose specification
(`combinationPortable`) is the canonical sum of the actual products; compiled
replay uses the approved native sparse accumulator `combinationAttempt` on its
supported range (`2 ≤ p < 2^32`, canonical inputs, exponents below `2^31`):
one hash update per product term into a table keyed by exact exponent vectors,
with native-versus-portable agreement checked by `CombinationConformance`.
Slots use multilinear hashes with weights drawn per call, so the expected probe
count per update is constant on every input, crafted or not; the answer never
depends on the weights. `verifyWith` decides all quotient rows of a pair check
in one native call (`combinationsAttempt`, through `checkPairsBatched`, which
`checkPairsBatched_eq` identifies with `checkPairs`): each addressed basis
member is converted once per call rather than once per entry, and a row whose
exponents fit `64 / n`-bit fields accumulates into a dense table shared by the
whole batch, keyed by one-word packed monomials, in which each shifted member
`x^s · gₖ` addressed by a quotient term is translated to its columns once and
reused by every later row (the rows of a pair check reuse few distinct shifted
members).
Every addressed member is converted before any product is formed; a batch
refused for any row is decided again by the portable path.
Replay reserves the native estimate for a row only when
every validated exponent is below `2^30`, which keeps the S-polynomial target
(whose coordinates are sums of two basis coordinates) inside the native range.
A `Pair.divide i j s` entry leaves the quotient row to the checker: it divides
`S(gᵢ, gⱼ)` by the basis (`divideLoop`: the largest remaining term is cancelled
by the first member whose leading monomial divides it) for at most `s` steps,
and the quotients of a division that reaches zero are checked as a
`Pair.reduce` row, so `checkPair_sound` covers the entry with no new proof.
Compiled replay decides every division of a pair check in one native call
(`dividesAttempt`, `ffi/divide.c`) on its range: prime residues below
`2^32`, between 1 and 32 variables, a graded order, canonical monic members, and
every pair LCM of total degree below `2^(64/n - 1)`. In a graded order every
monomial a division forms has total degree at most that of the LCM, so every
monomial is one word of `64/n`-bit fields, divisibility is one word operation,
and the largest remaining monomial comes from a heap of touched columns ordered
by a two-word order key. The remainder is accumulated in one dense table shared
by all divisions, in which each monomial and each reducer `x^s · gₖ` is
translated once. A division that reaches zero gives quotients that pass the
row check, so the native answer is `divideAnswer`; agreement of the answers, of
the counts and of the stopping point with `dividesAttemptPortable` is the
audited native obligation, exercised by `CombinationConformance`,
`BasisConformance` and `certificate_native_selftest.c`. The call counts its
steps, the terms of their reducers (one multiply-add each) and the reducer
terms at a monomial new to the division (one heap insertion each), and stops
before the first step whose counts would exceed the remaining step, work or
byte allowance (`DivideCaps`). `verifyWith` runs the divisions before the pure
check, charges what they did, and passes the answers to the pure check
(`checkPairsFrom_eq`). Outside the range each division is reserved for its full
fuel and decided by the portable body. `certifyWith` runs the divisions once,
in its candidate-first precheck, which rejects a candidate whose S-polynomial
does not reduce to zero; it hands the answers, with their specification
(`Divisions`), to replay, which uses them only for the same basis and pair
list. Such an entry carries no polynomial data
and the checker's division replaces both the producer's division and the
replay of its quotient products.
A `Pair.chain i j k` entry applies Buchberger's chain
criterion: `lm gₖ` divides the pair LCM and the pairs `(i, k)` and `(k, j)` are
justified by earlier entries. Pairs with coprime leading monomials need no
entry (Buchberger's product criterion), and neither do diagonal or reversed
pairs. The checker records justified pairs in a table and finally requires
every pair to be recorded, coprime or diagonal. In the kernel specification
the table is a `Nat` bitset, whose bit operations the kernel evaluates on
GMP numbers; `checkPairsBatched` keeps an `Array Bool` updated in place, and
`checkPairListArray_related` relates the two. Unrestricted ideal identities
cannot replace the LCM bound. `HexGroebnerTheory.groebner_of_repBelow`
proves Buchberger's criterion for representations strictly below the pair LCM,
`RepBelow.coprime` and `RepBelow.chain` prove both criteria, and `HexGroebnerTheory.checkBasis_sound`
proves the complete semantic postcondition through the existing polynomial and
order correspondences. Literal examples replay in the ordinary kernel.

The witness size is proportional to the explicitly reduced pairs and their
nonzero quotients; coprime, chain-justified and division pairs cost no
polynomial data.
The final coverage scan and the justification table are quadratic in the basis
size. Shared quotient derivations across pairs are not used.

The pure predicates have no operational allowance. The separate
`Certificate.BasisVerification.verifyWith` wrapper validates and reserves nested
replay work, coefficient products, degree comparisons, shared derivations,
term storage and certificate nodes/pairs. Each shared derivation is replayed
once. Compiled replay first calls the approved native evaluator
`replayAttempt` (`ffi/replay.c`, specification `replayAttemptPortable`) on its
supported range (`2 ≤ p < 2^32`, canonical inputs and factors, exponents below
`2^31`): it evaluates the derivation on packed rows of `uint32` exponents with
the canonical operations of `replay`, within a word-operation cap derived from
the remaining work, byte and term allowances and checked before each node, and
returns the root comparison with every value's term count and every product's
exponent width. Those sizes are then charged exactly as the portable replay
charges them, so `Usage` is unchanged; native-versus-portable agreement is
checked by `ReplayNativeConformance`, and equal outcomes and counters by
`BasisReplayConformance`. On any native refusal or failed charge, the portable
replay runs node by node after its reservation, by the same `evaluate` as the
pure checker, from the same counters; `packed := false` selects it directly.
The kernel specification `checkContainment` keeps replayed values newest first
in a `List` (`replayList`), since every `Array.push` makes each later kernel
lookup reduce through it again; `replayList_reverse` relates it to `replay`.
Under kernel reduction `Setting.checkBasis` decides the S-pair identities by
`Certificate.Packed.checkPairs`, which stores every exponent vector of the
check as one natural number, its digits in base `2M + 1` for the largest
exponent `M` of the basis and the quotients, so that the kernel compares and
multiplies monomials by at most two `Nat.blt` and one `Nat.add`; `checkPairs_eq`
proves it equal to `Certificate.checkPairs`. Its merges, insertions and
comparisons are `List.rec` and `Nat.rec` folds branching by `Bool.rec` on
`Nat.blt` and `Nat.beq`, which the kernel reduces about twice as fast as the
structurally recursive forms; compiled code runs the dispatching check
`Certificate.pairs`, native for digit codes (`@[csimp] checkPairs_csimp`). The
kernel keeps every term it reduces within one declaration in its caches, so
one `decide +kernel` over a large certificate holds all of them at once.
`Setting.checkBasis_of_stages`, `Certificate.Packed.checkPairs_of_stages` and
`checkPairList_chain` instead assemble the result from separate declarations:
each containment, the shape, the packing base, consecutive parts of the pair
list with the justified-pair table between them as a literal, and the final
coverage. `hexgroebner_certify --emit-parts K` writes a literal certificate in
this form.
`Certificate.sum` adds a quotient row's products in balanced pairwise rounds
rather than a left fold, so each term is merged about `log₂` of the row length
times.
Quotient identities are charged for the native accumulator
when every validated exponent is below `2^31`, and for the portable list
summation otherwise. Repeated
preflight work is charged on resumption. Each pair entry counts once against
the pair cap. Candidate timing excludes certificate production and replay.

`divideWith` performs exact ordered division on canonical natural-residue term
lists and returns explicit quotients plus an irreducible remainder. Divisors
need not form a Gröbner basis; zero divisors are skipped and nonmonic divisors
use exact prime-field inverses. Independent `Certificate.checkDivision` replay
checks reconstruction, irreducibility and product-degree bounds before success.
`Certificate.Division.computeWith` separately exposes unchecked division
candidates. Quotient and remainder terms accumulate in reverse and undergo
one final balanced normalization. This list-based certificate route is separate from packed F4 hot
loops. `normalFormWith` requires a `CheckedBasis` and yields the unique normal
form in the original ideal coset. Positive queries compose the accepted
containment and checked division proofs, avoiding repeated evaluation of the
forward derivation; the standalone checker remains independent. `memberWith` distinguishes membership with
explicit cofactors against that accepted basis and a standalone composed
certificate against the original generators from a checked nonmembership
witness with nonzero normal form. `checkMember` accepts direct shared derivations or a forward containment with
explicit zero-remainder cofactors;
`checkNonmember` checks the complete basis and division witness.
`Certificate.Derivation` stores direct nodes and a result root; wrap it with
`Certificate.Member.derivation`. `Certificate.Member.combination` specializes
in standard zero-remainder representations and shares a forward containment.
Direct derivations also support arbitrary cofactor identities with cancellation.

`Certificate.Budget` counts cumulative scalar/coordinate work, attempted
division steps, certificate nodes and pairs. `allocatedBytes` and
`allocatedTerms` are cumulative logical allocation allowances, including input
and temporary payload; they measure neither live nor peak memory. It also
bounds variables and exponent bits. Logical bytes reserve list
cells, exponent limbs and auxiliary payload, excluding allocator capacity,
call stacks and general runtime control objects. Exponent width is an
allowance: 81-bit exponent inputs work when the allowance is raised. Natural
size arithmetic is checked before allocation. Addressability checks apply to
single allocations separately from cumulative allocation counters. Production, reconstruction replay and membership classification
consume the same parent allowance. `resumeDivideWith`, `resumeMemberWith` and
basis replay retain sealed input/field/order identity and consumed counters;
production retains committed division transitions. Replay preflight is atomic
and retains identity and counters, rather than a validated prefix; retrying it
charges repeated work and allocation. Node/pair caps count witness structure
once, including across retries. Basis-replay continuations retain the parent
baselines. Membership applies the caps to all returned certificate data,
including pointer-shared forward/backward derivations and final pairs. Low-level `verifyFrom` helpers accept caller-supplied
parent counters, which callers must preserve across nested operations. Invalid
input, rejection, exhaustion and arithmetic invariant failure remain distinct.
Completed checked receipts carry actual Boolean acceptance proofs. Compiled
verification and downstream kernel checking remain separate stages.

`basisWith context limits generators` accepts canonical natural-residue
polynomials in descending lex storage; `context.order` selects the mathematical
order independently. Coefficients are nonzero and below the explicit prime.
`certifyWith` takes an additional candidate in the same format. Its accepted
receipt is indexed by the exact original context, generators and candidate;
no producer metadata can substitute a different ideal. Access the receipt's
`value` to use its `CheckedBasis` with normal forms and membership.

`BasisLimits.computation` controls F4 shape, matrix, pair and round allowances.
`BasisLimits.certificate` controls certificate work, cumulative logical
allocation, term slots, division steps, nodes/pairs and exponent bits. Both
phases use the smaller work, allocation and variable cap, including input
conversion and final receipt construction. Completed F4 history is retained
through certification: lowering a consumed F4 allowance on resume still
reports exhaustion. Node/pair caps bound certificate structure; work and
allocation include failed/repeated attempts. The node allowance also bounds
the unpruned polynomial derivation during traced F4; pruning can make the final
witness smaller. Matrix input records reuse existing roots and have an
additional row-count allowance rather than consuming polynomial-node capacity.

A separate traced F4 pass constructs the forward containment using the same
packed polynomials, pair queue, reducer lookup, symbolic closure and exact
matrix elimination. Shared `RowOp` derivations become polynomial certificate
nodes. Independent tail reductions retain each target's coefficient one, so
restoring its head gives the corresponding full derivation. Original-generator
divisions construct the reverse containment. Final S-pairs are visited in
increasing LCM order: coprime pairs are skipped, a pair with an already
justified chain through some middle element gets a chain entry, and the rest
get division entries when the divisions lie in the checker's native range, with
the step allowance as their fuel (`pairWitnesses (divide := false)` keeps
quotient rows, as kernel-proof producers may prefer), and otherwise sparse
quotient rows from division. A bounded reverse reachability pass
drops unused forward nodes and renumbers the retained shared derivation before
replay. Matrix provenance reserves logical bytes per operation actually recorded,
then polynomial-node construction charges its separately allocated data. Complete
independent `checkBasis` replay precedes success.

`certifyWith` checks the supplied candidate first, before any F4 run: reduced
monic sorted shape, division of every input by the candidate with zero remainder
(the reverse containment), and a zero reduction or criterion for every candidate
S-pair. Division entries are run here too, natively (`pairWitnesses
(confirm := true)`), so a candidate with an S-polynomial that does not reduce
to zero is rejected before F4; replay divides again. Any failure rejects the
candidate. It uses neither the external producer's seed nor its internal
state. These witnesses are retained for the final certificate.

The forward containment, expressing each candidate member in terms of the
inputs, is the one obligation that cannot be read off the candidate. It is an
ideal-membership lifting problem: finding cofactors for `g ∈ ⟨F⟩` needs a
Gröbner basis computation of `⟨F⟩` with cofactor tracking, or an equivalent
solve of a Macaulay system of multiples of `F` at a sufficient degree, which in
general costs no less than F4 itself. The cheapest sound route used here is
traced F4 guided by the candidate. Once its working basis `B` has leading
monomials generating the candidate's, the remaining pair rounds are skipped and
traced interreduction runs directly. Since `⟨B⟩ ⊆ ⟨F⟩ ⊆ ⟨G⟩`, the candidate `G`
is a Gröbner basis and `⟨lm B⟩ ⊇ ⟨lm G⟩`, the leading-term ideals agree and
`⟨B⟩ = ⟨G⟩`. So `B` is already a Gröbner basis and interreduces to `G`. This
skips the trailing rounds whose pairs all reduce to zero, but not the rounds
that discover the basis. The guidance only shortens the traced run: the
canonical comparison with the candidate and complete independent replay still
decide acceptance. Checking an existing supplied complete certificate through
`BasisVerification.verifyWith` does not rerun F4. Rejection and exhaustion never
produce a checked basis.

The traced producer is separate from the fast unchecked candidate route.
Certificate production and final replay are separately charged and reported;
these costs are excluded from existing candidate benchmark claims. Traced
input/pair/interreduction stages retain committed checkpoints. Certificate
assembly and final replay are atomic reservations: resumption keeps the
completed traced candidate and all consumed work, and repeated attempts pay
again. `resumeBasisWith` retains the original input identity through all stages.
Invalid input, rejection, F4 exhaustion, certificate exhaustion and platform
representation limits remain distinct.

The prime-field route retains its current unsigned-32-bit exponent arena.
Canonical inputs beyond that representation return an explicit exponent
representation failure; a larger certificate exponent allowance does not
silently narrow them. Wider representations and more efficient certificate
production remain required.

Verification:

```sh
lake build HexGroebner +HexGroebner.Conformance +HexGroebner.MonomialConformance \
  +HexGroebner.F4Conformance +HexGroebner.DivisionConformance \
  +HexGroebner.DivisionAPIConformance +HexGroebner.MembershipConformance \
  +HexGroebner.BasisReplayConformance +HexGroebner.NormalFormConformance \
  +HexGroebner.TraceConformance +HexGroebner.CertificateProducerConformance \
  +HexGroebner.ProducerConformance \
  +HexGroebner.BasisConformance hexgroebner_emit_fixtures hexgroebner_emit_f4 \
  hexgroebner_emit_division hexgroebner_bench
HEX_LIBRARY_FILTER=HexGroebner bash scripts/ci/run_oracles.sh
lake exe hexgroebner_bench verify
```

The 175 matrix cases independently check row-space equality, reducer subspaces
and derivations with Python exact modular RREF. The oracle also checks every
unscaled independent target remainder and tracks input coefficients to ensure
its derivation contains its own target exactly once and no other target. Native/portable comparisons cover every matrix fixture, both provenance modes,
and a 5000-entry pivot spanning multiple native calls. Primitive tests cover
all coefficient widths, boundary moduli, aliasing and malformed slices. Both
compiled C arithmetic paths have standalone reference checks and sanitizer
coverage. A downstream literal row update reduces in the kernel with no
axioms. Core checks cover malformed
representations, all resource categories, inclusive boundaries, retained failure
counters, scalar/sugar metadata, scan-block extension and 100,000-column sparse
work bounds. Monomial tests force collisions, table growth and both widening
boundaries, check overflow rejection and compare packed ordering with the
lawful Hex orders. Ordinary-kernel byte decoding has an axiom audit.

The literal prime-field example shares Mathlib-free data with an exact
automatic-generation regression check. The emitter also computes and
independently certifies all 567 systems with each scheduling strategy, comparing its accepted basis with fast candidate production. The
indexed API separately certifies supplied candidates, exercises all phase
allowances and resumes sealed computations with their original input identity.

The 567-system F4 corpus has 1134 degree/sugar profiles. Exact problem and basis
equality binds the paired profiles; each unique problem is checked once by
SymPy F5B and,
when available, Singular over
seven primes and three orders. Cases include cyclic-3, Katsura-2, generated
quadratic systems, positive-dimensional systems, nonmonic inputs, raw
cancellation and ordinary characteristic-two polynomials. Oracle rejection
tests cover wrong ideals, missing S-pairs, nonmonic output, wrong orders and
false Boolean-quotient reductions. Core tests also exercise cumulative-state
resumption at every work boundary of the S-pair example, every resource
category, scalar-preserving remainders and sealed checkpoint identities. The
emitter also recomputes all 1134 profiles with batch size one and requires the
same reduced basis. It also compares shared versus separate tail reductions.
Core resume sweeps switch both pair criteria and final-reduction strategy at
every work boundary. Product/chain counters demonstrate criterion use.

The division emitter checks 1,134 ordered divisions against exact SymPy
quotients and remainders over seven fields and three orders, using both
original generator lists and completed bases. Another 154 bounded normal-form
and membership cases use independently replayed basis receipts over `𝔽₂` and
`𝔽₇`. SymPy recomputes the complete reduced bases from their original generators
and checks every normal form and membership outcome. Zero, unit, linear and
nontrivial three-polynomial bases are included. Fixture data excludes work
counters. Core tests sweep every work boundary of a nontrivial division and
of a smaller independent replay, exercise all relevant resource categories
and oversized exponents, and reject malformed division and shared-basis
witnesses. Bounded basis replay agrees with the pure checker on the complete
three-polynomial witness and its malformed-certificate variants. Ordinary
characteristic-two division retains `x² mod (x²+x) = x`.

Lean-bench registrations cover dense elimination with/without provenance,
clustered and spread sparse supports, monomial interning, and fixed cyclic-4,
cyclic-5, cyclic-6 and Katsura-3 F4 calls. Full-system timings are candidate production
through final interreduction; input generation, certification and kernel
checking are excluded. IO-backed input reads prevent cached pure fixed results.
Packed helpers require canonical workspace-owned identifiers and coefficients;
`Polynomial.remainder` operates on unchecked internal divisors and supplies no
certified membership claim. Portable accessors retain checked byte operations and `Nat` indices. Wide gaps
inside an active interval are still scanned. No performance leadership is
claimed from these kernel or candidate measurements.

`HexGroebnerTheory.Refines.computeWith_refines` proves that every candidate of
`computeWith`, on every route, denotes the reference F4 output of `f4_spec`, and
that on the plain route (`route := .f4`) large enough allowances end in a
candidate or a hard representation cap. Complete basis, division and both
membership checkers and soundness proofs are available; standalone pure
predicates have no operational allowance. Primes beyond `ZMod64.Bounds`
(`p ≥ 2^31`) run on the extension route, with a native kernel below `2^62` and
the portable route from `2^62` up. Settling (part 2 of
`computeWith_refines`) on the `.signature` and `.auto` routes remains open.
[#10987](https://github.com/kim-em/hex-dev/issues/10987) tracks the continuing
correctness and finite-field scope requirements. No library phase is claimed.

### Performance on corpus v3

On the 120-input primary split of `f4-fixed-corpus-v3`, single-threaded on
the shared development desktop (AMD EPYC 9R14, Zen 4), Hex meets the
fastest-open-source criterion of
[the contract](../SPEC/Libraries/hex-groebner.md). That criterion is no loss
of solved-instance coverage under matched resource limits, and a
family-balanced geometric mean of Hex/comparator ratios strictly below one
against each fully open-source comparator. Every process ran with 300 s of
CPU, an 8 GiB address space and a 2 GiB cap per output file. Ratios are
Hex/comparator process CPU time on jointly solved inputs.

- Default msolve (signature-based F4), from cactus frame 98 at `main`
  `95e505042` ([per-family table](../reports/bench-results/hexgroebner-cactus.md)):
  - Hex solves 118 inputs, including every input msolve solves; msolve
    solves 114.
  - Family-balanced Hex/msolve is 0.658, and Hex is faster than msolve in
    every family; the closest is noon, at 0.960.
  - On the 42 inputs where msolve takes at least 1 s the ratio is 0.446,
    and Hex is faster than msolve on every one of them.
- Giac 2.1.0, Singular 4.4.1 and Groebner.jl 0.10.12, measured against
  frame 94's Hex at `8ad7fbcca`
  ([report](../reports/bench-results/hexgroebner-comparators-v3.md)):
  - Family-balanced Hex/comparator is 0.143 for Giac, 0.183 for Singular
    and 0.019 for Groebner.jl's whole process (0.162 against its warm
    in-process call).
  - Each of them solves a strict subset of Hex's 118 inputs: Giac 101,
    Singular 80, Groebner.jl 101.

Hex uses more memory than msolve. Its peak resident set exceeds msolve's
on most jointly solved inputs. On the largest ones it is about 2–2.5×
msolve's in the noon, dense-quadratic and kat families: noon10 1.2 GiB
against 0.5 GiB, dense-quadratic13 0.7 GiB against 0.3 GiB, kat14 1.2 GiB
against 0.6 GiB. It is below msolve's on cyclic10 over F₂, triangular150
over F₃₂₀₀₃ and F₂₁₄₇₄₈₃₆₄₇, triangular200 over all three fields, and the
MQ n13/m11 system over F₂.

These results hold only for this corpus, this host and one thread. Both
Hex and msolve fail to solve cyclic10 over F₃₂₀₀₃ and F₂₁₄₇₄₈₃₆₄₇. Plain-F4
msolve and mathicgb were not remeasured on corpus v3. Parallel leadership
and the overall-fastest goal (GamBa, Magma, FGb) are separate claims, and
neither is made here.

Reducer-trie traversal caches node depths and keeps node IDs alone on its stacks.
[Matched allocation measurements](../reports/bench-results/hexgroebner-allocation.md)
retain all successful and unsuccessful variants and their complete samples.

`Limits.gebauerMoller` enables minimal-LCM pair installation and proper-LCM
chain pruning by default. When a newer leading monomial divides an older one,
the older index retires from future pair generation after installation of their
connecting pair obligation. Its polynomial remains available as a reducer and
all existing queued pairs remain. Equal-LCM retirement chains are covered
through the installation-level component of the pair-coverage measure
(`HexGroebnerTheory.Refines.Coverage`).
Set the option to false at the start for the product/resolved-chain reference.
A mid-run change preserves the existing queue and retirements; it does not
reconstruct a fresh reference run. Omitted obligations remain distinct from
completed pairs, and the basis is not deleted or renumbered.
The `pairs` statistic and allowance count considered pairs: retired indices
produce no future pair attempts under GM. [Matched pair-management measurements](../reports/bench-results/hexgroebner-gm.md)
include the small-system regression and full raw samples.
[Retirement measurements](../reports/bench-results/hexgroebner-retirement.md)
retain both tested data structures, per-family regressions and the matched
remaining gap to msolve.

GM installation plans each new element's pairs on transient LCM exponent
vectors (`Native.Install.plan`, a bounded native frame in `ffi/pair_install.h`
with the portable `planReference`): equal-LCM grouping, the product and
retirement tests, the increasing-order sort and the minimal-LCM divisor tests
read only the borrowed exponent arena and the cached support masks. A pair
whose support masks are disjoint, or whose exponent vectors are coprime, is a
product pair: it forms no LCM group and does no LCM work, and all product pairs
of the new element are resolved at once as one bit row of the resolved set
(`PairSet.insertRow`). A new element whose leading monomial an eligible one
divides receives its pairs but does not become eligible and retires nothing.
The queue caches the leading monomials of the eligible indices. Installation
interns no LCM: a queued pair carries its two indices, sugar and priority, and
its LCM degree comes from the plan. Selection interns the LCM of each pair it
pops, before the chain criteria, so pairs left in the queue when the run
stops add no monomials.
Each considered pair charges `2 * (variables + 1)` work units; the product row
charges its length plus a logarithmic set charge, and the sort reservation and
divisor tests keep their earlier charges; LCM interning is charged at
selection. The native
frame admits at most 2^20 pairs and 2^26 pair-exponents; larger or
`nativeMonomials := false` installations use the reference plan, with identical
results and charges ([matched measurements](../reports/bench-results/hexgroebner-install-lcm.md)).
The frame takes a lex, grlex or grevlex order code. Block orders use
`planWith`, the same reference plan with the LCM sort under
`TermOrder.compareExponents`, the exponent-vector form of packed block
comparison; their charges and GM decisions follow the same definition.
Planning covers only the pairs the remaining pair and work allowances can
reach, so an exhausted installation does not first plan the whole frame.
The interned LCMs of popped pairs still count against
`monomials` and `packedBytes`; a GM run can exhaust an allowance that suffices
for the reference route. Native execution, pair criteria, final reduction and batch-cap controls
may change on resume; allowances remain absolute cumulative bounds. Scheduling
is fixed when the computation starts and retained by its sealed continuations.

Scheduling timing evidence currently covers grevlex only; relative lex/grlex
performance remains unmeasured. All three orders have independent correctness
coverage with both strategies.

`Limits.scheduling` defaults to `.degree`, selecting the actual critical-pair
LCM total degree; `.sugar` selects the propagated sugar degree. Both use stable
basis-index ties and process a whole priority class in batches of at most
`batchSize` pairs, except that a batch following one of the same priority takes
the rest of the class while at most `batchProbe` thousandths (default 500) of
the pairs it pops are pruned. Over GF(2), or when the rows of the last
Macaulay matrix averaged at most `sparseTerms` (default 256) terms, a class's first batch takes the
whole class, so each class is one round, as in msolve: elimination is then
cheap next to the reducer rows a split class forms twice. After a denser
matrix the first batch stops at `batchSize`, so its elements can prune the rest
of the class. A new
inhomogeneous pair may have lower degree than an earlier batch. Sugar remains
separate propagated metadata under both strategies.
[Matched scheduling measurements](../reports/bench-results/hexgroebner-scheduling.md)
retain work reductions, timing regressions and all samples. Pair coverage, final
interreduction and independent certification remain required.

The default batch cap is 1024; `Limits.batchSize` permits smaller or
larger caps. Degree/sugar boundaries still separate batches, and all nested
matrix/memory/work allowances remain in force. The retained
[batch comparisons](../reports/bench-results/hexgroebner-batches.md) explain the
choice and include failures, full output comparisons and variability.

Candidates report the batch cap and implementation controls supplied at
completion; earlier resumed stages may have used different controls. The
reported scheduling strategy is the original retained choice. Checked results
record that choice in `history.scheduling`.
`Statistics.largestBatch` records the largest selected pair batch, while
`peakMatrixRows` and `peakMatrixEntries` record maximum rows and logical
validated input-plus-output entries of one matrix call, including failed calls.
These are matrix-size counters, separate from process peak RSS and cumulative
matrix work.


`Limits.certifiedExit` (default `true`) enables the certified early exit of
plain F4. A `.pairs` step whose basis has grown since the last attempt first
runs `Exit.attempt`. When the leading monomials leave a finite staircase `B`
of `N ≤ 2048` monomials and at least `8 N` pairs are pending, an untrusted
search (`HexGroebner.ExitSearch`) reduces the border monomials of `B` by the
current basis, applies Berlekamp–Massey to a random projection of the Krylov
sequence of the multiplication by the last variable, and proposes a modulus
`χ ∈ 𝔽_p[t]` of degree `N`, a point `q` and a linear form `ℓ` with `f(q) ≡ 0`
modulo `χ` for every input generator and `ℓ(q) ≡ t`. `Exit.check` tests the
staircase cover and the congruences. An accepted witness gives a surjection
`R/I → 𝔽_p[t]/(χ)`, so `dim R/I ≥ N`, while the staircase gives `dim R/I ≤ N`:
the basis is a Gröbner basis, the pending pairs are dropped and final
interreduction follows (`HexGroebnerTheory.Refines.Exit.groebner_of_check`).
The argument holds for every `χ`; a failed search continues with the round.
The output is the same either way; only the statistics differ. The search and
the check are charged as work, and their verdict depends only on the arena,
the support scratch and the flags. Signature-based F4 does not attempt the
exit; on the default route it applies after a handover to plain F4.
Two kernels of the exit (`HexGroebner.ExitKernel`) are pure Lean references
with C implementations in `ffi/exit_kernels.c`, linked by
`HexGroebnerExitNative`: `Exit.mulReduce`, each plan product reduced modulo
`χ`, which the check trusts to match its reference, and, used only by the
search, `Exit.krylov` (the Krylov sequences on densified border forms),
`Exit.heads` (the polynomial parts of their generating series) and
`Exit.invert` (inverses modulo `χ` and `t^N`, by the extended Euclidean
algorithm). Dot products use 16-bit words for `p ≤ 2^15` and split 64-bit
accumulators otherwise. The selftest `ffi/exit_kernels_selftest.c` (run by
`check_groebner_rows.sh`, with and without AVX2) compares each kernel with a
transcription of its reference, the
mutants of `scripts/bench/groebner_exit_mutants.py` must each fail it, and
`conformance/HexGroebner/ExitConformance.lean` compares them with the Lean
references.
Each group uses its sparsest participating face as a known reducer and retains
every other face once as a target. Symbolic closure preserves those pivots;
certificate production records fresh basis multiples before matrix operations.
Selected S-polynomial identities remain in the resulting row span, including
disconnected same-LCM pair components. Final certification independently checks
the complete reduced-basis contract. See the retained
[multiplied-row measurements](../reports/bench-results/hexgroebner-pair-rows.md).

## Block orders and elimination

`TermOrder.block blocks rest` is the product order of consecutive variable
blocks. `blocks` lists `(component, size)` pairs from variable `0`, most
significant first, and `rest` orders every remaining variable, so coverage is
complete by construction. Blocks are clipped to the arity; a block past it is
empty. The constructor requires `validBlocks`: at least one block, each of
positive size (checked by `decide` for literals and by `TermOrder.ofName?`).
A comparison therefore visits at most one block per variable, so packed and
certificate comparisons cost `O(arity)` whatever the descriptors, within a
constant factor of the per-comparison work reserved by sorting and certificate
replay. Each component is `lex`, `grlex` or `grevlex` on its block, and the first block on
which two monomials differ decides. The comparator is
`compareLex (Mono.onBlock start (min size (n - start)) cmp) …` from
[`HexMvPoly.BlockOrder`](../HexMvPoly/BlockOrder.lean), whose
`IsMonomialOrder` instance is proved there (a single block is a monomial
preorder; its lexicographic product with a monomial order is a monomial
order). Interchange names list the blocks and the remaining component:
`block [(.grevlex, k)] .grevlex` is `grevlex(k),grevlex`, Singular's
`(dp(k),dp(n-k))` and msolve's elimination order. Packed comparison of block
orders uses the portable coordinate loops of `TermOrder.compareBlocksOn`,
shared with the exponent-vector comparison of the installation plan; like the packed lex, grlex and
grevlex comparisons, it is checked against the mathematical comparator by
`MonomialConformance` rather than proved. Certificate replay consumes the
exponent lists block by block, proved equal to the same comparator in
`HexGroebnerTheory.Certificate.compare_eq`.

A leading block eliminates its variables. `TermOrder.freeOf_of_block` states
that a monomial not above a monomial free of the first block is free of it,
and `HexGroebnerTheory.freeOf_support_of_degree` transports this to Mathlib:
every monomial of `f` is free of the block once the ordered degree of `f` is.
Hence the reduced basis polynomials free of the first block's variables are
the reduced basis of the elimination ideal `I ∩ K[remaining variables]`.
Implicitizing `(t², t³)` eliminates `t`:

```lean
def implicit : Hex.Groebner.ComputeResult :=
  Hex.Groebner.computeWith ⟨field, 3, .block [(.grevlex, 1)] .grevlex⟩ {} #[
    #[⟨#[0, 1, 0], 1⟩, ⟨#[2, 0, 0], 6⟩],   -- x - t²
    #[⟨#[0, 0, 1], 1⟩, ⟨#[3, 0, 0], 6⟩]]   -- y - t³
```

The candidate basis meets `𝔽₇[x, y]` in exactly `x³ - y²`, checked by
`F4Conformance`; `f4.jsonl` carries this system and every fixture system in
`grevlex(1),grevlex`, `lex(1),grlex` and `lex(1),grlex(1),grevlex`, compared
with SymPy's `ProductOrder` and, when available, Singular product orderings.
The four-variable `elimination-4` system has a three-variable tail block in
which the grlex and grevlex reduced bases differ, so the fixtures distinguish
Singular's `Dp` and `dp` blocks. `division.jsonl` also covers
`grevlex(1),grevlex`.

## Signature-based F4

`Limits.route := .signature` selects signature-based F4
(`HexGroebner/Signature/`) for degree reverse lexicographic order over primes
`2 < p < 2^31` without handover, for testing; other contexts return
`.invalid .route`. `Limits.route := .auto` runs the same route under a handover
policy, and runs plain F4 at once on other contexts (handover `.context`). The
default route is `.auto`; on the four-arm route campaign
(`reports/bench-results/hexgroebner-route-campaign.md`) it is family-balanced
0.939 of `.f4` in wall time and 0.937 in CPU time, with no coverage loss. Part (1) of `computeWith_refines`
(`HexGroebnerTheory`), output correctness, covers every route, including
`.auto`; part (2), settling under large allowances, covers only
`route := .f4`. The route and the labelled phase's batch size are
fixed when a computation starts: resuming with a different route is
`ComputeError.route`, and the resuming limits' batch size is ignored in the
labelled phase.

The handover policy follows msolve's `sg_hand_over` (`src/neogb/sigf4.c`,
037477e3). A handover discards the labelled state and, as msolve does, restarts
plain F4 from the input in reduced row echelon form, as the signature route
computed it before sorting it into the indexed generators, within the remaining
allowances, charging the abandoned work. The handover
checkpoint carries the indexed generators until plain F4 has installed their
pairs, in one atomic step, so the input elimination is not repeated.
`Signature.F4.handover` states the gate; its counters are summed over a degree
class (the rounds that take one selection degree's pending signatures, a single
round unless the batch size caps it):

| reason | test |
|---|---|
| `dense` | before elimination: at least 1000 signature rows and 10% of row-column positions nonzero |
| `work` | elimination stops once a class's multiply-adds exceed 24 times those of the previous class that built a matrix, and `2^27` |
| `early` | first class with Schreyer-minus-lead degree 2: at least 25 new elements and zero reductions under 25% of them, or over 60% divisible |
| `gap` | first class with degree gap 4: zero reductions under half the new elements, or over 60% divisible |
| `outgrown` | at least 5 new elements, at least 80% divisible |
| `divisible` | at least 50 new elements, zero reductions under 25% of them, at least 30% divisible (Hex only) |
| `pairs` | the new elements' pairs `n·old + n(n−1)/2` at least 1000 and at least `⌊3w/2⌋` for the class's multiply-adds `w` |

A new element is divisible when an element older than its class has a leading
monomial dividing its own. Multiply-adds follow the charging rule of msolve's
`nsubs` in its single-threaded deterministic elimination (`-t 1`, default
linear algebra): for each pivot applied in elimination, its entries, leading
entry included, times the rows applying it (`Native.Signature.Step.subs`); a
band row reduced by an earlier row of its band is not charged. As in msolve, the
bound is tested before each row, a band being charged at its first row. A class
whose selected rows are all consumed without a matrix leaves the previous
class's count in place, as msolve's `sg_round` returns before counting a round
without rows. The counts can still differ from msolve's where the matrices do:
the two group rows into bands differently.
Two points differ from msolve:
- the counters span a degree class, which is msolve's round when the batch size
  does not cap it;
- the `divisible` test is Hex's own. On the corpus inputs, each traced to
  completion or for 60 s, it hands over cyclic and reimer systems some degree
  classes before msolve's tests do, and it does not fire on kat,
  dense-quadratic, noon or minrank, which msolve keeps in signature mode. The
  signature rounds it saves cost more in Hex than in msolve.
  `scripts/ci/check_groebner_handover.py` checks that it does not fire on the
  held-out kat16 and kat17, where msolve hands over on `work`.

Before the first round, `Signature.F4.direct` hands the reduced row echelon
generators to plain F4 without building labelled state, with handover round 0:

| reason | test |
|---|---|
| `binomial` | every generator has at most two terms |
| `coprime` | the generators' leading monomials are pairwise coprime |

In a binomial ideal every S-polynomial of two binomials, and every
cancellation of a term of a binomial by a multiple of another, is again a
binomial, so plain F4's rows stay narrow and its zero reductions are cheap;
the `binomial` test is a performance heuristic on that ground, not a claim
that signature criteria save nothing. Generators with pairwise coprime leading
monomials already form a Gröbner basis, and plain F4's product criterion
discards every pair. Neither test has a threshold. msolve 037477e3 has no
binomial or coprime test before its first round. On the corpus at `-g 2 -t 1`,
msolve hands over in its first two rounds on triangular8, triangular10 and
positive-dimensional 9 to 11; it completes triangular6 and positive-dimensional
6 to 8 in signature mode, and sparse-structured in signature mode without a
round.

Carrying labelled elements into plain F4 at a handover did not pay in a
measured experiment. Plain F4 was started from the reduced input together with
the labelled elements committed before the round that triggered the handover,
either appended as they are or brought to reduced row echelon form with the
input. On cyclic7 (handover at round 11), plain F4 still ran all of its rounds,
with 91199 or 90313 pairs against 89712 and 2122 or 2136 zero reductions
against 2064, in 1.00 or 1.03 times the time; on reimer6 and eco11 the times
were within 2%. The carried elements turn pairs plain F4 must still form into
zero reductions rather than removing them, because plain F4's pair coverage
does not use signatures.

A labelled phase that still has pending signatures after
`Signature.F4.roundCap` committed rounds stops before charging another round.
`.auto` hands over with reason `rounds`, numbered as the next round
`roundCap + 1`, which is neither run nor charged, and
`.signature`, which cannot hand over, fails with `ComputeError.route`, as on an
unsupported context. The cap is a constant, independent of the input and of
every allowance, so resumption cannot pass it. It is the fallback that bounds
the labelled phase for a termination proof of `.auto`. Whether a run reaches it
depends on the batch size: on the 126 corpus inputs, run for at most 300 s,
labelled phases took at most 42 rounds at the default batch size (207 on a
`.signature` run stopped at 300 s) and 18520 at batch size 1 (19907 stopped),
against a cap of `10⁶`. The `roundCap` docstring lists the runs.

`Statistics.signature.handover` and `handoverRound` record the reason and the
committed labelled round that ended the phase.

Input generators are brought to reduced row echelon form and sorted by
increasing leading monomial; they are the indexed generators `fᵢ` with
signatures `eᵢ`. A signature `t·eᵢ` is stored as its index and multiplier with a
cached Schreyer monomial `t·lm(fᵢ)`, in packed `UInt32` buffers. Signatures
compare in the Schreyer order (Schreyer monomials in grevlex, then indices).
Each element carries the rank of its sig-lead ratio class, assigned by binary
search with renumbering charged to the work allowance.

Syzygy signatures are kept as one minimal set per index: principal syzygies
of every new element against every generator (for generators, their Koszul
syzygies), coprime regular pairs and rows reduced to zero. Each new element is
paired with every earlier element; equal-ratio pairs are not formed, and a pair
signature divisible by a syzygy signature of its index is discarded. Rounds take
the pending signatures of least Schreyer degree, as an increasing-signature
prefix of at most `batchSize` distinct signatures, with every pending copy,
when the batch size caps the degree class. A pending signature stays a packed
exponent vector until it is selected; a class taken whole is screened natively
for the syzygy criterion and repeats first, so only the signatures that yield a
row are interned. A signature yields one row
`a·g` for the element of largest ratio whose signature divides it (rewrite
criterion). As in msolve's `sg_round`, the 1-singular rule then consumes a
signature without a row when no element of smaller ratio than its rewriter has
a leading monomial dividing the row's leading monomial; a round whose selected
signatures all go this way builds no matrix. Symbolic preprocessing adds for
each monomial one reducer row, the multiple of the element of least ratio whose
leading monomial divides it, unless its signature is not below the largest
signature of a retained row. Rows are sorted by
signature, and reduced in that order by `SymbolicMatrix.ordered`: a reducer
row whose leading column is free is installed as a pivot, unreduced; a selected
row is always reduced, in leading and tail terms, by the pivots of earlier rows,
and so is a reducer row whose leading column is taken. A reducer row repeating
an earlier row's signature is only a pivot. Each row carries its mode in a byte
passed to `Native.Signature.step`, which reduces runs of up to 32 rows over an
odd prime below `2^16` (in UInt16 lanes), and 16 otherwise (in u32 lanes), as a
band, as msolve does: a band row's entries at the leading columns of earlier
band rows are cancelled lazily, so the remainders, which are unique modulo
pivots of distinct leading columns, equal row-by-row reduction. A run of one
row is reduced in a contiguous dense row instead. Little-endian 32-bit rows are
read in place; an installed row's output reuses its input columns, and its
input values when it is monic.
Each call does at most `2^40` units of work plus one band. Syzygy tests,
pair installation and reducer lookup are native scans over 64-bit divisibility
masks, eight masks at a time (AVX-512 where available), with full divisibility
checked on a mask hit (`HexGroebner/NativeSignature.lean`, `ffi/signature.h`);
each has a portable reference with the same results and work. A reducer lookup
builds the lead vectors and masks only as far as its scans reach, so a single
query, such as a selected signature's 1-singular test, does not convert the
leads after the divisor it finds. Contexts beyond the native
bounds (more than 4096 variables, more than `2^20` columns) run the portable
cores. Syzygy queries are `u64` vectors, so a signature with an exponent above
`2^32 - 1` is tested before it would need to be represented. Reducer lookup
has two representation limits, which no allowance raises: a lead table holds at
most `2^24` distinct leading monomials, and a labelled basis with more returns
`.representation .index`; and preprocessing queries the table in waves of at most
`2^24` monomials, which does not change the reducer of any monomial. A reducer row whose leading column was free gives no
new element; every other row that does not reduce to zero does. The labelled
basis then goes through plain F4's final minimisation and interreduction.

The result is an unchecked candidate. Signatures are untrusted producer data:
`certifyWith` checks the candidate without reading them. No termination or
completeness claim is made for the route. `Statistics.route` and
`Statistics.signature` record the route and the counts of pairs, signatures,
syzygies, rewritten and 1-singular signatures, rows and zero reductions.
`scripts/bench/groebner_signature_check.py` compares complete bases with plain
F4 and Singular on driver inputs. The
[first-slice measurements](../reports/bench-results/hexgroebner-signature.md)
compare zero reductions, matrix sizes and candidate time with plain F4 and
default msolve; the
[native-frame measurements](../reports/bench-results/hexgroebner-signature-native.md)
compare this route's native frames with the first slice and msolve, the
[elimination measurements](../reports/bench-results/hexgroebner-signature-elimination.md)
the elimination and decoding changes after them, the
[handover measurements](../reports/bench-results/hexgroebner-signature-handover.md)
compare `auto` with plain and signature-only F4 over the corpus, and the
[restart measurements](../reports/bench-results/hexgroebner-signature-restart.md)
cover the restart, the `divisible` test, the batch limit and F₂ pivots. The
[1-singular measurements](../reports/bench-results/hexgroebner-signature-singular.md)
compare rows per round with msolve after the 1-singular rule moved before
preprocessing.

## Standalone candidate computation

`lake build hexgroebner_compute hexgroebner_compute_full` builds a JSON driver from
`bench/HexGroebner/Driver` and an otherwise identical full-initialization reference.
The default uses the SDK's internal `libinitialize_minimal` archive only on the
pinned compiler revision `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`, when present.
Other compiler revisions or missing archives use ordinary initialization, which
links all of libLean into the driver and costs tens of milliseconds of startup.
CI checks the actual linked initializer as well as complete output agreement,
and fails on any other compiler revision until the pin is reviewed and moved.
The dedicated driver never elaborates Lean source or invokes its interpreter.
Its import closure must also initialize every module reachable through
extern/export calls; ordinary imports alone do not guarantee that condition.
These restrictions require review when extending the driver. Benchmark and
kernel replay executables keep their own initialization contracts.

For example, save this input as `input.json`:

```json
{"p":7,"variables":2,"order":"grevlex","generators":[[[[2,0],1],[[0,1],6]],[[[1,1],1],[[0,0],6]]]}
```

Run `.lake/build/bin/hexgroebner_compute input.json`. Terms are
`[exponents, coefficient]`; coefficients must lie in `[0,p)` and exponent-vector
lengths must equal `variables`. Orders are `lex`, `grlex` and `grevlex`. Field
bounds are checked before primality testing. The usual canonicalization and
zero/unit-ideal conventions apply, including ordinary polynomial semantics at
characteristic two.

Successful output has `kind: "unchecked_candidate"`, explicit field/order
metadata, `scheduling: "degree"` or `"sugar"`, the complete candidate basis and cumulative statistics. It is not a
checked basis receipt. Use `certifyWith` or `basisWith` for checked results.
Consumers must compare parsed JSON values: object field order and whitespace
are not part of the output contract. The driver emits `basis` after its metadata.
Malformed input, exhausted allowances, representation exhaustion and internal
matrix failures have distinct kinds: exit 2 is invalid input, 3 exhaustion,
4 representation exhaustion and 5 an internal matrix error. Uncaught IO failures
(such as a broken output stream) use the ordinary Lean process error exit, 1.
Only `kind` is a stable machine-readable discriminator; `message` is diagnostic
text. On handled failure, no partial basis is
reported as a completed candidate. The driver does not serialize resumable
states; the library APIs retain that facility.

`--help` lists options; options precede the input filename.
`--scheduling degree` is the default; `--scheduling sugar` selects sugar batches of plain F4, which under the default route applies only after a handover (or on a context signature-based F4 does not support).
`--route auto` (signature-based F4 with handover) is the default; `--route f4` selects plain F4 and `--route signature` signature-based F4 without handover. The statistics JSON reports `signature.handover` and `signature.handoverRound`.
`--certified-exit false` disables the certified early exit of plain F4.
`--basis` and `--variables` adjust their corresponding bounds.
`--batch-size 0` selects the effective minimum batch size one. `--batch-probe N`
sets `Limits.batchProbe` (default 500); `--batch-probe 0` makes `--batch-size` a
hard cap on every batch. Allowances are the same absolute cumulative
`Limits` used by `computeWith`; for example `--work 1000000000` raises the work
cap. Input parsing and filesystem work lie outside those computation counters.
The deterministic driver returns random state zero without sampling.
`candidateNanos` times `resumeBasis`, which ends at the internal reduced basis,
then `chargeCandidate`, the decoding charges of `decodeCandidate`, and then the
encoding of each basis member to interchange text with
`ResumeState.encodeMember`, summed over the members; input parsing and writing
the output lie outside it. The driver writes each member's text as soon as it is
encoded, so it holds neither interchange polynomials nor the whole basis text,
and `candidateNanos` is the last field of the response. `--basis-nanos` adds
`basisNanos`, the first part alone.
`hexgroebner_compute_full` accepts the same inputs and options, providing a
reference for initialization and full-output comparisons.
Freeze a staged build with `python3 scripts/bench/groebner_freeze.py output-dir`.
Matched development sweeps use `scripts/bench/groebner_cli_measure.py`; its help
requires that frozen binary/source manifest, a suite and explicit output directory.
msolve comparisons require its `.libs/msolve` ELF and a clean source tree.
It retains raw samples and inputs, checks full outputs and applies no timing gate.

Import `HexGroebnerStateNative` to use the matrix continuation separately.
`MatrixState` provides an owned continuation for untraced matrix elimination.
`start` fixes the field, inputs, column map and resource limits. `advance`
returns an exact paused state or a terminal result; its phase count is bounded
by the matrix shape. Saved snapshots and input buffers remain immutable.
The 64-bit native frame admits up to 65,536 columns and input rows; other
shapes use ordinary Lean scheduling with bounded native scan/gather. The
scalar `advancePortable` is independent of those kernels. `advance_spec`
relates their Lean models; agreement with C is a tested native obligation.

The continuation has a separate native carrier. Untraced F4 matrix calls retain
the small bounded bulk frame. When it declines, calls within the native
scheduler's 65,536-column/input-row limits use the continuation; larger frames
retain the reference's bounded native scan/gather kernels.
`MatrixState.finish_reference` proves that completion returns exactly the
`Elimination.reference` result and counters for every input, budget, quantum and
provider choice. Import `HexGroebner.EliminationDispatchProof` for
`Elimination.run_spec`, which covers production dispatch without adding proof
modules to the executable import graph.
Conformance compares complete rows, metadata, intermediate states and charged
counters. `finishState_done` proves that the shape-based allowance suffices for
terminal completion, including suspended scan/gather states. Per-row scan/gather
quantum exhaustion can still produce `rowUpdate`; these quantum counts and
error boundaries match the reference, and neither implementation currently has
a proof excluding that error on validated inputs. Standalone matrix kernel
benchmarks make no full-system performance claim.

Terminal continuations retain their workspace for inspection of exact phase
state and charged prefixes. `finishState` returns this terminal state with its
workspace attached; `finishWith` extracts the result and statistics and releases
the state. Manual drivers should drop terminal-state references after extracting
the result.
The build-time `MatrixLayout` conformance check compares the listed matrix records and tags with the layout table mirrored
from `matrix_state.c`, including field names, object slots, scalar offsets
and same-type swaps.

Within the admitted 64-bit geometry, native validation admits at most
`columns+1` entries per phase, bounding charge amounts as well as reads and preserves the first error's row/entry indices
and resource prefix. Larger well-shaped rows use the checked Lean phase.
Malformed packed lengths fail before the entry loop. `validate_ok` and
`validate_error` state the corresponding successful and failed Lean model
transitions; agreement with C is checked by native conformance.

The admitted native workspace phase charges packed bytes and work before
allocating its zeroed dense and slot buffers. At most 524,288 bytes are
allocated for the admitted column/width geometry. Exhaustion retains the
exact charged prefix and leaves the previous buffers unchanged.
Every Lean workspace phase in `advanceKernels` or the exported `next` uses
`Matrix.zerosWith` for each buffer: a native zeroing call admits at most one MiB, with larger buffers falling
back to portable initialization. Address and cumulative byte/work checks precede
both allocations. `advancePortable` retains independent scalar initialization.
[Wide-frame measurements](../reports/bench-results/hexgroebner-workspace-zero.md)
report the effect separately from full-system F4 timings.

`MatrixValidation.validateFrom_zero` equates combined-cursor validation with the
reference's reducer-then-target loops, including first errors and charged
prefixes. `Native.Scan.untraced_events` proves that an untraced scalar scan produces
no derivation events. `State.valid` combines workspace geometry and the
terminal-result invariant, preserved by `next_valid`, `advance_valid` and
`finishState_valid`. `finishState_result` guarantees a stored success or error,
excluding the empty-result fallback. `finishState_schedule` proves exact whole-state
agreement for arbitrary completion quanta and either provider's Lean definition;
`finishState_resume` proves exact agreement after arbitrary bounded suspension.
`advance_one` identifies single-phase calls, and `finishState_next` supplies their
resumption corollary. Native C agreement remains separately audited and tested.
Equivalence with `Elimination.reference` remains required before integration.
Excluding per-row quantum exhaustion on validated inputs is a separate proof
obligation shared with the reference.
