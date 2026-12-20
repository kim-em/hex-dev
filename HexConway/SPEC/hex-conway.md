# hex-conway (verified imported Conway polynomials)

HexConway is a Mathlib-free library of imported Conway polynomials. It depends
on HexBerlekamp for Rabin soundness and HexPrimality for factor-prime
certificates. Coefficients come from Lübeck's table. The proofs here establish
irreducibility, primitivity, and compatibility. `HexConway.Order` defines
Conway's order and the predicate `IsConway`; the Mathlib companion
`HexGFqTheory.Minimality` proves `IsConway` for every supported entry,
including lexicographic minimality, by replaying the rejection certificates
checked by `HexConway.Reject` (see [§Minimality](#minimality)).

## Verified scope

The exact supported pairs are committed in `scripts/conway/scope.json` and
exported as `Hex.Conway.supportedPairs`. The README lists the concrete coverage.
Every advertised entry must have all of the following:

- a prime characteristic within the `ZMod64` bounds;
- a monic polynomial of the degree specified by its lookup key;
- a kernel-checked Rabin irreducibility certificate;
- primitivity of the quotient's distinguished generator;
- compatibility with every supported positive proper-divisor degree.

The scope must preserve existing supported pairs and be closed under positive
degree divisors. A coefficient row in the source cache is not verified library
coverage. Nonrectangular scopes must be described by their exact pairs or by
ranges with explicit exceptions. Prefer broad low-degree coverage and useful
depth in small characteristic over adding degree-one entries alone.

`luebeckConwayPolynomial? p n` returns `none` outside this scope. A
`SupportedEntry p n` packages a successful lookup, its polynomial and a
characteristic-primality witness. `conwayPoly` recovers the selected modulus;
`conwayPoly_monic`, `conwayPoly_nonconstant`, `conwayPoly_irreducible` and
`luebeckConwayPolynomial?_degree_eq` provide the field-construction facts.

## Rebuild budget

The ceiling is **300 seconds for a clean rebuild of Conway-specific code and
proofs with dependencies already built**. Measure `lake build HexConway`,
including coefficient tables, polynomial literals, supported-entry APIs,
irreducibility, primitivity, compatibility, regeneration tools, and the
library's normal Lean and C outputs. Remove every Conway output before each
run; do not restore those outputs from a build cache. Retain dependency caches.

Use the shared measurement host, a fixed Lean version, and fixed
parallelism. The report must identify the command, thread settings,
generated-module scheduling, and source hashes. Run the baseline and
candidate scopes at least three times; the accepted scope must remain below
the ceiling in all three runs. Record
wall time, per-module costs, peak memory and generated artifact sizes. Measure
additional `HexGFqTheory` rebuild costs separately, including generator-order
specializations and the subfield bridge. Record CI timings as additional
observations, not as a substitute for controlled runs on the shared
measurement host.

`scripts/conway/measure.py` removes the Conway output directories, disables
Lake's remote build cache and records these measurements using only the
Python standard library. The kernel-reported maximum child RSS and the
sampled aggregate process-tree RSS have distinct labels.
Capped runs are lower bounds on an unfinished rebuild, not successful checks.
Compare an added entry together with its missing divisor dependencies and all
new compatibility obligations. Keep compiled runtime measurements distinct
from elaboration and kernel replay.

The initial expansion envelope is degrees 1–32 at characteristic 2, 1–16 at
3, 5 and 7, 1–8 at the other primes below 100, and 1–4 at primes between 100
and 1000. Also assess binary degrees 64 and 128 with their divisor dependencies.
Record unavailable source entries explicitly. If this envelope fits comfortably,
continue expanding; if it exceeds the ceiling, profile expensive cases and
improve verification before selecting a smaller scope. Generated modules may
be sharded. CI keeps the repository's existing single-job convention.

## Deterministic generation and provenance

`scripts/conway/import_source.py` is the explicit network step. It imports
`scripts/conway/candidates.json` from Lübeck's `CPimport.txt`, recording the
source URL, source-file SHA-256, ascending coefficient lists, and unavailable
requested pairs. Ordinary builds neither fetch coefficients nor search for
factorizations or certificates.

`scripts/conway/generate.py` reads that committed input and the exact scope.
With the pinned Python dependency in `scripts/conway/requirements.txt`, it
emits the coefficient dispatcher, literals, supported entries, Rabin
certificates, prime-factor certificates, primitivity facts, every required
compatibility fact, generator-order and subfield-embedding specializations, and the runtime verification
driver. It also emits `HexGFq.CommittedEntry` instances for the same scope.
`--check` checks deterministic regeneration without changing the tree.
The generator rejects missing divisor entries and loss of baseline coverage.
Its arithmetic and searches are untrusted preparation: the generated Lean
proofs must still pass the verified checkers.

The shared `scripts/oracle/luebeck_conway_cache.json` continues to supply the
integer-factorization corpus. The expansion inputs are separate so that changing
verified Conway coverage does not silently change that corpus. The preflight
checks agreement wherever the two caches overlap. Source conformance compares
all supported entries against the pinned expansion input, and optionally
against the `conway-polynomials` package.

The older `rebuild_luebeckConwayPolynomial?` and `#conway_entry_source` commands
remain available for inspecting coefficient and Tier 1 source generation. The
complete regeneration path is the Python generator; neither Lean command runs
implicitly during a build.

## Certificate replay

`HexConway.Power` supplies structural square-and-multiply and structural Horner
composition. Their equality theorems identify them with the existing polynomial
operations. Binary powers avoid work linear in the characteristic. Structural
composition avoids entering a packed implementation that the kernel cannot
reduce; a proved compiler rewrite retains the optimized runtime dispatcher.

Rabin certificates contain the Frobenius chain and Bezout witnesses. The
binary checker is proved equal to the existing incremental Rabin checker,
whose soundness yields irreducibility. There is no new trust assumption.

Primitivity validates a factorization of `N = p^n - 1`, computes the full and
prime-divided exponents directly, and verifies
`α^N = 1` and `α^(N/q) ≠ 1` for every factor prime `q`. A factor-primality proof
is shared across all entries using that prime. Factors below 100000 use bounded
trial division. Larger factors use `Hex.Nat.checkPockArith` with separately
proved child primes through `Hex.Nat.prime_of_pocklington`. Child proofs are
shared in increasing-prime order, so the same table leaf or child certificate
is not repeatedly normalized in different parents. In `GF(2)`,
`N = 1`: an empty factor list and `α^1 = 1` explicitly certify the trivial
multiplicative group.

For compatibility, when `0 < m` and `m ∣ n`, the norm

```
α ^ ((p^n - 1) / (p^m - 1))
```

must be a root of `C(p, m)`. `normX_eq_pow` and `subfieldGen_eq_norm` connect
the executable product of Frobenius images with this exponent.
`eval_conwayPoly_subfieldGen_eq_zero` promotes the checked composition to
vanishing in the quotient. Generated `compat_p_m_n` proofs cover every proper
divisor obligation; `not_compatible_11_4_6` remains a negative control.

`HexGFqTheory` transports primitivity to `orderOf_gen_p_n` and constructs
`conwayEmbed`, the ring homomorphism sending the smaller generator to the
specified norm in the larger field. These bridges do not replace any
Conway-side certificate replay.

No `native_decide`, new axioms, or unfinished proofs are permitted in completed
certificates.

## Minimality

### Order and predicate

`HexConway.Order` formalizes Lübeck's order on monic degree-`n` polynomials:
the coefficient of `x^i` is multiplied by `(-1)^(n-i)`, read in `[0, p)`, and
the resulting digits are compared from `x^(n-1)` down to `x^0`. `rank n g`
reads these digits as a base-`p` number and `ofRank p n k` is the polynomial
at position `k`, so the order is the order of `Nat`.

`Admissible p n lower g` states every Conway condition except minimality:
`g` is monic of degree `n`, irreducible, primitive, and for every proper
divisor `m` of `n` compatible with some `c` satisfying `lower m c`.
`IsConway p n g` requires `Admissible p n (below p n) g`, where
`below p n m c` is `IsConway p m c` for `m < n`, and that no admissible
polynomial has smaller rank. The divisor choices are therefore Conway
polynomials themselves; an arbitrary compatible family does not qualify.
`IsConway` determines `g` (`IsConway.unique`).

### Rejection certificates

Every candidate of smaller rank than `C(p, n)` that could be admissible gets
a code naming a reason it is not admissible. `HexConway.Reject` replays the
codes with Kronecker-packed `Nat` arithmetic (`HexConway.Packed`):
coefficients are digits of width `W` in a single natural number, products are
single `Nat.mul` calls, and reduction modulo `p` and modulo the candidate is
Barrett reduction on whole packed numbers. The kernel's GMP acceleration of
`Nat` operations makes each candidate cost about a millisecond. The codes are:

- a root `a` (degree at least two), so the candidate is reducible;
- two packed nonconstant factors whose product reduces to the candidate;
- a prime `q` with `x^((p^n - 1) / q) = 1`, so `x` is not primitive;
- in degree one, `x^(p - 1) ≠ 1`;
- a divisor entry `(m, r)` whose polynomial does not vanish at
  `x^((p^n - 1) / (p^m - 1))`, so the candidate is not compatible with the
  Conway polynomial `C(p, m)`.

A wrong code makes the checker return `false`; the generator is untrusted.
Negative controls `not_checkOne_5_2` and `not_checkOne_5_4` check that codes
neither reject a Conway polynomial nor transfer to another candidate.

Only candidates with the constant coefficient forced by compatibility with
`C(p, 1)` are enumerated. The finite-field norm of the class of `x` is both
`(-1)^n g(0)` and `x^((p^n - 1) / (p - 1))`, and compatibility with
`C(p, 1) = x - a` makes the latter `a`. So for `n ≥ 2` every admissible
polynomial has rank `≡ rank C(p, 1)` modulo `p`
(`HexGFqTheory.Minimality.rank_mod_of_admissible`), and only every `p`-th rank
needs a code. In degree one, every smaller rank is checked.

### Soundness and API

`HexGFqTheory.Minimality` proves the packed arithmetic correct against Mathlib
polynomials, proves that each accepted code refutes admissibility
(`checkRange_sound`), and assembles `IsConway` from the committed entry's
primitivity and compatibility certificates and the refutation of all earlier
candidates (`isConway_of_refuted`). The generated theorems are

```
theorem HexGFqTheory.isConway_p_n :
    IsConway p n (conwayPoly p n supportedEntry_p_n)
```

for every supported pair. They use the divisor theorems `isConway_p_m`, so the
minimality scope must be closed under positive divisors.

### Generation and scope

`scripts/conway/minimality.py` enumerates the earlier candidates, chooses the
cheapest code for each (a root, then a factor found by distinct- and
equal-degree splitting, then the cheaper of an order witness and an
incompatible divisor), and emits sharded modules under
`HexGFqTheory/Minimality/Entries/` with 256 codes per theorem. Shards follow
four import chains, with all entries of one characteristic in one chain, so
that divisor theorems precede their uses. `--check` regenerates into a temporary tree and compares
byte for byte. `--analysis` derives the earlier-candidate counts per degree
from the committed scope and coefficients. If an entry is not least among the
admissible polynomials, generation fails when it reaches the admissible
candidate; if an entry is moved to an earlier candidate, its generated proof
changes and `--check` fails.

An entry is certified only if all its divisor entries are certified and its
predicted kernel cost is at most five CPU seconds. Every supported entry
meets this rule: the 594 entries have 62,879 earlier candidates in their
residue classes, and the most expensive entry (a quartic) takes about three
CPU seconds. The minimality proofs therefore cover the whole supported scope.

The minimality theorems need Mathlib (the norm argument and the field
`F_p[x] / (g)`), so they are part of the companion build, measured by
`scripts/conway/measure.py --companion`. The Mathlib-free modules `Order`,
`Packed` and `Reject` are part of `lake build HexConway` and count toward its
ceiling.

## Runtime evidence and external comparators

`hexconway_replay` checks the entire supported scope in compiled code and
reports irreducibility, primitivity and compatibility timings separately. Its
mutable polynomial input prevents compile-time folding of closed successful
checks. The LeanBench lookup registration derives its keys from `supportedPairs`;
fixed registrations provide expected-result checks.
See `reports/hex-conway-performance.md` for the measured limits and raw evidence.

Lübeck's database and the optional package adapter are input sources, not
independent performance comparators; there is no external executable
comparator for this imported-table service.

### Benchmark tiers

Conway benchmarks follow the three-tier design and are reported separately,
never aggregated into a single "Conway runtime" number. The tier is part of
the registration name:

- **Tier 1:** irreducibility of committed Conway polynomials, one fixed
  registration per measured entry.
- **Tier 2:** full table verification (irreducibility, primitivity,
  compatibility with divisor-degree entries) on committed entries, one fixed
  registration per measured entry.
- **Tier 3:** search for missing entries, once implemented (see
  [§Tier 3](#tier-3)). Naturally parametric in the search degree at a fixed
  prime; individual canonical search probes (e.g. the smallest unsolved degree
  at a given prime, like `(2, 410)`) may be fixed registrations.

Useful cases include entries near the top of the Lübeck table (e.g.
`(2, 409)`, `(3, 263)`, `(5, 251)`), entries for medium and large primes
(e.g. `(97, 127)`, `(521, 13)`, `(65537, 7)`), just-beyond-table search
probes (e.g. `(2, 410)`, `(97, 128)`), and large-degree irreducibility stress
tests over `F_2` at degrees `512`, `1024`, `2048` and beyond when feasible.

## Tier 3

On-demand search for a lexicographically minimal compatible polynomial is a
separate, unimplemented feature. The minimality certificates above prove that
committed entries are least; they do not search for missing entries. Lookup and verification do not invoke it, and
expanding imported coverage does not reopen that search feature.

Primitivity and compatibility APIs expose named `primitive_p_n` and
`compat_p_m_n` facts for each supported pair. Unlike the irreducibility and
monicity APIs, these do not dispatch over an arbitrary lookup witness.
