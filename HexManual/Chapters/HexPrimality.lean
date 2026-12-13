/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual

import HexPrimality
import HexPrimalityTheory

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "HexPrimality: certified primality at scale" =>
%%%
tag := "hex-primality"
%%%

# Introduction
%%%
tag := "hex-primality-intro"
%%%

`HexPrimality` decides primality far past trial division and proves its
positive answers in the kernel. The engine is the Pocklington
certificate: an untrusted, randomized search factors `n - 1`, assembles
a certificate, and the kernel replays a Boolean checker on that
certificate by reduction alone. Nothing about the search — randomness,
fuel, Pollard rho — appears in the proof term.

The library is Mathlib-free and states its results for the
project-local {name}`Hex.Nat.Prime` predicate. The companion library
`HexPrimalityTheory` transports everything to Mathlib's `Nat.Prime`,
extends the `primality` tactic to goals stated with it, and registers
an explicitly opted-in `norm_num` policy.

Import `HexPrimality` for the Mathlib-free API and tactics, or
`HexPrimalityTheory` to use them with Mathlib's `Nat.Prime`.

# Deciding primality
%%%
tag := "hex-primality-decide"
%%%

{name}`Hex.Nat.isPrime` is the total convenience decision: the committed
table below `10^5`, exact trial division below `6 · 10^6`, and certificate
search above.

```lean (name := isPrimeEval)
#eval Hex.Nat.isPrime 1945555039024054273  -- 27 · 2^56 + 1
```
```leanOutput isPrimeEval
true
```

```lean (name := isPrimeCarmichael)
#eval Hex.Nat.isPrime 561  -- a Carmichael number
```
```leanOutput isPrimeCarmichael
false
```

{docstring Hex.Nat.isPrime}

{docstring Hex.Nat.isPrime_iff}

Callers that need a real time bound use the resumable form, which
returns the advanced random state on failure instead of silently
retrying:

{docstring Hex.Nat.isPrime?}

{docstring Hex.Nat.isPrime?_spec}

Compositeness is filtered by Miller-Rabin before any certificate work
begins. The test is deliberately not exposed to proofs — it appears
in no proof term — but it is available as a runtime filter:

{docstring Hex.Nat.isProbablePrime}

# The `primality` tactic
%%%
tag := "hex-primality-tactic"
%%%

The bare tactic closes a {name}`Hex.Nat.Prime` goal on a numeral; the
search runs during elaboration and the kernel replays only
the certificate check:

```lean
example : Hex.Nat.Prime 2147483647 := by primality
```

It is also a term elaborator, and with an explicit numeral in tactic
mode it adds a hypothesis (`this`, or a chosen name):

```lean
example : Hex.Nat.Prime 2147483647 := primality 2147483647

example : True := by
  primality 65537
  primality fermat : 257
  exact trivial
```

On a composite input the tactic fails with the witness that refutes
primality:

```lean +error (name := primalityComposite)
example : Hex.Nat.Prime 561 := primality 561
```
```leanOutput primalityComposite
primality: 561 is not prime (Miller-Rabin witness 2)
```

# Optional elliptic-curve certificates

Import `HexECPPTheory.Native` explicitly to use
`primality? (method := ecpp)` for bounded native ECPP production through
256 bits. An optional `(seed := 7)` makes proposal randomness reproducible.
The producer takes no supplied curve, point, trace or factorization. It shares
one finite allocation across recursive children and backtracking; exhaustion
reports the unresolved subject and resource and is not a compositeness verdict.
The complete allocation is defined by `Hex.ECPP.SearchBudget`.

The suggestion freezes a compact certificate and its checked terminal Hex
certificate. Replaying it imports `HexECPPTheory.Compact` and uses `ecpp using`
to obtain an unconditional kernel proof without rerunning CM search or PARI.
In batch builds, `#ecpp_export (method := ecpp) Module.Name cert for n` writes
that data to a new module. Existing destinations are preserved. Importing
`HexECPPTheory.Pari` also provides the explicit PARI production route.
These optional imports do not change ordinary `primality`.

Importing `HexECPPTheory.Auto` instead lets plain `primality?` use the same
search automatically, with a smaller fixed allocation. For integers above 160
bits it tries elliptic curves first and falls back to Pocklington construction;
for smaller integers it tries elliptic curves only after construction fails.
The {ref "hex-ecpp-auto"}[ECPP chapter] describes the details. Without this
import, `primality?` behaves exactly as described below.

# Reusable certificates with `primality?`
%%%
tag := "hex-primality-construction"
%%%

The explicitly requested construction tactic `primality?` uses a larger,
finite search profile. It proves the Curve25519 field prime and offers a
clickable `Try this:` replacement containing the complete checked certificate.
This example checks the entire suggestion text, so changes to the generated
certificate or its formatting are detected:

```lean
/--
info: Try this:
  [apply] exact
    Hex.Nat.prime_of_checkPrimeAt (c :=
      Hex.Nat.PrimeCert.pock 57896044618658097711785492504343953926634992332820282019728792003956564819949
        [(2, 0,
            Hex.Nat.PrimeCert.pock3 74058212732561358302231226437062788676166966415465897661863160754340907
              2028478494862525422475607 22304740449229861598212 2028478494862525422475606
              [(2, 0, Hex.Nat.PrimeCert.small 2), (2, 0, Hex.Nat.PrimeCert.small 353),
                (2, 0, Hex.Nat.PrimeCert.small 57467),
                (2, 0,
                  Hex.Nat.PrimeCert.pock3 31757755568855353 4028945 289 4028944
                    [(5, 2, Hex.Nat.PrimeCert.small 2), (2, 0, Hex.Nat.PrimeCert.small 223),
                      (2, 0, Hex.Nat.PrimeCert.small 4153)])])])
      (by decide +kernel)
-/
#guard_msgs in
example : Hex.Nat.Prime (2 ^ 255 - 19) := by
  primality?

```

Apply the suggestion to keep certificate search out of subsequent builds. The
replacement uses {name}`Hex.Nat.prime_of_checkPrimeAt` and `decide +kernel`;
the kernel still replays the certificate. A standalone file containing the
replacement needs only `import HexPrimality.Cert`. The goal retains the
expression `2 ^ 255 - 19`. With `HexPrimalityTheory` imported, `primality?`
also handles `Nat.Prime` and suggests the corresponding bridge theorem.

Construction supports inputs through 521 bits, recursive depth 32, and a
shared limit of 1024 attempts. `primality? (maxAttempts := 29)` sets a smaller
limit; with only `HexPrimality` imported, Curve25519 succeeds at 29 and
exhausts at 28. It uses
stage-one Pollard `p - 1` up to 524288, bounded rho work, and deterministic
small witnesses before random candidates. Every limit is finite; exhaustion
reports the seed, attempts, and resource profile. Success depends on finding
enough factors of predecessors for Pocklington, rather than on bit length
alone. Construction first tries the factors found by table division before
running the more expensive factor search. It can use a power of two alone and
can trade up to 63 small-divisor checks for a smaller factored part of the
predecessor. These checks are included in the reusable certificate and replayed
by the kernel. The ordinary `primality` policy keeps its existing smaller budget.

With `import HexIntFactor`, plain `primality?` uses a stronger search that
combines Pollard's `p - 1` method with elliptic-curve factorization (ECM).
Both methods look for factors of the predecessors needed by Pocklington;
ECM here is a factoring algorithm, distinct from the elliptic-curve primality
certificates described in the {ref "hex-ecpp"}[ECPP chapter]. The search
retains factors as it finds them and changes methods according to the size
of the remaining composite. It stops when it has enough factors for the
primality criterion, then recursively proves the primality of those factors.

This import selects the stronger provider before construction begins. One
search shares the same 1024 attempts across factoring, recursive proofs and
witnesses. It discovers certificates for secp256k1, P-384 and Curve448 without
supplied factors or curve parameters. See the
{ref "tutorial-field-primes"}[field-prime tutorial] for complete examples.
The tutorial uses a finite `maxHeartbeats` allowance of 4000000. Exhaustion
means that this search failed within its allowance; it does not show that
the number is composite. Native search runs synchronously, so heartbeats
are not a wall-clock timeout.

Importing only `HexPrimality` retains the smaller portfolio described above,
including Curve25519's 29-attempt construction. With `HexIntFactor`, that
certificate is unchanged and takes 31 attempts. An explicit `factor :=`
provider or a supplied `using` certificate bypasses automatic selection.
Use `primality? (factor := Hex.Nat.Construction.factorSearch)` to select the
core route, or `primality? (factor := Hex.Nat.interleavedConstructionFactor)`
to select the stronger route explicitly. Ordinary `primality` keeps its
separate search policy.

A comparison tested the stronger native search on 300 independently generated
primes: 75 each at 128, 256, 384 and 512 bits, with a 180-second limit per search. It
constructed 186 certificates, compared with 138 for the previous automatic
Hex policy and 170 for PrimeCert with SymPy. Every successful certificate
was replayed by the Lean kernel. These are observations on a fixed corpus
and shared host, not completeness or latency guarantees. In particular,
at 512 bits, 12 searches succeeded, 12 exhausted their schedules and 51 hit
the 180-second process limit. The tactic has no such timeout and can take
more than three minutes on difficult inputs. A smaller `maxAttempts` or the
explicit core-only provider reduces the search allocation; neither is a
wall-clock limit.
On one unsuccessful 507-bit subject, two native trials of the stronger search
completed in about 147 seconds, while two reached the 180-second process limit.
The previous policy exhausted in 18–21 seconds in all four trials. These
[paired failure measurements](https://github.com/kim-em/hex-dev/blob/main/reports/primality/adoption/README.md)
illustrate the cost of the larger search; a timeout does not establish exhaustion.

The [comparison report](https://github.com/kim-em/hex-dev/blob/main/reports/primality/factor-policy/corpus-v3.md)
contains all samples, failures, exact certificates and reproduction instructions.

The Curve25519 result has three non-leaf certificate nodes and eight factor
entries. Kernel replay reads the already verified sieve bitset for table
leaves, and compiled prime enumeration reads 64 candidate bits at a time.
Both changes are proved equal to their original implementations.

The fixed-corpus comparison measured Curve25519 native decision at
0.57 seconds and a fresh complete `primality?` build from its numeral at
1.63 seconds, including Lake overhead and kernel replay. Paired runs using
the original `2 ^ 255 - 19` expression took 2.17–2.29 seconds, compared with
7.01–10.41 seconds before these optimizations. FLINT and PARI native decisions
took 25.9 and 55.4 milliseconds respectively. The native timings use a
standalone executable; the complete tactic build also includes interpreted
core search, elaboration and kernel checking. Importing the precompiled
`HexIntFactor` producer selects native execution as well as a stronger policy. These measurements use the revisions pinned in the
report, rather than the current stronger search policy. All completed samples are
retained. These are host-specific observations, not latency guarantees. The
[measurement report](https://github.com/kim-em/hex-dev/blob/main/reports/hex-primality-construction.md)
records every sample, certificate sizes, and the comparison with the larger
reference certificate.

The fixed comparison corpus also includes standard cryptographic field
primes. The current construction profile finds P-256 and the structured
511/512-bit benchmark primes and P-521. The core-only profile exhausts on
secp256k1, P-384 and Curve448. Importing `HexIntFactor` enables all three:
see {ref "tutorial-field-primes"}[the field-prime tutorial] for complete
examples and reusable proofs. The core-only P-521 construction uses 25 factor candidates and 170 attempts; the constructor
admits at most 32 factors and still examines at most 4096 subsets. For the
expression `2 ^ 521 - 1`, set local `maxRecDepth` to 1024 and
`exponentiation.threshold` to 521; its numeral needs neither option.
The [standard-field report](https://github.com/kim-em/hex-dev/blob/main/reports/hex-primality-fields.md)
records the default profile's factoring barriers and separate construction, rendering,
and replay measurements. This is not a general-purpose prover for
arbitrary cryptographic-size primes.

The first cactus plot compares native exact primality decisions with the
complete `primality?` build. Native timings exclude Lean proof emission and
kernel replay, imports, and input conversion. Hex uses certificate
construction and a compiled self-check internally to decide primality;
FLINT and PARI return exact decisions through their native algorithms. The
dashed curve includes the full fresh Lake build: certificate construction,
proof emission, imports, and kernel checking.

![Native decision and complete Lean proof](https://kim-em.github.io/hex-dev/figures/hex-primality-complete-cactus.svg)

Direct kernel measurements exclude imports, search, and proof elaboration.
They check complete proof bodies, including expanded local auxiliary proofs.
With PrimeCert’s fixed-window powering and the same selected Pocklington
factors, supplied Curve25519 replay takes about 4.54 milliseconds for Hex
and 3.54 milliseconds for PrimeCert on the recorded host. Curve448 takes
9.30 and 6.44 milliseconds. PrimeCert uses common witness bases; a separate
matched-base experiment distinguishes that certificate choice from checker cost.

Complete automatic construction is a separate comparison. On the matched
Curve25519 `Nat.Prime` goal, the repeated fresh-module experiment measures
about 2.39 seconds for Hex `primality?` and 3.55 seconds for PrimeCert
`prime_cert?`, including imports, construction, elaboration, and checking.
These noisy shared-host observations are not portable performance promises.
The [replay attribution](https://github.com/kim-em/hex-dev/blob/main/reports/hex-primality-replay-attribution.md)
records exact revisions, every sample, component costs, negative controls,
and construction regression checks. Hex uses Lean 4.34.0 and PrimeCert uses
Lean 4.33.0; identical-code calibration is reported separately.
The kernel replay comparison uses a supplied Curve448 certificate in both systems.
The search in {ref "tutorial-field-primes"}[the field-prime tutorial]
constructs its own certificate. Those replay measurements use a small,
structured corpus; the independent comparison above tests broader search coverage.

# The Mathlib correspondence
%%%
tag := "hex-primality-theory"
%%%

The two predicates agree, and the companion registers a handler on the
same syntax kind, so the tactic closes Mathlib-stated goals directly:

```lean
example : Nat.Prime 2147483647 := by primality
```

{docstring Hex.Nat.prime_iff}

An ordinary import leaves Mathlib's `Nat.Prime` `norm_num` behavior
unchanged: its trial-division extension registered before Hex's and is
therefore consulted first. A module that wants the supported Hex policy
opts in explicitly. Numerals below `2^24` then use a guarded trial-division
alias, while 25-bit and larger numerals use bounded certificate search:

```lean
use_hex_primality_norm_num

example : Nat.Prime 2147483647 := by norm_num
example : ¬ Nat.Prime 2147483649 := by norm_num
example : Nat.Prime 101 := by norm_num
```

The choice is per-module and does not persist across imports. If bounded
certificate or factor search exhausts above the threshold, the Hex policy
fails rather than falling back to a large trial-division computation.

# Certificates
%%%
tag := "hex-primality-certs"
%%%

The tactic is a convenience wrapper; the underlying objects are public.
A certificate is plain data, and the checker is one structural Boolean
function, so certificates can be built by hand, stored, or produced by
an external tool and replayed later. Each Pocklington factor list must be in
strictly ascending order of the child certificates' subjects:

{docstring Hex.Nat.PrimeCert}

{docstring Hex.Nat.checkPrime}

```lean (name := certReplay)
def certM31 : Hex.Nat.PrimeCert :=
  .pock 2147483647
    [(1745337962, 0, .small 2), (1371693800, 1, .small 3),
     (1615909500, 0, .small 7), (447824900, 0, .small 11),
     (505209180, 0, .small 31), (1783259301, 0, .small 151),
     (904659249, 0, .small 331)]

theorem certM31_replays :
    Hex.Nat.checkPrime certM31 = true := by
  decide +kernel
```

Soundness turns a successful replay into primality of the certificate's
subject; the tactic emits exactly this composition:

{docstring Hex.Nat.prime_of_checkPrimeAt}

The certificate search itself is available as a runtime function
returning a {name}`Hex.Nat.CheckedPrimeCert`, a certificate bundled
with the proof that it is about the requested number:

{docstring Hex.Nat.primeCert?}

The search factors `n - 1` with trial division against the table
followed by Brent's variant of Pollard rho; the rho primitive is public,
reused by hex-int-factor, and validates every factor it returns:

{docstring Hex.Nat.rhoFactor?}

{docstring Hex.Nat.rhoFactor?_spec}

# Deterministic bounded splitting
%%%
tag := "hex-primality-squfof"
%%%

{name}`Hex.Nat.Squfof.factor` searches for a proper divisor of an input below
`2^64`, using exact arithmetic and no random seed. Its result includes the
actual multiplier attempts, recurrence steps, and peak queue length. A
reported divisor need not itself be prime; {name}`Hex.Nat.Squfof.factor_spec`
proves that it is strictly between one and the input and divides the input.

The combined forward/reverse budget is visible on a small example:

```lean (name := squfofTrace)
#eval let r := Hex.Nat.Squfof.factor 22117019
        { multipliers := 1, steps := 25 }
      let d := match r.outcome with
        | .factor d => some d
        | _ => none
      (d, r.attempts, r.steps)
```
```leanOutput squfofTrace
(some 4451, 1, 25)
```

One fewer step exhausts the selected search. Exhaustion is not a primality
verdict:

```lean (name := squfofExhausted)
#eval (Hex.Nat.Squfof.factor 22117019
  { multipliers := 1, steps := 24 }).outcome == .exhausted
```
```leanOutput squfofExhausted
true
```

Very close factors can give an immediate square form even at 64 bits. This
example has factors `4026531853` and `4026532019`:

```lean (name := squfofClose)
#eval let r := Hex.Nat.Squfof.factor 16212959431627901207
        { multipliers := 1, steps := 128 }
      let d := match r.outcome with
        | .factor d => some d
        | _ => none
      (d, r.attempts, r.steps)
```
```leanOutput squfofClose
(some 4026531853, 1, 2)
```

This close-factor example does not predict the cost of a general 64-bit
composite. Primes, unsuitable forms, and resource exhaustion can produce no
factor; inputs at or above `2^64` return `unsupported`. The complete checked
factorization interface offers an explicit SQUFOF policy in
{ref "hex-int-factor-squfof"}[the integer-factorization chapter].

# The prime table and initial segments
%%%
tag := "hex-primality-table"
%%%

A committed table of the 9,592 primes below `10^5` anchors the small
end: compiled membership uses binary search, while kernel replay reads a
bit from the verified final sieve state. Both lookup paths are proved equal
at every input. Both directions of correctness are proved against a
kernel-replayed sieve run (the batched
verification is regenerated, never hand-edited, via the
`#rebuild_primeTable` command).

{docstring Hex.Nat.isTablePrime}

The verified compiled sieve also provides a list of every prime strictly
below a requested bound, including the exceptional primes 2 and 3. Its
membership and strict ordering theorems are independent of the committed
table. Pollard `p - 1` and ECM use this runtime source for their stage primes:

{docstring Hex.Nat.primesBelow}

{docstring Hex.Nat.mem_primesBelow}

{docstring Hex.Nat.primesBelow_pairwise_lt}

The interval API still uses trial division, with no upper bound tied to the
table:

```lean (name := segmentEval)
#eval Hex.Nat.primesIn 0 100
```
```leanOutput segmentEval
#[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
```

{docstring Hex.Nat.primesIn}

{docstring Hex.Nat.mem_primesIn}

# Reach
%%%
tag := "hex-primality-reach"
%%%

What the certificate tier can do depends on how much of `n - 1` the
untrusted search can factor:

* Ordinary `primality` has a 512-bit ceiling; reusable `primality?`
  construction has a 521-bit ceiling and constructs P-521. The release probes include
  table-smooth certificates from 31 through 511 bits and a 512-bit certificate
  whose search discovers an above-table factor with bounded rho work.
* The bounded search reports exhaustion rather than claiming compositeness. A
  separate 512-bit probable-prime probe exercises this path, while a 513-bit
  input is rejected by ordinary `primality` before search begins.
* Negative answers are conclusive only when a size check, table lookup, exact
  trial decision, or one of the thirteen fixed Miller-Rabin bases supplies a
  witness. Passing all fixed bases is not itself a primality result.

# Cross-references
%%%
tag := "hex-primality-cross-references"
%%%

* {ref "hex-arith"}[`HexArith`] supplies the Mathlib-free prime predicate,
  modular exponentiation, gcd, and exact trial-division foundation.
* {ref "hex-basic"}[`HexBasic`] supplies the explicit reproducible random state
  used by every bounded randomized search.
* {ref "hex-int-factor"}[`HexIntFactor`] reuses primality certificates and the
  factor-search primitives to certify complete natural-number factorizations.
