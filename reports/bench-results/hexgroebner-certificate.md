# HexGroebner certification stages

Raw samples are in `hexgroebner-certificate.jsonl`, measured at revision
`683494b34`. Later witness-generation and replay charges (exponent widths,
boxed tables, LCM temporaries) raise the reported work units, e.g. cyclic4
pair-witness work from 24.5k to 32.3k and `certifyWith` work from 706k to
721k. Each record holds one run of
`scripts/bench/groebner_certify.py`, pinned with `taskset -c 79` on the shared
host, with the load average recorded before and after the run. Wall-clock
values are specific to this host, which had a load of 20–60 on 192 cores. Work
is reported as `Usage.work` units. The small systems are cyclic4, cyclic5,
katsura3 and katsura4 over p = 32003 in grevlex, measured three times each.
Corpus inputs are the `-15` (p = 32003) members of the fixed F4 corpus,
measured once each with a 300 s cap.

Checked work, wall time (ms), and kernel time for the literal `decide +kernel`
proof (s, measured as the full file minus the same file without the theorem):

| input | basis / terms | traced F4 work | pair-witness work | replay work | `certifyWith` work | `certifyWith` ms | kernel s |
|---|---|---|---|---|---|---|---|
| cyclic4 | 7 / 30 | 23.9k | 24.5k | 623k | 706k | 1.0 | 0.68–0.82 |
| katsura3 | 7 / 49 | 33.4k | 96.7k | 1.88M | 2.06M | 1.5 | 2.1–2.4 |
| katsura4 | 13 / 168 | 146k | 1.39M | 18.8M | 20.5M | 7.9 | 23.6–24.5 |
| cyclic5 | 20 / 232 | 389k | 1.43M | 21.9M | 24.0M | 13.2 | 87–98 |
| minrank q4 | 15 / 477 | 213k | 2.17M | 33.8M | 36.7M | 13 | – |
| dense-quadratic6 | 39 / 1989 | 2.76M | 146M | 2.07G | 2.22G | 402 | – |
| kat8 | 74 / 6823 | 16.1M | 1.96G | 32.8G | 34.8G | 4445 | – |
| cyclic7 | 209 / 27185 | 159M | 5.10G | 117G | 123G | 18085 | – |

Wall time (ms) by stage, each row from a single record (dense-quadratic8: its
second record, which raised the standalone replay byte cap to `2^50`):

| input | candidate | traced F4 | reverse containment | pair witnesses | guided F4 | native replay |
|---|---|---|---|---|---|---|
| kat8 | 27 | 104 | 24 | 2248 | 101 | 1947 |
| cyclic7 | 283 | 692 | 149 | 6030 | 661 | 11347 |
| dense-quadratic8 | 94 | 335 | 95 | 18511 | 327 | 15404 |

Certificate shape:
- kat8: 376 reduce rows, 1606 chain entries and 719 coprime pairs out of 2701 pairs; 88k quotient terms.
- cyclic7: 946 reduce rows, 18720 chain entries and 2070 coprime pairs out of 21736 pairs; 126k quotient terms, compared with 9.13M dense cofactor slots.

Inputs not measured:
- Timed out at 300 s: KLYZ12, KLYZ22, cyclic9, cyclic10, eco14, eco15, kat14 and kat15.
- KLYZ13, dense-quadratic10 and eco11: traced F4 stops with `certificateExhausted .allocatedTerms`, because they hit the default forward-derivation cap `termLimit := 1000000` in `Producer.resumeWith`.
- dense-quadratic8: `certifyWith` is exhausted under the driver's limits.

## Replay redesign: adjacent arms against #11082

Raw samples are in `hexgroebner-certificate-replay.jsonl` (field `label`:
`base` is the #11082 driver, `new` this branch). Each input ran the arms in
`AB` then `BA` order on one leased CPU (82 for the first three inputs, 163 for
the rest), with a 300 s cap on the whole driver run; every completed or timed
out sample is retained. Host load was 26–136 on 192 cores.

Where the replay cost went (cyclic7, before): of 11.3 s, 3.9 s was preflight
that evaluated the forward derivation and every S-polynomial once only to
charge for them; 2.3 s was the Boolean check evaluating the same derivation
again; 5.3 s was S-pair rows, of which 3.1 s formed the 84858 products
`q·gₖ` (12.2M terms) as canonical lists and 1.4 s summed them by repeated
list addition. The work units were dominated by a per-entry summation charge
that grows quadratically with the row length.

| input | arm | traced F4 work / ms | pair-witness work / ms | replay work / ms | `certifyWith` work / ms |
|---|---|---|---|---|---|
| katsura4 | base | 146k / 2 | 1.39M / 2 | 18.8M / 3 | 20.5M / 8 |
| katsura4 | new | 146k / 2 | 1.39M / 2 | 3.33M / 2 | 5.06M / 6 |
| kat8 | base | 16.1M / 102–106 | 1.96G / 2218–2236 | 32.8G / 1885–1900 | 34.8G / 4321–4350 |
| kat8 | new | 16.1M / 102–103 | 1.96G / 2248–2272 | 1.03G / 401 | 3.03G / 2809–2816 |
| cyclic7 | base | 159M / 682–683 | 5.10G / 6106–6109 | 117G / 11162–11341 | 123G / 17809–17875 |
| cyclic7 | new | 159M / 681–684 | 5.10G / 6083–6128 | 7.25G / 3586–3588 | 12.7G / 10607–10614 |

After the change, cyclic7 replay is 2.4 s for the single forward-derivation
replay (68614 additions merging 31M terms and 69145 scalings of 9.7M terms) and
0.7 s for S-pair rows. A native merge for derivation additions was measured at
1466 ms against 1707 ms for `addMod` on the same cyclic7 additions and was not
kept. The S-pair witness generation, not replay, now dominates `certifyWith`.

Previously failing inputs (stage times in seconds, from the driver's stage
reports before it was stopped):

| input | base | new |
|---|---|---|
| KLYZ13 | traced F4 `certificateExhausted .allocatedTerms` (2 samples) | timeout: candidate 88.7 / 102.0, traced F4 140.2 / 155.6 |
| dense-quadratic10 | traced F4 `certificateExhausted .allocatedTerms` (2 samples) | timeout: candidate 3.5 / 3.1, traced F4 9.6 / 9.0, reverse containment 2.6 / 2.4, pair witnesses unfinished |
| eco11 | traced F4 `certificateExhausted .allocatedTerms` (2 samples) | timeout: candidate 1.2 / 1.2, traced F4 5.0 / 5.1, reverse containment 0.9 / 0.9, pair witnesses unfinished |

With the term cap derived from `packedBytes`, traced F4 now completes on all
three. Within the cap, KLYZ13 spends the time in candidate production and
traced F4. dense-quadratic10 and eco11 spend more than 280 s generating S-pair
witnesses.

These arms were measured with #11082 at `683494b34`. In that driver the
standalone traced stage used the default term cap, which is why the base arm
stops on the three inputs above. After rebasing onto the later #11082 head
`4933adffe`, one `rebased` sample each (CPU 128) gave replay work 7.15G / 3633 ms
for cyclic7 and 1.02G / 407 ms for kat8, the same as the `new` arm. Pair-witness
time in those samples was 8.9 s for cyclic7 and 3.5 s for kat8.

## Shared-matrix S-pair witnesses: adjacent arms against main

Raw samples are in `hexgroebner-pair-witness.jsonl` (field `label`: `base` is
`main` at `603d1c5ad` with the driver fixed to build with block orders, `new`
this branch). Each input ran the arms in `base, new, new, base` order, every
invocation of `scripts/bench/groebner_certify.py` pinned to one automatically
leased CPU, with a 900 s cap on the whole driver run (600 s for reimer7, reimer8,
eco11 and dense-quadratic10). Every completed or timed-out sample is retained.
Host load was 52–172 on 192 cores. Kernel times are the literal
`decide +kernel` file minus the same file without the theorem, run
`full, baseline` in every sample.

Where certification time went on `main` (cyclic7, ms): candidate 186–197,
reverse containment ~140, S-pair witnesses 9968–10083, guided traced F4
518–522, native replay 3201–3254; `certifyWith` 13907–14106. Witness
generation was 72% of `certifyWith`. The S-pair witnesses are 923 quotient rows
with 115206 division steps, but those steps use only 1578 distinct reducers
`x^shift · gₖ` (kat8: 86256 steps, 619 reducers; noon7: 435132 steps, 17788
reducers). The one-pair-at-a-time division re-formed each reducer product at
every step, into an ordered map keyed by exponent lists.

The witnesses now come from one shared Macaulay matrix: symbolic preprocessing
from the monomials that survive in some S-polynomial gives each reachable
monomial the reducer of its first dividing basis member (cyclic7: 2640
columns), and every S-polynomial is reduced in a dense accumulator over the
sorted columns. The division is the same (largest monomial first, first
dividing head), so the certificates are unchanged: the emitted literal
certificate is byte-identical to `main`'s on all 22 inputs where `main`
finishes (cyclic4, cyclic5, katsura3, katsura4 and the `-15` members of cyclic7,
kat8, dense-quadratic6/8, minrank q4/q6/q7, noon5/6/7, reimer6,
triangular6/8/10, positive-dimensional6/8/10). Replay and kernel checking are
therefore unaffected.

| input | arm | samples | pair witnesses ms | pair work | candidate ms | guided ms | replay ms | `certifyWith` ms | `certifyWith` work | kernel s |
|---|---|---|---|---|---|---|---|---|---|---|
| cyclic4 | base | 2 ok | 0.1 | 33k | 0.5–0.6 | 0.5 | 0.3 | 1.0 | 391k | 0.9–0.9 |
| cyclic4 | new | 2 ok | 0.2 | 41.7k | 0.6 | 0.5 | 0.3 | 1.0 | 400k | 0.6–0.9 |
| katsura3 | base | 2 ok | 0.3 | 115k | 0.5–0.6 | 0.6 | 0.4 | 1.4 | 820k | 2.2–2.3 |
| katsura3 | new | 2 ok | 0.1–0.2 | 43.6k | 0.6 | 0.6 | 0.4 | 1.3 | 748k | 2.2–2.2 |
| katsura4 | base | 2 ok | 3.8–4.1 | 1.53M | 1.0–1.2 | 1.6–32 | 1.7–1.8 | 7.5–39 | 5.13M | 24.1–30.0 |
| katsura4 | new | 2 ok | 0.6 | 290k | 1.1–1.2 | 1.6 | 1.6–1.7 | 4.2–4.4 | 3.89M | 25.4–26.2 |
| cyclic5 | base | 2 ok | 3.5–3.8 | 1.54M | 2.5–2.7 | 4.0–4.5 | 2.9–3.2 | 11–12 | 8.27M | 89.9–107.9 |
| cyclic5 | new | 2 ok | 1.1–1.3 | 572k | 2.6–3.2 | 4.3–5.0 | 3.1–3.6 | 8.7–11 | 7.3M | 92.4–98.0 |
| cyclic7-15 | base | 2 ok | 9968–10083 | 4.92G | 186–197 | 518–522 | 3201–3254 | 13907–14106 | 12G | - |
| cyclic7-15 | new | 2 ok | 267–324 | 257M | 188–197 | 509–525 | 3265–3304 | 4476–4571 | 7.32G | - |
| kat8-15 | base | 2 ok | 3869–4102 | 1.99G | 23–25 | 95–100 | 407–433 | 4390–5184 | 3.05G | - |
| kat8-15 | new | 2 ok | 81–88 | 71.5M | 24–25 | 101–110 | 376–387 | 629–642 | 1.13G | - |
| dense-quadratic6-15 | base | 2 ok | 393–400 | 149M | 5.8–6.4 | 16–17 | 61–64 | 469–479 | 272M | - |
| dense-quadratic6-15 | new | 2 ok | 12–13 | 7.75M | 5.0–5.6 | 14–15 | 50–53 | 77–84 | 130M | - |
| minrank_d_2_p_2_q_4_r_2-15 | base | 2 ok | 7.3–46 | 2.38M | 1.0–9.8 | 1.7–2.4 | 3.2–12 | 14–40 | 8.86M | - |
| minrank_d_2_p_2_q_4_r_2-15 | new | 2 ok | 0.9 | 277k | 1.0–1.1 | 1.5–1.6 | 3.3–3.9 | 6.7–7.1 | 6.76M | - |
| minrank_d_2_p_2_q_6_r_2-15 | base | 2 ok | 4977–5406 | 1.91G | 21–22 | 64–68 | 703–730 | 5858–6244 | 3.27G | - |
| minrank_d_2_p_2_q_6_r_2-15 | new | 2 ok | 92–97 | 38.8M | 22–23 | 60–61 | 668–683 | 900–920 | 1.4G | - |
| minrank_d_2_p_2_q_7_r_2-15 | base | 2 ok | 96847–100175 | 38.2G | 157–179 | 418–427 | 14864–16602 | 114161–128232 | 58G | - |
| minrank_d_2_p_2_q_7_r_2-15 | new | 2 ok | 967–980 | 424M | 158 | 413–414 | 12625–13176 | 14312–14703 | 20.2G | - |
| dense-quadratic8-15 | base | 2 ok | 31469–37739 | 14.9G | 74–77 | 256–305 | 2701–5154 | 33758–43702 | 21.7G | - |
| dense-quadratic8-15 | new | 2 ok | 363–383 | 256M | 73–79 | 239–270 | 2563–2936 | 3201–3656 | 7.08G | - |
| reimer6-15 | base | 2 ok | 15307–15585 | 6.8G | 77–79 | 165–167 | 1218–1250 | 17791–18657 | 9.98G | - |
| reimer6-15 | new | 2 ok | 335–344 | 147M | 82–84 | 173–190 | 1142–1194 | 1933–2001 | 3.33G | - |
| triangular6-15 | base | 2 ok | 0.0 | 2.17k | 0.9–1.0 | 0.6 | 0.1 | 0.9 | 216k | - |
| triangular6-15 | new | 2 ok | 0.0 | 2.23k | 1.0–1.1 | 0.6–1.6 | 0.1 | 0.9–1.0 | 217k | - |
| triangular8-15 | base | 2 ok | 0.0 | 4.33k | 1.7 | 1.1–1.2 | 0.2 | 1.5–1.6 | 451k | - |
| triangular8-15 | new | 2 ok | 0.0 | 4.42k | 1.6 | 1.1 | 0.2 | 1.5 | 451k | - |
| triangular10-15 | base | 2 ok | 0.0 | 7.53k | 2.9–3.3 | 1.9–2.2 | 0.2 | 2.5–2.9 | 852k | - |
| triangular10-15 | new | 2 ok | 0.0 | 7.64k | 3.1 | 2.1 | 0.2–0.3 | 2.7 | 852k | - |
| noon5-15 | base | 2 ok | 58–61 | 39.8M | 9.8 | 18–20 | 18–21 | 99–111 | 112M | - |
| noon5-15 | new | 2 ok | 14 | 12.8M | 10–11 | 19 | 20 | 58–59 | 85.1M | - |
| noon6-15 | base | 2 ok | 770–774 | 690M | 50–53 | 111–112 | 212–214 | 1121–1126 | 1.63G | - |
| noon6-15 | new | 2 ok | 122–124 | 177M | 49 | 99–100 | 170–171 | 425–426 | 1.12G | - |
| noon7-15 | base | 2 ok | 9669–9860 | 12.3G | 270–311 | 618–679 | 2010–2137 | 12963–13358 | 25.9G | - |
| noon7-15 | new | 2 ok | 1353–1420 | 2.82G | 263–269 | 597–614 | 1827–1830 | 4389–4441 | 16.4G | - |
| positive-dimensional6-15 | base | 2 ok | 0.1 | 17.9k | 0.4 | 0.3 | 0.2 | 0.5 | 163k | - |
| positive-dimensional6-15 | new | 2 ok | 0.1 | 31.9k | 0.4–0.5 | 0.3 | 0.2 | 0.6 | 177k | - |
| positive-dimensional8-15 | base | 2 ok | 0.1 | 46.4k | 0.5–0.6 | 0.4 | 0.2–0.3 | 0.8 | 400k | - |
| positive-dimensional8-15 | new | 2 ok | 0.2 | 87.6k | 0.5–0.6 | 0.4 | 0.2–0.3 | 0.9 | 441k | - |
| positive-dimensional10-15 | base | 2 ok | 0.2–0.4 | 92.5k | 0.8 | 0.5 | 0.3–0.5 | 1.2–1.3 | 776k | - |
| positive-dimensional10-15 | new | 2 ok | 0.3 | 184k | 0.8 | 0.5 | 0.4 | 1.4 | 867k | - |

Inputs where `main` does not finish within the 600 s cap (stage times in
seconds; `main` never finished generating S-pair witnesses on any of them):

| input | arm | samples | candidate | traced F4 | reverse containment | S-pair witnesses | guided F4 | replay | `certifyWith` |
|---|---|---|---|---|---|---|---|---|---|
| reimer7 | base | 2 timeout | 1.4–1.5 | 2.8–2.9 | 5.1–5.2 | unfinished | – | – | – |
| reimer7 | new | 2 ok | 1.4 | 2.8 | 5.1–5.2 | 14.3–14.5 | 2.4–2.5 | 49.4–55.1 | 71.8–76.3 |
| eco11 | base | 2 timeout | 1.2–1.4 | 5.2–6.2 | 1.0–1.2 | unfinished | – | – | – |
| eco11 | new | 2 ok | 1.1–1.2 | 5.1 | 1.0 | 9.3–12.0 | 4.1–4.4 | 102.5–122.9 | 117.4–133.3 |
| dense-quadratic10 | base | 2 timeout | 2.2–2.7 | 5.7–7.0 | 2.3–2.6 | unfinished | – | – | – |
| dense-quadratic10 | new | 2 ok | 2.2–2.3 | 5.7–6.0 | 2.3 | 16.0–17.9 | 5.6–5.8 | 260.3–287.8 | exhausted (89.8–94.7) |
| reimer8 | base | 2 timeout | 60.5–62.8 | 87.2–94.8 | 111.1–215.9 | unfinished | – | – | – |
| reimer8 | new | 2 timeout | 54.6–59.1 | 79.4–83.9 | 100.5–107.9 | unfinished | – | – | – |

On dense-quadratic10 the standalone replay accepts the certificate, but the
checked `certifyWith` and `basisWith` stop with `certificateExhausted
.allocatedBytes` under the driver's limits. These three inputs now spend most
of their time in replay; reimer8 spends it before witness generation.

After the change, cyclic7 `certifyWith` (4476–4571 ms) is candidate 188–197,
reverse containment ~140, S-pair witnesses 267–324, guided traced F4 509–525
and native replay 3265–3304 ms: replay is now 72% of it. The kernel check,
measured on the small inputs, dominates proof production by three to four
orders of magnitude (cyclic5: 90–98 s against 9–12 ms for `certifyWith`) and is
unchanged, since the certificate is.

Alternatives measured on cyclic7 while developing this (stage timer of single
driver runs, adjacent pairs, pinned to one CPU):

- *Fewer explicit rows from pair criteria.* The chain-criterion selection
  already emits the minimum: for every LCM `L`, the explicit rows needed are
  the connected components, minus one, of the graph on the basis members whose
  leading monomial divides `L`, with an edge wherever the pair's LCM is a
  proper divisor of `L`. This sum, the number of minimal first syzygies of the
  leading monomials, equals the emitted row count on cyclic7 (923), kat8 (373),
  dense-quadratic6 (156) and noon7 (2885). No Gebauer–Möller or chain variant
  checked by the same criterion can skip more.
- *Where the remaining witness time goes.* Stopping after pair selection gave
  99–105 ms, stopping after preprocessing and the column sort 251–277 ms, and
  the full stage 260–271 ms. The dense reductions themselves are within the
  noise, so batching them through the grouped elimination kernel, or reusing
  F4's own reduction rows (which reduce against intermediate bases and would
  need translating into quotients by the final basis), has at most the
  ~170 ms of preprocessing to win on cyclic7.
- *Loop shape.* The first shared-matrix version, updating the accumulator with
  `Array.modify` inside the monadic loop, took 507–912 ms; explicit
  `set!` 616–707 ms; pure tail-recursive `axpy` and `seek` 261–287 ms (kept).

Preprocessing builds reducers before any division needs them, so a term that
cancels during a division can start a chain of unused reducers. Their number is
capped by four times the surviving S-polynomial support plus 4096, and their
cost by half of the remaining work, term and byte allowances; past either cap,
and for exponent allowances wider than 64 bits (where coordinate hashes
collide), every S-polynomial is divided on its own as before. None of the
measured inputs reaches the cap. Exponent widths are checked only on the terms
the division actually forms, as before.

The `new` arm above was built before the last review change, which stops
speculative preprocessing at half of the remaining allowances. Adjacent
`AB`/`BA` arms of that build (`v5`) against the final one (`v6`), campaign
`final-revision-check`, gave identical work and S-pair witness times of
279–291 / 284–296 ms on cyclic7, 1529–1530 / 1444–1487 ms on noon7 and
82–83 / 77–84 ms on kat8. Records of an earlier, superseded revision whose
run was stopped are kept with label `earlier-revision`.

## Packed native replay: adjacent arms against the shared-matrix witnesses

Raw samples are in `hexgroebner-native-replay.jsonl` (field `label`: `base` is
the shared-matrix witness branch at `c4cdb4bcc`, `new` this branch; field
`campaign`: `replay` for the main comparison, `producer-only` for the balanced
chains without packed replay). Each input ran the arms in `base, new, new,
base` order through `scripts/bench/groebner_certify.py`, pinned to one
automatically leased CPU, with a 900 s cap on the whole driver run (1500 s for
dense-quadratic10, 300 s for `producer-only`). Every completed or timed-out
sample is retained.

Where `verifyWith` time went at the base (cyclic7, `--replay-stages`, ms):
portable forward replay 1710, backward replay 10, forward root comparison 390
(mostly releasing the 127132 retained values), shape 40, S-pair identities 740,
and about 140 for the reservation walks. The forward replay merged 31M terms in
68614 additions, at about 40 ns per term in the shared list representation.

Two changes:

* The producer emits each matrix row's chain of additions as its scaled
  summands combined by a balanced tree of additions, so replay no longer
  materialises every partial sum of the chain (same node count). Alone
  (`producer-only`), this cut cyclic7's portable forward replay from 1.71 s to
  1.56 s and replay work by 8%.
* `Certificate.replayAttempt` (`ffi/replay.c`, Lean body
  `replayAttemptPortable`) replays a whole shared derivation on packed `uint32`
  rows, freeing each value after its last use, and returns the root comparison
  with every value's term count and every product's exponent width. Basis
  replay charges exactly the portable reservations from those sizes, so
  `verifyWork` and every other counter are unchanged by it; any refusal or
  failed charge reruns the portable replay from the same counters. On
  cyclic7 the native forward replay takes 173–181 ms against 1526–1565 ms
  for the portable one (two `--replay-stages` runs), and nothing is left to
  release afterwards.

Campaign `replay` (traced and guided F4 include the producer change; `verifyWith`
work changes only through it, since packed and portable replay charge
identically):

| input | arm | samples | traced ms | guided ms | `verifyWith` ms | `verifyWith` work | `certifyWith` ms | `certifyWith` outcome | `basisWith` ms |
|---|---|---|---|---|---|---|---|---|---|
| cyclic7 | base | 2 ok | 527–531 | 488–501 | 3293–3359 | 6.67G | 4208–4225 | success | 4069–4238 |
| cyclic7 | new | 2 ok | 386–390 | 376–383 | 924–929 | 6.11G | 1731–1750 | success | 1720–1729 |
| kat8 | base | 2 ok | 102–103 | 96–97 | 368–369 | 1.01G | 576–586 | success | 520–529 |
| kat8 | new | 2 ok | 70–71 | 66–67 | 218–220 | 920M | 393–397 | success | 400–401 |
| dense-quadratic8 | base | 2 ok | 259–260 | 239–242 | 2513–2514 | 6.59G | 3332–3346 | success | 3186–3187 |
| dense-quadratic8 | new | 2 ok | 184–187 | 177–178 | 1512–1517 | 6.19G | 2139–2144 | success | 2077–2091 |
| minrank_d_2_p_2_q_7_r_2 | base | 2 ok | 426–442 | 410–425 | 8684–14210 | 18.9G | 10728–16848 | success | 10954–17538 |
| minrank_d_2_p_2_q_7_r_2 | new | 2 ok | 346–348 | 339–342 | 5752–6354 | 18.1G | 8436–10708 | success | 7289–8764 |
| reimer6 | base | 2 ok | 200–216 | 155–183 | 1114–1204 | 2.84G | 1771–1827 | success | 1897–1963 |
| reimer6 | new | 2 ok | 151–155 | 122–126 | 591–623 | 2.69G | 1307–1343 | success | 1355–1362 |
| noon7 | base | 2 ok | 641–696 | 617–637 | 1901–1927 | 12.3G | 4833–5069 | success | 4450–4829 |
| noon7 | new | 2 ok | 575–617 | 560–607 | 1360–1429 | 10.9G | 4031–4040 | success | 4037–4121 |
| reimer7 | base | 2 ok | 2715–2935 | 2314–2327 | 42382–46244 | 112G | 64092–73826 | success | 63685–69272 |
| reimer7 | new | 2 ok | 2216–2225 | 1792–1842 | 30481–32729 | 104G | 53095–53214 | success | 53042–54652 |
| eco11 | base | 2 ok | 5173–5236 | 4115–4149 | 88941–97831 | 203G | 105461–105818 | success | 102500–104746 |
| eco11 | new | 2 ok | 3220–3249 | 2597–2657 | 55654–67030 | 141G | 68978–81308 | success | 69821–81623 |
| dense-quadratic10 | base | 2 ok | 5708–6059 | 5500–5801 | 252346–296987 | 405G | 87004–95740 | certificateExhausted allocatedBytes | 86102–90214 |
| dense-quadratic10 | new | 2 ok | 4244–4426 | 4151–4198 | 190273–201546 | 373G | 209009–211984 | success | 216423–234684 |

dense-quadratic10's base `certifyWith` and `basisWith` stop with
`certificateExhausted allocatedBytes` because the base driver caps the
end-to-end certificate allocation at `min packedBytes allocatedBytes = 2^40`
(1.10e12 B), while its standalone `verifyWith` uses `2^50`. Replay alone
reserves 9.93e11 B there (`verifyBytes`; 515M term slots), so the remaining F4
and witness reservations exceed the cap. These are cumulative logical
reservations, as `Budget` documents, not live memory. The driver now passes
`packedBytes := 2^50`, so both paths have the same cap and `certifyWith`
succeeds.

Campaign `producer-only` (`new` is a build with only the balanced-chain
producer, replay still portable):

| input | arm | samples | traced ms | guided ms | `verifyWith` ms | `verifyWith` work | `certifyWith` ms | `certifyWith` outcome | `basisWith` ms |
|---|---|---|---|---|---|---|---|---|---|
| cyclic7 | base | 2 ok | 529–553 | 491–519 | 3223–3379 | 6.67G | 4268–4534 | success | 4296–4298 |
| cyclic7 | new | 2 ok | 389–401 | 389–391 | 3068–3126 | 6.11G | 3875–3888 | success | 3865–3886 |
| kat8 | base | 2 ok | 102–105 | 96–97 | 367–379 | 1.01G | 578–596 | success | 524–540 |
| kat8 | new | 2 ok | 70–71 | 66–67 | 348–350 | 920M | 534–536 | success | 480–497 |

After this change cyclic7's `verifyWith` (about 0.95 s) is native forward
replay 0.18 s and the S-pair identities, through the existing native
combination accumulator, 0.61 s; on reimer6 the S-pair identities are 460 of
581 ms. They are the next replay target.

Alternatives measured on cyclic7 and dropped (single adjacent runs, ms):
regrouping each source's chain summands into one `multiply` node with a
polynomial factor (forward replay 2490 vs 1710: products by many-term factors
cost more than the merges they replace); a specialised list merge without the
length pass or the `%` (1670 vs 1680–1720); dropping each list value after its
last use (1560–1860 vs 1570–1590 plus the release afterwards); Barrett instead
of `%` in the combination accumulator (pair check 667–690 vs 698–758) and
sizing its table to the target (800–813 vs 650–703).

Kernel check on cyclic5 (one `decide +kernel` sample per file minus a baseline
file of the same declarations): the full `checkBasis` 122 s; forward
containment alone 86 s, the S-pair check 25 s, backward containment and shape
below 1 s each. `(replay … forward.nodes #[]).isSome`, which forces the
derivation skeleton without any polynomial arithmetic, already costs 28 s for
876 nodes. An 876-node scale chain costs 28–33 s with the `Array.push`
accumulator of `replay`, and nothing measurable above the baseline file with
the values kept newest first in a `List`: kernel indexing through the nested
pushes is quadratic in the number of nodes.


## Kernel replay and batched S-pair identities

Raw samples are in `hexgroebner-kernel-replay.jsonl`. Records with
`campaign: "compiled"` are `scripts/bench/groebner_certify.py` runs (`label`
`base` is the packed native replay branch at `ac130bc71`, `new` this branch),
in `base, new, new, base` order, pinned to one automatically leased CPU, 900 s
cap. Records with `campaign: "kernel"` are wall-clock times of `lake env lean`
on a file stating `checkBasis … = true := by decide +kernel` for an emitted
certificate (`arm` `before` at `ac130bc71`, `after` this branch), next to a
baseline file holding the same literal declarations without the check; kernel
time is the difference. Arms alternate order across the two repeats on one
pinned CPU. Campaigns `kernel-list-only`, `kernel-stages` and
`kernel-pair-variants` hold the intermediate measurements described below.
The host was shared (load 15–46 during these runs), and the `before` arm,
which allocates far more, varies most.

Three changes for the kernel:

* `checkContainment` and `Setting.checkDerivation` replay into a newest-first
  `List` (`replayList`) instead of pushing onto an `Array`; every kernel lookup
  into a chain of `Array.push` terms reduces through the chain again, so the
  `Array` store was quadratic in the node count. The compiled path still uses
  `replay` into an `Array`, related by `replayList_reverse`.
* The S-pair justification table of `checkPairs` is a `Nat` bitset
  (`Nat.testBit`, `|||`, `<<<`, all evaluated on GMP numbers by the kernel)
  instead of an `Array Bool` updated with `set!`, whose chain of updates the
  kernel reduces again on every lookup.
* `Certificate.sum` adds a row's products in balanced rounds (`sumRounds`)
  instead of a left fold.

Kernel time, cyclic5 and katsura5 (s, file minus baseline, one value per
repeat):

| input | before | after |
|---|---|---|
| cyclic5 | 90.3, 207.9 | 11.1, 17.2 |
| katsura5 | 312.6, 663.7 | 60.6, 92.9 |

katsura6 with this branch only: 1185 s for the file against 80 s for its
baseline, so about 1105 s of kernel time (one sample; resident memory reached
85 GB). The `before` arm was not run on katsura6.

An earlier campaign with only the `List` store (before at `ac130bc71`, after
an intermediate build; same method) measured cyclic5 83.1, 120.0 → 20.3, 21.9 s
and katsura5 230.3, 220.3 → 70.5, 69.5 s. With that store, single stage files
gave (file times, s), for cyclic5 (baseline 4.1 s): forward containment 8.2, backward 4.4,
S-pair check 19.4, shape 4.7; and for katsura5 (baseline 10.2 s): forward 17.8,
backward 10.4, S-pair check 68.0, shape 11.7. The forward arithmetic is
therefore about 4 s of cyclic5 and 8 s of katsura5 once the store is linear;
most of the 86 s formerly attributed to forward containment was the store.

The S-pair check alone, by variant (file times, one sample per file, s; baseline 4.2 s on
cyclic5 and 9.7 s on katsura5, the latter from the `kernel-list-only` baselines, since the variant baseline file failed to elaborate):

| variant | cyclic5 | katsura5 |
|---|---|---|
| `Array Bool` table, fold sum | 19.9 | 70.4 |
| `Array Bool` table, tree sum | 19.0 | 64.0 |
| `Array Bool` table, `combinationPortable` without the range test | 18.9 | 66.5 |
| `Array Bool` table, identities not decided | 15.3 | 25.6 |
| bitset, fold sum | 10.2 | 55.8 |
| bitset, tree sum (this branch) | 9.1 | 51.2 |
| bitset, identities not decided | 5.3 | 12.4 |

The `Array Bool` table cost about 10 s on cyclic5. What remains of the S-pair
check is deciding the quotient identities, `combination`, about 4 s on cyclic5
and 39 s on katsura5: products and merges of terms whose monomials are
`List Nat` exponent vectors, compared and added coordinate by coordinate.
Packing each monomial into one `Nat` (as the compiled packed path does in
64-bit words) is the natural next step, and would need a packed term order
with its correspondence to the list order.

For the compiled path, `verifyWith` decides every quotient row of the pair
check in one native call, `combinationsAttempt` (`ffi/combination.c`), through
`checkPairsBatched` (proved equal to `checkPairs`). At the base, cyclic7's
pair check was 620 ms, of which the single-row `combination` provider took
535 ms, about 500 ms of that converting addressed basis members (10.5M member
terms over 80805 entries). The batch converts each member once, keys rows that
fit `64 / n`-bit fields by one packed word, and reduces accumulated
coefficients modulo `p` only when a 64-bit sum would overflow. On cyclic7 the
pair check is now 170–250 ms (`--replay-stages`): the native batch 82–100 ms,
forming the S-polynomial targets 36 ms and the list walk 31 ms. Lazy reduction
alone, without the batch and packed keys, gave no measurable gain.

Campaign `compiled` (`verifyWith` work is unchanged; the native batch is
charged like the single-row provider):

| input | arm | samples | traced ms | guided ms | `verifyWith` ms | `verifyWith` work | `certifyWith` ms | `certifyWith` outcome | `basisWith` ms |
|---|---|---|---|---|---|---|---|---|---|
| cyclic7 | base | 2 ok | 387–413 | 379–399 | 917–944 | 6.11G | 1719–1787 | success | 1692–1771 |
| cyclic7 | new | 2 ok | 401–415 | 396–402 | 530–541 | 6.11G | 1390–1478 | success | 1298–1424 |
| kat8 | base | 2 ok | 70–71 | 67 | 225–226 | 920M | 401–404 | success | 403–409 |
| kat8 | new | 2 ok | 71–73 | 67–68 | 123–136 | 920M | 305–322 | success | 291–311 |
| reimer6 | base | 2 ok | 144–145 | 119–121 | 578–579 | 2.69G | 1254–1256 | success | 1276–1283 |
| reimer6 | new | 2 ok | 148–149 | 121–122 | 301–310 | 2.69G | 985–988 | success | 980–991 |
| noon7 | base | 2 ok | 563–570 | 512–513 | 1136–1152 | 10.9G | 3495–3520 | success | 3428–3529 |
| noon7 | new | 2 ok | 540–561 | 515–534 | 1043–1090 | 10.9G | 3474–3656 | success | 3320–3341 |
| dense-quadratic8 | base | 2 ok | 185–189 | 177–178 | 1521–1526 | 6.19G | 2149–2164 | success | 2086–2096 |
| dense-quadratic8 | new | 2 ok | 189–190 | 181–183 | 625–629 | 6.19G | 1253–1272 | success | 1231–1251 |
| minrank_d_2_p_2_q_7_r_2 | base | 2 ok | 345–364 | 342–345 | 5204–10367 | 18.1G | 7250–9335 | success | 6711–12229 |
| minrank_d_2_p_2_q_7_r_2 | new | 2 ok | 358–362 | 345–346 | 1384–1412 | 18.1G | 3359–3372 | success | 3233–3306 |

The `new` arm of this campaign predates the review fixes to the batch
(converting every addressed member before any accumulation, small minimum
tables, and an answer for an empty batch). On cyclic7 (`--replay-stages`, adjacent
`before, after, after, before` runs) the pair check of the final build is
199–200 ms against 192–194 ms for that arm. A pre-pass that also validated
every target and quotient term before accumulation took 223–225 ms against
189–193 ms and was dropped: a refusal is decided again by the portable path,
which costs far more than the native work it would have saved.

The ASan/UBSan harness `scripts/ci/check_groebner_rows.sh` now also builds
`ffi/certificate_native_selftest.c` with `ffi/replay.c` and
`ffi/combination.c`, linked to the Lean runtime, and checks both against a
dense reference, including malformed inputs, cap boundaries, both batch key
paths and table growth.

## Packed monomials and staged kernel checking

Raw samples are in `hexgroebner-kernel-packed.jsonl`. Records with campaign
`kernel-r1` or `kernel-r2` are wall-clock times and peak resident set sizes
of `lake env lean` on an emitted literal certificate. In arm `before` the file
states `checkBasis … = true := by decide +kernel` and runs at the kernel
replay branch (`861a72430`). Arm `after` is the same file on this branch.
Arm `staged` is the `--emit-parts 8` file on this branch. Each arm has a
baseline file with the same literal declarations and no check. All arms run
adjacently on one pinned CPU, alternating order across repeats. The `staged`
files of `kernel-r1` came from the first emitter, whose splitter moved each
part's last pair to the front of that part; they still checked, and they are
kept and marked. The host was heavily shared (load 40–165).

Two changes:

* `Certificate.Packed.checkPairs` decides the quotient identities with every
  exponent vector stored as one `Nat`: its digits in base `2M + 1`, where `M`
  is the largest exponent of the basis and the quotients. Comparison is by
  `Nat.blt` and the monomial product by `Nat.add`. `cmp_pack` proves that the
  packed comparison is `expCmp`, and `pack_addExp` proves that packing is
  additive. `checkPairs_eq` proves the packed check equal to
  `Certificate.checkPairs`, and `Setting.checkBasis` now uses it.
* The kernel forms of the term operations (`insertK`, `mergeK`, `mulTermK`,
  `beqK`, `cmpK`) are `List.rec` and `Nat.rec` folds that branch with
  `Bool.rec` on `Nat.blt` and `Nat.beq`. Each has a `@[csimp]` equation to
  its structural form. Compiled code runs `Certificate.checkPairs` itself
  (`@[csimp] checkPairs_csimp`).

The S-pair check alone, measured as the kernel's `type checking` time under
`set_option profiler true` (s, one value per run):

| variant | cyclic5 | katsura5 |
|---|---|---|
| exponent lists (`Certificate.checkPairs`) | 6.62 | 51.6, 49.8 |
| packed, structural recursion | — | 45.6, 47.4 |
| packed, recursor folds | 3.51 | 25.0, 25.8 |
| packed, recursor folds (this branch) | 3.28 | 29.4 |

Packing alone saves little. Comparing a list of at most 7 small entries costs
about as much as comparing GMP numbers, once the kernel has unfolded the
structural-recursion machinery around either. The recursor folds halve the
cost. On katsura5, the products of quotients with basis members are about
13 s of the 25 s, and the sum and final comparison about 6 s. A literal base
and literal modulus, tail-recursive merges, and list-backed arrays gave no
further gain.

Whole-file kernel time (file minus baseline, s) and peak resident memory:

| input | before | after | staged |
|---|---|---|---|
| cyclic5 | 32.3, 17.0, 17.4, 18.1 | 20.9, 13.1, 16.0, 9.9 | 14.8, 15.0 |
| katsura5 | 138.3, 91.6, 91.2, 68.3 | 47.7, 55.1, 51.9, 51.0 | 40.3, 40.8 |
| katsura6 | 979 | 458 | 441 |
| cyclic5 peak RSS | 2.9 GB | 2.4 GB | 1.7 GB |
| katsura5 peak RSS | 10.6 GB | 7.2 GB | 2.8 GB |
| katsura6 peak RSS | 86.6 GB | 56.3 GB | 15.6 GB |

The `before` and `after` values are the `kernel-r1` and then the `kernel-r2`
repeats. The `staged` values for cyclic5 and katsura5 are `kernel-r2` only.
katsura6 has one sample per arm, against an 80 s baseline.

The katsura6 memory comes from the kernel itself, not from how the checker
retains values. Checked one conjunct at a time, the exponent-list
specification peaked at 16 GB for forward containment, 3.6 GB for backward
containment and 72.7 GB for the S-pair check. Stack samples of the S-pair
check spend about 30% of their time freeing the type checker's state, and much
of the rest in its expression-keyed reduction caches. The kernel keeps every
term reduced within one declaration until that declaration ends, so one
`decide +kernel` over the whole check holds all intermediate polynomials of
all 540 pairs at once.

`Setting.checkBasis_of_stages`, `Certificate.Packed.checkPairs_of_stages` and
`checkPairList_chain` let a literal certificate be checked as separate
declarations:

* each containment;
* the shape;
* the packing base, stated as a literal;
* consecutive parts of the pair list, each passing the justified-pair bitset
  to the next as a literal;
* the final coverage.

`hexgroebner_certify --emit-parts K` writes this form, with at most `K` parts
of about equal quotient size. With 8 parts, the katsura6 peak is 15.6 GB,
about the forward containment's alone, and the time is unchanged.

Compiled `Setting.checkBasis` on the extension-field route
(`hexgroebner_extension`, `checkNanos`; campaigns `compiled-extension-*`) is
unchanged with `checkPairs_csimp`. Without it, compiled code ran the
structural packed operations and was 1.1–1.5× slower (`compiled-extension-r1`).
