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

