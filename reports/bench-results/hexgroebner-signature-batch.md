# HexGroebner: signature batches count kept signatures

The signature route caps a round at `batchSize` (default 1024) distinct
signatures of the least degree class. The cap used to count every pending
copy of the class, before the syzygy criterion. Now, when the criterion can
be applied to the whole class (no packed copies, or `screenAdmits` admits
them), it is applied first, and the cap counts only the signatures it keeps.
The kept rest of the class stays pending, interned.

## Profile

A per-round trace (degree, pending copies, selected signatures, matrix rows,
columns, zero reductions, new elements, multiply-adds) was collected once per
input under `.auto`, with the cap at 1024 and with whole degree classes. Only
two inputs have a class over 1024 copies before the handover:

- **eco14-15**: 55 labelled matrices with the copy cap, 21 with whole classes.
  The class at degree 12 takes 7 rounds with the copy cap, which select 287,
  113, 19, 12, 4, 12 and 1 signatures. Each round rebuilds a reducer closure of
  37k–44k rows, because most of each 1024-signature prefix is discarded by the
  syzygy criterion.
- **kat14-15**: 22 matrices with the copy cap, 14 with whole classes.

In each split class, the rounds together build the same number of signature rows,
zero reductions and new elements as the whole class does. For example:

- eco14-15, degree 8: 2110 rows, 1098 zero reductions, 1066 elements;
- eco14-15, degree 12: 432 rows, 250 zero reductions, 246 elements;
- kat14-15, degree 9: 1119 rows.

So on the signature route, splitting a class removes no rows. It only repeats
symbolic preprocessing. Plain F4 is different: there an early batch's elements
make the rest of the class redundant under the chain criterion
(KLYZ13-15 in [hexgroebner-probe-batch.md](hexgroebner-probe-batch.md)).

cyclic9-15, noon10-15, KLYZ13-15, reimer8-15, minrank q10 and
triangular150-15 have identical traces under both policies. Their labelled
phases (at most 10 matrices, all under 1024 selected signatures) hand over
before any class reaches the cap, and eco15-2 never enters the labelled phase.
On these inputs, the cyclic9 and noon10 slowdowns seen with whole classes do
not come from the signature cap. Their labelled rounds are unchanged.

With the cap counting kept signatures:

- eco14-15 has 31 matrices. Degrees 6–10 split into two or three rounds of 1024
  kept signatures, and every class from degree 11 up is one round.
- kat14-15 has 16 matrices. Degrees 8 and 9 each split once.
- dense-quadratic12-15 loses 5 rounds without a matrix, in which every selected
  signature was a syzygy signature.

The cap still bounds the signature rows of a matrix. Peak RSS on kat14-15
rises from 1.67 to 1.83 GB, because its degree 10–12 classes, which the copy
cap split into rounds of 15–562 signature rows, are now one matrix each. The largest
frame grows from 85.8M to 92.3M entries, against the 8 GiB frame cap.

## Matched A/B

A is main `64eac1d1f` and B is this change. The run uses
`scripts/bench/groebner_ab.py`, six adjacent AB/BA pairs per input, one leased
CPU and process CPU time, with the default `.auto` route. Every pair returned
the same basis.

| Input | Median A ms | B/A | Pair range | Peak RSS A/B KiB | Counters |
|---|---:|---:|---|---:|---|
| eco14-15 | 20376.2 | 0.765 | 0.747–0.784 | 679716/731596 | changed |
| eco14-31 | 24149.0 | 0.830 | 0.822–0.847 | 477240/532200 | changed |
| eco15-2 | 5276.2 | 1.010 | 0.921–1.065 | 687600/687536 | identical |
| cyclic9-15 | 24994.3 | 1.001 | 0.989–1.007 | 1002340/1001776 | work only |
| noon10-15 | 43442.0 | 0.992 | 0.972–1.010 | 1162456/1162704 | identical |
| kat14-15 | 26979.0 | 0.920 | 0.821–0.998 | 1668016/1834196 | changed |
| KLYZ13-15 | 5085.1 | 0.998 | 0.995–1.001 | 386620/386704 | identical |
| reimer8-15 | 11529.1 | 1.016 | 0.994–1.089 | 954056/953980 | identical |
| dense-quadratic12-15 | 1946.2 | 0.990 | 0.969–1.006 | 359572/357316 | changed |
| minrank q10-15 | 14393.0 | 0.993 | 0.951–1.018 | 506032/505832 | work only |
| triangular150-15 | 5087.7 | 0.997 | 0.985–1.017 | 316620/316784 | identical |

B/A is the geometric mean over pairs of the candidate-time ratio. The process CPU ratios agree with it to within 0.003. "Identical"
means every statistic, `work` included, is equal in every pair, so both arms
run the same computation. "Work only" means the criterion is charged for the
whole class.

reimer8-15 and eco15-2 run identical computations, and their first sessions
were inconclusive (one pair at 1.089 and two above 1.05, with load 39–132 on
192 CPUs). An unchanged rerun of those two inputs:

| Input | Median A ms | B/A | Pair range | Peak RSS A/B KiB | Counters |
|---|---:|---:|---|---:|---|
| reimer8-15 | 11270.3 | 1.001 | 0.995–1.006 | 954296/954240 | identical |
| eco15-2 | 5309.3 | 1.021 | 0.943–1.093 | 688736/687476 | identical |

eco15-2 is a GF(2) input. `.auto` sends it to plain F4 before any labelled
state is built, so it never runs the changed code, and its counters are
identical in every pair. Its pairs spread over ±8% in both sessions, with no
order effect. Over all 12 pairs B/A is 1.016, with 95% t-interval
[0.983, 1.050].

An earlier session on main `7bb7f17de`, before #11736, gave eco14-15 0.761,
eco14-31 0.821, kat14-15 0.927 and the other inputs 0.990–1.021.
