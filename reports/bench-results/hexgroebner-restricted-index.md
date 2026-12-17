# Reducer index over the eligible basis elements

Each F4 round builds a divisibility trie for symbolic preprocessing. Under
`grlex` and `grevlex` the trie now holds only the elements that are still
eligible for new pairs (`PairQueue.restrict`). The leading monomial of an
element that Gebauer–Möller installation retired is a multiple of an eligible
element's leading monomial, so the smaller trie finds a reducer for every
monomial that the whole-basis trie does. Under `lex` and block orders the trie
still holds the whole basis.

## Why the order matters

On the conformance fixtures (`conformance-fixtures/HexGroebner/f4.jsonl`, 406
records per order), dropping retired reducers changes the statistics as
follows:

| Order | Work | Rounds |
|---|---:|---:|
| grlex | 0.989 | 812 → 812 |
| grevlex | 0.988 | 794 → 794 |
| lex | 1.116 | 1319 → 1595 |
| lex(1),grlex | 1.105 | 952 → 1168 |
| grevlex(1),grevlex | 1.110 | 910 → 1126 |
| lex(1),grlex(1),grevlex | 1.116 | 1319 → 1595 |

Under the non-graded orders a retired element's pairs with the elements that
retired it are often still queued, and reducing by the retired element performs
those reductions early. Every basis is unchanged under every order. With the
order gate, only the 306 `grlex` and 306 `grevlex` records change, all of them
in statistics only.

## Corpus check

All 122 inputs of the primary corpus v3 slice plus `triangular100-15` and
`triangular100-31` were run once on each binary, with one leased CPU per input.
Every complete reduced basis and result kind is identical.

## Matched A/B

A is main `598a91041` and B is this change. The run uses six adjacent AB/BA
pairs per input, `scripts/bench/groebner_ab.py` on one leased CPU, and the
shared dev host (1-minute load 44–63).

| Input | Median A ms | B/A | Pair range | Peak RSS A/B KiB |
|---|---:|---:|---|---:|
| triangular100-15 | 2279.9 | 0.515 | 0.483–0.541 | 107360/96336 |
| triangular150-15 | 11724.3 | 0.443 | 0.435–0.449 | 325664/316776 |
| triangular150-31 | 11558.9 | 0.444 | 0.440–0.447 | 326480/314896 |
| kat14-15 | 27136.2 | 0.991 | 0.978–1.000 | 1668536/1668360 |
| eco14-15 | 21347.5 | 0.995 | 0.981–1.010 | 676368/676032 |
| cyclic9-15 | 25913.5 | 0.991 | 0.972–1.010 | 986120/1002328 |
| reimer8-15 | 11616.2 | 0.999 | 0.990–1.012 | 944568/954544 |
| dense-quadratic12-15 | 1950.5 | 0.986 | 0.979–0.996 | 359804/359608 |
| minrank_d_2_p_2_q_10_r_2-15 | 14373.5 | 0.994 | 0.990–1.000 | 506284/506260 |
| noon10-15 | 43245.9 | 1.012 | 0.983–1.031 | 1159632/1162976 |
| KLYZ13-15 | 5082.3 | 0.987 | 0.980–0.992 | 363208/386808 |

In the single-run corpus check, triangular200-15 and triangular200-31 went from
34.5 s to 15.8 s. The GF(2) triangular inputs did not change.
