# hex-sign-det

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-sign-det` implements Ben-Or–Kozen–Reif sign determination: for a
squarefree univariate polynomial `P` over an ordered field and an ordered
list of query polynomials, it computes how many distinct roots of `P` in an
open interval realize each sign condition. It also provides Thom encodings
of selected roots, their comparison, the signs of further polynomials at a
selected root, and literal replay certificates for all of these. It runs
Tarski queries through [`hex-sturm`](https://github.com/kim-em/hex-dev/tree/main/HexSturm)
and solves the integer moment systems with
[`hex-matrix`](https://github.com/leanprover/hex-matrix),
[`hex-row-reduce`](https://github.com/leanprover/hex-row-reduce) and
[`hex-rank`](https://github.com/kim-em/hex-dev/tree/main/HexRank); polynomials come from
[`hex-poly`](https://github.com/leanprover/hex-poly). It does not import
Mathlib. The correspondence with real roots is proved in
[`hex-sign-det-theory`](https://github.com/kim-em/hex-dev/tree/main/HexSignDetTheory).
The [implementation overview](https://github.com/kim-em/hex-dev/blob/main/HexSignDet/OVERVIEW.md) describes the replay, graph and
codec interfaces in detail, and the
[manual](https://kim-em.github.io/hex-dev/find/?domain=Verso.Genre.Manual.section&name=hex-sign-det)
explains the API with checked examples.

# Quickstart

`hex-sign-det` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexSignDet`.

```lean
import HexSignDet
open Hex Hex.SignDet

def x : DensePoly Rat := DensePoly.ofCoeffs #[0, 1]
def p : DensePoly Rat := DensePoly.ofCoeffs #[-1, 0, 1]

-- The roots -1 and 1 of x² - 1 give signs [-1, -1] and [1, 0] for [x, x - 1].
#guard (determine Sturm.orderSign 7 p .negInf .posInf [x, x - 1]).map
  (fun t => t.rows.toList) = some [([-1, -1], 1), ([1, 0], 1)]

-- The sign of the derivative 2x selects each root of x² - 1 on the whole line.
def accepted (signs : List Int) : Bool :=
  match Descriptor.build Sturm.orderSign 7 ⟨7, p, .negInf, .posInf, [1], signs⟩ with
  | .ok (.ok _) => true
  | _ => false

#guard accepted [-1] && accepted [1] && !accepted [0]
```

# Functionality

- `determine` returns the sparse `SignTable` of a head polynomial and an
  ordered query list on an open interval with finite or infinite endpoints;
  `SignTable.count` returns zero for omitted conditions.
  `determinePrepared` and `buildTablePrepared` reuse a `Sturm.PreparedDomain`.
- `System.check` validates an integer moment system (the BKR matrix, its
  scaled left inverse and nonnegative counts); `Replay.check` replays a
  finite tree of BKR nodes with their Tarski and rank certificates.
- `Dag.encode`, `Dag.replay?` and `Dag.validate?` share repeated subtrees of
  replay evidence; `Dag.decodeBytes` reads the versioned byte codec.
- `Descriptor.build` validates a Thom encoding (a list of derivative signs)
  as selecting exactly one root; `Descriptor.buildRoots` returns every root
  as a full Thom encoding, in increasing order.
- `Thom.compareSigns` and `Descriptor.fullOrder` compare full Thom
  encodings of the same polynomial; `Descriptor.buildComparison` and
  `Descriptor.buildReencoding` compare roots of different polynomials through a
  checked common multiple.
- `Descriptor.signAt` and `SelectedSigns` give the signs of query
  polynomials at a selected root; `Descriptor.complete` extends a partial
  Thom encoding to all derivatives, and `Descriptor.convert` transports a
  descriptor along a change of coefficients.

# Verification

The finite algebra is proved here: acceptance of the moment-system checker
is characterized exactly (`System.check_eq`), accepted counts are the unique
integer solution (`System.unique`), support pruning keeps every positive
coordinate, graph encoding and expansion preserve the literal replay tree,
and decoding accepted bytes retains the tree checker's evidence. No `sorry`
remains in the library.

The correspondence with mathematical roots is proved in
[`hex-sign-det-theory`](https://github.com/kim-em/hex-dev/tree/main/HexSignDetTheory),
for any coefficient interpretation into an ordered real closed field that
respects the arithmetic and the sign operation. Its headline theorem states
that a returned table has the exact root count for every sign condition:

```lean
theorem determine_correct (context : Ctx) (p : DensePoly E) (a b : Endpoint E)
    (qs : List (DensePoly E)) (reduced : Bool) (table : SignTable qs.length)
    (h : determine sign context p a b qs reduced = some table) :
    HexSturmTheory.Domain f hz p a b ∧ ∀ word,
      table.count word = ((Tarski.rootsIn (interpret f hz p) (a.map f) (b.map f)).filter
        (fun x => signsAt f hz qs x = word)).card
```

The companion also proves soundness of arbitrary accepted replay
certificates, success of the producers on every valid domain, and the
correctness of Thom root lists, comparison, re-encoding, signs at a
selected root and coefficient conversion. It does not construct an
embedding of an arbitrary nested tower into the ordinary reals.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
