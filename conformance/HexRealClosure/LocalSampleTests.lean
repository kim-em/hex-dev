/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.Sample
public import HexRealClosure.SampleSigns

/-!
# Local section and sector sample conformance checks

Checks section and sector samples of `family` for polynomial families over `ℚ` with irrational
roots, and over `ℚ(ε)` with infinitesimally close roots.

- **Oracle:** none (expected values are hand-computed sign vectors of each family on its sections
  and sectors)
- **Mode:** always
- **Covered operations:**
  - `family`
  - `Family.sections`
  - `Family.sectors`
  - `Family.sector?`
  - `Family.sectorBetween?`
  - `Family.cells`
  - `Family.boundaries`
  - `Sample.sector`
- **Covered properties:**
  - sample sign vectors match the expected section and sector signs and the ordinary cell signs
  - each sample lies in its cell, and its context adds at most two root levels
  - `sectorBetween?` accepts adjacent boundaries and the outer rays, and rejects reversed,
    non-adjacent or non-boundary endpoints, and so does the checked `Sample.sector`
  - an irreducible cubic yields three boundaries, and `X² - 2` and `(X² - 2)(X² - 3)` yield four
- **Covered edge cases:**
  - repeated roots (`q` and `q²`), which merge into shared boundaries
  - a family of a nonzero constant and the zero polynomial, with the whole line as one sector
  - roots `ε` and `2ε` in `ℚ(ε)`
  - an out-of-range sector index
-/

namespace Hex.RealClosure.Tower.Sample.LocalTests

private def registry : BaseContext.Registry := fun _ => none
private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def check {parent : Context registry} {ps : List parent.Poly}
    (f : Family parent ps) (sections sectors : List (List Int)) : IO Unit := do
  let actualSections := f.sections
  let actualSectors := f.sectors
  require (actualSections.map (fun s => s.signs ps) == sections) "local section signs differ"
  require (actualSectors.map (fun s => s.signs ps) == sectors) "local sector signs differ"
  for s in actualSections ++ actualSectors do
    require (s.cell.contains s.value) "local sample is outside its cell"
    require (s.input.context.signature.roots.length ≤ parent.signature.roots.length + 2)
      "local sector collected unrelated root contexts"
  require (f.sector? (f.boundaries.length + 1)).isNone "local invalid index accepted"
  require (f.cells.map (fun region => region.localSigns ps) == sections ++ sectors)
    "infinitesimal sector signs differ from ordinary cell signs"

private def run : IO Unit := do
  let base := Context.base (BaseContext.rational registry)
  let x : base.Poly := DensePoly.ofCoeffs #[0, 1]
  let q := x * x - DensePoly.C (1 + 1)
  let duplicates := family base [q, q * q]
  require (duplicates.boundaries.length == 2) "irrational duplicate roots survived sorting"
  check duplicates [[0, 0], [0, 0]] [[1, 1], [-1, 1], [1, 1]]
  let some lower := duplicates.boundaries[0]?
    | throw (IO.userError "missing negative irrational boundary")
  let some upper := duplicates.boundaries[1]?
    | throw (IO.userError "missing positive irrational boundary")
  require (duplicates.sectorBetween? (.finite lower) (.finite upper)).isSome
    "local irrational bounded request rejected"
  require (duplicates.sectorBetween? (.finite upper) (.finite lower)).isNone
    "local reversed irrational request accepted"
  require (duplicates.sectorBetween? .negInf (.finite lower)).isSome "local left ray rejected"
  require (duplicates.sectorBetween? (.finite upper) .posInf).isSome "local right ray rejected"
  require (duplicates.sectorBetween? (.finite lower) (.finite (.point 0))).isNone
    "local non-boundary point accepted"
  let cubic := x * x * x - DensePoly.C (1 + 1 + 1) * x + DensePoly.C 1
  let three := family base [cubic]
  require (three.boundaries.length == 3) "irreducible cubic lost roots"
  check three [[0], [0], [0]] [[-1], [1], [-1], [1]]
  let quartic := q * (x * x - DensePoly.C (1 + 1 + 1))
  let mixed := family base [q, quartic]
  require (mixed.boundaries.length == 4) "mixed irrational family has duplicate or missing roots"
  check mixed [[1, 0], [0, 0], [0, 0], [1, 0]]
    [[1, 1], [1, -1], [-1, 1], [1, -1], [1, 1]]
  let some first := mixed.boundaries[0]?
    | throw (IO.userError "missing first mixed boundary")
  let some last := mixed.boundaries[3]?
    | throw (IO.userError "missing last mixed boundary")
  require (mixed.sectorBetween? (.finite first) (.finite last)).isNone
    "local non-adjacent irrational boundaries accepted"
  let whole := family base [DensePoly.C (1 + 1 : base.Value), 0]
  check whole [] [[1, 0]]
  require (whole.sectorBetween? .negInf .posInf).isSome "local whole line rejected"
  let staged := (BaseContext.rational registry).infinitesimal
  let inf := Context.base staged
  let epsilon : inf.Value := BaseContext.Element.infinitesimal (BaseContext.rational registry)
  let y : inf.Poly := DensePoly.ofCoeffs #[0, 1]
  let close := (y - DensePoly.C epsilon) * (y - DensePoly.C (epsilon + epsilon))
  let infinitesimal := family inf [close]
  check infinitesimal [[0], [0]] [[1], [-1], [1]]
  require (infinitesimal.sectorBetween? (.finite (.point epsilon))
    (.finite (.point (epsilon + epsilon)))).isSome "local infinitesimal gap request rejected"
  let some bounded := Sample.sector base [q, q * q] (.finite lower) (.finite upper)
    | throw (IO.userError "checked bounded sector rejected")
  require (bounded.signs [q, q * q] == [-1, 1] && bounded.cell.contains bounded.value)
    "checked bounded sector has wrong signs or lies outside its cell"
  require (Sample.sector base [q] (.finite upper) (.finite lower)).isNone
    "checked reversed sector accepted"
  require (Sample.sector base [q, quartic] (.finite first) (.finite last)).isNone
    "checked non-adjacent sector accepted"
  require (Sample.sector base [q] .negInf .posInf).isNone "checked whole line ignored boundaries"
  require (Sample.sector base [DensePoly.C (1 + 1 : base.Value), 0] .negInf .posInf).isSome
    "checked root-free whole line rejected"
  require (Sample.sector base [x] .negInf (.finite (.point 0))).isSome
    "checked left ray at a point boundary rejected"
  require (Sample.sector base [x] (.finite (.point 0)) (.finite (.point 1))).isNone
    "checked sector with a non-boundary endpoint accepted"
  IO.println "local section and sector samples passed"

#eval run

end Hex.RealClosure.Tower.Sample.LocalTests
