/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexMvFactor.Leading
public import HexMvFactor.Leading

public section

namespace Hex.MvFactor

open Hex
open Hex.MvPoly

private def y : MvPoly 1 Int Mono.lex := X 0
private def atFive : Fin 1 → Int := fun _ => 5
private def h₁ : ZPoly := DensePoly.ofList [1, 10]
private def h₂ : ZPoly := DensePoly.ofList [5, 3]

/- The integer content is forced across both leading coefficients:
   `(2y, 3)`, not `(6y, 1)`. -/
private def splitContent : Decomp 1 Mono.lex :=
  { content := 6
    factors := [⟨y, 1⟩] }

#guard
  match distribute? 0 Mono.lex atFive splitContent [h₁, h₂] 1 with
  | some (leading, images) =>
      leading == [C 2 * y, C 3] && images == [h₁, h₂]
  | none => false

/- The separated residual of `Ω(5) = 6` against `2` is `3`, but
   multiplicity counting must still divide by the full value `6`: `9` has no
   full division, while dividing by the residual would count two. -/
private def sharedScalar : Decomp 1 Mono.lex :=
  { content := 2
    factors := [⟨y + 1, 2⟩] }

private def sharedImage : ZPoly := DensePoly.ofList [1, 9]

#guard nonDivisors 2 [6] == some [3]
#guard runningCounts 9 [(6, 2)] == ([0], 9)

/- The image content holds the contents of the evaluated true factors, so it
   multiplies `lc h` in the count.  For an irreducible target with
   `Λ = 2(y + 1)²` whose image at `y = 5` is `8·(9x + 1)`, the content `8`
   shares the prime `2` with `Ω(5) = 6`, and `6² ∣ 9 · 8` assigns both copies
   of `Ω` to the one factor. -/
#guard
  match distribute? 0 Mono.lex atFive sharedScalar [sharedImage] 8 with
  | some (leading, images) =>
      leading == [C 2 * (y + 1) ^ 2] && images == [DensePoly.ofList [8, 72]]
  | none => false

/- The running division takes the entries last first.  For
   `(y(y + 4)x + 2)((y + 15)x + 1)` at `y = 6`, the image is
   `2·(30x + 1)(21x + 1)`.  The value `6` of `y` divides `2 · 21` as well as
   `2 · 30`, but `21` is taken from `2 · 21` first, so `y` goes only to the
   first factor. -/
private def atSix : Fin 1 → Int := fun _ => 6

private def runningLeading : Decomp 1 Mono.lex :=
  { content := 1
    factors := [⟨y, 1⟩, ⟨y + 4, 1⟩, ⟨y + 15, 1⟩] }

#guard
  match distribute? 0 Mono.lex atSix runningLeading
      [DensePoly.ofList [1, 30], DensePoly.ofList [1, 21]] 2 with
  | some (leading, images) =>
      leading == [y * (y + 4), y + 15] &&
        images == [DensePoly.ofList [2, 60], DensePoly.ofList [1, 21]]
  | none => false

/- A value without a factor distinct from all earlier values is rejected by
   the non-divisor condition. -/
#guard nonDivisors 6 [12] |>.isNone

end Hex.MvFactor
