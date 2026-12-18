/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexRealRoots
open Hex

/-- Pseudo-random nonzero coefficients in [-9, 9], odd leading coefficient. -/
def coeffList (D seed : Nat) : List Int :=
  let rec go : Nat → Nat → List Int
    | 0, _ => []
    | k + 1, s =>
      let s' := (s * 1103515245 + 12345) % 2147483648
      let v : Int := ((s' / 65536) % 9 : Nat) + 1
      let v := if (s' / 16) % 2 == 0 then v else -v
      v :: go k s'
  let cs := go (D + 1) seed
  -- force odd leading coefficient
  cs.take D ++ [if cs.getLast! % 2 == 0 then cs.getLast! + 1 else cs.getLast!]

def litInt (i : Int) : String := if i < 0 then s!"({i})" else s!"{i}"
def litPoly (p : ZPoly) : String :=
  "(DensePoly.ofCoeffs #[" ++ ", ".intercalate (p.coeffs.toList.map litInt) ++ "] : ZPoly)"
def litDy (d : Dyadic) : String :=
  match d with
  | .zero => "(0 : Dyadic)"
  | .ofOdd n k _ => s!"(Dyadic.ofIntWithPrec {litInt n} {litInt k})"
def litEnd : Endpoint Dyadic → String
  | .finite d => s!"(.finite {litDy d})"
  | _ => panic! "infinite endpoint"
def litStep (s : RemainderStep Int) : String :=
  s!"⟨{litInt s.leftScale}, {litPoly s.quotient}, {litInt s.rightScale}⟩"
def litChain (c : SignedRemainderChain Int) : String :=
  let term := match c.terminal with
    | none => "none"
    | some (a, q) => s!"(some ({litInt a}, {litPoly q}))"
  "⟨#[" ++ ", ".intercalate (c.chain.toList.map litPoly) ++ "], #[" ++
    ", ".intercalate (c.degrees.toList.map toString) ++ "], " ++ litStep c.initial ++ ", #[" ++
    ", ".intercalate (c.steps.toList.map litStep) ++ "], " ++ term ++ "⟩"
def litCert (c : IntTarskiCertificate) : String :=
  "(⟨(), " ++ litPoly c.head ++ ", " ++ litPoly c.queryPoly ++ ", " ++ litEnd c.lower ++ ", " ++
    litEnd c.upper ++ ", " ++ litChain c.squarefree ++ ", " ++ litChain c.remainders ++ ", #[" ++
    ", ".intercalate (c.lowerSigns.toList.map litInt) ++ "], #[" ++
    ", ".intercalate (c.upperSigns.toList.map litInt) ++ "], " ++ toString c.lowerVariations ++ ", " ++
    toString c.upperVariations ++ ", " ++ litInt c.value ++ "⟩ : IntTarskiCertificate)"

def emit (D : Nat) : IO Unit := do
  let p : ZPoly := DensePoly.ofCoeffs (coeffList D 12345).toArray
  -- Cauchy bound is ≤ 1 + 9 = 10, so (-21/2, 21/2) holds every real root; odd lc excludes half-integer roots
  let I : DyadicInterval := ⟨Dyadic.ofIntWithPrec (-21) 1, Dyadic.ofIntWithPrec 21 1, by decide⟩
  match IntTarskiCertificate.certify p 1 I with
  | none => IO.println s!"D={D}: certify returned none"
  | some c =>
    IO.println s!"D={D}: sqfree L={c.squarefree.chain.size} rem L={c.remainders.chain.size} value={c.value} degs={c.remainders.degrees.toList.take 5} check={IntTarskiCertificate.check p 1 I c.value c}"
    IO.FS.writeFile s!"./cert{D}.txt" (litCert c)

#eval emit 64
#eval emit 256
