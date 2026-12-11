/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexRealFormula

/-!
Lean source for literal certificates. The emitter prints closed terms that a
fresh module elaborates and checks with `decide +kernel`, so kernel replay
is measured on exactly the exported data.
-/

namespace Hex.Coverings.Literal

open Hex Hex.RealFormula

private def list (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"
private def arr (xs : List String) : String := "#" ++ list xs
private def int (z : Int) : String := if z < 0 then s!"({z})" else toString z

def zpoly (p : ZPoly) : String := s!"(DensePoly.ofCoeffs {arr (p.toArray.toList.map int)} : ZPoly)"

def dyadic (d : Dyadic) : String :=
  let q := d.toRat
  s!"(Dyadic.ofIntWithPrec {int q.num} {q.den.log2})"

def endpoint : Endpoint Dyadic → String
  | .negInf => ".negInf" | .posInf => ".posInf"
  | .finite d => s!"(.finite {dyadic d})"

def step (s : RemainderStep Int) : String :=
  s!"⟨{int s.leftScale}, {zpoly s.quotient}, {int s.rightScale}⟩"

def chain (c : SignedRemainderChain Int) : String :=
  let terminal := match c.terminal with
    | none => "none"
    | some (a, p) => s!"(some ({int a}, {zpoly p}))"
  s!"⟨{arr (c.chain.toList.map zpoly)}, {arr (c.degrees.toList.map toString)}, " ++
    s!"{step c.initial}, {arr (c.steps.toList.map step)}, {terminal}⟩"

def tarski (c : IntTarskiCertificate) : String :=
  s!"(⟨(), {zpoly c.head}, {zpoly c.queryPoly}, {endpoint c.lower}, {endpoint c.upper}, " ++
    s!"{chain c.squarefree}, {chain c.remainders}, {arr (c.lowerSigns.toList.map int)}, " ++
    s!"{arr (c.upperSigns.toList.map int)}, {c.lowerVariations}, {c.upperVariations}, " ++
    s!"{int c.value}⟩ : IntTarskiCertificate)"

def sample (s : LiteralSample) : String :=
  let coords := s.coords.map fun (a, d) => s!"({zpoly a}, {d})"
  s!"(\{ m := {zpoly s.m}, lo := {dyadic s.lo}, hi := {dyadic s.hi}, " ++
    s!"coords := {list coords}, count := {tarski s.count} } : LiteralSample)"

def witness (w : SignWitness) : String :=
  s!"(\{ scale := {int w.scale}, quotient := {zpoly w.quotient}, " ++
    s!"remainder := {zpoly w.remainder}, sign := {int w.sign}, cert := {tarski w.cert} } : SignWitness)"

def model (c : ModelCert) : String :=
  s!"(\{ sample := {sample c.sample}, signs := {list (c.signs.map witness)} } : ModelCert)"

def cmp : Cmp → String
  | .eq => ".eq" | .ne => ".ne" | .lt => ".lt" | .le => ".le" | .gt => ".gt" | .ge => ".ge"

def terms (p : MvPoly.Kernel.PolyList Int) : String :=
  list (p.map fun (e, c) => s!"({list (e.map toString)}, {int c})")

def body : Kernel.Body → String
  | .atom p c => s!"(.atom {terms p} {cmp c})"
  | .tt => ".tt" | .ff => ".ff"
  | .not p => s!"(.not {body p})"
  | .and p q => s!"(.and {body p} {body q})"
  | .or p q => s!"(.or {body p} {body q})"

end Hex.Coverings.Literal
