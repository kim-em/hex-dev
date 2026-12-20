/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings
public import HexRealFormula

public section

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
  | .iff p q => s!"(.iff {body p} {body q})"

/-! # Refutation certificates -/

private def nat (k : Nat) : String := toString k
private def opt (f : α → String) : Option α → String
  | none => "none" | some a => s!"(some {f a})"
private def pair (a b : String) : String := s!"({a}, {b})"

def bpoly (p : BPoly) : String :=
  s!"(DensePoly.ofCoeffs {arr (p.toArray.toList.map zpoly)} : BPoly)"

def stepC (s : Step) : String :=
  s!"(⟨{int s.scale}, {bpoly s.quotient}, {bpoly s.next}, {int s.nextScale}, " ++
    s!"{bpoly s.carry}, {witness s.nextLead}⟩ : Step)"

def chainC (c : Chain) : String :=
  s!"(⟨{int c.scale}, {bpoly c.head}, {bpoly c.carry}, {witness c.headLead}, " ++
    s!"{list (c.steps.map stepC)}⟩ : Chain)"

def fact (f : Fact) : String :=
  s!"(⟨{chainC f.chain}, {dyadic f.lo}, {dyadic f.hi}, {witness f.loSide}, " ++
    s!"{witness f.hiSide}, {list (f.loSigns.map witness)}, {list (f.hiSigns.map witness)}, " ++
    s!"{witness f.atPoint}⟩ : Fact)"

def point (p : Cert.Point) : String :=
  s!"(⟨{sample p.sample}, " ++
    s!"{list (p.facts.map fun (j, f, fa) => s!"({j}, {terms f}, {fact fa})")}⟩ : Cert.Point)"

def cell : Cert.Cell → String
  | .root k a => s!"(.root {k} {a})"
  | .sector lo hi =>
    let b := opt fun (k, a) => pair (nat k) (nat a)
    s!"(.sector {b lo} {b hi})"

def prod (p : Cert.Prod) : String :=
  s!"(⟨{int p.c}, {int p.d}, {list (p.factors.map fun (j, k, e) => s!"({j}, {k}, {e})")}⟩ : Cert.Prod)"

def known (k : Cert.Known) : String := s!"(⟨{witness k.sign}, {prod k.factors}⟩ : Cert.Known)"

mutual
partial def node : Cert.Node → String
  | .conflict c m p a =>
    s!"(.conflict {cell c} {list (m.map nat)} {point p} {list (a.map (opt known))})"
  | .split c m p s => s!"(.split {cell c} {list (m.map nat)} {point p} {cover s})"

partial def cover : Cert.Cover → String
  | .mk fam proj chain children assign =>
    let bnd (b : Cert.Boundary) :=
      s!"(⟨{list (b.aliases.map fun (k, a) => pair (nat k) (nat a))}, {point b.point}⟩ : Cert.Boundary)"
    s!"(.mk {list (fam.map terms)} {list (proj.map prod)} {list (chain.map bnd)} " ++
      s!"{list (children.map node)} {list (assign.map nat)} : Cert.Cover)"
end

namespace Covering

def chainWitness : Option Hex.Coverings.Chain.Witness → String
  | none => "none"
  | some w =>
    let c := w.cert
    let kl (l : List KPoly) := list (l.map terms)
    let steps := c.steps.map fun s => s!"⟨{terms s.h}, {kl s.next}⟩"
    let pt := match w.point with
      | none => "none"
      | some p => s!"(some ⟨{p.W}, {list (p.vars.map fun (ab : Nat × Nat) => s!"({ab.1}, {ab.2})")}⟩)"
    s!"(some ⟨{kl w.f}, {kl w.g}, ⟨{terms c.h₂}, {kl c.g₃}, {list steps}⟩, {pt}⟩)"

def resCerts (rc : Hex.CAD.Cert.ResCerts) : String :=
  s!"⟨{list (rc.args.map chainWitness)}, " ++
    s!"{list (rc.prim.map fun m => list (m.map fun ps => list (ps.map chainWitness)))}⟩"

def cell : Covering.Cell → String
  | .section i => s!"(.section {i})"
  | .sector lo hi => s!"(.sector {opt nat lo} {opt nat hi})"

mutual
partial def node : Covering.Node → String
  | .conflict c m p a =>
    s!"(.conflict {cell c} {list (m.map nat)} {point p} {list (a.map (opt known))})"
  | .split c m p s => s!"(.split {cell c} {list (m.map nat)} {point p} {cover s})"

partial def cover : Covering.Cover → String
  | .mk fam req chain children assign certs =>
    let bnd (b : Covering.Bound) := s!"(⟨{b.member}, {b.index}, {point b.point}⟩ : Covering.Bound)"
    -- Collins' certificates carry no chain certificates, and print as before.
    let certs := if certs.isEmpty then "" else s!" {list (certs.map resCerts)}"
    s!"(.mk {list (fam.map terms)} {list (req.map prod)} {list (chain.map bnd)} " ++
      s!"{list (children.map node)} {list (assign.map nat)}{certs} : Covering.Cover)"
end

end Covering

end Hex.Coverings.Literal
