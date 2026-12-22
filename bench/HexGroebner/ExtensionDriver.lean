/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexGroebner.Extension
import HexGFqField.Example
import HexPrimality.Search
import Lean.Data.Json.Parser
import Lean.Data.Json.FromToJson.Basic

/-! Timing driver for the generic extension-field route.

Input is one JSON object: `field` (a name below), `variables`, `order` and
`generators`, each a list of `[exponents, code]` terms in descending lex
storage. With `--checked` the driver makes exactly one checked `basisWith`
call (production of the basis, both containments and the sparse S-pair
witnesses, then independent `Setting.checkBasis` replay) and prints its time
and the reduced basis; this is the timed arm. With `--candidate` it makes
exactly one unchecked `computeWith` call and prints its time and the candidate,
so that the process time is that of the candidate. Without either, the driver also
times the unchecked candidate (`computeWith`) and the replay alone, and reports
certificate sizes. `--route` fixes the producer; every output reports the
producer that ran. -/

namespace Hex.Groebner.ExtensionDriver

open Lean Hex

private def gf625 (_ : Unit) : Adapter :=
  Adapter.gfq GFqField.Example.modulus GFqField.Example.modulus_pos_degree
    GFqField.Example.prime_five GFqField.Example.modulus_irreducible

/-- The quotient field `F_p[a]/(f)` for a monic `f` given by its residue
coefficients from the constant term upward, admitted by the checked Rabin
irreducibility test. -/
private def rabin (p : Nat) [ZMod64.Bounds p] (hp : Hex.Nat.Prime p) (coeffs : Array Nat) :
    Option Adapter :=
  have : ZMod64.PrimeModulus p := ⟨hp⟩
  let f : FpPoly p := FpPoly.ofCoeffs (coeffs.map fun c => ZMod64.ofNat p c)
  if hm : f.leadingCoeff = 1 then
    if hd : 0 < FpPoly.degree f then
      if hr : Berlekamp.rabinTest f hm = true then
        some (Adapter.gfq f hd hp (Berlekamp.rabinTest_imp_irreducible f hm hr))
      else none
    else none
  else none

private instance : ZMod64.Bounds 3 := ⟨by decide, by decide⟩
private instance : ZMod64.Bounds 7 := ⟨by decide, by decide⟩
private instance : ZMod64.Bounds 251 := ⟨by decide, by decide⟩

/-- The prime field of a raw modulus, admitted by the checked primality
decision `Hex.Nat.isPrime?` within its default fuel. A composite modulus and
an exhausted search are both refused. -/
private def primeOf? (p : Nat) : Option Adapter :=
  match h : Hex.Nat.isPrime? p (Hex.Rand.ofSeed p) (Hex.Nat.defaultPrimeFuel p) with
  | .ok (true, _) => some (Adapter.primeOf p ((Hex.Nat.isPrime?_spec h).mp rfl))
  | _ => none

/-- The packed polynomial `Σ x^e` over the given exponents. -/
private def gf2poly (exponents : List Nat) : GF2Poly :=
  exponents.foldl (fun g e => g + GF2Poly.monomial e) 0

set_option compiler.extract_closed false in
/-- Named fields: `gfq5^4` is `F_5[a]/(a^4 + 2)`, `gfq3^2` and `gfq7^3` use
the Conway moduli `a^2 + 2a + 2` and `a^3 + 6a^2 + 4`, `gfq7^5` and
`gfq251^2`, of 16807 and 63001 elements, use `a^5 + a + 4` and `a^2 + 1`,
`gf2^n` are packed fields `F_2[a]/(a^n + irr)`, `gf2poly^n` are the
arbitrary-degree packed fields of the same moduli for `n = 16, 40`, and `prime:<p>` is the prime
field of any prime `p`, including `p ≥ 2^31`, on the portable route. Only the
requested field is built: closed-term extraction is off so that the others are
not constructed, with their tables, at startup. -/
private def field? : String → Option Adapter
  | "gfq5^4" => some (gf625 ())
  | "gfq3^2" => rabin 3 (by decide) #[2, 2, 1]
  | "gfq7^3" => rabin 7 (by decide) #[4, 0, 6, 1]
  | "gfq7^5" => rabin 7 (by decide) #[4, 1, 0, 0, 0, 1]
  | "gfq251^2" => rabin 251 (by decide) #[1, 0, 1]
  | "gf2^4" => Adapter.binary? 4 0b0011
  | "gf2^8" => Adapter.binary? 8 0x1B
  | "gf2^16" => Adapter.binary? 16 0x2D
  | "gf2^40" => Adapter.binary? 40 0x39
  | "gf2^63" => Adapter.binary? 63 0b11
  | "gf2poly^16" => Adapter.gf2nPoly? (gf2poly [16, 5, 3, 2, 0])
  | "gf2poly^40" => Adapter.gf2nPoly? (gf2poly [40, 5, 4, 3, 0])
  | name =>
    if name.startsWith "prime:" then (name.drop 6).toNat?.bind primeOf? else none

private def parseTerm (j : Json) : Except String (List Nat × Nat) := do
  let values ← j.getArr?
  if values.size != 2 then throw "term needs [exponents,code]"
  let powers ← values[0]!.getArr? >>= fun a => a.mapM Json.getNat?
  return (powers.toList, ← values[1]!.getNat?)

/-- The decimal digits of `n`. -/
private def pushNat (out : ByteArray) (n : Nat) : ByteArray := Id.run do
  if n < 10 then return out.push (48 + n).toUInt8
  let mut digits : Array UInt8 := #[]
  let mut m := n
  while m > 0 do
    digits := digits.push (48 + m % 10).toUInt8
    m := m / 10
  let mut out := out
  for i in [:digits.size] do out := out.push digits[digits.size - 1 - i]!
  return out

/-- The basis as the JSON array of `[[exponents],code]` term lists, written
directly as bytes: the same value as the `Json` tree of its terms, which
`Json.compress` spends a noticeable share of a checked run printing. -/
private def basisBytes (polynomials : Array Certificate.Polynomial) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 4096
  out := out.push '['.toUInt8
  for h : i in [:polynomials.size] do
    if i > 0 then out := out.push ','.toUInt8
    out := out.push '['.toUInt8
    let mut first := true
    for (exponents, code) in polynomials[i] do
      if !first then out := out.push ','.toUInt8
      first := false
      out := (out.push '['.toUInt8).push '['.toUInt8
      let mut head := true
      for e in exponents do
        if !head then out := out.push ','.toUInt8
        head := false
        out := pushNat out e
      out := (out.push ']'.toUInt8).push ','.toUInt8
      out := (pushNat out code).push ']'.toUInt8
    out := out.push ']'.toUInt8
  return out.push ']'.toUInt8

/-- Print the JSON object `fields` with the basis as its `basis` field, and a
newline. -/
private def printWithBasis (fields : List (String × Json))
    (polynomials : Array Certificate.Polynomial) : IO Unit := do
  let rest := (Json.mkObj fields).compress
  let out ← IO.getStdout
  out.write "{\"basis\":".toUTF8
  out.write (basisBytes polynomials)
  out.write ("," ++ (rest.drop 1).toString ++ "\n").toUTF8
  out.flush

private def terms (polynomials : Array Certificate.Polynomial) : Nat :=
  polynomials.foldl (fun n f => n + f.length) 0

@[noinline] private def time (action : Unit → α) (force : α → Nat) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let value := action ()
  let n := force value
  let stop ← IO.monoNanosNow
  if n == 0xFFFFFFFFFFFF then IO.println ""
  return (value, stop - start)

def run (checked candidateOnly : Bool) (route : Option Extension.Route) (path : String) :
    IO UInt32 := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let name ← IO.ofExcept (j.getObjValAs? String "field")
  let some A := field? name | throw (IO.userError s!"unknown field {name}")
  let n ← IO.ofExcept (j.getObjValAs? Nat "variables")
  let orderName ← IO.ofExcept (j.getObjValAs? String "order")
  let some order := TermOrder.ofName? orderName | throw (IO.userError "unknown order")
  let generators ← IO.ofExcept do
    let a ← j.getObjVal? "generators" >>= Json.getArr?
    a.mapM fun p => do
      let ts ← p.getArr?
      return (← ts.mapM parseTerm).toList
  let limits : Extension.Limits := { work := 1000000000000, route }
  if candidateOnly then
    let (candidate, candidateNanos) ← time (fun _ => A.computeWith n order limits generators)
      fun | .ok b => terms b + 1 | .error _ => 0
    match candidate with
    | .ok basis =>
      printWithBasis [("field", toJson name), ("candidateNanos", toJson candidateNanos)] basis
      return 0
    | .error e => IO.eprintln s!"candidate failed: {repr e}"; return 6
  let (result, basisNanos) ← time (fun _ => A.basisWith n order limits generators)
    fun | .success b _ => terms b.polynomials + 1 | _ => 0
  match result with
  | .success basis work =>
    if checked then
      printWithBasis [("field", toJson name), ("route", toJson (reprStr basis.route)),
        ("basisNanos", toJson basisNanos), ("work", toJson work)] basis.polynomials
      return 0
    let (candidate, candidateNanos) ← time (fun _ => A.computeWith n order limits generators)
      fun | .ok b => terms b + 1 | .error _ => 0
    let setting := A.setting n order
    let (accepted, checkNanos) ← time
      (fun _ => setting.checkBasis generators basis.polynomials basis.certificate)
      fun b => if b then 1 else 2
    let certificate := basis.certificate
    let reduces := certificate.pairs.foldl (fun k p => match p with | .reduce .. => k + 1 | _ => k) 0
    let quotientTerms := certificate.pairs.foldl (fun k p => match p with
      | .reduce _ _ qs => k + qs.foldl (fun m e => m + e.2.length) 0 | _ => k) 0
    let same := match candidate with | .ok b => b == basis.polynomials | .error _ => false
    printWithBasis [
      ("field", toJson name), ("route", toJson (reprStr basis.route)),
      ("candidateNanos", toJson candidateNanos),
      ("basisNanos", toJson basisNanos), ("checkNanos", toJson checkNanos),
      ("accepted", toJson accepted), ("candidateMatches", toJson same), ("work", toJson work),
      ("basisSize", toJson basis.polynomials.size), ("basisTerms", toJson (terms basis.polynomials)),
      ("forwardNodes", toJson certificate.forward.nodes.length),
      ("backwardNodes", toJson certificate.backward.nodes.length),
      ("pairEntries", toJson certificate.pairs.length), ("reduceEntries", toJson reduces),
      ("quotientTerms", toJson quotientTerms)] basis.polynomials
    return 0
  | .invalid i => IO.eprintln s!"invalid input polynomial {i}"; return 2
  | .rejected _ => IO.eprintln "certificate rejected"; return 3
  | .exhausted _ => IO.eprintln "work allowance exhausted"; return 4
  | .internal _ => IO.eprintln "internal failure"; return 5

end Hex.Groebner.ExtensionDriver

/-- Parse `[--checked | --candidate] [--route f4|buchberger] input.json`. -/
partial def parse (checked candidate : Bool) (route : Option Hex.Groebner.Extension.Route) :
    List String → Option (Bool × Bool × Option Hex.Groebner.Extension.Route × String)
  | ["--checked"] | ["--candidate"] => none
  | "--checked" :: rest => if candidate then none else parse true candidate route rest
  | "--candidate" :: rest => if checked then none else parse checked true route rest
  | "--route" :: "f4" :: rest => parse checked candidate (some .f4) rest
  | "--route" :: "buchberger" :: rest => parse checked candidate (some .buchberger) rest
  | [path] => some (checked, candidate, route, path)
  | _ => none

def main (args : List String) : IO UInt32 :=
  match parse false false none args with
  | some (checked, candidate, route, path) =>
    Hex.Groebner.ExtensionDriver.run checked candidate route path
  | none => do
    IO.eprintln "usage: hexgroebner_extension [--checked | --candidate] [--route f4|buchberger] input.json"
    return 1
