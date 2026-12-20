/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Hex.BenchOracle.Flint
public import Std.Data.HashMap
public import HexMvFactor.Families
public import LeanBench

public section

/-!
The FLINT `fmpz_mpoly_factor` arm of the `hex-mv-factor` comparisons.

Requests go through the shared persistent python-flint driver
(`scripts/oracle/flint_bench_driver.py`, op `fmpz_mpoly`/`factor`). Every
FLINT registration sets `warmupFirstIter`, so each benchmark child starts the
driver before its timed batch and reuses it across the inner repeats.
The warmup call also prepares the polynomial in the driver (op
`factor_prepare`), so a timed call is one constant-size request that runs
`fmpz_mpoly_factor` on the stored polynomial (op `factor_cached`); the JSON
and python-flint conversions of the input and of the factors stay outside the
timed region. The warmup reply is put in the same canonical form as the Hex
answer, so `compare` checks that the two systems agree up to units and factor
order. `runFlintOverhead` measures the framing cost of one request without
polynomial work, which is the part of a timed FLINT call that is not
`fmpz_mpoly_factor`.
-/

namespace Hex.MvFactorBench.Flint

open Lean (Json JsonNumber)
open Hex
open Hex.MvPoly

def termsJson {n : Nat} (p : P n) : Json :=
  Json.arr <| (p.termsList.map fun term =>
    Json.arr #[
      Json.arr (term.1.toList.map fun e => Json.num (JsonNumber.fromNat e)).toArray,
      Json.num (JsonNumber.fromInt term.2)]).toArray

private def expect (context : String) : Except String α → IO α
  | .ok value => return value
  | .error msg => throw <| IO.userError s!"FLINT factor reply: {context}: {msg}"

def jsonTerms (value : Json) : IO Terms := do
  let encoded ← expect "terms" value.getArr?
  encoded.toList.mapM fun term => do
    match (← expect "term" term.getArr?).toList with
    | [exps, coeff] =>
        let exps ← (← expect "exponents" exps.getArr?).toList.mapM fun e =>
          expect "exponent" e.getNat?
        return (exps, ← expect "coefficient" coeff.getInt?)
    | _ => throw <| IO.userError "FLINT factor reply: malformed term"

private def parseFactor (reply : Json) : IO Answer := do
  let content ← expect "content" (reply.getObjValAs? Int "content")
  let factors ← expect "factors" (reply.getObjVal? "factors" >>= Json.getArr?)
  let factors ← factors.toList.mapM fun entry => do
    match (← expect "factor" entry.getArr?).toList with
    | [terms, m] => return (← jsonTerms terms, ← expect "multiplicity" m.getNat?)
    | _ => throw <| IO.userError "FLINT factor reply: malformed factor"
  return canonical content factors

/-- Answers of the polynomials prepared in this benchmark child, by key. -/
initialize prepared : IO.Ref (Std.HashMap String Answer) ← IO.mkRef {}

/-- FLINT's factorization of `f`, in canonical form, timing only
`fmpz_mpoly_factor`. The first call for `key` (the warmup call of a
benchmark child) sends `f`, stores the constructed polynomial in the driver
under `key` and keeps the canonical answer. Each later call sends only `key`;
the driver factors the stored polynomial again and replies with the number of
factors, which must match the kept answer. -/
def flintFactor {n : Nat} (key : String) (f : P n) : IO Answer := do
  if let some answer := (← prepared.get)[key]? then
    let line := (Json.mkObj [("family", "fmpz_mpoly"), ("op", "factor_cached"),
      ("key", Json.str key)]).compress
    let count ← expect "count" (← Hex.BenchOracle.Flint.runLine
      "fmpz_mpoly" "factor_cached" line).getNat?
    unless count == answer.factors.length do
      throw <| IO.userError s!"FLINT factor_cached {key}: {count} factors, expected \
        {answer.factors.length}"
    return answer
  let answer ← parseFactor (← Hex.BenchOracle.Flint.runOp "fmpz_mpoly" "factor_prepare" #[
    ("key", Json.str key), ("nvars", Json.num (JsonNumber.fromNat n)), ("a", termsJson f)])
  prepared.modify (·.insert key answer)
  return answer

/-- Hex's factorization of `f` under `cfg`, in canonical form; a stopped
search is an error, so the registration fails rather than hashing a partial
answer. -/
def hexFactorWith {n : Nat} (cfg : MvFactor.Config) (f : P n) : IO Answer :=
  match MvFactor.factorWith cfg f with
  | .ok (D, _) => return answerOf D.raw
  | .error stopped =>
      let reason := match stopped.reason with
        | .zero => "zero"
        | .point attempts _ => s!"point after {attempts} attempts"
        | .lift _ => "lift"
        | .recombine levels => s!"recombine at {levels} levels"
        | .irreducible _ => "irreducible"
        | .random _ => "random"
      throw <| IO.userError s!"hex-mv-factor: factorization stopped: {reason}"

/-- `hexFactorWith` at `Config.default`, the public `factor?`. -/
def hexFactor {n : Nat} (f : P n) : IO Answer :=
  hexFactorWith MvFactor.Config.default f

/-- Steady-state framing and dispatch cost of one driver request. -/
def runFlintOverhead (_ : Unit) : IO Nat := do
  let _ ← Hex.BenchOracle.Flint.runOp "fmpz_mpoly" "overhead" #[]
  return 7

def hexConfig (family : String) (hash : UInt64) : LeanBench.FixedBenchmarkConfig :=
  { repeats := 5, maxSecondsPerCall := 60.0, minTotalSeconds := 0.2,
    warmupFirstIter := true, expectedHash := some hash,
    tags := #[scheduledHardwareTag, "mv-factor-comparator", family, "hex"] }

def flintConfig (family : String) (hash : UInt64) : LeanBench.FixedBenchmarkConfig :=
  { repeats := 5, maxSecondsPerCall := 60.0, minTotalSeconds := 0.2,
    warmupFirstIter := true, expectedHash := some hash,
    tags := #[scheduledHardwareTag, "mv-factor-comparator", family, "flint"] }

end Hex.MvFactorBench.Flint
