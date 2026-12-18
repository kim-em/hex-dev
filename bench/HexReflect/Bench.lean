/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexReflect
import LeanBench

/-!
Benchmark registrations for `hex-reflect`.

The registrations cover the SPEC's batch, normalization and
condition-deduplication costs, and the cost of quoting dense term lists. The
batch-sharing family quotes each entry's sparse normal form, at constant size
per entry. All but the batch-sharing family take pure
inputs; the batch-sharing family imports the
`HexReflect` environment once per process, outside the timed region, and runs
the session in `MetaM`:

* batch sharing: reflecting a batch of `n` constant-size inputs over four
  shared atoms through the real session (`reflectRingBatch`), with reification,
  cache lookup, sealing, conversion and proof reconstruction, `O(n)`;
* characteristic-aware normalization: converting a product of `n` distinct
  linear factors both without characteristic evidence and modulo a small
  characteristic, `2^n` output terms and `O(n 4^n)` work;
* term-list quotation: quoting the converted term list of a dense
  two-variable polynomial with `n` terms as a `Lean.Expr` literal, as consumers
  do for explicit polynomial arguments, `O(n)` syntax nodes, and a 64-term list
  over `n` atoms, `O(n)` syntax nodes;
* condition deduplication: `2n` conditions on `n` distinct propositions,
  expected `O(n)`.

Input construction is hoisted through `prep`. Timed targets return structural
hashes of their outputs so result traversal stays within the declared cost.
-/

namespace Hex.ReflectBench

open Hex Hex.Reflect
open Lean.Grind.CommRing (Expr)

/-! # Batch sharing -/

/-- A batch of `n` distinct commutative-ring inputs over four shared atoms,
reflected through the real session (`reflectRingBatch`) in an imported
environment. Entry `i` is `x_(i % 4) * x_((i + 1) % 4) + (i + 1)`, so every
atom recurs across the batch and every input is a distinct canonical source. -/
structure SessionInput where
  n : Nat
  /-- The imported environment, the local context declaring the atoms, and
  the inputs; `none` only when setup failed, which is reported on stderr. -/
  setup : Option (Lean.Environment × Lean.LocalContext × Array Lean.Expr)
  deriving Inhabited

instance : Hashable SessionInput where
  hash input := mixHash (hash input.n) (hash (input.setup.map (·.2.2.size)))

/-- The environment of the `HexReflect` umbrella, imported once per process.
The search path is the toolchain's library, `LEAN_PATH`, and this
executable's own `lib/lean` build directory, which must hold the `HexReflect`
oleans: with Lake's artifact cache enabled, build with
`LAKE_RESTORE_ARTIFACTS=true` (as CI does) so they are materialized there. -/
initialize sessionEnvRef : IO.Ref (Option Lean.Environment) ← IO.mkRef none

unsafe def sessionEnv : IO Lean.Environment := do
  if let some env ← sessionEnvRef.get then return env
  let appDir ← IO.appDir
  Lean.initSearchPath (← Lean.findSysroot) [appDir / ".." / "lib" / "lean"]
  Lean.enableInitializersExecution
  let env ← Lean.importModules #[{ module := `HexReflect }] {} (loadExts := true)
  sessionEnvRef.set (some env)
  return env

/-- Core context for a session run: no heartbeat limit, so the timing covers
the whole batch. -/
def sessionCore : Lean.Core.Context :=
  { fileName := "<hexreflect_bench>", fileMap := default, maxHeartbeats := 0 }

private def buildInputs (n : Nat) : Lean.MetaM (Lean.LocalContext × Array Lean.Expr) := do
  let int := Lean.mkConst ``Int
  let decls : Array (Lean.Name × Lean.Expr) :=
    (Array.range 4).map fun i => (Lean.Name.mkNum `x i, int)
  Lean.Meta.withLocalDeclsDND decls fun xs => do
    let mut inputs := #[]
    for i in [0:n] do
      let p ← Lean.Meta.mkAppM ``HMul.hMul #[xs[i % 4]!, xs[(i + 1) % 4]!]
      inputs := inputs.push (← Lean.Meta.mkAppM ``HAdd.hAdd #[p, Lean.toExpr (Int.ofNat (i + 1))])
    return (← Lean.getLCtx, inputs)

/-- Report a setup or run failure and stop the process, so `verify` fails. -/
def die {α : Type} [Inhabited α] (msg : String) : BaseIO α := do
  (IO.eprintln s!"hexreflect_bench: {msg}").catchExceptions fun _ => pure ()
  (IO.Process.exit 1 : IO α).catchExceptions fun _ => pure default

/-- Import the environment and build the inputs outside the timed region. -/
unsafe def prepSessionImpl (n : Nat) : SessionInput := unsafeBaseIO do
  match ← (do
      let env ← sessionEnv
      let ((lctx, inputs), _) ← (buildInputs n).toIO sessionCore { env }
      return (env, lctx, inputs)).toBaseIO with
  | .ok setup => return { n, setup := some setup }
  | .error e => die s!"session setup failed: {e}; the HexReflect oleans must be in \
    this build's lib/lean (set LAKE_RESTORE_ARTIFACTS=true with the Lake artifact cache)"

@[implemented_by prepSessionImpl]
opaque prepSession (n : Nat) : SessionInput

/-- Reflect the batch: reify every input, seal once, convert every entry and
reconstruct its interpretation proof. Returns a hash of the atom count and of
every entry's term count and proof; the proof contains the quoted normal form,
so the hash depends on every entry's terms. -/
unsafe def runSessionImpl (input : SessionInput) : UInt64 := unsafeBaseIO do
  let some (env, lctx, inputs) := input.setup | die "no session input"
  let run : Lean.MetaM UInt64 := do
    match ← reflectRingBatch inputs .grevlex with
    | .success batch _ =>
      return batch.entries.foldl
        (fun acc e => mixHash acc (mixHash (hash e.conversion.terms.length) (hash e.result.proof)))
        (hash batch.sealed.n)
    | o => throwError "the batch did not succeed: {o.toMessageData fun _ => m!""}"
  match ← (run.toIO sessionCore { env } { lctx }).toBaseIO with
  | .ok (h, _) => return h
  | .error e => die s!"session run failed: {e}"

@[implemented_by runSessionImpl]
opaque runSession (input : SessionInput) : UInt64

/-! # Characteristic-aware normalization -/

/-- The product of `n` distinct linear forms `x_i + 1` over `n` variables. -/
def prepProduct (n : Nat) : RingExpr :=
  (List.range n).foldl (fun acc i => .mul acc (.add (.var i) (.num 1))) (.num 1)

private def termsHash {n : Nat} (ts : List (Mono n × Int)) : UInt64 :=
  ts.foldl (fun acc t => mixHash acc (mixHash (hash t.1.toArray) (hash t.2))) (hash ts.length)

/-- Convert without characteristic evidence. -/
def runConvert (e : RingExpr) : UInt64 :=
  match convertTerms? (RingExpr.varBound e) none e with
  | some ts => termsHash ts
  | none => 0

/-- Convert modulo the characteristic `3`. -/
def runConvertChar3 (e : RingExpr) : UInt64 :=
  match convertTerms? (RingExpr.varBound e) (some 3) e with
  | some ts => termsHash ts
  | none => 0

/-! # Proof reconstruction -/

/-- A converted term list over two variables. -/
structure TermsInput where
  n : Nat
  terms : List (Mono 2 × Int)

instance : Hashable TermsInput where
  hash input := mixHash (hash input.n) (termsHash input.terms)

/-- The dense two-variable polynomial with `n` terms of the form
`(i + 1) * x^i * y^(n - i)`. -/
def prepTerms (n : Nat) : TermsInput :=
  { n
    terms := (List.range n).map fun i =>
      (Mono.mul (Mono.scale i (Mono.unit 0)) (Mono.scale (n - i) (Mono.unit 1)),
        Int.ofNat (i + 1)) }

/-- Quote the term list as a `Lean.Expr` literal, returning its hash. -/
def runQuoteTerms (input : TermsInput) : UInt64 :=
  hash (quoteTerms 2 input.terms)

/-- A converted term list of 64 terms over `n` atoms. -/
structure AtomTermsInput where
  n : Nat
  terms : List (Mono n × Int)

instance : Hashable AtomTermsInput where
  hash input := mixHash (hash input.n) (termsHash input.terms)

/-- 64 distinct terms over `n` atoms: term `i` is `(i + 1) * x_(i % n)^(i + 1)`,
a dense exponent vector of length `n`. -/
def prepAtomTerms (n : Nat) : AtomTermsInput :=
  { n
    terms := (List.range 64).map fun i =>
      (Vector.ofFn fun j : Fin n => if j.val = i % n then i + 1 else 0, Int.ofNat (i + 1)) }

/-- Quote the 64-term list over `n` atoms, returning its hash. -/
def runQuoteAtoms (input : AtomTermsInput) : UInt64 :=
  hash (quoteTerms input.n input.terms)

/-! # Condition deduplication -/

/-- `2n` conditions on `n` distinct propositions. -/
structure ConditionsInput where
  n : Nat
  conditions : Array Condition

instance : Hashable ConditionsInput where
  hash input := mixHash (hash input.n) (hash input.conditions.size)

/-- `2n` conditions on `n` distinct propositions, each occurring twice, the
second occurrences after all first ones. Both occurrences share one condition
record, so they have the same pointer-identity key and the second is a
duplicate. -/
def prepConditions (n : Nat) : ConditionsInput :=
  let firsts : Array Condition := (Array.range n).map fun i =>
    let p := Lean.mkConst (Lean.Name.mkNum `p i)
    { proposition := p, provider := `bench, source := p, operation := "pivot",
      reason := "nonzero" }
  { n, conditions := firsts ++ firsts }

/-- Deduplicate the conditions, returning the count kept, which is `n`. -/
def runDedupConditions (input : ConditionsInput) : UInt64 :=
  (dedupConditions input.conditions).size.toUInt64

/- Cost model: each of the `n` inputs has constant size over four shared
atoms. Reification, cache lookup (indexed by canonical source), conversion and
proof reconstruction cost a constant per input, the sealed context has four
atoms, and the result hash reads each entry once, so the batch costs `O(n)`. -/
setup_benchmark runSession n => n
  with prep := prepSession
  where {
    paramFloor := 64
    paramCeiling := 4096
    paramSchedule := .custom #[64, 128, 256, 512, 1024, 2048, 4096]
    maxSecondsPerCall := 20.0
    targetInnerNanos := 200000000
    signalFloorMultiplier := 1.0
  }

/- Cost model: core's `Poly.mul` multiplies the running product of `k`
factors, `2^k` terms, by `x_k + 1` term by term, merging each two-term partial
product into the running result, a sorted list of up to `2^(k+1)` terms. That
is `O(4^k)` monomial comparisons. Each comparison (`Mon.grevlex`) computes
both monomials' degrees and walks them, and a monomial of the product has up
to `k` variables, so it costs `O(k)`. Summed over the `n` factors, the
reference model is `n 4^n`. -/
setup_benchmark runConvert n => n * 4 ^ n
  with prep := prepProduct
  where {
    paramFloor := 4
    paramCeiling := 12
    paramSchedule := .custom #[4, 6, 8, 10, 12]
    maxSecondsPerCall := 10.0
    targetInnerNanos := 200000000
    signalFloorMultiplier := 1.0
  }

/- Cost model: the same expansion with every coefficient reduced modulo `3`;
no coefficient of this family vanishes, so the term count and the comparisons
are unchanged, `n 4^n`. -/
setup_benchmark runConvertChar3 n => n * 4 ^ n
  with prep := prepProduct
  where {
    paramFloor := 4
    paramCeiling := 12
    paramSchedule := .custom #[4, 6, 8, 10, 12]
    maxSecondsPerCall := 10.0
    targetInnerNanos := 200000000
    signalFloorMultiplier := 1.0
  }

/- Cost model: each term quotes to a constant number of syntax nodes, so the
literal has `O(n)` nodes. -/
setup_benchmark runQuoteTerms n => n
  with prep := prepTerms
  where {
    paramFloor := 16
    paramCeiling := 4096
    paramSchedule := .custom #[16, 64, 256, 1024, 4096]
    maxSecondsPerCall := 6.0
    targetInnerNanos := 200000000
    signalFloorMultiplier := 1.0
  }

/- Cost model: each of the 64 terms quotes its exponent vector of length `n`
as `n` literals, so the literal has `O(64 n)` nodes: the `O(terms · atoms)`
cost of quoting dense exponent vectors at a fixed term count. -/
setup_benchmark runQuoteAtoms n => n
  with prep := prepAtomTerms
  where {
    paramFloor := 16
    paramCeiling := 4096
    paramSchedule := .custom #[16, 64, 256, 1024, 4096]
    maxSecondsPerCall := 6.0
    targetInnerNanos := 200000000
    signalFloorMultiplier := 1.0
  }

/- Cost model: each of the `2n` insertions is one expected constant-time hash
membership test on the condition's identity fields, and at most one push, so
deduplication is expected `O(n)`. -/
setup_benchmark runDedupConditions n => n
  with prep := prepConditions
  where {
    paramFloor := 64
    paramCeiling := 65536
    paramSchedule := .custom #[64, 256, 1024, 4096, 16384, 65536]
    maxSecondsPerCall := 6.0
    targetInnerNanos := 200000000
    signalFloorMultiplier := 1.0
  }

end Hex.ReflectBench

def main (args : List String) : IO UInt32 :=
  LeanBench.Cli.dispatch args
