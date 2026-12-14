/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Driver.Input
public import HexGroebner.Basis

public section

open Lean

/-! Separate timings for each certification stage of one input. Each stage is
timed on its own, so the stages can be compared but are not a single pipeline:

* `candidateNanos`: unchecked fast candidate production (`computeWith` on plain
  F4, `route := .f4`, the route the traced stages run).
* `tracedNanos`: traced F4, which also yields the forward containment.
* `backwardNanos`, `pairNanos`: reverse containment and S-pair witnesses
  generated from the candidate polynomials alone.
* `guidedNanos`: traced F4 guided by the candidate, as in `certifyWith`.
* `verifyNanos`: independent native replay of the complete certificate;
  `verifyBytes` and `verifyTerms` are its cumulative allocation reservations.
* `certifyNanos`, `basisNanos`: the public checked `certifyWith` and
  `basisWith`, end to end.

`--replay-stages` also times the pure pieces of that replay on stderr: the
portable and native forward replay, the backward replay, the root comparisons,
the shape check, and the pair check both batched (`pairsCheck`, as replay runs
it) and row by row (`pairsPerRow`).

Kernel checking is measured separately: `--emit-lean FILE` writes the literal
certificate with a `decide +kernel` acceptance theorem, and `--emit-baseline FILE`
writes the same declarations without that theorem. `--emit-parts K` writes
the check in stages instead, with the pair list split into at most `K` parts, so that
the kernel does not hold every intermediate term of the whole check at once. -/

namespace Hex.Groebner.Driver.Certify

private def usage :=
  "hexgroebner_certify [--emit-lean FILE] [--emit-baseline FILE] [--emit-max-terms N] [--emit-parts K] [--replay-stages] input.json"

/-- Time one stage; its duration is also reported on stderr as soon as it ends,
so a run stopped by an external timeout still records its completed stages. -/
@[noinline] private def time (stage : String) (action : Unit → α) (force : α → Nat) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let value := action ()
  let n := force value
  let stop ← IO.monoNanosNow
  -- Keep the forced size observable so the value cannot be discarded.
  if n == 0xFFFFFFFFFFFF then IO.println ""
  IO.eprintln s!"stage {stage} {stop-start}"
  (← IO.getStderr).flush
  return (value, stop-start)

private def terms (polynomials : Array Certificate.Polynomial) : Nat :=
  polynomials.foldl (fun n f => n+f.length) 0

private def nodeTerms (nodes : List Certificate.Node) : Nat :=
  nodes.foldl (fun n node => match node with
    | .multiply f _ => n+f.length
    | _ => n) 0

private def quotientTerms (pairs : List Certificate.Pair) : Nat :=
  pairs.foldl (fun n pair => match pair with
    | .reduce _ _ qs => n+qs.foldl (fun m e => m+e.2.length) 0
    | .chain .. | .divide .. => n) 0

/-- Lean source for a term order; a block order's validity proof is left to
its `by decide` auto-parameter. -/
private def orderLiteral : TermOrder → String
  | .block blocks rest _ =>
      let parts := blocks.map fun (o, k) => s!"(.{o.name}, {k})"
      s!"(.block [{String.intercalate ", " parts}] .{rest.name})"
  | order => s!".{order.name}"

private def literal (context : Context) (generators basis : Array Certificate.Polynomial)
    (certificate : Certificate.Basis) (theorem? : Bool) : String :=
  let order := orderLiteral context.order
  s!"import HexGroebner.CertificateBasis\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n\n" ++
  "open Hex.Groebner\n\n" ++
  s!"def context : Context := ⟨⟨{context.field.modulus.toNat}, Hex.Nat.isPrimeTrial_isPrime (by decide +kernel), by decide⟩, {context.variables}, {order}⟩\n\n" ++
  s!"def generators : Array Certificate.Polynomial := {reprStr generators}\n\n" ++
  s!"def basis : Array Certificate.Polynomial := {reprStr basis}\n\n" ++
  s!"def certificate : Certificate.Basis :=\n  ⟨⟨{reprStr certificate.forward.nodes},\n    {reprStr certificate.forward.roots}⟩,\n   ⟨{reprStr certificate.backward.nodes},\n    {reprStr certificate.backward.roots}⟩,\n   {reprStr certificate.pairs}⟩\n" ++
  (if theorem? then "\ntheorem accepted : checkBasis context generators basis certificate = true := by\n  decide +kernel\n" else "")

/-- Split `pairs`, in order, into at most `parts` consecutive nonempty lists of about
equal quotient size. -/
private def split (parts : Nat) (pairs : List Certificate.Pair) : List (List Certificate.Pair) :=
  let target := (quotientTerms pairs + pairs.length) / parts + 1
  let (done, current, _) := pairs.foldl (fun (done, current, size) pair =>
    let size := size + quotientTerms [pair] + 1
    if size ≥ target then ((pair :: current).reverse :: done, [], 0)
    else (done, pair :: current, size)) ([], [], 0)
  let done := if current.isEmpty then done else current.reverse :: done
  done.reverse

/-- Lean source for the literal certificate checked in stages: each containment,
the shape, the packing base, the pair-list parts and the final table are decided
by separate `decide +kernel` declarations, so the kernel frees its reduction
caches between them; `accepted` assembles them by
`Setting.checkBasis_of_stages`. With `theorem? = false` only the declarations
of the data are written. -/
private def staged (context : Context) (generators basis : Array Certificate.Polynomial)
    (certificate : Certificate.Basis) (parts : Nat) (theorem? : Bool) : String := Id.run do
  let order := orderLiteral context.order
  let C := Coefficients.prime context.field.modulus.toNat
  let n := context.variables
  let heads := basis.map (Certificate.leading context.order)
  let chunks := split parts certificate.pairs
  if chunks.flatten != certificate.pairs then
    return "#guard false -- the pair list split does not restore the pair list\n"
  let B := Certificate.Packed.bound basis certificate.pairs
  let mut out := s!"import HexGroebner.CertificateBasis\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n\n" ++
    "open Hex.Groebner\n\n" ++
    s!"def context : Context := ⟨⟨{context.field.modulus.toNat}, Hex.Nat.isPrimeTrial_isPrime (by decide +kernel), by decide⟩, {context.variables}, {order}⟩\n\n" ++
    s!"def generators : Array Certificate.Polynomial := {reprStr generators}\n\n" ++
    s!"def basis : Array Certificate.Polynomial := {reprStr basis}\n\n"
  let mut index := 0
  for chunk in chunks do
    out := out ++ s!"def pairs{index} : List Certificate.Pair := {reprStr chunk}\n\n"
    index := index + 1
  let names := (List.range chunks.length).map (s!"pairs{·}")
  let pairs := match names with
    | [] => "[]"
    | _ => String.intercalate " ++ (" names ++ String.mk (List.replicate (names.length - 1) ')')
  out := out ++ s!"def certificate : Certificate.Basis :=\n  ⟨⟨{reprStr certificate.forward.nodes},\n    {reprStr certificate.forward.roots}⟩,\n   ⟨{reprStr certificate.backward.nodes},\n    {reprStr certificate.backward.roots}⟩,\n   {pairs}⟩\n"
  if !theorem? then return out
  let lit := "context.setting.coefficients context.variables context.order basis"
  let packed := s!"(basis.map (Certificate.leading context.order)) {B} (basis.map (Certificate.Packed.packPoly {B}))"
  out := out ++ "\ntheorem forward : Certificate.containment context.setting.coefficients context.variables generators basis certificate.forward = true := by\n  decide +kernel\n" ++
    "\ntheorem backward : Certificate.containment context.setting.coefficients context.variables basis generators certificate.backward = true := by\n  decide +kernel\n" ++
    "\ntheorem shape : Certificate.checkShape context.order basis = true := by\n  decide +kernel\n" ++
    s!"\ntheorem bound : Certificate.Packed.bound basis certificate.pairs = {B} := by\n  decide +kernel\n" ++
    s!"\ntheorem start : Certificate.Packed.start {lit} = true := by\n  decide +kernel\n"
  let mut table := 0
  let mut tables := #[]
  index := 0
  for chunk in chunks do
    let some next := Certificate.checkPairList C n context.order basis heads table chunk
      | return out ++ s!"\n#guard false -- the pair list fails at part {index}\n"
    out := out ++ s!"\ntheorem part{index} : Certificate.Packed.checkPairList {lit} {packed} {table} pairs{index} = some {next} := by\n  decide +kernel\n"
    tables := tables.push next
    table := next
    index := index + 1
  out := out ++ s!"\ntheorem final : Certificate.Packed.final (basis.map (Certificate.leading context.order)) basis.size {table} = true := by\n  decide +kernel\n"
  let parts := (List.range chunks.length).map (s!"part{·}")
  let chain := match parts.reverse with
    | [] => "rfl"
    | last :: rest => rest.foldl (fun acc p => s!"(Certificate.Packed.checkPairList_chain {p} {acc})") last
  out := out ++ s!"\ntheorem accepted : checkBasis context generators basis certificate = true :=\n  Setting.checkBasis_of_stages forward backward shape\n    (Certificate.Packed.checkPairs_of_stages bound start\n      {chain} final)\n"
  return out

private structure Options where
  lean : Option String := none
  base : Option String := none
  /-- Literal files are written only for bases with at most this many terms. -/
  maxTerms : Nat := 0
  /-- Also time the pure pieces of replay separately. -/
  replayStages : Bool := false
  /-- If positive, write the kernel file in at most this many pair-list stages. -/
  parts : Nat := 0
  deriving Inhabited

private def options : List String → Options → Except String (String × Options)
  | [filename], o => if filename.startsWith "--" then .error usage else .ok (filename,o)
  | "--emit-lean"::file::rest, o => options rest { o with lean := some file }
  | "--emit-baseline"::file::rest, o => options rest { o with base := some file }
  | "--replay-stages"::rest, o => options rest { o with replayStages := true }
  | "--emit-parts"::k::rest, o => match k.toNat? with
    | some k => options rest { o with parts := k }
    | none => .error usage
  | "--emit-max-terms"::n::rest, o => match n.toNat? with
    | some n => options rest { o with maxTerms := n }
    | none => .error usage
  | _, _ => .error usage

private def outcome {context : Context} {generators : Array Certificate.Polynomial}
    {expected : Option (Array Certificate.Polynomial)} : BasisResult context generators expected → String
  | .success .. => "success"
  | .invalid i _ => s!"invalid {i}"
  | .rejected .. => "rejected"
  | .computeExhausted r _ => s!"computeExhausted {repr r}"
  | .certificateExhausted r _ => s!"certificateExhausted {repr r}"
  | .representation .. => "representation"
  | .address _ => "address"
  | .internal _ => "internal"

def run (args : List String) : IO UInt32 := do
  let .ok (filename,opts) := options args {} | do IO.eprintln usage; return 2
  let parsed := Json.parse (← IO.FS.readFile filename) >>= Driver.parseInput
  let .ok (context,raw) := parsed | do IO.eprintln s!"invalid input: {parsed.toOption.isNone}"; return 2
  let limits : Limits := {
    work := 10^15
    -- `certifyWith` and `basisWith` cap the certificate allocation by
    -- `min packedBytes allocatedBytes`, so both match the standalone checks.
    packedBytes := 2^50
    monomials := 10^9
    pairs := 10^9
    rounds := 10^6
    matrixEntries := 10^12
    matrixRows := 10^10
    basis := 10^7
    route := .f4 }
  let budget : Certificate.Budget := {
    work := 10^15
    allocatedBytes := 2^50
    allocatedTerms := 10^11
    steps := 10^11
    nodes := 10^10
    pairs := 10^10 }
  let nodeLimit := 10^10
  let (fast,candidateNanos) ← time "candidate" (fun _ => computeWith context limits raw) fun
    | .candidate c _ => c.polynomials.size+1
    | _ => 1
  let .candidate _ _ := fast | do IO.eprintln "candidate production failed"; return 3
  -- The standalone traced runs use the same forward-derivation term allowance
  -- as the checked calls below.
  let (traced,tracedNanos) ← time "traced" (fun _ => Producer.resumeWith limits nodeLimit
      (Producer.begin context raw (scheduling := limits.scheduling)) budget.allocatedTerms) fun
    | .candidate c _ => c.polynomials.size+c.forward.nodes.length+1
    | _ => 1
  let .candidate candidate tracedStats := traced | do
    let reason := match traced with
      | .exhausted r _ => s!"exhausted {repr r}"
      | .traceExhausted _ => "traceExhausted"
      | .certificateExhausted r _ => s!"certificateExhausted {repr r}"
      | .representation _ _ => "representation"
      | .invalid _ _ => "invalid"
      | .internal _ _ => "internal"
      | .candidate .. => "candidate"
    IO.eprintln s!"traced F4 failed: {reason}"; return 3
  let basis := candidate.polynomials
  let (backward,backwardNanos) ← time "backward"
    (fun _ => (Producer.containment context budget basis candidate.generators).run {})
    fun (r,_) => match r with | .ok c => c.nodes.length+1 | .error _ => 1
  -- Emitted kernel certificates keep explicit quotient rows.
  let divide := opts.lean.isNone && opts.base.isNone
  let (pairs,pairNanos) ← time "pairs" (fun _ => (Producer.pairWitnesses context budget basis divide).run {})
    fun (r,_) => match r with | .ok ps => ps.length+1 | .error _ => 1
  let (.ok backward,backwardUsage) := backward | do IO.eprintln "reverse containment failed"; return 3
  let (.ok pairs,pairUsage) := pairs | do IO.eprintln "pair witnesses failed"; return 3
  let cover := basis.filterMap (Certificate.leading context.order ·) |>.map (·.1)
  let (guided,guidedNanos) ← time "guided"
    (fun _ => Producer.resumeWith limits nodeLimit
      (Producer.begin context raw (scheduling := limits.scheduling) (cover := cover)) budget.allocatedTerms)
    fun
    | .candidate c _ => c.polynomials.size+c.forward.nodes.length+1
    | _ => 1
  let (guidedRounds,guidedSame) := match guided with
    | .candidate c s => (s.rounds, c.polynomials == basis)
    | _ => (0,false)
  let certificate : Certificate.Basis := ⟨candidate.forward,backward,pairs⟩
  if opts.replayStages then
    let C := Coefficients.prime context.field.modulus.toNat
    let n := context.variables
    let (fv,_) ← time "replayForward"
      (fun _ => Certificate.replay C n candidate.generators certificate.forward.nodes #[])
      fun | some v => v.size+1 | none => 1
    let (bv,_) ← time "replayBackward"
      (fun _ => Certificate.replay C n basis certificate.backward.nodes #[])
      fun | some v => v.size+1 | none => 1
    let _ ← time "replayForwardNative"
      (fun _ => Certificate.replayAttempt context.field.modulus.toNat n candidate.generators
        certificate.forward.nodes certificate.forward.roots basis (2^64))
      fun | some (b, sizes, _) => if b then sizes.size+2 else 1 | none => 0
    let fv := fv.getD #[]
    let bv := bv.getD #[]
    let _ ← time "rootsForward" (fun _ => Certificate.checkContainmentFrom C n candidate.generators basis
      certificate.forward.roots fv) fun b => if b then 2 else 1
    let _ ← time "rootsBackward" (fun _ => Certificate.checkContainmentFrom C n basis candidate.generators
      certificate.backward.roots bv) fun b => if b then 2 else 1
    let _ ← time "shape" (fun _ => Certificate.checkShape context.order basis) fun b => if b then 2 else 1
    let _ ← time "pairsCheck" (fun _ => Certificate.checkPairsBatched C n context.order basis certificate.pairs)
      fun b => if b then 2 else 1
    let _ ← time "pairsPerRow" (fun _ => Certificate.checkPairs C n context.order basis certificate.pairs)
      fun b => if b then 2 else 1
  let (verified,verifyNanos) ← time "verify"
    (fun _ => Certificate.BasisVerification.verifyWith context budget candidate.generators basis certificate)
    fun | .checked _ u => u.work % 1000+1 | _ => 1
  let (accepted,verifyWork) := match verified with | .checked _ u => (true,u.work) | _ => (false,0)
  let verifyUsage : Certificate.Usage := match verified with
    | .checked _ u | .invalid _ u | .rejected u | .internal u => u
    | .exhausted _ s | .address s => s.usage
  let verifyOutcome := match verified with
    | .checked .. => "checked"
    | .invalid i _ => s!"invalid {i}"
    | .rejected .. => "rejected"
    | .exhausted r _ => s!"exhausted {repr r}"
    | .address _ => "address"
    | .internal _ => "internal"
  let checkedLimits : BasisLimits := { computation := limits, certificate := budget }
  let (certified,certifyNanos) ← time "certify"
    (fun _ => Hex.Groebner.certifyWith context checkedLimits candidate.generators basis)
    fun | .success _ u => u.work % 1000+1 | _ => 1
  let (complete,basisNanos) ← time "basis" (fun _ => Hex.Groebner.basisWith context checkedLimits candidate.generators)
    fun | .success _ u => u.work % 1000+1 | _ => 1
  let (certifyOk,certifyWork) := match certified with | .success _ u => (true,u.work) | _ => (false,0)
  let (basisOk,basisWork) := match complete with | .success _ u => (true,u.work) | _ => (false,0)
  let reduce := pairs.countP fun | .reduce .. => true | _ => false
  let chain := pairs.countP fun | .chain .. => true | _ => false
  let divided := pairs.countP fun | .divide .. => true | _ => false
  let s := basis.size
  let emit := decide (terms basis ≤ opts.maxTerms)
  if emit then
    if let some file := opts.lean then
      IO.FS.writeFile file (if opts.parts = 0 then literal context candidate.generators basis certificate true
        else staged context candidate.generators basis certificate opts.parts true)
    if let some file := opts.base then
      IO.FS.writeFile file (if opts.parts = 0 then literal context candidate.generators basis certificate false
        else staged context candidate.generators basis certificate opts.parts false)
  IO.println (Json.mkObj [
    ("basisSize",toJson s),("basisTerms",toJson (terms basis)),
    ("candidateNanos",toJson candidateNanos),("tracedNanos",toJson tracedNanos),
    ("tracedRounds",toJson tracedStats.rounds),("tracedWork",toJson tracedStats.work),
    ("backwardWork",toJson backwardUsage.work),("pairWork",toJson pairUsage.work),
    ("verifyWork",toJson verifyWork),("verifyBytes",toJson verifyUsage.allocatedBytes),
    ("verifyTerms",toJson verifyUsage.allocatedTerms),("certifyWork",toJson certifyWork),("basisWork",toJson basisWork),
    ("backwardNanos",toJson backwardNanos),("pairNanos",toJson pairNanos),
    ("guidedNanos",toJson guidedNanos),("guidedRounds",toJson guidedRounds),
    ("guidedSame",toJson guidedSame),
    ("verifyNanos",toJson verifyNanos),("verifyOutcome",toJson verifyOutcome),("accepted",toJson accepted),
    ("certifyNanos",toJson certifyNanos),("certifyOk",toJson certifyOk),
    ("certifyOutcome",toJson (outcome certified)),
    ("basisNanos",toJson basisNanos),("basisOk",toJson basisOk),
    ("basisOutcome",toJson (outcome complete)),
    ("emitted",toJson emit),
    ("forwardNodes",toJson candidate.forward.nodes.length),
    ("forwardFactorTerms",toJson (nodeTerms candidate.forward.nodes)),
    ("backwardNodes",toJson backward.nodes.length),
    ("backwardFactorTerms",toJson (nodeTerms backward.nodes)),
    ("unorderedPairs",toJson (s*(s-1)/2)),("denseCofactorSlots",toJson (s*s*s)),
    ("reduceEntries",toJson reduce),("chainEntries",toJson chain),("divideEntries",toJson divided),
    ("coprimePairs",toJson (s*(s-1)/2-reduce-chain-divided)),
    ("quotientTerms",toJson (quotientTerms pairs))]).compress
  return 0

end Hex.Groebner.Driver.Certify
