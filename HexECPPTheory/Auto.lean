/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexECPPTheory.Compact
public import HexECPP.Search
public meta import HexECPP.Search
public import HexPrimalityTheory.NormNum

/-!
# Automatic elliptic curve fallback for `primality?`

Importing this module lets ordinary `primality?` try Hex's built-in elliptic
curve primality search, with one fixed seed and a reduced finite allocation
(`Hex.ECPP.autoBudget`). Subjects of more than 160 bits are offered to the
search before Pocklington construction; smaller subjects only after
construction exhausts. When the search fails, the other route still runs.

The suggestion is a complete `ecpp using (ecpp_cert% "rows" using leaf)`
replacement. It checks the saved certificate without searching, so the final
proof needs only `HexECPPTheory.Compact`. `primality?` checks the proof in
Lean's kernel before suggesting it. Search failure does not imply
compositeness; `primality? (method := ecpp) (bits := 512)` has a larger
allocation.
-/

@[expose] public section

open Lean Elab Meta

namespace Hex.ECPP.Auto

/-- Subjects with more bits than this are offered to elliptic search before
Pocklington construction. On the frozen portfolio corpus, construction proves
every subject of at most 133 bits under default heartbeats; from 164 bits it
fails on some subjects, after more heartbeats than the default limit allows,
while this search succeeds or fails within seconds. -/
meta def earlyBits : Nat := 160

/-- Allocations shared by every recursive search step. Exhausting one of these,
rather than a local portfolio, is what a larger explicit allocation can help. -/
meta def shared (r : Resource) : Bool :=
  r matches .candidates | .roots | .nonresidues | .points | .factorWork | .scalarWork
    | .polynomialWork | .outputBits | .memo

/-- Describe a bounded search failure with its allocation and spent counters. -/
meta def describe (bits : Nat) (e : SearchError) (s : SearchStats) : String :=
  let b := autoBudget bits
  let hint := if shared e.resource then
    "; `primality? (method := ecpp) (bits := 512)` has a larger allocation" else ""
  s!"ECPP seed {autoSeed} stopped at {repr e.resource} with unresolved subject \
    {e.subject}; allocation {b.maxCandidates} candidates, {b.maxRoots} roots, \
    {b.maxNonresidues} nonresidues, {b.maxPoints} points, {b.maxFactorWork} factor \
    work, {b.maxScalarWork} scalar work, {b.maxPolynomialWork} polynomial work; \
    spent {s.candidates} candidates, {s.roots} roots, {s.nonresidues} nonresidues, \
    {s.points} points, {s.factorWork} factor work, {s.scalarWork} scalar work, \
    {s.polynomialWork} polynomial work{hint}"

/-- Elliptic rows above the terminal certificate. -/
meta def rows : Cert → Nat
  | .base _ => 0
  | .step _ _ _ _ _ _ _ child => rows child + 1

/-- Run the automatic search as one effect, so that it completes before the
next phase boundary rather than wherever its result is first used. -/
@[noinline] meta def search (n bits : Nat) : IO SearchResult :=
  pure (produce n autoSeed (autoBudget bits))

set_option hygiene false in
/-- Search with the automatic allocation, convert the result to its frozen
form, check it, and propose the exact replacement. The caller elaborates the
replacement and checks its proof in the kernel. -/
meta def suggest : Hex.PrimalityTactic.SuggestionProducer := fun request => do
  let n := request.subject
  let bits := n.log2 + 1
  if bits > maxBits then
    return .declined s!"ECPP admits at most {maxBits} bits; the subject has {bits} bits"
  if request.constructionLimit == 0 then
    return .declined "a zero construction allowance disables ECPP"
  Core.checkSystem "ECPP search"
  let result ← search n bits
  Core.checkSystem "ECPP conversion"
  let c ← match result.result with
    | .error e => return .exhausted (describe bits e result.state.stats)
    | .ok c => pure c
  -- Before construction, a certificate with no elliptic row is only a
  -- Pocklington certificate in disguise; construction yields a plainer one.
  if request.early && rows c == 0 then
    return .declined "ECPP found no elliptic row; deferring to construction"
  validateCert c
  let source := frozenRows c
  let frozen ← match convertText defaultImportBudget source (terminalCert c) with
    | .error e => throwError "ECPP: frozen conversion failed at row {e.row}: {repr e.kind}"
    | .ok frozen => pure frozen
  discard <| certProof frozen n request.expression
  Core.checkSystem "ECPP preflight"
  let compact ← compactSyntax source frozen
  if request.predicate == ``Hex.Nat.Prime then
    return .proposed (← `(tactic| exact Hex.Nat.prime_iff.mpr (by ecpp using ($compact))))
  return .proposed (← `(tactic| ecpp using ($compact)))

/-- The registration discovered by ordinary `primality?`. -/
meta def suggestionExtension : Hex.PrimalityTactic.SuggestionExtension :=
  ⟨Hex.PrimalityTactic.suggestionVersion, ``suggest, earlyBits⟩

end Hex.ECPP.Auto
