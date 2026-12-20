/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CertificateNode
public import HexGroebner.CertificateCombination

@[expose] public section

/-! Native replay of a shared prime-field derivation. `replayAttemptPortable`
is the specification: on its supported range it returns the result of comparing
every target with its root in the portable `replay`, together with the term
count of every value and the exponent bit length of every product, which
compiled basis replay uses to charge the same reservations as the portable
replay. Compiled code calls an approved native evaluator; any `none` falls back
to the portable replay. -/

namespace Hex.Groebner.Certificate

/-- Target comparison at explicit roots; `checkRoots` restated over
`CertificateNode`. -/
def rootsMatch (targets : Array Polynomial) (roots : Array Nat) (values : Array Polynomial) : Bool :=
  (List.finRange targets.size).all fun i =>
    match values[roots[i.val]?.getD values.size]? with
    | none => false
    | some value => Hex.MvPoly.Kernel.beq value targets[i]

/-- Native word operations of one node: `n + 1` words per operand term of an
addition or scaling, and per row term of a product's balanced merges. -/
def nodeCost (n : Nat) (values : Array Polynomial) : Node → Nat
  | .add l r => (n + 1) * ((values[l]?.getD []).length + (values[r]?.getD []).length)
  | .scale _ i => (n + 1) * (values[i]?.getD []).length
  | .multiply f i => (n + 1) * (f.length * (values[i]?.getD []).length * (f.length.log2 + 4))
  | _ => 0

/-- Native words of scratch and results per node. -/
def nodeWords : Nat := 32

/-- Native words of scratch per generator and target. -/
def entryWords : Nat := 8

/-- Native word operations of a whole replay: every generator and target with
its terms, every node with its scratch and results, every factor term, and every
node's arithmetic. -/
def replayCost (n : Nat) (generators targets : Array Polynomial) (nodes : List Node)
    (values : Array Polynomial) : Nat :=
  entryWords * (generators.size + targets.size) +
    (n + 1) * (generators.foldl (fun t f => t + f.length) 0 + targets.foldl (fun t f => t + f.length) 0) +
    nodeWords * nodes.length +
    nodes.foldl (fun t node => t + match node with
      | .multiply f _ => (n + 1) * f.length
      | _ => 0) 0 +
    nodes.foldl (fun total node => total + nodeCost n values node) 0

/-- The largest native cost, independent of the caller's cap. -/
def replayCeiling : Nat := 2^62

/-- Bit length of a coordinate, as recorded by `exponent`. -/
def exponentBits (e : Nat) : Nat := if e == 0 then 0 else e.log2 + 1

/-- Largest coordinate bit length of a polynomial. -/
def maxBits (f : Polynomial) : Nat :=
  f.foldl (fun m t => t.1.foldl (fun m e => max m (exponentBits e)) m) 0

/-- Bit length recorded for a product node, and zero for every other node. -/
def nodeBits : Node → Polynomial → Nat
  | .multiply .., v => maxBits v
  | _, _ => 0

/-- The native range: `2 ≤ p < 2^32`, at most 4096 variables, one root per
target, and fitting generators, targets and multiplication factors. -/
def replaySupported (p n : Nat) (generators : Array Polynomial) (nodes : List Node)
    (roots : Array Nat) (targets : Array Polynomial) : Bool :=
  2 ≤ p && p < 4294967296 && n ≤ 4096 && roots.size == targets.size &&
    generators.all (combinationFits p n) && targets.all (combinationFits p n) &&
    nodes.all fun
      | .multiply f _ => combinationFits p n f
      | _ => true

/-- Pure model of the native attempt: on the supported range, when the
derivation replays with fitting values and a cost within `cap` and
`replayCeiling`, the root
comparison, every value's term count and every product's exponent bit length;
`none` otherwise. -/
def replayAttemptPortable (p n : Nat) (generators : Array Polynomial) (nodes : List Node)
    (roots : Array Nat) (targets : Array Polynomial) (cap : Nat) :
    Option (Bool × Array Nat × Array Nat) :=
  if replaySupported p n generators nodes roots targets then
    match replay (.prime p) n generators nodes #[] with
    | none => none
    | some values =>
      if values.all (combinationFits p n) &&
          decide (replayCost n generators targets nodes values ≤ min cap replayCeiling) then
        some (rootsMatch targets roots values, values.map List.length,
          ((nodes.zip values.toList).map fun (node, v) => nodeBits node v).toArray)
      else none
  else none

/-- Native packed replay (`lean_hex_groebner_replay`, in `ffi/replay.c`). All
arguments are borrowed; no Lean object is retained or mutated. The provider
validates `replaySupported` while unpacking generators, targets and factors
into rows of `uint32` exponents and a residue, evaluates every node in order
with the canonical operations of the portable replay (linear merges dropping
zero sums, scaling dropping zero products, products as balanced merges of
translated rows), and returns `none` on any failed reference, scalar, product
exponent at or above `2^31` or exceeded cost, and otherwise compares every
target with its root. The input part of `replayCost` is checked by walking the
lists before anything is allocated and each node's part before the node is
evaluated, so the work and storage of a call are linear in `min cap
replayCeiling`. On the
supported range every replayed value is canonical, so equal polynomials are
equal lists; agreement with this body is the audited native obligation,
exercised by `ReplayNativeConformance`. Values are freed after their last
reference unless they are roots, and all scratch is freed before return;
allocation failure aborts through the Lean runtime. -/
@[extern "lean_hex_groebner_replay"]
def replayAttempt (p n : @& Nat) (generators : @& Array Polynomial) (nodes : @& List Node)
    (roots : @& Array Nat) (targets : @& Array Polynomial) (cap : @& Nat) :
    Option (Bool × Array Nat × Array Nat) :=
  replayAttemptPortable p n generators nodes roots targets cap

/-- A native answer is the portable replay's root comparison on canonical
inputs. -/
theorem replayAttempt_some {p n : Nat} {generators : Array Polynomial} {nodes : List Node}
    {roots : Array Nat} {targets : Array Polynomial} {cap : Nat} {answer : Bool}
    {sizes bits : Array Nat}
    (h : replayAttempt p n generators nodes roots targets cap = some (answer, sizes, bits)) :
    replaySupported p n generators nodes roots targets = true ∧
      ∃ values, replay (.prime p) n generators nodes #[] = some values ∧
        rootsMatch targets roots values = answer := by
  unfold replayAttempt replayAttemptPortable at h
  split at h
  · rename_i hs
    refine ⟨hs, ?_⟩
    split at h
    · cases h
    · rename_i values hv
      split at h
      · cases h
        exact ⟨values, hv, rfl⟩
      · cases h
  · cases h

end Hex.Groebner.Certificate
