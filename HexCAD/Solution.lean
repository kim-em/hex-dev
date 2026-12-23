/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCAD.Decompose
public import Std.Data.HashSet

@[expose] public section

/-!
Solution formulas from the signs of projection factors at free cells.

Each free cell lies in a sign-invariant cell of the projection factors of the
free levels, so its *signature* (the vector of their signs at its sample) is
the signature of every point of the cell. The free cells partition the space
of free coordinates. When no true cell and false cell share a signature
(the decomposition is *projection-definable*), the disjunction over the true
signatures of the corresponding sign conditions is equivalent to the
quantified formula.

The construction follows Brown (2001). A sign condition on one factor is a
nonempty subset of `{-, 0, +}`, encoded as a three-bit mask. Factors are
dropped while the true and false signatures stay distinct; each true
signature becomes a conjunction, which is then widened, one factor at a time,
for as long as it admits no false signature (signatures that no cell
realizes are don't-cares); finally conjunctions covered by the others are
removed. A formula describing the false signatures is built the same way,
negated and put in negation normal form, and the candidate with fewer syntax
nodes is returned, the one from the true signatures on a tie.
-/

namespace Hex.CAD

open Hex Hex.RealFormula Hex.Coverings

variable {N : Nat}

/-- The bit of a sign: `1` negative, `2` zero, `4` positive. -/
def signBit (s : Int) : Nat := if s < 0 then 1 else if s = 0 then 2 else 4

/-- A conjunction of sign conditions, one three-bit mask per factor; `7` is
no condition. -/
abbrev Term := Array Nat

/-- Whether a signature satisfies every sign condition. -/
def Term.admits (t : Term) (sig : Array Int) : Bool :=
  (List.range t.size).all fun i => t[i]! &&& signBit sig[i]! != 0

/-- Restriction of signatures to the kept factors. -/
def restrict (keep : Array Bool) (sig : Array Int) : Array Int :=
  (List.range sig.size).foldl (fun acc i => if keep[i]! then acc.push sig[i]! else acc) #[]

/-- Distinct elements, preserving the first occurrence. -/
def dedup [BEq α] [Hashable α] (xs : Array α) : Array α :=
  (xs.foldl (fun (acc : Array α × Std.HashSet α) x =>
    if acc.2.contains x then acc else (acc.1.push x, acc.2.insert x)) (#[], {})).1

/-- Whether two signature sets are disjoint. -/
def disjoint (a b : Array (Array Int)) : Bool :=
  let bs : Std.HashSet (Array Int) := Std.HashSet.ofArray b
  a.all fun x => !bs.contains x

/-- The hash of the sign `v` at position `i`. A restriction hashes to the sum over its kept
positions (`keptHash`), so dropping a position subtracts one term. -/
def coordHash (i : Nat) (v : Int) : UInt64 := mixHash (hash i) (hash v)

/-- The sum of `coordHash` over the positions of `sig` that `keep` marks. Equal restrictions
keep the same positions with the same signs, so they have equal sums. -/
def keptHash (keep : Array Bool) (sig : Array Int) : UInt64 :=
  (List.range (min sig.size keep.size)).foldl
    (fun h i => if keep[i]! then h + coordHash i sig[i]! else h) 0

/-- `disjoint (yes.map (restrict trial)) (no.map (restrict trial))` for `trial := keep.set! i
false` and `i < keep.size`, given the `keptHash`es `hy` and `hn` under `trial`: only signatures
with equal hashes have their restrictions compared. -/
def disjointKept (keep : Array Bool) (i : Nat) (yes no : Array (Array Int))
    (hy hn : Array UInt64) : Bool :=
  let kept (sig : Array Int) : Array Int := (List.range (min sig.size keep.size)).foldl
    (fun acc k => if keep[k]! && k != i then acc.push sig[k]! else acc) #[]
  let buckets := (List.range yes.size).foldl (fun (b : Std.HashMap UInt64 (List Nat)) j =>
    b.alter hy[j]! fun js => some (j :: js.getD [])) {}
  (List.range no.size).all fun j => match buckets.get? hn[j]! with
    | none => true
    | some ks => let r := kept no[j]!; ks.all fun k => kept yes[k]! != r

/-- Drop factors, last first, while the restricted signatures stay distinct, running `tick`
before each trial. Each trial derives every signature's `keptHash` from the last in `O(1)`, so
it costs `O(|yes| + |no|)` plus a comparison per hash match. -/
def selectFactorsM {m : Type → Type} [Monad m] (tick : m Unit) (width : Nat)
    (yes no : Array (Array Int)) : m (Array Bool) := do
  let mut keep := Array.replicate width true
  let mut hy := yes.map (keptHash keep)
  let mut hn := no.map (keptHash keep)
  for j in [0:width] do
    tick
    let i := width - 1 - j
    let drop (s : Array Int) (h : UInt64) := if i < s.size then h - coordHash i s[i]! else h
    let ty := yes.mapIdx fun k s => drop s hy[k]!
    let tn := no.mapIdx fun k s => drop s hn[k]!
    if disjointKept keep i yes no ty tn then
      keep := keep.set! i false
      hy := ty
      hn := tn
  return keep

/-- Widen each position of a term while it admits no signature of `no`, running `tick` before
each position. `cnt[k]` counts the positions of the term that reject `no[k]`, so the term admits
`no[k]` exactly when `cnt[k] = 0`, and a candidate is checked in `O(|no|)`. -/
def widenM {m : Type → Type} [Monad m] (tick : m Unit) (no : Array (Array Int)) (t : Term) :
    m Term := do
  let mut t := t
  let rej (mask : Nat) (v : Int) : Nat := if mask &&& signBit v == 0 then 1 else 0
  let mut cnt := no.map fun s => (List.range t.size).foldl (fun n k => n + rej t[k]! (s.getD k 0)) 0
  for i in [0:t.size] do
    tick
    let mask := t[i]!
    if mask == 7 then continue
    let candidates := [7] ++ ([1, 2, 4].filter (· &&& mask == 0)).map (· ||| mask)
    for c in candidates do
      let trial := no.mapIdx fun k s => cnt[k]! - rej mask (s.getD i 0) + rej c (s.getD i 0)
      if trial.all (· != 0) then
        t := t.set! i c
        cnt := trial
        break
  return t

/-- Remove terms whose admitted signatures of `yes` are admitted by the
remaining terms, keeping a count of the kept terms admitting each signature, running `tick`
before each term's cover and each removal trial. -/
def pruneM {m : Type → Type} [Monad m] (tick : m Unit) (yes : Array (Array Int))
    (ts : Array Term) : m (Array Term) := do
  let cover : Array (Array Nat) ← ts.mapM fun t => do
    tick
    return ((List.range yes.size).filter fun j => Term.admits t yes[j]!).toArray
  let mut count : Array Nat := Array.replicate yes.size 0
  for c in cover do
    for j in c do count := count.modify j (· + 1)
  let mut keep := Array.replicate ts.size true
  -- Try to remove the most specific terms first.
  let width (t : Term) := t.foldl (fun acc b => acc + (if b == 7 then 0 else 1)) 0
  let order := (List.range ts.size).mergeSort fun i j => width ts[i]! ≥ width ts[j]!
  for i in order do
    tick
    if cover[i]!.all fun j => count[j]! > 1 then
      keep := keep.set! i false
      for j in cover[i]! do count := count.modify j (· - 1)
  return ((List.range ts.size).filterMap fun j => if keep[j]! then some ts[j]! else none).toArray

/-- Comparison of a nonempty proper sign mask. -/
def maskCmp : Nat → Cmp
  | 1 => .lt | 2 => .eq | 4 => .gt | 3 => .le | 6 => .ge | _ => .ne

/-- Left-nested conjunction, with unit `.tt`. -/
def conj (ps : List (QF n)) : QF n :=
  match ps with | [] => .tt | p :: ps => ps.foldl .and p

/-- Left-nested disjunction, with unit `.ff`. -/
def disj (ps : List (QF n)) : QF n :=
  match ps with | [] => .ff | p :: ps => ps.foldl .or p

/-- The formula of a set of terms over the kept factors. -/
def termsFormula (factors : Array (Poly n)) (ts : Array Term) : QF n :=
  disj <| ts.toList.map fun t =>
    conj <| (List.range t.size).filterMap fun i =>
      let m := t[i]!
      if m == 7 then none else some (.atom ⟨factors[i]!, maskCmp m⟩)

/-- Terms describing `yes` and excluding `no`, over the kept factors, running `tick` through
the widening and pruning. -/
def describeM {m : Type → Type} [Monad m] (tick : m Unit) (keep : Array Bool)
    (yes no : Array (Array Int)) : m (Array Term) := do
  let yes := dedup (yes.map (restrict keep))
  let no := dedup (no.map (restrict keep))
  let ts := dedup (← yes.mapM fun s => widenM tick no (s.map signBit))
  pruneM tick yes ts

/-- The factors that `keep` marks. -/
def keepFactors (keep : Array Bool) (xs : Array (Poly n)) : Array (Poly n) :=
  (List.range xs.size).foldl (fun acc i => if keep[i]! then acc.push xs[i]! else acc) #[]

/-- A solution formula in the free coordinates from the free cells, or
`none` when some true and false cells share a signature, running `tick` through the factor
selection, widening and pruning. -/
def solutionM {m : Type → Type} [Monad m] (tick : m Unit) (factors : Array (Poly n))
    (cells : Array (Array Int × Bool)) : m (Option (QF n)) := do
  let yes := dedup (cells.filterMap fun (s, b) => if b then some s else none)
  let no := dedup (cells.filterMap fun (s, b) => if b then none else some s)
  if yes.isEmpty then return some .ff
  if no.isEmpty then return some .tt
  if !disjoint yes no then return none
  let keep ← selectFactorsM tick factors.size yes no
  let kept := keepFactors keep factors
  let pos := termsFormula kept (← describeM tick keep yes no)
  let neg := (QF.not (termsFormula kept (← describeM tick keep no yes))).nnf
  return some (if neg.nodeCount < pos.nodeCount then neg else pos)

/-- A solution formula in the free coordinates from the free cells, or
`none` when some true and false cells share a signature: `solutionM` without a tick. -/
def solution (factors : Array (Poly n)) (cells : Array (Array Int × Bool)) : Option (QF n) :=
  Id.run (solutionM (pure ()) factors cells)

end Hex.CAD
